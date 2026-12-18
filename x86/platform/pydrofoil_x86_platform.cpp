// C interface to the hand-written parts of the sail-x86 system emulator: physical
// memory, devices, interrupt controllers, MSRs and floating point operations.
// Everything is in the Model class, see sail_x86_model.h. The functions here are
// called by cplatform.py.

#include "pydrofoil_x86_platform.h"
#include "sail_x86_model.h"
#include "x86-helpers.h"
#include <algorithm>
#include <fcntl.h>
#include <poll.h>
#include <unistd.h>

using x86::Model;

// The devices keep the state of their timers in private members. To be able to
// compute when the next one is due without changing sail-x86, get pointers to
// these members: access checks don't apply to the arguments of an explicit
// template instantiation.
template <typename Tag, auto Member> struct Expose {
  friend constexpr auto member(Tag) { return Member; }
};
#define EXPOSE(Class, field)                                                   \
  struct Class##_##field { friend constexpr auto member(Class##_##field); };   \
  template struct Expose<Class##_##field, &Class::field>;
#define PRIVATE(object, Class, field) ((object).*member(Class##_##field{}))

EXPOSE(CMOS, regs)
EXPOSE(LocalAPIC, lvt)
EXPOSE(LocalAPIC, current)
EXPOSE(LocalAPIC, divide)
EXPOSE(LocalAPIC, last_time)
EXPOSE(LocalAPIC, remainder)
EXPOSE(IDEChannel, master)
EXPOSE(IDEChannel, slave)
EXPOSE(IDEDevice, next_block_pending)
EXPOSE(IDEDevice, next_block_at)
EXPOSE(FloppyController, irq_delay)

namespace {

constexpr u64 NEVER = ~0ULL;

struct Platform : Model {
  u64 result[3] = {}; // of the last operation with a wide result
  u64 instructions = 0;
  u64 next_pit_tick = 0;
  u64 tsc_frac = 0;
  u64 ips = 1; // million instructions per virtual second
  bool poll_stdin = false;
  bool interactive = false;

  void store_result(const lbits &bv) {
    u8 buf[24] = {};
    memcpy(buf, bv.bytes, std::min<size_t>(bv.len / 8, sizeof(buf)));
    memcpy(result, buf, sizeof(result));
  }

  // The following is the main loop of x86-system-sim.cpp, without the display.

  static constexpr u64 PIT_CYCLES_PER_TICK = 1193; // one millisecond
  static constexpr u64 TSC_PER_PIT_TICK = PIT_CYCLES_PER_TICK * 1000000000ULL / 1193182;

  // wait for up to timeout milliseconds
  void read_stdin(int timeout) {
    if (!poll_stdin) return;
    struct pollfd pfd = {STDIN_FILENO, POLLIN, 0};
    if (poll(&pfd, 1, timeout) <= 0) return;
    u8 buf[64];
    ssize_t n = ::read(STDIN_FILENO, buf, sizeof(buf));
    if (n <= 0) poll_stdin = false;
    for (ssize_t i = 0; i < n; i++) uart.rx_push(buf[i]);
  }

  void pit_tick() {
    kbd.tick();
    if (pit.tick(PIT_CYCLES_PER_TICK)) pulse_irq(0);
  }

  // The main loop of sail-x86 calls the devices after every instruction. That is
  // too slow, particularly with a JIT. Instead, pydrofoil counts instructions
  // and calls advance only
  // - when something that depends on time is due, see instructions_until_event
  // - before the guest accesses a device, and after that instruction.
  // The result is the same as that of a call after every instruction.
  void advance(u64 count) {
    u64 before = instructions;
    instructions += count;
    tsc_frac += 1000 * count; // 1 GHz TSC: 1000 cycles per instruction at 1 MIPS
    tsc += tsc_frac / ips;
    tsc_frac %= ips;
    if ((before >> 10) != (instructions >> 10)) read_stdin(0);
    if (instructions >= next_pit_tick) {
      pit_tick();
      next_pit_tick = instructions + 1000 * ips;
    }
    for (u64 i = 0; i < count && PRIVATE(floppy, FloppyController, irq_delay) > 0; i++)
      floppy.tick();
    set_irq(4, uart.has_irq());
    set_irq(1, kbd.has_data());
  }

  // Would z__check_pending_irq do anything? Can return true unnecessarily.
  bool need_irq_check() {
    auto ide_changed = [this](IDEChannel &ide, unsigned irq) {
      return ide.irq_pending || ide.irq_asserted != irq_lines[irq] ||
             ide_deadline(ide) <= tsc;
    };
    return floppy.irq_pending || cmos.has_irq() != irq_lines[8] ||
           ide_changed(ide0, 14) || ide_changed(ide1, 15) ||
           lapic.pending() >= 0 || pic_slave.has_pending() ||
           (pic_connected() && pic_master.has_pending());
  }

  // z__check_pending_smi also closes the SMRAM after the end of an SMI handler
  bool need_smi_check() const { return smi_pending || phys_mem.smram_active; }

  // The deadlines are values of the TSC, which counts virtual nanoseconds. They
  // can be too early, but not too late.

  u64 ide_deadline(IDEChannel &ide) {
    auto deadline = [](IDEDevice &dev) {
      return PRIVATE(dev, IDEDevice, next_block_pending)
                 ? PRIVATE(dev, IDEDevice, next_block_at) : NEVER;
    };
    return std::min(deadline(PRIVATE(ide, IDEChannel, master)),
                    deadline(PRIVATE(ide, IDEChannel, slave)));
  }

  u64 lapic_deadline() {
    u64 current = PRIVATE(lapic, LocalAPIC, current);
    if (!current || (PRIVATE(lapic, LocalAPIC, lvt)[0] & 0x10000)) return NEVER;
    u32 divide = PRIVATE(lapic, LocalAPIC, divide); // like LocalAPIC::advance
    unsigned shift = ((divide & 3) | ((divide & 8) >> 1)) + 1;
    u64 length = current * 10 * (1u << (shift & 7));
    return PRIVATE(lapic, LocalAPIC, last_time) + length -
           PRIVATE(lapic, LocalAPIC, remainder);
  }

  u64 cmos_deadline() {
    constexpr u64 SECOND = 1000000000;
    const auto &regs = PRIVATE(cmos, CMOS, regs);
    u8 enabled = regs[0x0B];
    // nothing new happens until the guest acknowledges a pending interrupt
    if ((regs[0x0C] & 0x80) || (regs[0x0A] & 0x70) != 0x20) return NEVER;
    u64 res = NEVER;
    if (enabled & 0x30) res = (tsc / SECOND + 1) * SECOND; // update, alarm
    unsigned rate = regs[0x0A] & 15;
    if ((enabled & 0x40) && rate) { // periodic, like CMOS::update
      unsigned shift = rate <= 2 ? rate + 6 : rate - 1;
      u64 ticks = (tsc % SECOND) * 32768 / SECOND;
      u64 next = ((ticks >> shift) + 1) << shift;
      res = std::min(res, tsc / SECOND * SECOND + (next * SECOND + 32767) / 32768);
    }
    return res;
  }

  // after how many instructions does advance need to be called at the latest?
  // at least 1
  u64 instructions_until_event() {
    u64 res = next_pit_tick - instructions;
    if (poll_stdin) res = std::min(res, 1024 - (instructions & 1023));
    int irq_delay = PRIVATE(floppy, FloppyController, irq_delay);
    if (irq_delay > 0) res = std::min<u64>(res, irq_delay);
    u64 deadline = std::min({lapic_deadline(), cmos_deadline(),
                             ide_deadline(ide0), ide_deadline(ide1)});
    // if it is in the past need_irq_check returns true
    if (deadline > tsc && deadline - tsc < res * 1000 / ips + 1000)
      res = std::min(res, ((deadline - tsc) * ips - tsc_frac + 999) / 1000);
    return std::max<u64>(res, 1);
  }

  // The floppy controller is the only device that writes to RAM. Remember where,
  // because pydrofoil needs to know whether code was overwritten.
  u64 dma_addr = 0, dma_count = 0;

  template <typename Func> void port_out(u64 port, unsigned size, Func func) {
    u16 p = port;
    if (p + size <= 0x3F0 || p > 0x3F7) {
      func();
      return;
    }
    u64 addr = dma.get_addr(2);
    u16 count = dma.get_count(2) + 1;
    func();
    if (dma.get_addr(2) != addr) {
      dma_addr = addr;
      dma_count = count;
    }
  }

  // Pass the time until there is an interrupt, or until the TSC reaches the
  // deadline. If somebody can type something a virtual millisecond takes a real
  // one, otherwise time passes as quickly as possible.
  bool wait_for_interrupt(u64 deadline) {
    while (!interrupt_pending() && !should_exit) {
      if (tsc >= deadline) return false;
      if (interactive) {
        if (poll_stdin) read_stdin(1);
        else usleep(1000);
      } else {
        read_stdin(0);
      }
      if (uart.has_irq()) set_irq(4, true);
      tsc += TSC_PER_PIT_TICK;
      pit_tick();
      set_irq(1, kbd.has_data());
    }
    return true;
  }
};

void write_stdout(u8 ch) { (void)!::write(STDOUT_FILENO, &ch, 1); }

lbits make_f80(u64 low, u64 high) {
  lbits res;
  create_lbits(&res);
  res.len = 80;
  memcpy(res.bytes, &low, 8);
  memcpy(res.bytes + 8, &high, 2);
  return res;
}

Platform *P(void *p) { return static_cast<Platform *>(p); }

} // namespace

extern "C" {

// returns NULL if the RAM can't be allocated
void *pydrofoil_x86_new(u64 ram_size) {
  Platform *p = new Platform();
  if (!p->phys_mem.init(ram_size)) {
    delete p;
    return nullptr;
  }
  p->cmos.set_ram_size(ram_size);
  p->fw_cfg.set_ram_size(ram_size);
  p->kbd.a20_gate = &p->za20_enabled;
  p->uart.output_fn = write_stdout;
  p->next_pit_tick = 1000;
  return p;
}

void pydrofoil_x86_free(void *p) { delete P(p); }

void pydrofoil_x86_set_ips(void *p, u64 ips) {
  P(p)->ips = ips;
  P(p)->next_pit_tick = 1000 * ips;
}

void pydrofoil_x86_set_bios_debug(void *p, u64 value) { P(p)->bios_debug = value != 0; }

void pydrofoil_x86_connect_stdin(void *p) {
  P(p)->poll_stdin = true;
  P(p)->interactive = isatty(STDIN_FILENO);
}

// ---------------------------------------------------------------------------
// memory

void *pydrofoil_x86_ram(void *p) { return P(p)->phys_mem.ram_ptr(); }

void pydrofoil_x86_load_rom(void *p, const char *data, u64 len) {
  PhysicalMemory &mem = P(p)->phys_mem;
  mem.load_rom(reinterpret_cast<const u8 *>(data), len);
  // Like x86-system-sim.cpp: point all interrupt vectors to an IRET, for BIOS
  // calls that happen before there is a handler.
  mem.write8(0x400, 0xCF);
  for (int i = 0; i < 256; i++) {
    mem.write16(i * 4, 0x400);
    mem.write16(i * 4 + 2, 0);
  }
}

void pydrofoil_x86_load_vga_rom(void *p, const char *data, u64 len) {
  std::vector<u8> rom(data, data + len);
  u8 sum = 0;
  for (u8 byte : rom) sum += byte;
  if (len) rom[len - 1] -= sum; // the bytes of an option ROM must add up to 0
  P(p)->phys_mem.load_vga_rom(rom.data(), len, 0xFEB00000ULL);
  P(p)->pci.vga_rom_size = (u32)len;
}

// for up to 8 bytes
u64 pydrofoil_x86_read(void *p, u64 addr, u64 numbytes) {
  u64 res = 0;
  P(p)->phys_mem.read_bytes(addr, &res, numbytes);
  return res;
}

void pydrofoil_x86_write(void *p, u64 addr, u64 numbytes, u64 value) {
  P(p)->phys_mem.write_bytes(addr, &value, numbytes);
}

// ---------------------------------------------------------------------------
// disks, all of these return 0 if the file can't be used

u64 pydrofoil_x86_open_hda(void *p, const char *path) { return P(p)->ide0.open_disk(path); }
u64 pydrofoil_x86_open_cdrom(void *p, const char *path) { return P(p)->ide1.open_cdrom(path); }
u64 pydrofoil_x86_open_fda(void *p, const char *path) {
  if (!P(p)->floppy.open(path)) return 0;
  P(p)->cmos.set_floppy(true);
  return 1;
}
void pydrofoil_x86_set_boot_order(void *p, const char *order) { P(p)->cmos.set_boot_order(order); }

// ---------------------------------------------------------------------------
// I/O ports. Port writes can change the A20 gate.

u64 pydrofoil_x86_port_in8(void *p, u64 port) { return P(p)->z__port_in8(port) & 0xFF; }
u64 pydrofoil_x86_port_in16(void *p, u64 port) { return P(p)->z__port_in16(port) & 0xFFFF; }
u64 pydrofoil_x86_port_in32(void *p, u64 port) { return P(p)->z__port_in32(port) & 0xFFFFFFFF; }
void pydrofoil_x86_port_out8(void *p, u64 port, u64 value) {
  P(p)->port_out(port, 1, [&] { P(p)->z__port_out8(port, value); });
}
void pydrofoil_x86_port_out16(void *p, u64 port, u64 value) {
  P(p)->port_out(port, 2, [&] { P(p)->z__port_out16(port, value); });
}
void pydrofoil_x86_port_out32(void *p, u64 port, u64 value) {
  P(p)->port_out(port, 4, [&] { P(p)->z__port_out32(port, value); });
}
// the number of bytes in RAM that a device has written since the last call
u64 pydrofoil_x86_take_dma_count(void *p) {
  u64 res = P(p)->dma_count;
  P(p)->dma_count = 0;
  return res;
}
u64 pydrofoil_x86_dma_addr(void *p) { return P(p)->dma_addr; }
u64 pydrofoil_x86_get_a20(void *p) { return P(p)->za20_enabled; }
void pydrofoil_x86_set_a20(void *p, u64 value) { P(p)->za20_enabled = value != 0; }

// ---------------------------------------------------------------------------
// time, interrupts, system registers

u64 pydrofoil_x86_get_tsc(void *p) { return P(p)->tsc; }
// Tell the devices that count instructions were executed. Must not be more than
// what pydrofoil_x86_until_event returned.
void pydrofoil_x86_advance(void *p, u64 count) { P(p)->advance(count); }
// What needs to be done before the next instruction? bit 0: should_exit or
// take_reboot, bit 1: check_pending_irq, bit 2: check_pending_smi
u64 pydrofoil_x86_attention(void *p) {
  u64 res = P(p)->should_exit || P(p)->reboot_pending || P(p)->kbd.reboot_requested;
  if (P(p)->need_irq_check()) res |= 2;
  if (P(p)->need_smi_check()) res |= 4;
  return res;
}
u64 pydrofoil_x86_until_event(void *p) { return P(p)->instructions_until_event(); }
u64 pydrofoil_x86_wait_for_interrupt(void *p, u64 deadline) {
  return P(p)->wait_for_interrupt(deadline);
}
// returns the vector or -1
i64 pydrofoil_x86_check_pending_irq(void *p) {
  sail_int res;
  P(p)->z__check_pending_irq(&res, UNIT);
  return res.value;
}
u64 pydrofoil_x86_check_pending_smi(void *p) { return P(p)->z__check_pending_smi(UNIT); }
u64 pydrofoil_x86_should_exit(void *p) { return P(p)->should_exit; }
// did the guest ask for a reboot since the last call?
u64 pydrofoil_x86_take_reboot(void *p) {
  bool res = P(p)->reboot_pending || P(p)->kbd.reboot_requested;
  P(p)->reboot_pending = P(p)->kbd.reboot_requested = false;
  return res;
}
u64 pydrofoil_x86_read_cr8(void *p, u64 cr8) {
  P(p)->zCR8 = cr8;
  return P(p)->z__read_cr8(UNIT);
}
void pydrofoil_x86_write_cr8(void *p, u64 value) { P(p)->z__write_cr8(value); }
u64 pydrofoil_x86_rdmsr(void *p, u64 msr) { return P(p)->z__rdmsr(msr); }
void pydrofoil_x86_wrmsr(void *p, u64 msr, u64 value) { P(p)->z__wrmsr(msr, value); }

// ---------------------------------------------------------------------------
// display: one character of the 80x25 text screen

u64 pydrofoil_x86_screen_char(void *p, u64 row, u64 col) {
  u64 offset = (P(p)->vga.start_addr() + row * 80 + col) * 2;
  return P(p)->phys_mem.read8(0xB8000 + (offset & 0x7FFF));
}

// ---------------------------------------------------------------------------
// floating point. 80-bit arguments are passed as two u64. Wide results are
// stored and fetched with pydrofoil_x86_result.

u64 pydrofoil_x86_result(void *p, u64 index) { return P(p)->result[index]; }
void pydrofoil_x86_set_x87_cw(void *p, u64 cw) { P(p)->zx87_cw = cw; }

void pydrofoil_x86_ldmxcsr(void *p, u64 value) { P(p)->z__ldmxcsr(value); }
u64 pydrofoil_x86_stmxcsr(void *p) { return P(p)->z__stmxcsr(UNIT); }
u64 pydrofoil_x86_take_fp_flags(void *p) { return P(p)->z__take_fp_flags(UNIT); }
void pydrofoil_x86_put_fp_flags(void *p, u64 flags) { P(p)->z__put_fp_flags(flags); }
u64 pydrofoil_x86_peek_x87_flags(void *p) { return P(p)->z__peek_x87_flags(UNIT); }
u64 pydrofoil_x86_take_x87_flags(void *p) { return P(p)->z__take_x87_flags(UNIT); }

#define U_U(name)                                                              \
  u64 pydrofoil_x86_##name(void *p, u64 a) { return P(p)->z__##name(a); }
#define U_UU(name)                                                             \
  u64 pydrofoil_x86_##name(void *p, u64 a, u64 b) { return P(p)->z__##name(a, b); }
#define U_UUU(name)                                                            \
  u64 pydrofoil_x86_##name(void *p, u64 a, u64 b, u64 c) {                     \
    return P(p)->z__##name(a, b, c);                                           \
  }
#define U_UUUU(name)                                                           \
  u64 pydrofoil_x86_##name(void *p, u64 a, u64 b, u64 c, u64 d) {              \
    return P(p)->z__##name(a, b, c, d);                                        \
  }
#define STORE_RESULT(...)                                                      \
  lbits res;                                                                   \
  create_lbits(&res);                                                          \
  __VA_ARGS__;                                                                 \
  P(p)->store_result(res)
#define L_LL(name)                                                             \
  void pydrofoil_x86_##name(void *p, u64 a0, u64 a1, u64 b0, u64 b1) {         \
    STORE_RESULT(P(p)->z__##name(&res, make_f80(a0, a1), make_f80(b0, b1)));   \
  }
#define L_L(name)                                                              \
  void pydrofoil_x86_##name(void *p, u64 a0, u64 a1) {                         \
    STORE_RESULT(P(p)->z__##name(&res, make_f80(a0, a1)));                     \
  }
#define L_U(name)                                                              \
  void pydrofoil_x86_##name(void *p, u64 a) {                                  \
    STORE_RESULT(P(p)->z__##name(&res, a));                                    \
  }
#define L_(name)                                                               \
  void pydrofoil_x86_##name(void *p) { STORE_RESULT(P(p)->z__##name(&res, UNIT)); }
#define U_L(name)                                                              \
  u64 pydrofoil_x86_##name(void *p, u64 a0, u64 a1) {                          \
    return P(p)->z__##name(make_f80(a0, a1));                                  \
  }
#define U_LL(name)                                                             \
  u64 pydrofoil_x86_##name(void *p, u64 a0, u64 a1, u64 b0, u64 b1) {          \
    return P(p)->z__##name(make_f80(a0, a1), make_f80(b0, b1));                \
  }

U_U(f32_sqrt)
U_U(f64_sqrt)
U_U(f64_to_f32)
U_U(f32_to_f64)
U_U(f32_rcp)
U_U(f32_rsqrt)
U_U(int32_to_f32)
U_U(int64_to_f32)
U_U(uint32_to_f32)
U_U(uint64_to_f32)
U_U(int32_to_f64)
U_U(int64_to_f64)
U_U(uint32_to_f64)
U_U(uint64_to_f64)
U_U(f32_to_int32)
U_U(f32_to_int64)
U_U(f32_to_int32_trunc)
U_U(f32_to_int64_trunc)
U_U(f32_to_uint32)
U_U(f32_to_uint64)
U_U(f32_to_uint32_trunc)
U_U(f32_to_uint64_trunc)
U_U(f64_to_int32)
U_U(f64_to_int64)
U_U(f64_to_int32_trunc)
U_U(f64_to_int64_trunc)
U_U(f64_to_uint32)
U_U(f64_to_uint64)
U_U(f64_to_uint32_trunc)
U_U(f64_to_uint64_trunc)
U_U(f32_getexp)
U_U(f64_getexp)
U_U(f32_rcp14)
U_U(f64_rcp14)
U_U(f32_rsqrt14)
U_U(f64_rsqrt14)
U_U(f32_rcp28)
U_U(f64_rcp28)
U_U(f32_rsqrt28)
U_U(f64_rsqrt28)
U_U(f32_exp2)
U_U(f64_exp2)
U_U(int16_to_f16)
U_U(f16_to_int16)
U_U(f16_to_int16_trunc)
U_U(int32_to_f16)
U_U(f16_to_int32)
U_U(f16_to_int32_trunc)
U_U(int64_to_f16)
U_U(f16_to_int64)
U_U(f16_to_int64_trunc)
U_U(uint16_to_f16)
U_U(f16_to_uint16)
U_U(f16_to_uint16_trunc)
U_U(uint32_to_f16)
U_U(f16_to_uint32)
U_U(f16_to_uint32_trunc)
U_U(uint64_to_f16)
U_U(f16_to_uint64)
U_U(f16_to_uint64_trunc)
U_U(f16_to_f32)
U_U(f16_to_f64)
U_U(f32_to_f16)
U_U(f64_to_f16)
U_U(f16_sqrt)
U_U(f16_getexp)
U_U(f16_rcp)
U_U(f16_rsqrt)

U_UU(f32_add)
U_UU(f32_sub)
U_UU(f32_mul)
U_UU(f32_div)
U_UU(f32_min)
U_UU(f32_max)
U_UU(f64_add)
U_UU(f64_sub)
U_UU(f64_mul)
U_UU(f64_div)
U_UU(f64_min)
U_UU(f64_max)
U_UU(f32_round)
U_UU(f64_round)
U_UU(f32_compare)
U_UU(f64_compare)
U_UU(f16_compare)
U_UU(f32_scalef)
U_UU(f64_scalef)
U_UU(f32_rndscale)
U_UU(f64_rndscale)
U_UU(f32_getmant)
U_UU(f64_getmant)
U_UU(f32_reduce)
U_UU(f64_reduce)
U_UU(f16_add)
U_UU(f16_sub)
U_UU(f16_mul)
U_UU(f16_div)
U_UU(f16_min)
U_UU(f16_max)
U_UU(f16_scalef)
U_UU(f16_rndscale)
U_UU(f16_getmant)
U_UU(f16_reduce)

U_UUU(f32_fmadd)
U_UUU(f32_fmsub)
U_UUU(f32_fnmadd)
U_UUU(f32_fnmsub)
U_UUU(f64_fmadd)
U_UUU(f64_fmsub)
U_UUU(f64_fnmadd)
U_UUU(f64_fnmsub)
U_UUU(vdpbf16ps_elem)
U_UUU(f16_fmadd)
U_UUU(f16_fmsub)
U_UUU(f16_fnmadd)
U_UUU(f16_fnmsub)

U_UUUU(f32_fixupimm)
U_UUUU(f64_fixupimm)

L_LL(f80_add)
L_LL(f80_sub)
L_LL(f80_mul)
L_LL(f80_div)
L_LL(f80_scale)
L_LL(f80_atan2)
L_LL(f80_yl2x)
L_LL(f80_yl2xp1)
L_LL(f80_prem)
L_LL(f80_prem1)

L_L(f80_sqrt)
L_L(f80_abs)
L_L(f80_chs)
L_L(f80_sin)
L_L(f80_cos)
L_L(f80_sincos)
L_L(f80_2xm1)
L_L(f80_tan)
L_L(f80_extract_exponent)
L_L(f80_extract_significand)
L_L(f80_round)
L_L(f80_from_bcd)
L_L(f80_to_bcd)

L_U(f80_from_f32)
L_U(f80_from_f64)
L_U(f80_from_int32)
L_U(f80_from_int64)
L_U(f80_from_int16)

L_(f80_zzero)
L_(f80_one)
L_(f80_log2_10)
L_(f80_log2_e)
L_(f80_pi)
L_(f80_log10_2)
L_(f80_ln_2)

U_L(f80_to_f32)
U_L(f80_to_f64)
U_L(f80_to_int16)
U_L(f80_to_int32)
U_L(f80_to_int64)
U_L(f80_to_int16_trunc)
U_L(f80_to_int32_trunc)
U_L(f80_to_int64_trunc)
U_L(f80_classify)

U_LL(f80_compare)

} // extern "C"
