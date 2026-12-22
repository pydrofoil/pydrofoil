import os
import sys

from rpython.rlib import jit
from rpython.rlib.rarithmetic import r_uint, intmask
from rpython.rlib.rrandom import Random
from rpython.rtyper.lltypesystem import rffi, lltype

from pydrofoil import bitvector
from pydrofoil.bitvector import Integer
from pydrofoil.mem import (FlatMemory, Version, MEM_STATUS_IMMUTABLE,
        MEM_STATUS_MUTABLE, MEM_STATUS_NORMAL)
from pydrofoil.supportcode import *
from pydrofoil.supportcode import Globals as BaseGlobals
from x86 import cplatform, vector

# Support code for the x86-64 model https://github.com/shina-lab/sail-x86
#
# Only system emulation is supported, not the emulation of user programs and
# Linux syscalls. The functions called x86_* implement the externs that the
# model declares in model/extern.sail, see name_externs in targetx86.py. Most of
# them call the C++ code that sail-x86 uses for the same purpose, see
# cplatform.py.


class UnimplementedExtern(Exception):
    def __init__(self, name):
        self.name = name

    def __str__(self):
        return "extern not implemented: " + self.name


# the generated code, set by get_main
outx86 = None

DEFAULT_RAM_SIZE = 256 * 1024 * 1024
MAX_RAM_SIZE = 2048 * 1024 * 1024 # devices and ROM are above that

TLB_SIZE = 1024
NO_PAGE = r_uint(-1) # not a valid virtual page number


class Globals(BaseGlobals):
    _immutable_fields_ = ["platform", "ram", "ram_size", "tlb_tags", "tlb_pages"]

    # see the section about devices below
    instructions = 0 # does not include steps
    steps = 0
    next_event = 1
    devices_touched = True
    need_irq_check = True
    need_smi_check = True

    # see patch_fetch_interpreter
    fetch_page = NO_PAGE
    fetch_base = r_uint(0)

    def __init__(self, ram_size=DEFAULT_RAM_SIZE):
        assert 0x110000 <= ram_size <= MAX_RAM_SIZE
        self.platform = cplatform.new(r_uint(ram_size))
        if not self.platform:
            raise MemoryError
        self.ram = RAM(cplatform.ram(self.platform), ram_size)
        self.ram_size = r_uint(ram_size)
        self.random = Random(1) # deterministic for now
        self.tlb_tags = [r_uint(0)] * TLB_SIZE
        self.tlb_pages = [r_uint(0)] * TLB_SIZE


# ____________________________________________________________
# physical memory

# Most accesses are to plain RAM, they are done directly. Everything else, ie
# interrupt vectors, VGA memory, ROM, memory mapped devices, and unmapped
# addresses, is handled in C++.

class RAM(FlatMemory):
    """ The RAM that the C++ code has allocated. Keeps track of which words
    contain code, like FlatMemory. Data accesses are often not aligned on x86,
    therefore they are done without splitting them up. """

    _immutable_fields_ = ["ptr"]

    def __init__(self, ptr, size):
        self.size = size
        self.ptr = rffi.cast(rffi.CCHARP, ptr)
        self.mem = rffi.cast(rffi.UNSIGNEDP, ptr)
        self.status = [MEM_STATUS_NORMAL] * (size // 8)
        self.version = Version()
        self.mmap = False # it is not ours
        self.base_addr = 0

    def fetch(self, addr, numbytes):
        return self.read(addr, numbytes, executable_flag=True)

    def read_data(self, addr, numbytes):
        ptr = rffi.ptradd(self.ptr, intmask(addr))
        if numbytes == 1:
            return r_uint(ord(ptr[0]))
        elif numbytes == 2:
            return r_uint(rffi.cast(lltype.Unsigned, rffi.cast(rffi.USHORTP, ptr)[0]))
        elif numbytes == 4:
            return r_uint(rffi.cast(lltype.Unsigned, rffi.cast(rffi.UINTP, ptr)[0]))
        else:
            assert numbytes == 8
            return r_uint(rffi.cast(lltype.Unsigned, rffi.cast(rffi.ULONGP, ptr)[0]))

    def write_data(self, addr, numbytes, value):
        first = addr >> 3
        last = (addr + r_uint(numbytes - 1)) >> 3
        if (self.status[first] == MEM_STATUS_IMMUTABLE or
                self.status[last] == MEM_STATUS_IMMUTABLE):
            if self.read_data(addr, numbytes) != value:
                self.invalidate_range(addr, numbytes)
        ptr = rffi.ptradd(self.ptr, intmask(addr))
        if numbytes == 1:
            ptr[0] = chr(intmask(value & 0xff))
        elif numbytes == 2:
            rffi.cast(rffi.USHORTP, ptr)[0] = rffi.cast(rffi.USHORT, value)
        elif numbytes == 4:
            rffi.cast(rffi.UINTP, ptr)[0] = rffi.cast(rffi.UINT, value)
        else:
            assert numbytes == 8
            rffi.cast(rffi.ULONGP, ptr)[0] = rffi.cast(rffi.ULONG, value)

    @jit.dont_look_inside
    def invalidate_range(self, addr, numbytes):
        """ the bytes at addr are changed """
        index = intmask(addr >> 3)
        last = intmask((addr + r_uint(numbytes - 1)) >> 3)
        last = min(last, len(self.status) - 1)
        while index <= last:
            if self.status[index] == MEM_STATUS_IMMUTABLE:
                self._invalidate(r_uint(index))
            index += 1


def _is_plain_ram(machine, addr, numbytes):
    end = addr + r_uint(numbytes)
    if addr < 0xC0000 and end > 0xA0000:
        return False # VGA memory or SMRAM
    return addr < machine.g.ram_size and end <= machine.g.ram_size

def _is_access_size(numbytes):
    return numbytes == 1 or numbytes == 2 or numbytes == 4 or numbytes == 8


def phys_read(machine, addr, numbytes):
    """ read up to 8 bytes """
    assert 0 < numbytes <= 8
    # reads of interrupt vectors that are 0 have a special case in C++
    if (_is_access_size(numbytes) and addr >= 0x400 and
            _is_plain_ram(machine, addr, numbytes)):
        return machine.g.ram.read_data(addr, numbytes)
    if addr >= machine.g.ram_size:
        touch_devices(machine)
    return cplatform.read(machine.g.platform, addr, r_uint(numbytes))


def phys_fetch(machine, addr, numbytes):
    """ read 1, 2, 4, or 8 bytes of an instruction """
    if addr >= 0x400 and _is_plain_ram(machine, addr, numbytes):
        return machine.g.ram.fetch(addr, numbytes)
    return phys_read(machine, addr, numbytes)


def phys_write(machine, addr, numbytes, value):
    """ write up to 8 bytes """
    assert 0 < numbytes <= 8
    if _is_access_size(numbytes) and _is_plain_ram(machine, addr, numbytes):
        machine.g.ram.write_data(addr, numbytes, value)
        return
    if addr >= machine.g.ram_size:
        touch_devices(machine)
    else:
        machine.g.ram.invalidate_range(addr, numbytes)
    cplatform.write(machine.g.platform, addr, r_uint(numbytes), value)


def _phys_read_byte(machine, addr):
    return phys_read(machine, addr, 1)

def _phys_write_byte(machine, addr, value):
    phys_write(machine, addr, 1, value)


def _bytes_from_bits(numbits):
    assert numbits > 0 and numbits & 7 == 0
    return numbits >> 3


def _topmost_word_size(numbytes):
    # wide values are processed in 8-byte words, the topmost one can be smaller
    res = numbytes & 7
    if res == 0:
        return 8
    return res


@unwrap("o i")
def x86_read_mem(machine, addr, numbits):
    numbytes = _bytes_from_bits(numbits)
    if numbytes <= 8:
        return bitvector.from_ruint(numbits, phys_read(machine, addr, numbytes))
    return _read_mem_wide(machine, addr, numbytes)


# The width is determined by the instruction, therefore it's constant in a trace
# and the loops can be unrolled.

@jit.unroll_safe
def _read_mem_wide(machine, addr, numbytes):
    topsize = _topmost_word_size(numbytes)
    offset = numbytes - topsize
    res = bitvector.from_ruint(
        topsize * 8, phys_read(machine, addr + r_uint(offset), topsize))
    while offset > 0:
        offset -= 8
        res = res.append_64(phys_read(machine, addr + r_uint(offset), 8))
    return res


@unwrap("o i o")
def x86_write_mem(machine, addr, numbits, data):
    numbytes = _bytes_from_bits(numbits)
    assert data.size() == numbits
    if numbytes <= 8:
        phys_write(machine, addr, numbytes, data.touint())
    else:
        _write_mem_wide(machine, addr, numbytes, data)
    return ()


@jit.unroll_safe
def _write_mem_wide(machine, addr, numbytes, data):
    offset = 0
    while offset < numbytes:
        size = min(8, numbytes - offset)
        word = data.subrange_unwrapped_res((offset + size) * 8 - 1, offset * 8)
        phys_write(machine, addr + r_uint(offset), size, word)
        offset += size


def _translate_all(machine, addr, numbytes, access):
    """ Translate the virtual address of every byte. Returns None if that
    caused a (Sail) exception. """
    res = [r_uint(0)] * numbytes
    for i in range(numbytes):
        res[i] = outx86.func_ztranslate_addr(machine, addr + r_uint(i), access)
        if machine.have_exception:
            return None
    return res


@unwrap("o i o")
def x86_mem_read_crossing(machine, addr, numbits, access):
    numbytes = _bytes_from_bits(numbits)
    paddrs = _translate_all(machine, addr, numbytes, access)
    if paddrs is None:
        return bitvector.from_ruint(numbits, r_uint(0)) # ignored by the caller
    topsize = _topmost_word_size(numbytes)
    index = numbytes - 1
    word = r_uint(0)
    for i in range(topsize):
        word = (word << 8) | _phys_read_byte(machine, paddrs[index])
        index -= 1
    res = bitvector.from_ruint(topsize * 8, word)
    while index >= 0:
        word = r_uint(0)
        for i in range(8):
            word = (word << 8) | _phys_read_byte(machine, paddrs[index])
            index -= 1
        res = res.append_64(word)
    return res


@unwrap("o i o")
def x86_mem_write_crossing(machine, addr, numbits, data):
    # translate everything first, to not write anything if there is a fault
    numbytes = _bytes_from_bits(numbits)
    assert data.size() == numbits
    paddrs = _translate_all(
        machine, addr, numbytes, outx86.Enum_zPTAccess.zPT_Write)
    if paddrs is None:
        return ()
    for i in range(numbytes):
        byte = data.subrange_unwrapped_res(i * 8 + 7, i * 8)
        _phys_write_byte(machine, paddrs[i], byte)
    return ()


# The software TLB caches the translation of 4 KB pages. It is direct-mapped. A
# tag is the virtual page number shifted left by two, plus a bit for whether the
# entry can be used for writes, plus a bit for whether it is valid.

TLB_VALID = r_uint(1)
TLB_WRITABLE = r_uint(2)

def x86_tlb_lookup(machine, linear, is_write):
    page = linear >> 12
    index = intmask(page & (TLB_SIZE - 1))
    tag = machine.g.tlb_tags[index]
    if tag & ~TLB_WRITABLE != (page << 2) | TLB_VALID or (
            is_write and not tag & TLB_WRITABLE):
        return outx86.Union_zoptionzIbzK_zNonezIbzK.singleton
    paddr = (machine.g.tlb_pages[index] << 12) | (linear & 0xfff)
    return outx86.Union_zoptionzIbzK_zSomezIbzK(bitvector.from_ruint(64, paddr))

def x86_tlb_insert(machine, linear, paddr, is_write):
    page = linear >> 12
    index = intmask(page & (TLB_SIZE - 1))
    tag = (page << 2) | TLB_VALID
    if is_write:
        tag |= TLB_WRITABLE
    machine.g.tlb_tags[index] = tag
    machine.g.tlb_pages[index] = paddr >> 12
    if intmask(machine.g.fetch_page & (TLB_SIZE - 1)) == index:
        machine.g.fetch_page = NO_PAGE
    return ()

def x86_tlb_flush(machine, _):
    tags = machine.g.tlb_tags
    for i in range(TLB_SIZE):
        tags[i] = r_uint(0)
    machine.g.fetch_page = NO_PAGE
    return ()

def patch_translate_addr(outx86):
    """ Look into the TLB first, without allocating an option. This is the same
    thing that the model does. """
    func = outx86.func_ztranslate_addr
    assert func.func_code.co_varnames[:3] == ("machine", "zlinear", "zaccess")

    def translate_addr(machine, zlinear, zaccess):
        if ((machine._reg_zCR0 >> 31) & 1 and (machine._reg_zEFER >> 10) & 1 and
                zaccess != outx86.Enum_zPTAccess.zPT_ImplicitWrite):
            page = zlinear >> 12
            index = intmask(page & (TLB_SIZE - 1))
            tag = machine.g.tlb_tags[index]
            if zaccess != outx86.Enum_zPTAccess.zPT_Write:
                tag |= TLB_WRITABLE
            if tag == (page << 2) | TLB_WRITABLE | TLB_VALID:
                return (machine.g.tlb_pages[index] << 12) | (zlinear & 0xfff)
        return func(machine, zlinear, zaccess)
    outx86.func_ztranslate_addr = translate_addr


# ____________________________________________________________
# system

# The devices are not called after every instruction. Instead, g.steps counts the
# instructions since the last call and the main loop calls the devices again when
# there were g.next_event, which is when the next timer is due. An access to a
# device needs to bring the virtual time up to date first. It can also change
# what happens next, therefore the devices are called after that instruction too.
# need_irq_check and need_smi_check are False if x86_check_pending_irq and
# x86_check_pending_smi would not do anything.

def update_time(machine):
    g = machine.g
    if g.steps:
        cplatform.advance(g.platform, r_uint(g.steps))
        g.next_event -= g.steps
        g.instructions += g.steps
        g.steps = 0

def touch_devices(machine):
    update_time(machine)
    machine.g.next_event = 1
    machine.g.devices_touched = True

def update_devices(machine):
    """ called between two instructions. returns whether the platform wants to
    exit or reboot """
    g = machine.g
    update_time(machine)
    attention = cplatform.attention(g.platform)
    g.need_irq_check = attention & 2 != 0 or g.devices_touched
    g.need_smi_check = attention & 4 != 0
    g.devices_touched = False
    g.next_event = intmask(cplatform.until_event(g.platform))
    return attention & 1 != 0


def x86_rdtsc(machine, _):
    update_time(machine)
    return cplatform.get_tsc(machine.g.platform)

def _random64(machine):
    random = machine.g.random
    return (r_uint(random.genrand32()) << 32) | r_uint(random.genrand32())

# externs that return a tuple return an RPython tuple, the generated code turns
# it into the struct of the tuple
def x86_rdrand64(machine, _):
    return _random64(machine), r_uint(1)

def x86_rdseed64(machine, _):
    return _random64(machine), r_uint(1)

def x86_rdmsr(machine, msr):
    touch_devices(machine)
    return cplatform.rdmsr(machine.g.platform, msr)

def x86_wrmsr(machine, msr, value):
    touch_devices(machine)
    cplatform.wrmsr(machine.g.platform, msr, value)
    return ()

def x86_read_cr8(machine, _):
    touch_devices(machine)
    return cplatform.read_cr8(machine.g.platform, machine._reg_zCR8)

def x86_write_cr8(machine, value):
    touch_devices(machine)
    cplatform.write_cr8(machine.g.platform, value)
    return ()

def x86_check_pending_irq(machine, _):
    g = machine.g
    if not g.need_irq_check:
        return Integer.fromint(-1)
    update_time(machine)
    g.next_event = 1 # to update need_irq_check
    return Integer.fromint(
        rffi.cast(lltype.Signed, cplatform.check_pending_irq(g.platform)))

def x86_check_pending_smi(machine, _):
    g = machine.g
    if not g.need_smi_check:
        return False
    update_time(machine)
    g.next_event = 1 # to update need_smi_check
    return cplatform.check_pending_smi(g.platform) != 0

def x86_wait(machine, _):
    return ()

def x86_port_in8(machine, port):
    touch_devices(machine)
    return cplatform.port_in8(machine.g.platform, port)

def x86_port_in16(machine, port):
    touch_devices(machine)
    return cplatform.port_in16(machine.g.platform, port)

def x86_port_in32(machine, port):
    touch_devices(machine)
    return cplatform.port_in32(machine.g.platform, port)

def _after_port_write(machine):
    # the A20 gate is controlled by port 0x92 and by the keyboard controller
    platform = machine.g.platform
    machine._reg_za20_enabled = cplatform.get_a20(platform) != 0
    # floppy DMA writes to RAM
    count = cplatform.take_dma_count(platform)
    if count:
        machine.g.ram.invalidate_range(
            cplatform.dma_addr(platform), intmask(count))

def x86_port_out8(machine, port, value):
    touch_devices(machine)
    cplatform.port_out8(machine.g.platform, port, value)
    _after_port_write(machine)
    return ()

def x86_port_out16(machine, port, value):
    touch_devices(machine)
    cplatform.port_out16(machine.g.platform, port, value)
    _after_port_write(machine)
    return ()

def x86_port_out32(machine, port, value):
    touch_devices(machine)
    cplatform.port_out32(machine.g.platform, port, value)
    _after_port_write(machine)
    return ()

# these two are only used for user programs

def x86_software_interrupt(machine, vector):
    raise UnimplementedExtern("software_interrupt")

def x86_syscall(machine, rip, rflags):
    raise UnimplementedExtern("syscall")


# ____________________________________________________________
# floating point

def x86_ldmxcsr(machine, value):
    cplatform.ldmxcsr(machine.g.platform, value)
    return ()

def x86_stmxcsr(machine, _):
    return cplatform.stmxcsr(machine.g.platform)

def x86_take_fp_flags(machine, _):
    return cplatform.take_fp_flags(machine.g.platform)

def x86_put_fp_flags(machine, flags):
    cplatform.put_fp_flags(machine.g.platform, flags)
    return ()

def x86_peek_x87_flags(machine, _):
    return cplatform.peek_x87_flags(machine.g.platform)

def x86_take_x87_flags(machine, _):
    return cplatform.take_x87_flags(machine.g.platform)

def _make_compare(func):
    def compare(machine, arg0, arg1):
        return outx86.Enum_zFPCompareResult.convert_from_uint(
            func(machine, arg0, arg1))
    compare.func_name = func.func_name
    return compare

def _make_classify(func):
    def classify(machine, arg):
        return outx86.Enum_zFPClass.convert_from_uint(func(machine, arg))
    classify.func_name = func.func_name
    return classify

def _add_fp_externs():
    for name, func in cplatform.make_fp_externs().iteritems():
        if name in cplatform.COMPARISONS:
            func = _make_compare(func)
        elif name == "f80_classify":
            func = _make_classify(func)
        globals()["x86_" + name] = func

_add_fp_externs()


# ____________________________________________________________
# running

RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI = range(8)
SEG_ES, SEG_CS, SEG_SS, SEG_DS, SEG_FS, SEG_GS = range(6)

REGISTER_NAMES = [
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
    "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
]

RUN_LIMIT, RUN_HALTED, RUN_FAULTED, RUN_EXITED = range(4)

PAGE_PRESENT_WRITABLE = r_uint(0x03)
PAGE_LARGE = r_uint(0x80)

helptext = """
Usage: %s [options] -b <bios>
       %s [options] -k <bzImage>
       %s [options] <file>

Boot a BIOS image or a Linux kernel, or load a file with raw x86-64 machine code
into memory and run it in 64-bit mode until it executes a HLT instruction. The
serial port is connected to stdin and stdout.

-b/--bios <file>        BIOS ROM image, eg SeaBIOS
-k/--kernel <file>      Linux kernel (bzImage)
-i/--initrd <file>      initramfs for the kernel
--append <string>       command line of the kernel
--vga-rom <file>        VGA BIOS image
--hda <file>            disk image
--cdrom <file>          CD-ROM image
--fda <file>            floppy disk image
--boot <order>          drives to boot from, a: floppy, c: hard disk, d: CD-ROM
--bios-debug            print the debug output of the BIOS to stderr
--print-screen          print the contents of the text screen at the end
-m/--memory <n>         size of the RAM in MB (default 256)
--ips <n>               million instructions per virtual second (default 1,
                        with --kernel 20)
-l/--inst-limit <n>     exit after n instructions
-t/--time-limit <n>     exit after n virtual seconds
--jit <options>         set options of the JIT, eg --jit off
--load-address <n>      physical and virtual address of the code (default 65536)
--help                  print this information and exit
"""


def read_file(filename):
    fd = os.open(filename, os.O_RDONLY, 0777)
    chunks = []
    while 1:
        chunk = os.read(fd, 65536)
        if not chunk:
            break
        chunks.append(chunk)
    os.close(fd)
    return "".join(chunks)


def patch_fetch(outx86, name):
    """ The model reads instructions with read_mem_linear, with PT_Execute as the
    access type. Do this here instead, to use phys_fetch. """
    func = getattr(outx86, name)
    assert func.func_code.co_varnames[:4] == ("machine", "zn", "zaddr", "zaccess")

    def patched(machine, zn, zaddr, zaccess):
        if (zaccess == outx86.Enum_zPTAccess.zPT_Execute and
                not machine._reg_zept_active and
                zn & 7 == 0 and _is_access_size(zn >> 3) and
                (zaddr & 0xfff) + r_uint(zn >> 3) <= 0x1000):
            paddr = outx86.func_ztranslate_addr(machine, zaddr, zaccess)
            if machine.have_exception:
                return bitvector.UNITIALIZED_BV
            paddr = outx86.func_a20_mask_pure_core(
                machine, paddr, machine._reg_za20_enabled,
                machine._reg_zsystem_mode)
            return bitvector.from_ruint(zn, phys_fetch(machine, paddr, zn >> 3))
        return func(machine, zn, zaddr, zaccess)
    patched.func_name += "_" + func.func_name
    setattr(outx86, name, patched)


def patch_fetch_interpreter(outx86, name):
    """ Most fetches read a single byte, from the same page as the one before.
    Therefore the interpreter remembers the physical address of that page in
    64-bit mode. The page is always also in the TLB, it's forgotten when that
    entry is removed.

    Not done by the JIT: there, RAM.fetch needs to mark the words that contain
    code, and the fetches are constant-folded anyway. """
    func = getattr(outx86, name)
    assert func.func_code.co_varnames[:2] == ("machine", "zn")

    def fetch(machine, zn):
        if jit.we_are_jitted():
            return func(machine, zn)
        g = machine.g
        pos = machine._reg_zdecode_pos
        offset = pos & 0xfff
        if (pos >> 12 == g.fetch_page and _is_access_size(zn) and
                offset + r_uint(zn) <= 0x1000 and
                pos - machine._reg_zinsn_start + r_uint(zn) <= 15 and
                _can_remember_fetch_page(machine)):
            machine._reg_zdecode_pos = pos + r_uint(zn)
            return bitvector.from_ruint(
                zn << 3, g.ram.read_data(g.fetch_base + offset, zn))
        res = func(machine, zn)
        if not machine.have_exception and _can_remember_fetch_page(machine):
            _remember_fetch_page(machine, pos >> 12)
        return res
    fetch.func_name += "_" + func.func_name
    setattr(outx86, name, fetch)

def _can_remember_fetch_page(machine):
    return (machine._reg_zcur_mode == outx86.Enum_zProcessorMode.zLongMode and
            not machine._reg_zept_active and
            # see a20_mask in paging.sail
            (machine._reg_za20_enabled or not machine._reg_zsystem_mode))

def _remember_fetch_page(machine, page):
    g = machine.g
    index = intmask(page & (TLB_SIZE - 1))
    if g.tlb_tags[index] & ~TLB_WRITABLE != (page << 2) | TLB_VALID:
        return
    base = g.tlb_pages[index] << 12
    if base >= 0x1000 and _is_plain_ram(machine, base, 0x1000):
        g.fetch_page = page
        g.fetch_base = base


# where init_linux puts the 16-bit part of the kernel. The stack pointer starts at
# LINUX_HEAP_END, the command line is after that.
LINUX_SETUP_SEG = 0x1000
LINUX_HEAP_END = 0xde00
LINUX_CMDLINE = 0xe000
LINUX_DEFAULT_CMDLINE = (
    "earlyprintk=serial,0x3f8 console=ttyS0 tsc=reliable nokaslr norandmaps "
    "randomize_kstack_offset=off")

def _has_linux_header(kernel):
    return (kernel[0x202] == "H" and kernel[0x203] == "d" and
            kernel[0x204] == "r" and kernel[0x205] == "S")


def eval_cc(machine, cc):
    """ Evaluate a condition code. The version of the model computes all 16
    conditions and then picks one of them. cc is part of the opcode, so it's a
    constant for the JIT. """
    assert 0 <= cc <= 15
    kind = cc >> 1
    if kind == 0:
        res = machine._reg_zOF
    elif kind == 1:
        res = machine._reg_zCF
    elif kind == 2:
        res = machine._reg_zZF
    elif kind == 3:
        res = machine._reg_zCF | machine._reg_zZF
    elif kind == 4:
        res = machine._reg_zSF
    elif kind == 5:
        res = machine._reg_zPF
    else:
        res = machine._reg_zSF ^ machine._reg_zOF
        if kind == 7:
            res |= machine._reg_zZF
    if cc & 1:
        res ^= r_uint(1)
    return res


def get_main(outx86module):
    global outx86
    outx86 = outx86module

    # these are all the variants that are used for fetching
    for size in ["8", "16", "32", "i"]:
        patch_fetch(outx86module, "func_zread_mem_linear_specialized_%s_o_o" % size)
    patch_translate_addr(outx86module)
    for size in ["1", "2", "4", "i"]:
        patch_fetch_interpreter(outx86module, "func_zfetch_specialized_%s" % size)
    outx86module.func_zeval_cc = eval_cc
    vector.patch(outx86module)
    # The JIT does not look into functions with loops by default. These have short
    # loops and are used by (almost) every instruction. decode_execute is split
    # into several functions, one of them contains the loop of ENTER.
    unroll = ("func_zdecode_execute", "zdecode_execute_next_",
              "func_zinsn_breakpoint_matches", "func_zscan_prefixes",
              "func_znote_data_access", "func_zcheck_crossing_pages")
    for name in dir(outx86module):
        if name.startswith(unroll):
            getattr(outx86module, name)._jit_unroll_safe_ = True

    def get_printable_location(rip, cs_base, mode, cs_db, g):
        return "x86 0x%x cs base 0x%x mode %d db %d" % (
            rip, cs_base, mode, intmask(cs_db))

    driver = jit.JitDriver(
        get_printable_location=get_printable_location,
        greens=["rip", "cs_base", "mode", "cs_db", "g"],
        reds=["end", "deadline", "machine"],
        name="x86",
        is_recursive=True)

    class Machine(outx86module.Machine):
        def __init__(self, ram_size=DEFAULT_RAM_SIZE):
            # like the __init__ of the base class, but that would allocate
            # Globals with the default size
            self.l = outx86module.Machine.l
            self.g = Globals(ram_size)
            outx86module.func_zinitializze_registers(self, ())
            self.instruction_count = 0
            self.can_reboot = True

        def enable_all_features(self):
            # same as enable_all_features in sail-x86's x86-helpers.h
            outx86module.func_zenable_features_all(self, ())
            self._reg_zhas_movdiri = True
            self._reg_zhas_movdir64b = True
            self._reg_zhas_la57 = True

        def init_long_mode(self):
            """ Set up 64-bit mode with the first GB of memory identity-mapped,
            like init_model in sail-x86's test-basic.cpp. There is no IDT,
            therefore system_mode is off and faults are reported in the
            fault_* registers instead of being delivered. """
            self.enable_all_features()
            self._reg_zsystem_mode = False
            self._reg_zcur_mode = outx86module.Enum_zProcessorMode.zLongMode
            self._reg_zcur_cpl = 0
            self._reg_zSegCache[SEG_CS].zseg_l = r_uint(1)
            # PE + ET + NE + WP + PG
            self._reg_zCR0 = r_uint(0x80010031)
            # PAE + OSFXSR
            self._reg_zCR4 = r_uint(0x220)
            # SCE + LME + LMA + NXE
            self._reg_zEFER = r_uint(0xd01)
            # PML4 at 0x1000, PDPT at 0x2000, PD with 2 MB pages at 0x3000
            phys_write(self, r_uint(0x1000), 8,
                       r_uint(0x2000) | PAGE_PRESENT_WRITABLE)
            phys_write(self, r_uint(0x2000), 8,
                       r_uint(0x3000) | PAGE_PRESENT_WRITABLE)
            for i in range(512):
                phys = r_uint(i) << 21
                if phys >= self.g.ram_size:
                    break
                phys_write(self, r_uint(0x3000 + i * 8), 8,
                           phys | PAGE_LARGE | PAGE_PRESENT_WRITABLE)
            self._reg_zCR3 = r_uint(0x1000)
            for i in range(16):
                self._reg_zGPR[i] = r_uint(0)
            self._reg_zGPR[RSP] = r_uint(0x80000)

        def init_real_mode(self):
            """ like init_cpu_state in sail-x86's x86-reset.h """
            outx86module.func_zinitializze_registers(self, ())
            self.enable_all_features()
            x86_tlb_flush(self, ())
            self._reg_zsystem_mode = True
            self._reg_zcur_mode = outx86module.Enum_zProcessorMode.zRealMode
            self._reg_zcur_cpl = 0
            self._reg_zCR0 = r_uint(0x30) # ET + NE
            self._reg_zCR4 = r_uint(0)
            self._reg_zEFER = r_uint(0)
            for i in range(6):
                self._reg_zSegReg[i] = r_uint(0)
                cache = self._reg_zSegCache[i]
                cache.zseg_base = r_uint(0)
                cache.zseg_limit = r_uint(0xffff)
                cache.zseg_present = r_uint(1)
                cache.zseg_s = r_uint(1)
                cache.zseg_type = r_uint(0x3) # data, writable, accessed
                cache.zseg_dpl = 0
                cache.zseg_db = r_uint(0)
                cache.zseg_l = r_uint(0)
                cache.zseg_g = r_uint(0)
            self._reg_zIDTR_limit = r_uint(0x3ff)
            for i in range(16):
                self._reg_zGPR[i] = r_uint(0)
            self._reg_zSegCache[SEG_CS].zseg_type = r_uint(0xb) # code, readable
            cplatform.set_a20(self.g.platform, r_uint(1))
            self._reg_za20_enabled = True

        def init_bios(self):
            """ Set up real mode at the reset vector, like init_cpu_state_bios
            in sail-x86's x86-reset.h. """
            self.init_real_mode()
            self._reg_zSegReg[SEG_CS] = r_uint(0xf000)
            self._reg_zSegCache[SEG_CS].zseg_base = r_uint(0xffff0000)
            self._reg_zRIP = r_uint(0xfff0)

        def init_linux(self, kernel, cmdline, initrd):
            """ Load a bzImage and start it at its 16-bit entry point. There is
            no BIOS, all its interrupts return immediately. Like load_bzimage in
            sail-x86's x86-system-sim.cpp, see also
            Documentation/arch/x86/boot.rst in Linux. Raises ValueError if the
            files can't be used. """
            if len(kernel) < 0x300 or not _has_linux_header(kernel):
                raise ValueError
            if ord(kernel[0x206]) | (ord(kernel[0x207]) << 8) < 0x202:
                raise ValueError # needs at least version 2.02 of the protocol
            setup_sects = ord(kernel[0x1f1])
            if setup_sects == 0:
                setup_sects = 4
            setup_size = (setup_sects + 1) * 512
            loadflags = ord(kernel[0x211])
            kernel_addr = 0x10000
            if loadflags & 1: # LOAD_HIGH
                kernel_addr = 0x100000
            ram_size = intmask(self.g.ram_size)
            kernel_end = kernel_addr + len(kernel) - setup_size
            initrd_addr = (ram_size - len(initrd)) & ~0xfff
            if (setup_size > len(kernel) or setup_size > LINUX_HEAP_END or
                    len(cmdline) >= 0x1000 or kernel_end > initrd_addr):
                raise ValueError

            self.init_real_mode()
            base = r_uint(LINUX_SETUP_SEG << 4)
            self.load_code(r_uint(kernel_addr), kernel, setup_size)
            self.load_code(base, kernel, 0, setup_size)
            phys_write(self, base + 0x210, 1, r_uint(0xff)) # type_of_loader
            # loadflags: CAN_USE_HEAP
            phys_write(self, base + 0x211, 1, r_uint(loadflags | 0x80))
            phys_write(self, base + 0x224, 2, r_uint(LINUX_HEAP_END - 0x200))
            phys_write(self, base + 0x1fa, 2, r_uint(0xffff)) # vid_mode: normal
            self.load_code(base + LINUX_CMDLINE, cmdline + "\x00")
            phys_write(self, base + 0x228, 4, base + LINUX_CMDLINE)
            if initrd:
                self.load_code(r_uint(initrd_addr), initrd)
                phys_write(self, base + 0x218, 4, r_uint(initrd_addr))
                phys_write(self, base + 0x21c, 4, r_uint(len(initrd)))
            # all interrupts go to an IRET at 0x400
            phys_write(self, r_uint(0x400), 1, r_uint(0xcf))
            for i in range(256):
                phys_write(self, r_uint(i * 4), 4, r_uint(0x400))

            for i in range(6):
                seg = LINUX_SETUP_SEG
                if i == SEG_CS:
                    seg += 0x20
                self._reg_zSegReg[i] = r_uint(seg)
                self._reg_zSegCache[i].zseg_base = r_uint(seg << 4)
            self._reg_zGPR[RSP] = r_uint(LINUX_HEAP_END)
            self._reg_zRIP = r_uint(0)
            self.can_reboot = False

        def load_bios(self, rom):
            with rffi.scoped_nonmovingbuffer(rom) as buf:
                cplatform.load_rom(self.g.platform, buf, r_uint(len(rom)))

        def load_vga_bios(self, rom):
            with rffi.scoped_nonmovingbuffer(rom) as buf:
                cplatform.load_vga_rom(self.g.platform, buf, r_uint(len(rom)))

        def load_code(self, addr, code, start=0, end=sys.maxint):
            """ write code[start:end] into memory """
            for i in range(start, min(end, len(code))):
                _phys_write_byte(self, addr + r_uint(i - start),
                                 r_uint(ord(code[i])))

        def step(self):
            outx86module.func_zstep(self, ())
            if self.have_exception:
                # step catches all the exceptions that instructions can throw
                print "internal error: uncaught Sail exception"
                raise ValueError

        def run(self, limit, time_limit=0):
            """ run until HLT (in system mode only if interrupts are disabled),
            a fault, or until limit instructions were executed or the TSC has
            reached time_limit (no limit if they are 0). returns how it ended.
            """
            g = self.g
            deadline = r_uint(time_limit)
            if time_limit == 0:
                deadline = r_uint(-1)
            start = g.instructions
            end = start + limit
            if limit == 0:
                end = sys.maxint
            g.next_event = 1
            result = self._run(end, deadline)
            update_time(self)
            self.instruction_count = g.instructions - start
            return result

        def _run(self, end, deadline):
            g = self.g
            while 1:
                # the parts of the state that instruction decoding depends on.
                # in long mode the base of CS is ignored
                cs = self._reg_zSegCache[SEG_CS]
                mode = self._reg_zcur_mode
                cs_base = cs.zseg_base
                if mode == outx86module.Enum_zProcessorMode.zLongMode:
                    cs_base = r_uint(0)
                rip = self._reg_zRIP
                driver.jit_merge_point(
                    rip=rip, cs_base=cs_base, mode=mode, cs_db=cs.zseg_db, g=g,
                    machine=self, end=end, deadline=deadline)
                # doesn't change anything, but tells the JIT that the registers
                # have the (constant) values of the green variables
                self._reg_zRIP = rip
                self._reg_zcur_mode = mode
                # tell the JIT that self.g is the green variable g
                jit.promote(self.g)
                # these rarely change
                jit.promote(self._reg_zsystem_mode)
                jit.promote(self._reg_zcur_cpl)
                jit.promote(self._reg_zCR0)
                jit.promote(self._reg_zCR4)
                jit.promote(self._reg_zEFER)
                jit.promote(self._reg_zDR7)
                jit.promote(self._reg_za20_enabled)
                self.step()
                if self._reg_zfault_pending:
                    return RUN_FAULTED
                g.steps += 1
                if (g.steps >= g.next_event or self._reg_zsystem_state ==
                        outx86module.Enum_zSystemState.zSysHalted):
                    result = self._between_instructions(end, deadline)
                    if result >= 0:
                        return result
                if rip >= self._reg_zRIP: # backward jump
                    cs = self._reg_zSegCache[SEG_CS]
                    mode = self._reg_zcur_mode
                    cs_base = cs.zseg_base
                    if mode == outx86module.Enum_zProcessorMode.zLongMode:
                        cs_base = r_uint(0)
                    driver.can_enter_jit(
                        rip=self._reg_zRIP, cs_base=cs_base, mode=mode,
                        cs_db=cs.zseg_db, g=g, machine=self, end=end,
                        deadline=deadline)

        @jit.dont_look_inside
        def _between_instructions(self, end, deadline):
            """ Called when there is an event or if the CPU is halted. Returns
            a RUN_* constant, or -1 to continue. """
            g = self.g
            platform = g.platform
            attention = update_devices(self)
            if (self._reg_zsystem_state ==
                    outx86module.Enum_zSystemState.zSysHalted):
                if not self._reg_zsystem_mode or self._reg_zIF_flag == 0:
                    return RUN_HALTED
                if not cplatform.wait_for_interrupt(platform, deadline):
                    return RUN_LIMIT
                touch_devices(self)
                g.need_irq_check = True
                self._reg_zsystem_state = (
                    outx86module.Enum_zSystemState.zSysRunning)
            if attention:
                if cplatform.should_exit(platform):
                    return RUN_EXITED
                if cplatform.take_reboot(platform):
                    if not self.can_reboot:
                        return RUN_EXITED
                    os.write(2, "reboot after %d instructions\n" % g.instructions)
                    self.init_bios()
            if cplatform.get_tsc(platform) >= deadline:
                return RUN_LIMIT
            remaining = end - g.instructions
            if remaining <= 0:
                return RUN_LIMIT
            g.next_event = min(g.next_event, remaining)
            return -1

        def print_registers(self):
            print "rip 0x%x" % self._reg_zRIP
            for i in range(16):
                print "%s 0x%x" % (REGISTER_NAMES[i], self._reg_zGPR[i])
            print "cs 0x%x, base 0x%x" % (
                self._reg_zSegReg[SEG_CS], self._reg_zSegCache[SEG_CS].zseg_base)

        def screen_lines(self):
            """ the lines on the text screen, without trailing spaces """
            res = []
            for row in range(25):
                chars = ["\x00"] * 80
                length = 0
                for col in range(80):
                    num = intmask(cplatform.screen_char(
                        self.g.platform, r_uint(row), r_uint(col)))
                    char = chr(num) if 32 <= num < 127 else " "
                    chars[col] = char
                    if char != " ":
                        length = col + 1
                res.append("".join(chars[:length]))
            return res

    def main(argv):
        try:
            return _main(argv)
        except UnimplementedExtern as e:
            print "ERROR: extern not implemented yet:", e.name
            return 3
        except OSError as e:
            print "ERROR [errno %d]" % (e.errno, )
            return 1
        except IOError as e:
            print "ERROR [errno %d]" % (e.errno, )
            return 1

    def _parse_int_arg(argv, shortname, longname, default):
        arg = parse_args(argv, shortname, longname)
        if not arg:
            return default
        return int(arg)

    def _open_image(platform, func, filename):
        with rffi.scoped_str2charp(filename) as buf:
            if not func(platform, buf):
                print "ERROR: could not open image", filename
                return False
        return True
    _open_image._annspecialcase_ = "specialize:arg(1)"

    def _main(argv):
        if parse_flag(argv, "--help"):
            print helptext % (argv[0], argv[0], argv[0])
            return 0
        jit.set_param(None, "trace_limit", 50000)
        jitopts = parse_args(argv, "--jit", "--jit")
        if jitopts:
            try:
                jit.set_user_param(None, jitopts)
            except ValueError:
                print "ERROR: invalid JIT option"
                return 1
        limit = _parse_int_arg(argv, "-l", "--inst-limit", 0)
        time_limit = _parse_int_arg(argv, "-t", "--time-limit", 0)
        address = _parse_int_arg(argv, "--load-address", "--load-address", 0x10000)
        ram_mb = _parse_int_arg(argv, "-m", "--memory", 256)
        ips = _parse_int_arg(argv, "--ips", "--ips", -1)
        bios = parse_args(argv, "-b", "--bios")
        kernel = parse_args(argv, "-k", "--kernel")
        initrd = parse_args(argv, "-i", "--initrd")
        cmdline = parse_args(argv, "--append", "--append")
        vga_rom = parse_args(argv, "--vga-rom", "--vga-rom")
        hda = parse_args(argv, "--hda", "--hda")
        cdrom = parse_args(argv, "--cdrom", "--cdrom")
        fda = parse_args(argv, "--fda", "--fda")
        boot_order = parse_args(argv, "--boot", "--boot")
        bios_debug = parse_flag(argv, "--bios-debug")
        print_screen = parse_flag(argv, "--print-screen")
        if len(argv) != (1 if bios or kernel else 2) or (bios and kernel):
            print helptext % (argv[0], argv[0], argv[0])
            return 1
        if ram_mb < 2 or ram_mb > MAX_RAM_SIZE >> 20:
            print "ERROR: the memory size must be between 2 and %d MB" % (
                MAX_RAM_SIZE >> 20)
            return 1
        if ips == -1:
            # with a slower CPU, Linux only ever handles timer interrupts
            ips = 20 if kernel else 1
        if ips <= 0:
            print "ERROR: --ips must be positive"
            return 1

        machine = Machine(ram_mb << 20)
        platform = machine.g.platform
        cplatform.set_ips(platform, r_uint(ips))
        if bios:
            if bios_debug:
                cplatform.set_bios_debug(platform, r_uint(1))
            machine.load_bios(read_file(bios))
            if vga_rom:
                machine.load_vga_bios(read_file(vga_rom))
            if hda and not _open_image(platform, cplatform.open_hda, hda):
                return 1
            if cdrom and not _open_image(platform, cplatform.open_cdrom, cdrom):
                return 1
            if fda and not _open_image(platform, cplatform.open_fda, fda):
                return 1
            if cdrom and not boot_order:
                boot_order = "d"
            if boot_order:
                with rffi.scoped_str2charp(boot_order) as buf:
                    cplatform.set_boot_order(platform, buf)
            cplatform.connect_stdin(platform)
            machine.init_bios()
        elif kernel:
            initrd_content = ""
            if initrd:
                initrd_content = read_file(initrd)
            if not cmdline:
                cmdline = LINUX_DEFAULT_CMDLINE
            try:
                machine.init_linux(read_file(kernel), cmdline, initrd_content)
            except ValueError:
                print "ERROR: can't load the kernel"
                return 1
            cplatform.connect_stdin(platform)
        else:
            machine.init_long_mode()
            machine.load_code(r_uint(address), read_file(argv[1]))
            machine._reg_zRIP = r_uint(address)
        result = machine.run(limit, time_limit * 1000000000)
        if print_screen:
            print "-" * 80
            for line in machine.screen_lines():
                print line
            print "-" * 80
        if result == RUN_HALTED:
            print "HALTED"
        elif result == RUN_FAULTED:
            print "FAULT: vector %d, error code 0x%x" % (
                machine._reg_zfault_vector, machine._reg_zfault_error_code)
        elif result == RUN_EXITED:
            print "guest turned the machine off"
        else:
            print "limit reached"
        print "instructions: %d" % machine.instruction_count
        machine.print_registers()
        if result == RUN_FAULTED:
            return 2
        return 0

    main._machinecls = Machine
    return main
