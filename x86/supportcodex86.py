import os

from rpython.rlib import jit
from rpython.rlib.objectmodel import we_are_translated
from rpython.rlib.rarithmetic import r_uint, intmask
from rpython.rlib.rrandom import Random

from pydrofoil import bitvector
from pydrofoil import mem as mem_mod
from pydrofoil.bitvector import Integer
from pydrofoil.supportcode import *
from pydrofoil.supportcode import Globals as BaseGlobals

# Support code for the x86-64 model https://github.com/shina-lab/sail-x86
#
# Only system emulation is supported, not the emulation of user programs and
# Linux syscalls. The functions called x86_* implement the externs that the
# model declares in model/extern.sail, see name_externs in targetx86.py


class UnimplementedExtern(Exception):
    def __init__(self, name):
        self.name = name

    def __str__(self):
        return "extern not implemented: " + self.name


# the generated code, set by get_main
outx86 = None

DEFAULT_RAM_SIZE = 64 * 1024 * 1024


class Globals(BaseGlobals):
    _immutable_fields_ = ["mem"]

    def __init__(self):
        self.mem = mem_mod.BlockMemory()
        self.ram_size = r_uint(DEFAULT_RAM_SIZE)
        self.msrs = {}
        self.tsc = r_uint(0)
        self.random = Random(1) # deterministic for now
        self.mxcsr = r_uint(0x1F80)
        self.pending_fp_flags = r_uint(0)
        self.pending_x87_flags = r_uint(0)


# ____________________________________________________________
# physical memory

# There is only RAM so far. Like in sail-x86, reads outside of it give all ones
# and writes are ignored.

def _phys_read_byte(machine, addr):
    if addr >= machine.g.ram_size:
        return r_uint(0xff)
    return machine.g.mem.read(addr, 1)


def _phys_write_byte(machine, addr, value):
    if addr < machine.g.ram_size:
        machine.g.mem.write(addr, 1, value)


def _in_ram(machine, addr, numbytes):
    ram_size = machine.g.ram_size
    return addr < ram_size and r_uint(numbytes) <= ram_size - addr


def phys_read(machine, addr, numbytes):
    """ read up to 8 bytes """
    assert 0 < numbytes <= 8
    if (numbytes == 1 or numbytes == 2 or numbytes == 4 or numbytes == 8
            ) and _in_ram(machine, addr, numbytes):
        return machine.g.mem.read(addr, numbytes)
    res = r_uint(0)
    for i in range(numbytes - 1, -1, -1):
        res = (res << 8) | _phys_read_byte(machine, addr + r_uint(i))
    return res


def phys_write(machine, addr, numbytes, value):
    """ write up to 8 bytes """
    assert 0 < numbytes <= 8
    if (numbytes == 1 or numbytes == 2 or numbytes == 4 or numbytes == 8
            ) and _in_ram(machine, addr, numbytes):
        machine.g.mem.write(addr, numbytes, value)
        return
    for i in range(numbytes):
        _phys_write_byte(machine, addr + r_uint(i), value & 0xff)
        value = value >> 8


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
        return ()
    offset = 0
    while offset < numbytes:
        size = min(8, numbytes - offset)
        word = data.subrange_unwrapped_res((offset + size) * 8 - 1, offset * 8)
        phys_write(machine, addr + r_uint(offset), size, word)
        offset += size
    return ()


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


# The software TLB is purely an optimization. For now it is always empty.

def x86_tlb_lookup(machine, linear, is_write):
    return outx86.Union_zoptionzIbzK_zNonezIbzK.singleton

def x86_tlb_insert(machine, linear, paddr, is_write):
    return ()

def x86_tlb_flush(machine, _):
    return ()


# ____________________________________________________________
# system

def x86_rdtsc(machine, _):
    return machine.g.tsc

def _random64(machine):
    random = machine.g.random
    return (r_uint(random.genrand32()) << 32) | r_uint(random.genrand32())

def x86_rdrand64(machine, _):
    return outx86.Struct_ztuplez3z5bv64_z5bv1(_random64(machine), r_uint(1))

def x86_rdseed64(machine, _):
    return outx86.Struct_ztuplez3z5bv64_z5bv1(_random64(machine), r_uint(1))

def x86_rdmsr(machine, msr):
    # XXX sail-x86 has non-zero default values for a few of these
    return machine.g.msrs.get(msr, r_uint(0))

def x86_wrmsr(machine, msr, value):
    machine.g.msrs[msr] = value
    return ()

# without a local APIC CR8 is a plain register

def x86_read_cr8(machine, _):
    return machine._reg_zCR8

def x86_write_cr8(machine, value):
    return ()

# no devices yet, so there are no interrupts and nobody listens on the ports

def x86_check_pending_irq(machine, _):
    return Integer.fromint(-1)

def x86_check_pending_smi(machine, _):
    return False

def x86_wait(machine, _):
    return ()

def x86_port_in8(machine, port):
    return r_uint(0xff)

def x86_port_in16(machine, port):
    return r_uint(0xffff)

def x86_port_in32(machine, port):
    return r_uint(0xffffffff)

def x86_port_out8(machine, port, value):
    return ()

def x86_port_out16(machine, port, value):
    return ()

def x86_port_out32(machine, port, value):
    return ()


# ____________________________________________________________
# floating point status

def x86_ldmxcsr(machine, value):
    machine.g.mxcsr = value
    return ()

def x86_stmxcsr(machine, _):
    return machine.g.mxcsr

def x86_take_fp_flags(machine, _):
    res = machine.g.pending_fp_flags
    machine.g.pending_fp_flags = r_uint(0)
    return res

def x86_put_fp_flags(machine, flags):
    machine.g.pending_fp_flags |= flags
    return ()

def x86_peek_x87_flags(machine, _):
    return machine.g.pending_x87_flags

def x86_take_x87_flags(machine, _):
    res = machine.g.pending_x87_flags
    machine.g.pending_x87_flags = r_uint(0)
    return res


# ____________________________________________________________
# externs that are not implemented yet, mostly floating point operations

UNIMPLEMENTED = """
f16_add f16_compare f16_div f16_fmadd f16_fmsub f16_fnmadd f16_fnmsub
f16_getexp f16_getmant f16_max f16_min f16_mul f16_rcp f16_reduce
f16_rndscale f16_rsqrt f16_scalef f16_sqrt f16_sub f16_to_f32 f16_to_f64
f16_to_int16 f16_to_int16_trunc f16_to_int32 f16_to_int32_trunc f16_to_int64
f16_to_int64_trunc f16_to_uint16 f16_to_uint16_trunc f16_to_uint32
f16_to_uint32_trunc f16_to_uint64 f16_to_uint64_trunc f32_add f32_compare
f32_div f32_exp2 f32_fixupimm f32_fmadd f32_fmsub f32_fnmadd f32_fnmsub
f32_getexp f32_getmant f32_max f32_min f32_mul f32_rcp f32_rcp14 f32_rcp28
f32_reduce f32_rndscale f32_round f32_rsqrt f32_rsqrt14 f32_rsqrt28
f32_scalef f32_sqrt f32_sub f32_to_f16 f32_to_f64 f32_to_int32
f32_to_int32_trunc f32_to_int64 f32_to_int64_trunc f32_to_uint32
f32_to_uint32_trunc f32_to_uint64 f32_to_uint64_trunc f64_add f64_compare
f64_div f64_exp2 f64_fixupimm f64_fmadd f64_fmsub f64_fnmadd f64_fnmsub
f64_getexp f64_getmant f64_max f64_min f64_mul f64_rcp14 f64_rcp28
f64_reduce f64_rndscale f64_round f64_rsqrt14 f64_rsqrt28 f64_scalef
f64_sqrt f64_sub f64_to_f16 f64_to_f32 f64_to_int32 f64_to_int32_trunc
f64_to_int64 f64_to_int64_trunc f64_to_uint32 f64_to_uint32_trunc
f64_to_uint64 f64_to_uint64_trunc f80_2xm1 f80_abs f80_add f80_atan2 f80_chs
f80_classify f80_compare f80_cos f80_div f80_extract_exponent
f80_extract_significand f80_from_bcd f80_from_f32 f80_from_f64
f80_from_int16 f80_from_int32 f80_from_int64 f80_ln_2 f80_log10_2
f80_log2_10 f80_log2_e f80_mul f80_one f80_pi f80_prem f80_prem1 f80_round
f80_scale f80_sin f80_sincos f80_sqrt f80_sub f80_tan f80_to_bcd f80_to_f32
f80_to_f64 f80_to_int16 f80_to_int16_trunc f80_to_int32 f80_to_int32_trunc
f80_to_int64 f80_to_int64_trunc f80_yl2x f80_yl2xp1 f80_zero int16_to_f16
int32_to_f16 int32_to_f32 int32_to_f64 int64_to_f16 int64_to_f32
int64_to_f64 software_interrupt syscall uint16_to_f16 uint32_to_f16
uint32_to_f32 uint32_to_f64 uint64_to_f16 uint64_to_f32 uint64_to_f64
vdpbf16ps_elem
""".split()

def _make_unimplemented(name):
    def unimplemented(machine, *args):
        raise UnimplementedExtern(name)
    unimplemented.func_name = "x86_" + name
    return unimplemented

for _name in UNIMPLEMENTED:
    globals()["x86_" + _name] = _make_unimplemented(_name)
del _name


# ____________________________________________________________
# running

RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI = range(8)
SEG_ES, SEG_CS, SEG_SS, SEG_DS, SEG_FS, SEG_GS = range(6)

REGISTER_NAMES = [
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
    "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
]

RUN_LIMIT, RUN_HALTED, RUN_FAULTED = range(3)

PAGE_PRESENT_WRITABLE = r_uint(0x03)
PAGE_LARGE = r_uint(0x80)

helptext = """
Usage: %s [options] <file>

Load a file with raw x86-64 machine code into memory and run it in 64-bit mode
until it executes a HLT instruction. There are no devices yet.

-l/--inst-limit <n>     exit after n instructions
--load-address <n>      physical and virtual address of the code (default 65536)
--help                  print this information and exit
"""


def get_main(outx86module):
    global outx86
    outx86 = outx86module

    class Machine(outx86module.Machine):
        def __init__(self):
            outx86module.Machine.__init__(self)
            self.g = Globals()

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

        def load_code(self, addr, code):
            for i in range(len(code)):
                _phys_write_byte(self, addr + r_uint(i), r_uint(ord(code[i])))

        def step(self):
            outx86module.func_zstep(self, ())
            if self.have_exception:
                # step catches all the exceptions that instructions can throw
                print "internal error: uncaught Sail exception"
                raise ValueError
            self.g.tsc += 1

        def run(self, limit):
            """ run until HLT, a fault, or until limit instructions were
            executed (no limit if it is 0). returns how it ended. """
            count = 0
            result = RUN_LIMIT
            while limit == 0 or count < limit:
                self.step()
                if self._reg_zfault_pending:
                    result = RUN_FAULTED
                    break
                count += 1
                if (self._reg_zsystem_state ==
                        outx86module.Enum_zSystemState.zSysHalted):
                    result = RUN_HALTED
                    break
            self.instruction_count = count
            return result

        def print_registers(self):
            print "rip 0x%x" % self._reg_zRIP
            for i in range(16):
                print "%s 0x%x" % (REGISTER_NAMES[i], self._reg_zGPR[i])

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

    def _main(argv):
        if parse_flag(argv, "--help"):
            print helptext % argv[0]
            return 0
        limit = 0
        str_limit = parse_args(argv, "-l", "--inst-limit")
        if str_limit:
            limit = int(str_limit)
        address = 0x10000
        str_address = parse_args(argv, "--load-address")
        if str_address:
            address = int(str_address)
        if len(argv) != 2:
            print helptext % argv[0]
            return 1
        fd = os.open(argv[1], os.O_RDONLY, 0777)
        chunks = []
        while 1:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            chunks.append(chunk)
        os.close(fd)

        machine = Machine()
        machine.init_long_mode()
        machine.load_code(r_uint(address), "".join(chunks))
        machine._reg_zRIP = r_uint(address)
        result = machine.run(limit)
        if result == RUN_HALTED:
            print "HALTED"
        elif result == RUN_FAULTED:
            print "FAULT: vector %d, error code 0x%x" % (
                machine._reg_zfault_vector, machine._reg_zfault_error_code)
        else:
            print "instruction limit reached"
        print "instructions: %d" % machine.instruction_count
        machine.print_registers()
        if result == RUN_FAULTED:
            return 2
        return 0

    main._machinecls = Machine
    return main
