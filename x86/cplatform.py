import os

from rpython.rtyper.lltypesystem import rffi, lltype
from rpython.rlib.rarithmetic import r_uint
from rpython.translator.tool.cbuild import ExternalCompilationInfo

from pydrofoil import bitvector

# Interface to the hand-written C++ code of the sail-x86 system emulator:
# physical memory, devices, interrupt controllers, MSRs, and the floating point
# operations. See platform/pydrofoil_x86_platform.cpp for the C side.

PLATFORM_DIR = os.path.join(os.path.dirname(os.path.realpath(__file__)), "platform")
OBJECT_FILE = os.path.join(PLATFORM_DIR, "platform.o")

if not os.path.exists(OBJECT_FILE):
    raise ImportError("%s does not exist, build it with: make x86/platform/platform.o" %
                      OBJECT_FILE)

info = ExternalCompilationInfo(
    includes=["pydrofoil_x86_platform.h"],
    include_dirs=[PLATFORM_DIR],
    link_files=[OBJECT_FILE],
    libraries=["stdc++", "m"],
    # RPython puts the libraries before the object file on the command line, so
    # the linker would think that nothing needs them
    link_extra=["-Wl,--no-as-needed"],
    # needed for running untranslated: without any source file the object file
    # would not be turned into a shared library
    separate_module_sources=["/* empty */"],
)

def _external(name, args, result):
    return rffi.llexternal(
        "pydrofoil_x86_" + name, args, result, compilation_info=info,
        releasegil=False)

P = rffi.VOIDP
U = rffi.ULONG
VOID = lltype.Void

new = _external("new", [U], P)
free = _external("free", [P], VOID)
set_ips = _external("set_ips", [P, U], VOID)
set_bios_debug = _external("set_bios_debug", [P, U], VOID)
connect_stdin = _external("connect_stdin", [P], VOID)
ram = _external("ram", [P], P)
load_rom = _external("load_rom", [P, rffi.CCHARP, U], VOID)
load_vga_rom = _external("load_vga_rom", [P, rffi.CCHARP, U], VOID)
read = _external("read", [P, U, U], U)
write = _external("write", [P, U, U, U], VOID)
open_hda = _external("open_hda", [P, rffi.CCHARP], U)
open_cdrom = _external("open_cdrom", [P, rffi.CCHARP], U)
open_fda = _external("open_fda", [P, rffi.CCHARP], U)
set_boot_order = _external("set_boot_order", [P, rffi.CCHARP], VOID)
port_in8 = _external("port_in8", [P, U], U)
port_in16 = _external("port_in16", [P, U], U)
port_in32 = _external("port_in32", [P, U], U)
port_out8 = _external("port_out8", [P, U, U], VOID)
port_out16 = _external("port_out16", [P, U, U], VOID)
port_out32 = _external("port_out32", [P, U, U], VOID)
take_dma_count = _external("take_dma_count", [P], U)
dma_addr = _external("dma_addr", [P], U)
get_a20 = _external("get_a20", [P], U)
set_a20 = _external("set_a20", [P, U], VOID)
get_tsc = _external("get_tsc", [P], U)
advance = _external("advance", [P, U], VOID)
attention = _external("attention", [P], U)
until_event = _external("until_event", [P], U)
wait_for_interrupt = _external("wait_for_interrupt", [P, U], U)
check_pending_irq = _external("check_pending_irq", [P], rffi.LONG)
check_pending_smi = _external("check_pending_smi", [P], U)
should_exit = _external("should_exit", [P], U)
take_reboot = _external("take_reboot", [P], U)
read_cr8 = _external("read_cr8", [P, U], U)
write_cr8 = _external("write_cr8", [P, U], VOID)
rdmsr = _external("rdmsr", [P, U], U)
wrmsr = _external("wrmsr", [P, U, U], VOID)
screen_char = _external("screen_char", [P, U, U], U)
result = _external("result", [P, U], U)
set_x87_cw = _external("set_x87_cw", [P, U], VOID)
ldmxcsr = _external("ldmxcsr", [P, U], VOID)
stmxcsr = _external("stmxcsr", [P], U)
take_fp_flags = _external("take_fp_flags", [P], U)
put_fp_flags = _external("put_fp_flags", [P, U], VOID)
peek_x87_flags = _external("peek_x87_flags", [P], U)
take_x87_flags = _external("take_x87_flags", [P], U)


# ____________________________________________________________
# floating point
#
# The names are grouped by their types: result_arguments, where U is a number
# with up to 64 bits, and L is a wide bitvector (which has 80 bits, except for
# the result of f80_sincos, which has 160).

U_U = """
f32_sqrt f64_sqrt f64_to_f32 f32_to_f64 f32_rcp f32_rsqrt int32_to_f32
int64_to_f32 uint32_to_f32 uint64_to_f32 int32_to_f64 int64_to_f64
uint32_to_f64 uint64_to_f64 f32_to_int32 f32_to_int64 f32_to_int32_trunc
f32_to_int64_trunc f32_to_uint32 f32_to_uint64 f32_to_uint32_trunc
f32_to_uint64_trunc f64_to_int32 f64_to_int64 f64_to_int32_trunc
f64_to_int64_trunc f64_to_uint32 f64_to_uint64 f64_to_uint32_trunc
f64_to_uint64_trunc f32_getexp f64_getexp f32_rcp14 f64_rcp14 f32_rsqrt14
f64_rsqrt14 f32_rcp28 f64_rcp28 f32_rsqrt28 f64_rsqrt28 f32_exp2 f64_exp2
int16_to_f16 f16_to_int16 f16_to_int16_trunc int32_to_f16 f16_to_int32
f16_to_int32_trunc int64_to_f16 f16_to_int64 f16_to_int64_trunc
uint16_to_f16 f16_to_uint16 f16_to_uint16_trunc uint32_to_f16 f16_to_uint32
f16_to_uint32_trunc uint64_to_f16 f16_to_uint64 f16_to_uint64_trunc
f16_to_f32 f16_to_f64 f32_to_f16 f64_to_f16 f16_sqrt f16_getexp f16_rcp
f16_rsqrt
""".split()

U_UU = """
f32_add f32_sub f32_mul f32_div f32_min f32_max f64_add f64_sub f64_mul
f64_div f64_min f64_max f32_round f64_round f32_compare f64_compare
f16_compare f32_scalef f64_scalef f32_rndscale f64_rndscale f32_getmant
f64_getmant f32_reduce f64_reduce f16_add f16_sub f16_mul f16_div f16_min
f16_max f16_scalef f16_rndscale f16_getmant f16_reduce
""".split()

U_UUU = """
f32_fmadd f32_fmsub f32_fnmadd f32_fnmsub f64_fmadd f64_fmsub f64_fnmadd
f64_fnmsub vdpbf16ps_elem f16_fmadd f16_fmsub f16_fnmadd f16_fnmsub
""".split()

U_UUUU = """
f32_fixupimm f64_fixupimm
""".split()

L_LL = """
f80_add f80_sub f80_mul f80_div f80_scale f80_atan2 f80_yl2x f80_yl2xp1
f80_prem f80_prem1
""".split()

L_L = """
f80_sqrt f80_abs f80_chs f80_sin f80_cos f80_sincos f80_2xm1 f80_tan
f80_extract_exponent f80_extract_significand f80_round f80_from_bcd
f80_to_bcd
""".split()

L_U = """
f80_from_f32 f80_from_f64 f80_from_int32 f80_from_int64 f80_from_int16
""".split()

L_ = """
f80_zzero f80_one f80_log2_10 f80_log2_e f80_pi f80_log10_2 f80_ln_2
""".split()

U_L = """
f80_to_f32 f80_to_f64 f80_to_int16 f80_to_int32 f80_to_int64
f80_to_int16_trunc f80_to_int32_trunc f80_to_int64_trunc f80_classify
""".split()

U_LL = """
f80_compare
""".split()

COMPARISONS = ["f16_compare", "f32_compare", "f64_compare", "f80_compare"]

def _low(bv):
    return bv.subrange_unwrapped_res(63, 0)

def _high(bv):
    return bv.subrange_unwrapped_res(79, 64)

def _get_wide_result(platform, size):
    if size == 80:
        res = bitvector.from_ruint(16, result(platform, r_uint(1)))
    else:
        assert size == 160
        res = bitvector.from_ruint(32, result(platform, r_uint(2)))
        res = res.append_64(result(platform, r_uint(1)))
    return res.append_64(result(platform, r_uint(0)))

def make_fp_externs():
    """ returns a dict with a function(machine, ...) for every floating point
    operation. The comparisons and f80_classify return the index of the enum
    value as an r_uint. """
    res = {}

    def add(names, numargs, wide_args, wide_result):
        for name in names:
            numcargs = numargs * 2 if wide_args else numargs
            cfunc = _external(
                name, [P] + [U] * numcargs, VOID if wide_result else U)
            res[name] = _make_wrapper(
                name, cfunc, numargs, wide_args, wide_result)

    add(U_U, 1, False, False)
    add(U_UU, 2, False, False)
    add(U_UUU, 3, False, False)
    add(U_UUUU, 4, False, False)
    add(L_LL, 2, True, True)
    add(L_L, 1, True, True)
    add(L_U, 1, False, True)
    add(U_L, 1, True, False)
    add(U_LL, 2, True, False)
    for name in L_:
        cfunc = _external(name, [P], VOID)
        res[name] = _make_constant_wrapper(name, cfunc)
    res["f80_zero"] = res.pop("f80_zzero")
    return res

def _make_constant_wrapper(name, cfunc):
    def constant(machine, _):
        platform = machine.g.platform
        set_x87_cw(platform, machine._reg_zx87_cw)
        cfunc(platform)
        return _get_wide_result(platform, 80)
    constant.func_name = "x86_" + name
    return constant

def _make_wrapper(name, cfunc, numargs, wide_args, wide_result):
    # generate the code, to not need varargs in RPython
    args = ["arg%d" % i for i in range(numargs)]
    cargs = ["platform"]
    for arg in args:
        if wide_args:
            cargs.append("_low(%s)" % arg)
            cargs.append("_high(%s)" % arg)
        else:
            cargs.append(arg)
    lines = ["def x86_%s(machine, %s):" % (name, ", ".join(args)),
             "    platform = machine.g.platform"]
    if wide_args or wide_result:
        lines.append("    set_x87_cw(platform, machine._reg_zx87_cw)")
    call = "cfunc(%s)" % ", ".join(cargs)
    if wide_result:
        lines.append("    " + call)
        size = 160 if name == "f80_sincos" else 80
        lines.append("    return _get_wide_result(platform, %s)" % size)
    else:
        lines.append("    return " + call)
    namespace = {
        "cfunc": cfunc,
        "set_x87_cw": set_x87_cw,
        "_low": _low,
        "_high": _high,
        "_get_wide_result": _get_wide_result,
    }
    exec "\n".join(lines) in namespace
    return namespace["x86_" + name]
