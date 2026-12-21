""" Support code for the sail-riscv model with a runtime configuration (release
0.17 and later). The functions here implement what the C++ emulator of
sail-riscv implements outside of Sail. """

import os

from pydrofoil.supportcode import *
from pydrofoil.supportcode import Globals as BaseGlobals
from pydrofoil.supportcode import _platform_write_mem_slowpath
from pydrofoil.supportcode import _platform_read_mem_slowpath
from pydrofoil import configsupport, elf, jsonparser, softfloat

from rpython.rlib import objectmodel, jit
from rpython.rlib import debug as rdebug
from rpython.rlib.rarithmetic import r_uint, intmask
from rpython.rlib.rrandom import Random


class Globals(BaseGlobals):
    # set once from the configuration, at startup
    _immutable_fields_ = [
        "reservation_set_addr_mask?", "reservation_require_exact_addr?",
        "reservation_invalidate_on_same_hart_store?",
        "instructions_per_tick?", "max_time_to_wait?",
    ]

    def __init__(self):
        BaseGlobals.__init__(self)
        self.random = Random(1)
        self.term_fd = 1
        self.enable_experimental_extensions = False
        # load reservations, see c_emulator/riscv_model_impl.cpp
        self.reservation_addr = r_uint(0)
        self.reservation = r_uint(0)
        self.reservation_valid = False
        self.reservation_set_addr_mask = ~r_uint(7)
        self.reservation_require_exact_addr = False
        self.reservation_invalidate_on_same_hart_store = False
        # how the main loop drives the model
        self.instructions_per_tick = 1
        self.max_time_to_wait = 1
        # for the names of the instructions in JIT traces
        self.last_instbits = None
        self.dump_dict = {}

    def init_from_json(self, json):
        """ Read the settings that the C++ emulator reads itself. """
        lookup = configsupport.lookup
        to_int = configsupport.to_machineint
        size_exp = to_int(lookup(
            json, ["platform", "reservation", "reservation_set_size_exp"]
        ))
        self.reservation_set_addr_mask = ~((r_uint(1) << size_exp) - 1)
        self.reservation_require_exact_addr = lookup(
            json,
            ["platform", "reservation", "require_exact_reservation_addr"],
        ).value_bool()
        self.reservation_invalidate_on_same_hart_store = lookup(
            json, ["platform", "reservation", "invalidate_on_same_hart_store"]
        ).value_bool()
        self.instructions_per_tick = to_int(lookup(
            json, ["platform", "instructions_per_tick"]
        ))
        self.max_time_to_wait = to_int(lookup(
            json, ["platform", "max_time_to_wait"]
        ))


# memory


@unwrap("o o o i o")
def write_mem(machine, req, addr_size, addr, n, data):
    return _write_mem(machine, req, addr_size, addr, n, data)


@unwrap("o o o i o")
def write_mem_exclusive(machine, req, addr_size, addr, n, data):
    return _write_mem(machine, req, addr_size, addr, n, data)


def _write_mem(machine, req, addr_size, addr, n, data):
    assert addr_size in (64, 32)
    mem = jit.promote(machine.g).mem
    addr = addr.touint()
    if n == 1 or n == 2 or n == 4 or n == 8:
        mem.write(addr, n, data.touint())
    else:
        _platform_write_mem_slowpath(machine, mem, req, addr, n, data)
    g = machine.g
    if g.reservation_invalidate_on_same_hart_store and _match_reservation(
        g, addr
    ):
        g.reservation_valid = False
    return True



@unwrap("o o o i")
def read_mem_ifetch(machine, read_kind, addr_size, addr, n):
    """ Like the general one, but the fetched bits are promoted, so that the
    JIT can decode the instruction while tracing. """
    assert addr_size in (64, 32)
    mem = jit.promote(machine.g).mem
    addr = addr.touint()
    if n == 1 or n == 2 or n == 4 or n == 8:
        res = jit.promote(mem.read(addr, n, executable_flag=True))
        return bitvector.SmallBitVector(n * 8, res)
    else:
        return _platform_read_mem_slowpath(machine, mem, read_kind, addr, n)


# load reservations


def load_reservation(machine, addr, width):
    g = machine.g
    g.reservation_addr = addr
    g.reservation = addr & g.reservation_set_addr_mask
    g.reservation_valid = True
    return ()


def _match_reservation(g, addr):
    if not g.reservation_valid:
        return False
    if g.reservation_require_exact_addr:
        return addr == g.reservation_addr
    mask = g.reservation_set_addr_mask
    return (g.reservation & mask) == (addr & mask)


def match_reservation(machine, addr):
    return _match_reservation(machine.g, addr)


def cancel_reservation(machine, _):
    machine.g.reservation_valid = False
    return ()


def valid_reservation(machine, _):
    return machine.g.reservation_valid


# platform


def plat_term_write(machine, c):
    os.write(machine.g.term_fd, chr(intmask(c)))
    return ()


def plat_get_16_random_bits(machine, _):
    # pseudo-random, for determinism
    return r_uint(machine.g.random.genrand32()) & r_uint(0xFFFF)


def sys_enable_experimental_extensions(machine, _):
    return machine.g.enable_experimental_extensions


def event_callback(machine, event, privilege):
    # XXX the events that the hpm counters can count aren't supported yet
    return ()


# interface for isla, not needed here


@jit.not_in_trace
def _remember_instbits(g, bits):
    g.last_instbits = bits


def instr_announce(machine, bits):
    # remembers the bits of the fetched instruction, for the names of the
    # instructions in JIT traces. not part of the traces
    _remember_instbits(machine.g, bits)
    return ()


def branch_announce(machine, _, __):
    return ()


def reset_registers(machine, _):
    return ()


# softfloat. the C++ emulator returns the flags and the result as a tuple


def _make_softfloat(name, cfunc, restype_bool):
    @objectmodel.try_inline
    def wrapper(machine, *args):
        res = cfunc(*args)
        flags = r_uint(softfloat.get_exception_flags())
        if restype_bool:
            return flags, bool(res)
        return flags, r_uint(res)

    wrapper.func_name = "softfloat_" + name
    return wrapper


def _make_softfloat_roundtoint(name, cfunc):
    @objectmodel.try_inline
    def wrapper(machine, rm, value, exact):
        res = cfunc(rm, value, r_uint(exact))
        return r_uint(softfloat.get_exception_flags()), r_uint(res)

    wrapper.func_name = "softfloat_" + name
    return wrapper


def _init_softfloat():
    g = globals()
    for size in ("16", "32", "64"):
        f = "f" + size
        for op in "add sub mul div muladd sqrt".split():
            name = f + op
            g["softfloat_" + name] = _make_softfloat(
                name, getattr(softfloat, name), False
            )
        for op in "eq le lt le_quiet lt_quiet".split():
            name = f + op
            g["softfloat_" + name] = _make_softfloat(
                name, getattr(softfloat, name), True
            )
        name = f + "roundToInt"
        g["softfloat_" + name] = _make_softfloat_roundtoint(
            name, getattr(softfloat, f + "roundtoint")
        )
        conversions = ["i32", "i64", "ui32", "ui64"] + [
            "f" + other for other in ("16", "32", "64") if other != size
        ]
        for other in conversions:
            name = f + "to" + other
            g["softfloat_" + name] = _make_softfloat(
                name, getattr(softfloat, name), False
            )
            name = other + "to" + f
            if not other.startswith("f"):
                g["softfloat_" + name] = _make_softfloat(
                    name, getattr(softfloat, name), False
                )


_init_softfloat()


softfloat_f32tobf16 = _make_softfloat("f32tobf16", softfloat.f32tobf16, False)


# running the model


class ElfError(Exception):
    def __init__(self, msg):
        self.msg = msg


def load_elf(machine, fn, xlen):
    """ Load an ELF file into memory, return the entry point and the address of
    the tohost symbol (or -1 if there is none). Raises ElfError if it's not an
    ELF file or of the wrong class for xlen, like the C++ emulator. """
    with open(fn, "rb") as f:
        try:
            _, is_64bit = elf.read_header(f)
        except ValueError:
            raise ElfError("%s is not a valid ELF file" % (fn,))
    if is_64bit and xlen != 64:
        raise ElfError("64-bit ELF not supported by RV%d model." % (xlen,))
    if not is_64bit and xlen != 32:
        raise ElfError("32-bit ELF not supported by RV%d model." % (xlen,))
    mem = machine.g.mem
    with open(fn, "rb") as f:
        entry = elf.elf_read_process_image(mem, f)
    with open(fn, "rb") as f:
        img = elf.elf_reader(f)
    if "tohost" not in img.symbols:
        return entry, -1
    return entry, intmask(img.symbols["tohost"])


def load_dtb(machine, json, fn):
    """ Write a device tree blob to memory.dtb_address, like write_dtb_to_rom
    in c_emulator/riscv_sim.cpp. The model passes the address in a1. """
    addr = configsupport.to_smallfixedbitvector(
        configsupport.lookup(json, ["memory", "dtb_address"]), 64)
    mem = machine.g.mem
    data = read_file(fn)
    for i in range(len(data)):
        mem.write(addr + r_uint(i), 1, r_uint(ord(data[i])))


# Generated functions whose loops the JIT may unroll: they only loop over
# things that are constant in a trace (the misaligned parts of an access, the
# PMP entries, the trigger objects of the configuration). Without this, the JIT
# doesn't look inside them, and e.g. every instruction fetch is a call.
UNROLL_SAFE_PREFIXES = [
    "zchecked_mem_read", "zchecked_mem_write", "zvmem_read_addr",
    "zvmem_write_addr", "zmem_write_ea", "zpmpCheck",
    "zfind_highest_priority_pending_trigger", "zfire_pending_before_triggers",
    "zmatch_etrigger_triggers", "zmatch_icount_triggers",
    "zmatch_itrigger_triggers", "zmatch_memory_triggers", "zupdate_triggers",
    # memory accesses convert from and to lists of bytes of constant length
    "zread_ram", "zwrite_ram", "zsail_mem_read", "zsail_mem_write",
    "zto_bytes_le", "zfrom_bytes_le",
]


def mark_unroll_safe(outriscv):
    for attrname in dir(outriscv):
        name = attrname
        if name.startswith("impl_"):  # the body of a pure function
            name = name[len("impl_"):]
        if not name.startswith("func_"):
            continue
        name = name[len("func_"):]
        for prefix in UNROLL_SAFE_PREFIXES:
            if name == prefix or name.startswith(prefix + "_"):
                getattr(outriscv, attrname)._jit_unroll_safe_ = True
                break


# Structs of the configuration that the generated code never changes after
# creating them: no register has their types, so copy_into never writes into an
# existing instance. With immutable fields, the JIT can fold the lookup of the
# memory region of constant addresses, e.g. of instruction fetches, and copies
# can share the object, which saves the tracer a lot of work.
IMMUTABLE_STRUCTS = ["Struct_zPMA_Region", "Struct_zPMA",
                     "Struct_zPMAMisalignedExceptions"]


def _make_copy_into_immutable():
    # these structs are never changed, so a copy can share the object. there
    # is no register of these types, so res is always None. one function per
    # class, a shared one would merge the annotations of self
    def copy_into(self, machine, res=None):
        assert res is None
        return self
    return copy_into


def mark_immutable_structs(outriscv):
    for clsname in IMMUTABLE_STRUCTS:
        cls = getattr(outriscv, clsname)
        cls._immutable_fields_ = [info[0] for info in cls._field_info]
        cls.copy_into = _make_copy_into_immutable()


def make_runner(outriscv, name="rv64"):
    """ Return a Machine subclass for the JIT and the functions that
    initialize and run it, for the generated module outriscv. They are made
    here because RPython can't pass modules around. """

    mark_unroll_safe(outriscv)
    mark_immutable_structs(outriscv)

    def get_printable_location(pc, tick, insn_limit, g):
        if tick:
            return "TICK 0x%x" % (pc,)
        if pc in g.dump_dict:
            return "%s 0x%x: %s" % (name, pc, g.dump_dict[pc])
        return "%s 0x%x" % (name, pc)

    @jit.not_in_trace
    def disassemble_current_inst(pc, machine):
        if not rdebug.have_debug_prints_for("jit-log-opt"):
            return
        bits = machine.g.last_instbits
        if bits is None:
            return
        if bits.size() == 16:
            ast = outriscv.func_zext_decode_compressed(machine, bits.touint())
        else:
            ast = outriscv.func_zext_decode(machine, bits.touint())
        machine.g.dump_dict[pc] = outriscv.func_zassembly_forwards(machine, ast)

    driver = jit.JitDriver(
        get_printable_location=get_printable_location,
        greens=["pc", "tick", "insn_limit", "g"],
        reds=["step_no", "insn_cnt", "wait_steps_remaining", "machine"],
        virtualizables=["machine"],
        name=name,
        is_recursive=True,
    )

    class Machine(outriscv.Machine):
        _virtualizable_ = [
            "_reg_zminstret", "_reg_zPC", "_reg_znextPC", "_reg_zmstatus",
            "_reg_zmip", "_reg_zmie", "_reg_zsatp", "_reg_zx1", "_reg_zx15",
        ]

    def init_model(machine, entry, tohost):
        """ The equivalent of ModelImpl::init_sail_impl """
        outriscv.func_zset_pc_reset_address(machine, r_uint(entry))
        if tohost >= 0:
            outriscv.func_zenable_htif(machine, r_uint(tohost))
        outriscv.func_zinit_model(machine, "")
        outriscv.func_zinit_boot_requirements(machine, ())

    def run(machine, insn_limit=0, insn_cnt=0):
        """ The main loop, like run_sail in c_emulator/riscv_sim.cpp. Returns
        the number of instructions that were executed, and the number of
        instructions since the last clock tick (to continue with, the plugin
        runs the loop many times). The clock tick is a loop iteration of its
        own, so that the JIT sees it as a separate green "instruction". """
        g = machine.g
        wait_steps_remaining = 0
        step_no = 0
        tick = False
        while 1:
            driver.jit_merge_point(
                pc=machine._reg_zPC, tick=tick, insn_limit=insn_limit, g=g,
                step_no=step_no, insn_cnt=insn_cnt,
                wait_steps_remaining=wait_steps_remaining, machine=machine)
            if machine._reg_zhtif_done or (
                insn_limit != 0 and step_no >= insn_limit
            ):
                if tick:
                    outriscv.func_ztick_clock(machine, ())
                break
            if tick:
                outriscv.func_ztick_clock(machine, ())
                tick = False
                continue
            prev_pc = machine._reg_zPC
            jit.promote(machine._reg_zmstatus.zbits)
            jit.promote(machine._reg_zmisa.zbits)
            # the memory regions of the configuration. the register is only
            # written by init_model, promoting it makes the lookups of the
            # region of constant addresses fold
            jit.promote(machine._reg_zpma_regions)
            is_waiting = outriscv.func_ztry_step(
                machine, Integer.fromint(step_no), wait_steps_remaining == 0
            )
            if jit.we_are_jitted():
                disassemble_current_inst(prev_pc, machine)
            if is_waiting:
                if wait_steps_remaining == 0:
                    wait_steps_remaining = g.max_time_to_wait
                else:
                    wait_steps_remaining -= 1
            else:
                wait_steps_remaining = 0
                step_no += 1
                insn_cnt += 1
            if insn_cnt == g.instructions_per_tick:
                insn_cnt = 0
                tick = True
            elif wait_steps_remaining > 0:
                tick = True
            elif prev_pc >= machine._reg_zPC:  # backward jump
                driver.can_enter_jit(
                    pc=machine._reg_zPC, tick=tick, insn_limit=insn_limit,
                    g=g, step_no=step_no, insn_cnt=insn_cnt,
                    wait_steps_remaining=wait_steps_remaining,
                    machine=machine)
        return step_no, insn_cnt

    return Machine, init_model, run


# command line

HELP = """\
usage: %s [options] <elf file>

  --config <file>           use this configuration instead of the default one.
                            its base.xlen setting chooses the RV32 or RV64
                            model
  --rv32                    use the default RV32 configuration (for the
                            default configuration and --print-default-config)
  --config-override <file>  override some settings of the configuration, can be
                            given several times. later files override earlier
                            ones
  --print-default-config    print the default configuration and exit
  --print-config-schema     print the JSON schema of the configuration and exit
  --validate-config         check the configuration and exit
  --print-dts               print the device tree of the configuration and
                            exit (compile it with dtc for --dtb-file)
  --dtb-file <file>         load this device tree blob to memory.dtb_address
  -l, --inst-limit <n>      stop after n instructions
  --jit <options>           set JIT options ("--jit help" lists them)
"""


# computed before translation, the values of jit.PARAMETERS have different types
JIT_HELP = "\n".join(
    ["%s=<value>: %s (default: %s)" % (key, jit.PARAMETER_DOCS[key], value)
     for key, value in jit.PARAMETERS.items()]
    + ["off: turn the JIT off"])


def read_file(fn):
    with open(fn, "rb") as f:
        return f.read()


class Exit(Exception):
    def __init__(self, code):
        self.code = code


def load_config(default_config, config_file, overrides):
    """ Return the configuration as JSON, with the overrides merged in. Print
    the problems and raise Exit if it can't be read. """
    try:
        if config_file:
            source = read_file(config_file)
        else:
            source = default_config
        json = configsupport.parse(source)
        for fn in overrides:
            override = configsupport.parse(read_file(fn))
            json = configsupport.merge(json, override)
    except configsupport.ConfigError as e:
        print_config_errors(e)
        raise Exit(1)
    return json


def check_config(json, schema, fixed):
    """ Check the configuration against the schema and the settings fixed in
    the model. Print the problems and raise Exit if it's invalid. """
    try:
        configsupport.check(json, schema, fixed)
    except configsupport.ConfigError as e:
        print_config_errors(e)
        raise Exit(1)
    for path in configsupport.unknown_settings(json, schema):
        print "warning: unknown configuration setting '%s', ignored" % (
            path, )


def print_config_errors(e):
    print "invalid configuration:"
    for error in e.errors:
        print "  " + error


def get_xlen(json):
    """ The base.xlen setting if it is 32 or 64, otherwise -1. """
    if not isinstance(json, jsonparser.JsonObject):
        return -1
    base = json.get_dict_value("base")
    if not isinstance(base, jsonparser.JsonObject):
        return -1
    xlen = base.get_dict_value("xlen")
    if not isinstance(xlen, jsonparser.JsonInt):
        return -1
    value = xlen.value_int()  # an rbigint
    if value.int_eq(32):
        return 32
    if value.int_eq(64):
        return 64
    return -1


def make_model_main(outriscv, name, xlen):
    """ Return a function that runs the model of outriscv with a configuration
    (the part of main after choosing the model by xlen). """
    Machine, init_model, run = make_runner(outriscv, name)
    schema = outriscv._config_schema
    fixed = outriscv._config_fixed

    def model_main(json, elf_file, validate_only, print_dts, dtb_file,
                   limit):
        check_config(json, schema, fixed)
        machine = Machine(outriscv.Config(json))
        machine.g.init_from_json(json)
        if not outriscv.func_zconfig_is_valid(machine, ()):
            print "invalid configuration, see above"
            return 1
        if validate_only:
            print "configuration is valid"
            return 0
        if print_dts:
            os.write(1, outriscv.func_zgenerate_dts(machine, ()))
            return 0
        if elf_file is None:
            raise Exit(-1)  # print the help
        if dtb_file:
            load_dtb(machine, json, dtb_file)
        try:
            entry, tohost = load_elf(machine, elf_file, xlen)
        except ElfError as e:
            print e.msg
            return 1
        print "Entry point: 0x%x" % (entry,)
        if tohost < 0:
            print "Unable to locate tohost symbol; disabling HTIF."
        init_model(machine, entry, tohost)
        steps, _ = run(machine, limit)
        if machine._reg_zhtif_done:
            code = machine._reg_zhtif_exit_code
            if code == 0:
                print "SUCCESS"
            else:
                print "FAILURE: %d (0x%x)" % (code, code)
                return 1
        print "%d instructions" % (steps,)
        return 0

    model_main.func_name += "_" + name
    return model_main


def get_main(model64, model32):
    """ model64 and model32 are (generated module, default configuration).
    The base.xlen setting of the configuration chooses the model. """
    outriscv64, default_config64 = model64
    outriscv32, default_config32 = model32
    main64 = make_model_main(outriscv64, "rv64", 64)
    main32 = make_model_main(outriscv32, "rv32", 32)
    # the same for both, only the fixed settings differ
    schema = outriscv64._config_schema

    def main(argv):
        try:
            return _main(argv)
        except Exit as e:
            if e.code == -1:
                print HELP % (argv[0],)
                return 1
            return e.code
        except (OSError, IOError) as e:
            print "ERROR: %s" % (os.strerror(e.errno), )
            return 1

    def _main(argv):
        jit.set_param(None, "trace_limit", 20000)
        if parse_flag(argv, "--help") or parse_flag(argv, "-h"):
            print HELP % (argv[0],)
            return 0
        rv32 = parse_flag(argv, "--rv32")
        default_config = default_config32 if rv32 else default_config64
        if parse_flag(argv, "--print-default-config"):
            print default_config
            return 0
        if parse_flag(argv, "--print-config-schema"):
            print schema.tostring()
            return 0
        config_file = parse_args(argv, "--config")
        overrides = parse_args(argv, "--config-override", many=True)
        validate_only = parse_flag(argv, "--validate-config")
        print_dts = parse_flag(argv, "--print-dts")
        dtb_file = parse_args(argv, "--dtb-file")
        limit = 0
        str_limit = parse_args(argv, "-l", "--inst-limit")
        if str_limit:
            limit = int(str_limit)
        jitopts = parse_args(argv, "--jit")
        if jitopts:
            if jitopts == "help":
                print JIT_HELP
                return 0
            try:
                jit.set_user_param(None, jitopts)
            except ValueError:
                print "invalid jit option"
                return 1
        if len(argv) == 2:
            elf_file = argv[1]
        elif len(argv) == 1 and (validate_only or print_dts):
            elf_file = None
        else:
            print HELP % (argv[0],)
            return 1

        json = load_config(default_config, config_file, overrides)
        xlen = get_xlen(json)
        if xlen == 32:
            return main32(json, elf_file, validate_only, print_dts, dtb_file,
                          limit)
        if xlen == 64:
            return main64(json, elf_file, validate_only, print_dts, dtb_file,
                          limit)
        print "invalid configuration:"
        print "  base.xlen must be 32 or 64"
        return 1

    main.func_name = "main_riscvnew"
    return main
