""" Support code for the sail-riscv model with a runtime configuration (release
0.17 and later). The functions here implement what the C++ emulator of
sail-riscv implements outside of Sail. """

import os

from pydrofoil.supportcode import *
from pydrofoil.supportcode import Globals as BaseGlobals
from pydrofoil.supportcode import _platform_write_mem_slowpath
from pydrofoil import configsupport, elf, softfloat

from rpython.rlib import objectmodel, jit
from rpython.rlib.rarithmetic import r_uint, intmask
from rpython.rlib.rrandom import Random


class Globals(BaseGlobals):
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


def instr_announce(machine, _):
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


def load_elf(machine, fn):
    """ Load an ELF file into memory, return the entry point and the address of
    the tohost symbol (or -1 if there is none). """
    mem = machine.g.mem
    with open(fn, "rb") as f:
        entry = elf.elf_read_process_image(mem, f)
    with open(fn, "rb") as f:
        img = elf.elf_reader(f)
    if "tohost" not in img.symbols:
        return entry, -1
    return entry, intmask(img.symbols["tohost"])


def make_runner(outriscv):
    """ Return the functions that initialize and run a machine of the generated
    module outriscv. They are closures because RPython can't pass modules
    around. """

    def init_model(machine, entry, tohost):
        """ The equivalent of ModelImpl::init_sail_impl """
        outriscv.func_zset_pc_reset_address(machine, r_uint(entry))
        if tohost >= 0:
            outriscv.func_zenable_htif(machine, r_uint(tohost))
        outriscv.func_zinit_model(machine, "")
        outriscv.func_zinit_boot_requirements(machine, ())

    def run(machine, insn_limit=0):
        """ The main loop, like run_sail in c_emulator/riscv_sim.cpp. Returns
        the number of instructions that were executed. """
        g = machine.g
        max_wait_steps = g.max_time_to_wait
        insns_per_tick = g.instructions_per_tick
        wait_steps_remaining = 0
        step_no = 0
        insn_cnt = 0
        while not machine._reg_zhtif_done and (
            insn_limit == 0 or step_no < insn_limit
        ):
            is_waiting = outriscv.func_ztry_step(
                machine, Integer.fromint(step_no), wait_steps_remaining == 0
            )
            if is_waiting:
                if wait_steps_remaining == 0:
                    wait_steps_remaining = max_wait_steps
                else:
                    wait_steps_remaining -= 1
            else:
                wait_steps_remaining = 0
                step_no += 1
                insn_cnt += 1
            if insn_cnt == insns_per_tick:
                insn_cnt = 0
                outriscv.func_ztick_clock(machine, ())
            elif wait_steps_remaining > 0:
                outriscv.func_ztick_clock(machine, ())
        return step_no

    return init_model, run


# command line

HELP = """\
usage: %s [options] <elf file>

  --config <file>           use this configuration instead of the default one
  --config-override <file>  override some settings of the configuration, can be
                            given several times. later files override earlier
                            ones
  --print-default-config    print the default configuration and exit
  --print-config-schema     print the JSON schema of the configuration and exit
  --validate-config         check the configuration and exit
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


def load_config(schema, fixed, default_config, config_file, overrides):
    """ Return the configuration as JSON. Print the problems and raise Exit if
    it's invalid. """
    try:
        if config_file:
            source = read_file(config_file)
        else:
            source = default_config
        json = configsupport.parse(source)
        for fn in overrides:
            override = configsupport.parse(read_file(fn))
            json = configsupport.merge(json, override)
        configsupport.check(json, schema, fixed)
    except configsupport.ConfigError as e:
        print "invalid configuration:"
        for error in e.errors:
            print "  " + error
        raise Exit(1)
    return json


def get_main(outriscv, default_config):
    init_model, run = make_runner(outriscv)
    schema = outriscv._config_schema
    fixed = outriscv._config_fixed
    def main(argv):
        try:
            return _main(argv)
        except Exit as e:
            return e.code
        except (OSError, IOError) as e:
            print "ERROR: %s" % (os.strerror(e.errno), )
            return 1

    def _main(argv):
        if parse_flag(argv, "--help") or parse_flag(argv, "-h"):
            print HELP % (argv[0],)
            return 0
        if parse_flag(argv, "--print-default-config"):
            print default_config
            return 0
        if parse_flag(argv, "--print-config-schema"):
            print schema.tostring()
            return 0
        config_file = parse_args(argv, "--config")
        overrides = parse_args(argv, "--config-override", many=True)
        validate_only = parse_flag(argv, "--validate-config")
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

        json = load_config(schema, fixed, default_config, config_file,
                           overrides)
        machine = outriscv.Machine(outriscv.Config(json))
        machine.g.init_from_json(json)
        if not outriscv.func_zconfig_is_valid(machine, ()):
            print "invalid configuration, see above"
            return 1
        if validate_only:
            print "configuration is valid"
            return 0

        if len(argv) != 2:
            print HELP % (argv[0],)
            return 1
        entry, tohost = load_elf(machine, argv[1])
        print "Entry point: 0x%x" % (entry,)
        if tohost < 0:
            print "Unable to locate tohost symbol; disabling HTIF."
        init_model(machine, entry, tohost)
        steps = run(machine, limit)
        if machine._reg_zhtif_done:
            code = machine._reg_zhtif_exit_code
            if code == 0:
                print "SUCCESS"
            else:
                print "FAILURE: %d (0x%x)" % (code, code)
                return 1
        print "%d instructions" % (steps,)
        return 0

    main.func_name = "main_riscvnew"
    return main
