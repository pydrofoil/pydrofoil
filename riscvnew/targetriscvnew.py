""" The sail-riscv model with a runtime configuration (release 0.17 and later).
"""

import os
import sys

sys.setrecursionlimit(2 ** 31 - 1)

thisdir = os.path.dirname(os.path.abspath(__file__))
configdir = os.path.join(thisdir, "config")

SUPPORT_CODE = "from riscvnew import supportcoderiscvnew as supportcode"

PROMOTED_REGISTERS = {"zPC", "znextPC", "zcur_privilege"}

ENTRYPOINTS = """
ztry_step
ztick_clock
zinit_model
zinit_boot_requirements
zset_pc_reset_address
zenable_htif
zconfig_is_valid
zgenerate_dts
zext_decode
zext_decode_compressed
zassembly_forwards
""".split()


# The memory access functions of Sail's concurrency interface. They have only
# one caller each, read_ram and write_ram, and inlining them there lets the
# optimizer see that the bytes of a memory access are put back together right
# after splitting them up.
INLINE = {"zsail_mem_read", "zsail_mem_write"}


def should_inline(name):
    if name in INLINE:
        return True
    return None


def read(*path):
    with open(os.path.join(thisdir, *path)) as f:
        return f.read()


def default_config(rv64=True):
    """ The configuration sail-riscv's emulator uses by default (with --rv32
    for RV32). """
    if rv64:
        return read("config", "rv64d_v256_e64.json")
    return read("config", "rv32d_v256_e64.json")


def irfile(rv64):
    return os.path.join(thisdir, "riscv_model_%s.ir" % width(rv64))


def outfile(rv64):
    return os.path.join(thisdir, "generated", outmodule(rv64) + ".py")


def width(rv64):
    return "RV64" if rv64 else "RV32"


def outmodule(rv64):
    return "outriscvnew" if rv64 else "outriscvnew32"


def _make_code(rv64=True):
    from pydrofoil.makecode import parse_and_make_code

    with open(irfile(rv64), "rb") as f:
        s = f.read()
    res = parse_and_make_code(
        s,
        SUPPORT_CODE,
        PROMOTED_REGISTERS,
        entrypoints=ENTRYPOINTS,
        should_inline=should_inline,
        config_schema=read("config", "schema_%s.json" % width(rv64)),
        fixed_config=read("config", "fixed_%s.json" % width(rv64)),
        # the support code uses it to show the instructions in JIT traces
        keep_instr_announce=True,
    )
    with open(outfile(rv64), "w") as f:
        f.write(res)


def load_code(rv64=True):
    if rv64:
        from riscvnew.generated import outriscvnew as outriscv
    else:
        from riscvnew.generated import outriscvnew32 as outriscv
    return outriscv


def make_code(rv64=True):
    _make_code(rv64)
    return load_code(rv64)


def target(*args):
    from riscvnew import supportcoderiscvnew

    models = []
    for rv64 in (True, False):
        if os.environ.get("RISCVNEW_REUSE_CODE"):
            # for working on the support code: use the existing generated code
            outriscv = load_code(rv64)
        else:
            outriscv = make_code(rv64)
        models.append((outriscv, default_config(rv64)))
    print "translating to C!"
    return supportcoderiscvnew.get_main(models[0], models[1]), None


if __name__ == "__main__":
    _make_code(True)
    _make_code(False)
