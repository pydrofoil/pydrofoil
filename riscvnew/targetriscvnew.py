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
    assert rv64, "XXX RV32"
    return read("config", "rv64d_v256_e64.json")


def irfile(rv64):
    assert rv64, "XXX RV32"
    return os.path.join(thisdir, "riscv_model_RV64.ir")


def outfile(rv64):
    assert rv64, "XXX RV32"
    return os.path.join(thisdir, "generated", "outriscvnew.py")


def _make_code(rv64=True):
    from pydrofoil.makecode import parse_and_make_code

    width = "RV64" if rv64 else "RV32"
    with open(irfile(rv64), "rb") as f:
        s = f.read()
    res = parse_and_make_code(
        s,
        SUPPORT_CODE,
        PROMOTED_REGISTERS,
        entrypoints=ENTRYPOINTS,
        should_inline=should_inline,
        config_schema=read("config", "schema_%s.json" % width),
        fixed_config=read("config", "fixed_%s.json" % width),
        # the support code uses it to show the instructions in JIT traces
        keep_instr_announce=True,
    )
    with open(outfile(rv64), "w") as f:
        f.write(res)


def load_code(rv64=True):
    assert rv64, "XXX RV32"
    from riscvnew.generated import outriscvnew

    return outriscvnew


def make_code(rv64=True):
    _make_code(rv64)
    return load_code(rv64)


def target(*args):
    from riscvnew import supportcoderiscvnew

    if os.environ.get("RISCVNEW_REUSE_CODE"):
        # for working on the support code: use the existing generated code
        outriscv = load_code()
    else:
        outriscv = make_code()
    print "translating to C!"
    return supportcoderiscvnew.get_main(outriscv, default_config()), None


if __name__ == "__main__":
    _make_code()
