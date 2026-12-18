import os
import re
import sys

sys.setrecursionlimit(2 ** 31 - 1)

from rpython.rlib.rsre import rsre_constants
rsre_constants.V37 = False # horrible hack, circumvent weird skip in rlib/

thisdir = os.path.dirname(os.path.abspath(__file__))
x86ir = os.path.join(thisdir, "x86_model.ir")
outx86py = os.path.join(thisdir, "generated", "outx86.py")

PROMOTED_REGISTERS = set()

ENTRYPOINTS = """
zstep
ztranslate_addr
zenable_features_v1
zenable_features_v2
zenable_features_v3
zenable_features_v4
zenable_features_all
zx87_init
""".split()


def name_externs(s):
    """ The externs of the sail-x86 model are declared without a C name, ie
    they look like this in the IR:

        val z__rdmsr : (%bv32) ->  %bv64

    just like a function that is defined in Sail, but without the definition.
    Rewrite them to use an explicit name, which makes pydrofoil look them up in
    supportcodex86:

        val z__rdmsr = "x86_rdmsr" : (%bv32) ->  %bv64

    returns the new IR and the list of support code function names.
    """
    from pydrofoil.mangle import demangle
    defined = set(re.findall(r"^fn ([^ (]+)", s, re.MULTILINE))
    names = []

    def replace(match):
        name = match.group(1)
        if name in defined:
            return match.group(0)
        demangled = demangle(name)
        assert demangled.startswith("__"), "unexpected extern %s" % demangled
        pyname = "x86_" + demangled[2:]
        names.append(pyname)
        return 'val %s = "%s" :' % (name, pyname)

    s = re.sub(r"^val ([^ ]+) :", replace, s, flags=re.MULTILINE)
    return s, names


def regen_code():
    from pydrofoil.makecode import parse_and_make_code
    print "making python code"
    with open(x86ir, "rb") as f:
        s = f.read()
    s, _ = name_externs(s)
    support_code = "from x86 import supportcodex86 as supportcode"
    res = parse_and_make_code(
        s, support_code, PROMOTED_REGISTERS, entrypoints=ENTRYPOINTS)
    with open(outx86py, "w") as f:
        f.write(res)


def _make_code(regen=True):
    if regen:
        regen_code()
    from x86.generated import outx86
    return outx86


def make_code(regen=True):
    from x86 import supportcodex86
    return supportcodex86.get_main(_make_code(regen))


def target(driver, cmdlineargs):
    if driver is not None:
        driver.config.translation.suggest(output="pydrofoil-x86")
    main = make_code(regen="--no-x86-regen" not in cmdlineargs)
    print "translating to C!"
    return main


if __name__ == '__main__':
    if "--only-regen" in sys.argv:
        regen_code()
    else:
        sys.exit(target(None, sys.argv)(sys.argv))
