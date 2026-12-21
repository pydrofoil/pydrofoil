""" Run the riscv-tests of sail-riscv-tests (downloaded into riscvnew/riscv-tests
by 'make riscvnew-tests') with pydrofoil-riscvnew, the way sail-riscv's
test/CMakeLists.txt runs them. Writes the results to
pydrofoil-riscvnew-tests.xml. """

import glob
import os
import subprocess
import sys
import time

import junit_xml

thisdir = os.path.dirname(os.path.abspath(__file__))


def run(binary, fn):
    t1 = time.time()
    args = [binary, fn]
    if os.path.basename(fn).startswith("rv32"):
        # sail-riscv uses rv32d_v256_e32.json, the tests don't use the vector
        # extension, so the default RV32 configuration is just as good
        args = [binary, "--rv32", fn]
    p = subprocess.Popen(
        args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        close_fds=True)
    stdout, _ = p.communicate()
    case = junit_xml.TestCase(
        os.path.basename(fn), elapsed_sec=time.time() - t1, stdout=stdout)
    if p.returncode != 0 or "SUCCESS" not in stdout:
        case.add_failure_info("failed")
        print os.path.basename(fn), "FAILED"
        print stdout
    else:
        print os.path.basename(fn), "SUCCESS"
    return case


def main(binary="./pydrofoil-riscvnew"):
    testdir = os.path.join(thisdir, "riscv-tests")
    fns = sorted(glob.glob(os.path.join(testdir, "rv32*"))
                 + glob.glob(os.path.join(testdir, "rv64*"))
                 + glob.glob(os.path.join(testdir, "hypervisor*")))
    if not fns:
        sys.exit("ERROR: no tests found in " + testdir)
    cases = [run(binary, fn) for fn in fns]
    suite = junit_xml.TestSuite("pydrofoil-riscvnew", cases)
    with open("pydrofoil-riscvnew-tests.xml", "w") as f:
        f.write(junit_xml.TestSuite.to_xml_string([suite]))
    failures = [case for case in cases if case.is_failure()]
    print "%d passed, %d failed" % (len(cases) - len(failures), len(failures))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
