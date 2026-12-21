import sys
import os

PYTHON2 = sys.version_info.major == 2

currdir = os.path.dirname(__file__)

if PYTHON2:
    # the tools are Python 3 code, skip the subdirectories of the current
    # directory when running the tests of the RPython code. only defined
    # there, newer pytest versions don't have the path argument any more
    def pytest_ignore_collect(path, config):
        if str(path).startswith(currdir):
            return True
