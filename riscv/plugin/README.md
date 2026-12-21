# Tools built on the RISC-V plugin

Python 3 code that runs on `pypy-c-pydrofoil-riscv`, the PyPy with the
RISC-V plugin (see `docs/riscv.md`):

- `pyrudder`: a `RISCV64` subclass with callbacks for steps and memory
  accesses, register access by ABI name (`"sp"`, `"a0"`, ...) and registers
  read as Python ints.
- `gdb_pydrofoil`: a gdb server (remote serial protocol). Start it with
  `./pypy-c-pydrofoil-riscv -m gdb_pydrofoil <elf> <port>` from this
  directory, then connect with `target remote :<port>` in a RISC-V gdb.

Run their tests with `make plugin-riscv-tests`.
