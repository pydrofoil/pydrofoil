# Building Pydrofoil

On this page we'll describe how to build the Pydrofoil RISC-V emulator from
source.

## Requirements

Pydrofoil has been extensively tested on Ubuntu Linux on x86-64 host systems.
It should also work on WSL and on macOS (with x86-64 and ARM CPUs).

To build Pydrofoil, you need the following software installed:

- a C compiler (gcc or clang)
- GNU Make
- git and curl
- opam, the OCaml package manager, and the libraries that Sail needs (GMP,
  zlib, pkg-config)
- z3
- libffi and its development headers

On Ubuntu, you can install all of these with this command:

```
sudo apt install build-essential git curl opam libgmp-dev zlib1g-dev pkg-config z3 libffi-dev
```

If you have never used opam before, initialize it once with `opam init`.

The Makefile downloads everything else it needs: a PyPy 2.7 binary to run the
build, the RPython toolchain, and the Sail compiler and the Sail model of
RISC-V, which are submodules of the repository. Sail is installed into a local
opam switch in the subdirectory `sail`, so it doesn't interfere with any other
Sail installation you might have.

## Building the emulator

Clone the repository and run make:

```
git clone https://github.com/pydrofoil/pydrofoil.git
cd pydrofoil
make pydrofoil-riscv
```

The first build takes a while. It builds Sail, which takes a few minutes, and
uses it to turn the RISC-V model into an intermediate representation, a few
minutes for each of RV64 and RV32. Then the emulator is translated to C and
compiled, which takes about ten minutes and needs about 7.5 GB of memory.

You can test that it worked by running the riscv-tests:

```
make riscv-tests
```

The [RISC-V](riscv.md) page describes how to use the emulator, including how
to configure it and how to boot Linux.

If you are interested in working on Pydrofoil itself, please read the
instructions on the page [Developing Pydrofoil](developing_pydrofoil.md).
