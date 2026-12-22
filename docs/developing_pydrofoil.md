# Developing Pydrofoil

This page collects instructions on how various things work when you want to work
on Pydrofoil itself.

To get started, you should clone the Pydrofoil repository:

```
git clone https://github.com/pydrofoil/pydrofoil.git
```

## Building the emulator

To build the RISC-V emulator, run:

```
make pydrofoil-riscv
```

[Building Pydrofoil](building_pydrofoil.md) lists what needs to be installed
for that. The build has three steps:

- Sail, with Pydrofoil's plugin in `jibplugin/`, turns the Sail model into
  an intermediate representation (IR) of the model, a file that describes the
  model in a simpler form. For RISC-V it also writes the JSON schema of the
  model's configuration. The IR files aren't checked in, `make
  regen-riscv-ir-files` rebuilds them after Sail, the plugin or the model
  changed.
- Pydrofoil reads the IR and generates RPython code from it, into
  `riscv/generated/`.
- The RPython toolchain translates the generated code, together with the
  support code of Pydrofoil, into C, and compiles it into an executable with a
  JIT compiler.

The Makefile downloads a PyPy 2.7 binary to run the build, and the RPython
toolchain, from the `pypy2` submodule. At the moment the Makefile officially
supports x86-64 Linux. But we have gotten reports that it also works on
macOS, on Windows using WSL, and AArch64 Linux.
It should be possible to get this to work on any platform [supported by
PyPy](https://www.pypy.org/features.html).

## Running unit tests

Pydrofoil has a number of unit tests to check the correct behaviour of its
bitvector implementation and the rest of its support code. Those can be run
with:

```
make pydrofoil-test
```

This also runs the tests of the RISC-V support code, and those of the plugin
for PyPy, without translating it. They need the IR of the RISC-V model, which
make builds first if it doesn't exist yet.
