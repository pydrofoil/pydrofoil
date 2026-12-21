# Scripting API

**This is still a very experimental feature, we don't guarantee API stability
at this point.**

The [RISC-V emulator](riscv.md) can be used from Python, as a module of the
[PyPy](https://pypy.org) interpreter. A script can run programs step by step,
read and write registers and memory, call the functions of the Sail model
directly, and handle the memory accesses of the emulated hart in Python. So
far this exists only for RISC-V, but it can in principle also be added for
the other ISAs, given a small amount of effort.

## Building

To build a PyPy that contains the emulator, run this in your Pydrofoil
checkout:

```
make pypy-c-pydrofoil-riscv
```

This downloads the PyPy sources and translates PyPy together with the
emulator, which takes about half an hour and needs a lot of memory, about
18 GB. The result is a normal PyPy executable, `pypy-c-pydrofoil-riscv`, for
Python 3, with an additional built-in module `_pydrofoil`. To run its tests:

```
make plugin-riscv-tests
```

## Introduction

### Running a program

The module has two classes, `RISCV64` and `RISCV32`, that each represent an
emulated hart with its memory. Their constructor takes the file name of an ELF
file, which is loaded into the memory:

```pycon
>>>> import _pydrofoil
>>>> m = _pydrofoil.RISCV64('riscv/input/rv64ui-p-addi.elf')
```

`step()` executes one instruction, `disassemble_last_instruction()` returns
the assembly of the instruction that was executed last:

```pycon
>>>> m.step()
>>>> m.disassemble_last_instruction()
'jal x0, 0x4c'
>>>> m.step()
>>>> m.disassemble_last_instruction()
'csrrs x10, mhartid, x0'
```

`run()` runs the program until it signals its end through the HTIF device, or
for the number of instructions given as argument. This is where the JIT
compiler is used, so it's much faster than calling `step()` in a loop:

```pycon
>>>> m.run()
>>>> m.read_register('htif_done')
True
>>>> m.read_register('htif_exit_code')
bitvector(64, 0x0000000000000000)
```

To boot Linux, you need a firmware such as
[OpenSBI](https://github.com/riscv-software-src/opensbi) with the kernel as
its payload, and a device tree blob that describes the emulated hardware.
`device_tree_source()` returns the device tree source of the configuration,
which `dtc` turns into a blob:

```python
import subprocess
import _pydrofoil

with open("model.dts", "w") as f:
    f.write(_pydrofoil.RISCV64().device_tree_source())
subprocess.run(["dtc", "-o", "model.dtb", "model.dts"], check=True)

m = _pydrofoil.RISCV64("fw_payload.elf", dtb="model.dtb")
m.run()
```

The console output of the emulated system goes to stdout (`set_term_fd`
changes that):

```
OpenSBI v1.4
   ____                    _____ ____ _____
  / __ \                  / ____|  _ \_   _|
 | |  | |_ __   ___ _ __ | (___ | |_) || |
 | |  | | '_ \ / _ \ '_ \ \___ \|  _ < | |
 | |__| | |_) |  __/ | | |____) | |_) || |_
  \____/| .__/ \___|_| |_|_____/|____/_____|
        | |
        |_|

Platform Name             : ucbbar,spike-bare
...
Boot HART Base ISA        : rv64imafdcbvh
...
[    0.000000] Linux version 6.7.0 ...
[    0.000000] Machine model: ucbbar,spike-bare
...
```

### Inspecting the state of the hart

`read_register` and `write_register` access the registers of the model, by
their names in the Sail model. Bitvectors are returned as
`_pydrofoil.bitvector`, enums as strings:

```pycon
>>>> m = _pydrofoil.RISCV64('riscv/input/rv64ui-p-addi.elf')
>>>> m.read_register('pc')
bitvector(64, 0x0000000080000000)
>>>> m.read_register('mstatus')
bitvector(64, 0x0000000A00000000)
>>>> m.read_register('cur_privilege')
'Machine'
>>>> m.write_register('x5', 17)
>>>> m.read_register('x5')
bitvector(64, 0x0000000000000011)
>>>> m.read_register('x5').unsigned()
17
```

`register_info()` lists all registers with their Sail types.

`read_memory` and `write_memory` access the memory directly, with a width of
1, 2, 4 or 8 bytes:

```pycon
>>>> hex(m.read_memory(0x80000000, 4))
'0x4c0006f'
```

`step_monitor_mem()` executes one instruction and returns its memory accesses:

```pycon
>>>> m.step_monitor_mem()
[('read_executable', 2147483648, 4, 79691887)]
```

### Configuration

What the hart supports is set by a JSON configuration, see the section
"Configuration" of the [RISC-V page](riscv.md). Each class uses the default
configuration for its width, unless the constructor gets a complete
configuration as `config`, or a list of overrides as `config_overrides`, both
as JSON text:

```python
m = _pydrofoil.RISCV64(
    "program.elf",
    config_overrides=['{"platform": {"instructions_per_tick": 100}}'],
)
```

An invalid configuration raises `ValueError`.

### Calling the functions of the Sail model

The attribute `lowlevel` contains the functions of the Sail model, which can
be called with Python values. For example, `ext_decode` decodes an
instruction, and `assembly_forwards` returns its assembly:

```pycon
>>>> ast = m.lowlevel.ext_decode(_pydrofoil.bitvector(32, 0x00a00593))
>>>> ast
ITYPE(bitvector(12, 0x00A), bitvector(5, 0b00000), bitvector(5, 0b01011), 'ADDI')
>>>> m.lowlevel.assembly_forwards(ast)
'addi x11, x0, 0xa'
>>>> m.lowlevel.rX(0)
bitvector(64, 0x0000000000000000)
```

Not all functions of the model are there: only the ones that the emulator
needs, and that aren't inlined everywhere.

The attribute `types` contains the structs and unions of the model, to create
values of these types. Enum values are strings:

```pycon
>>>> ast = m.types.MUL(2, 1, 8, m.types.mul_op('High', 'Signed', 'Unsigned'))
>>>> ast
MUL(bitvector(5, 0b00010), bitvector(5, 0b00001), bitvector(5, 0b01000), mul_op('High', 'Signed', 'Unsigned'))
>>>> m.lowlevel.assembly_forwards(ast)
'mulhsu x8, x1, x2'
```

### Handling memory accesses in Python

With the constructor argument `callbacks`, Python functions replace the memory
of the model. `_pydrofoil.Callbacks` takes them as keyword arguments, in one
of two forms:

- `mem_read_intercept(address, num_bytes)` returns the value as a bitvector of
  `num_bytes * 8` bits, `mem_write_intercept(address, num_bytes, value)` stores
  it. `address` and `value` are bitvectors.
- `mem_read8_intercept(index)` returns the 8-byte word with this index (the
  address divided by 8) as a 64-bit bitvector, and
  `mem_write8_intercept(index, value)` stores one. Smaller accesses are made
  from these. `index` and `value` are bitvectors.

For example, to keep the memory in a dictionary and print every write:

```python
import _pydrofoil

memory = {}

def read(index):
    return _pydrofoil.bitvector(64, memory.get(index.unsigned(), 0))

def write(index, value):
    print("write", hex(index.unsigned() * 8), value)
    memory[index.unsigned()] = value.unsigned()

m = _pydrofoil.RISCV64(callbacks=_pydrofoil.Callbacks(
    mem_read8_intercept=read, mem_write8_intercept=write))
```

## Reference

### Constructor

`RISCV64` and `RISCV32` take these arguments, all optional:

- `elf`: the file name of an ELF file to load. Without it, the hart starts at
  the beginning of the first memory region of the configuration.
- `dtb`: the file name of a device tree blob, loaded to `memory.dtb_address`.
- `config`: a complete configuration, as JSON text. The default configuration
  for the class is used if it isn't given.
- `config_overrides`: a list of JSON texts, each overriding some settings of
  the configuration, like the emulator's `--config-override`.
- `callbacks`: a `_pydrofoil.Callbacks` object, to handle memory accesses in
  Python.

An invalid configuration raises `ValueError`. This also happens for unknown
settings, and if `base.xlen` doesn't match the class.

### Methods

- `step()`: execute one instruction.
- `run(limit=0)`: execute `limit` instructions, or until the program ends if
  `limit` is 0.
- `reset()`: reset the registers and go back to the entry point. The memory
  stays as it is.
- `read_register(name)`, `write_register(name, value)`: access a register of
  the model by its name in the Sail model (`pc`, `x1` to `x31`, `mstatus`,
  ...). Bitvector registers are returned as `_pydrofoil.bitvector`, writes
  also accept integers.
- `register_info()`: a list of `(name, sail_type)` tuples of all registers.
- `read_memory(address, width=8)`, `write_memory(address, value, width=8)`:
  access the memory directly, `width` is 1, 2, 4 or 8 bytes.
- `memory_info()`: a list of `(start, end)` tuples of the address ranges that
  are backed by memory.
- `step_monitor_mem()`: execute one instruction and return its memory
  accesses, as a list of `(kind, address, number_of_bytes, value)` tuples,
  where `kind` is `"read"`, `"read_executable"` or `"write"`.
- `disassemble_last_instruction()`: the assembly of the instruction that was
  executed last.
- `device_tree_source()`: the device tree source of the configuration, to
  compile with `dtc` and pass as `dtb`.
- `set_term_fd(fd)`, `get_term_fd()`: the file descriptor that the console
  output of the emulated program is written to.

### Attributes

- `lowlevel`: the functions of the Sail model.
- `types`: the structs and unions of the Sail model.

## Examples

### A simple profiler

This script counts how often the `pc` takes each value, and how often each
instruction is executed, in the first five million instructions of a Linux
boot:

```python
import sys
import time
from collections import Counter

import _pydrofoil

cpu = _pydrofoil.RISCV64(sys.argv[1], dtb=sys.argv[2])
instructions = 5_000_000
histogram_pcs = Counter()
histogram_instructions = Counter()
histogram_mnemonic = Counter()

t1 = time.time()
try:
    for i in range(instructions):
        cpu.step()
        histogram_pcs[cpu.read_register("pc").unsigned()] += 1
        dis = cpu.disassemble_last_instruction()
        histogram_instructions[dis] += 1
        histogram_mnemonic[dis.split()[0]] += 1
except KeyboardInterrupt:
    pass
t2 = time.time()
print(f"instructions: {i + 1}, kips: {round(i / (t2 - t1) / 1000, 2)}")

for counter in [histogram_mnemonic, histogram_instructions]:
    print()
    for key, value in counter.most_common(10):
        print(key, value)

print()
for pc, value in histogram_pcs.most_common(10):
    print(hex(pc), value)
```

After every instruction, it reads the `pc` and the disassembled instruction
and counts them in `collections.Counter` objects. At the end (or when Ctrl-C
is pressed), it prints the ten most common entries of each:

```
$ ./pypy-c-pydrofoil-riscv simpleprofiler.py fw_payload.elf model.dtb
...
instructions: 5000000, kips: 280.67

lbu 575132
jal 490265
slliw 453688
or 282098
c.mv 236917
c.ldsp 190747
c.addi 190078
c.addiw 189531
bltu 186169
c.or 177631

jal x1, -0x170 186428
blt x13, x14, -0x6 125922
or x14, x14, x16 106014
slliw x13, x13, 0x8 100808
jal x1, -0x108 97856
jal x1, -0x194 97477
or x14, x14, x17 95213
c.addiw x14, 0x0 93506
slliw x14, x14, 0x18 87447
slliw x16, x16, 0x10 80838

0x802010ae 43294
0x802010b2 43294
0x802010b4 43294
0x8000f824 34182
0x8000f826 34182
0x8000f828 34182
0x8000f82a 34182
0x8000f82e 34182
0x8000f832 34182
0x8000f836 34182
```

### Decoding every compressed instruction

This script decodes all 16-bit (compressed) instructions with the model's
`ext_decode_compressed` function and counts the kinds of instructions. Which
instructions are decoded depends on the extensions that the configuration
enables.

```python
import time
from collections import Counter
from _pydrofoil import RISCV64, bitvector

m = RISCV64()
c = Counter()
t1 = time.time()
for i in range(2**16):
    if i & 0b11 == 0b11:
        continue  # not a compressed instruction
    ast = m.lowlevel.ext_decode_compressed(bitvector(16, i))
    c[type(ast).__name__] += 1
t2 = time.time()
for name, count in c.most_common():
    print(name, count)
print("took", round(t2 - t1, 2), "seconds")
```

It prints:

```
C_ILLEGAL 9585
C_SLLI 2048
C_LW 2048
C_LI 2048
C_LD 2048
C_J 2048
C_SW 2048
C_BEQZ 2048
C_SWSP 2048
C_SD 2048
C_BNEZ 2048
C_SDSP 2048
C_ADDI4SPN 2040
C_ADDI 1984
C_ADDIW 1984
C_LWSP 1984
C_LDSP 1984
C_LUI 1953
C_MV 992
C_ADD 988
C_SRLI 512
C_SRAI 512
C_ANDI 512
C_LBU 256
C_SB 256
C_LHU 128
C_LH 128
C_SH 128
C_NOP 64
C_SUB 64
C_XOR 64
C_OR 64
C_AND 64
C_SUBW 64
C_ADDW 64
C_MUL 64
C_ADDI16SP 63
C_JR 31
C_JALR 31
ZCMOP 8
C_ZEXT_B 8
C_SEXT_B 8
C_ZEXT_H 8
C_SEXT_H 8
C_ZEXT_W 8
C_NOT 8
C_NTL 4
C_EBREAK 1
took 0.12 seconds
```
