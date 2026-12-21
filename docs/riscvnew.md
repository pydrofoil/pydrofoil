# RISC-V

Pydrofoil builds an emulator for RISC-V from the [Sail model of
RISC-V](https://github.com/riscv/sail-riscv), release 0.17.1. It emulates one
hart, RV64 or RV32, with machine, supervisor and user mode, the hypervisor
extension and a long list of other extensions. What exactly the hart supports
is set by a JSON configuration when the emulator starts, in the same format
that sail-riscv's own emulator uses.

## Building

The Sail model is the `sail-riscv` submodule of the Pydrofoil repository. To
build the emulator, run this in your Pydrofoil checkout:

```
make pydrofoil-riscvnew
```

The first build uses Sail to turn the model into an intermediate
representation (IR), together with the JSON schema of its configuration. That
takes a few minutes for each of RV32 and RV64. Then the emulator is translated
to C and compiled, which takes about ten minutes. After changing Sail or the
model, rebuild the IR with `make regen-riscvnew-ir-files`.

To run the [riscv-tests](https://github.com/riscv-software-src/sail-riscv-tests)
that sail-riscv uses (they are downloaded the first time):

```
make riscvnew-tests
```

## Running programs

The emulator takes an ELF file and runs it until the program signals its end
through the HTIF device (by writing to the `tohost` symbol), or until it has
executed the number of instructions given with `-l`/`--inst-limit`:

```
$ ./pydrofoil-riscvnew rv64ui-p-addi
Entry point: 0x80000000
SUCCESS
288 instructions
```

The emulator contains a model for RV64 and one for RV32. The `base.xlen`
setting of the configuration chooses between them. By default, the emulator
uses the RV64 configuration, `--rv32` switches to the default RV32 one:

```
$ ./pydrofoil-riscvnew --rv32 rv32ui-p-addi
Entry point: 0x80000000
SUCCESS
284 instructions
```

An ELF file for the other width is rejected:

```
$ ./pydrofoil-riscvnew rv32ui-p-addi
32-bit ELF not supported by RV64 model.
```

## Configuration

The configuration decides what the emulated hart supports: the extensions, the
memory regions, the number of PMP entries, the clock, and the behavior in the
many places where the RISC-V specification leaves a choice. The default
configurations are the ones that sail-riscv uses by default,
`rv64d_v256_e64.json` and `rv32d_v256_e64.json`. Their comments describe every
setting. To see them:

```
./pydrofoil-riscvnew --print-default-config         # RV64
./pydrofoil-riscvnew --rv32 --print-default-config  # RV32
```

There are two ways to change the configuration:

- `--config <file>` replaces the default configuration with a complete one of
  your own, for example a changed copy of the output of
  `--print-default-config`.
- `--config-override <file>` changes some settings. The file contains only the
  settings to change, nested the same way as in the configuration. The option
  can be given several times, later files override earlier ones. An override
  can only change settings that exist, not add new ones.

For example, the default configuration ticks the clock every 2 instructions.
To tick it every 100 instructions instead, put this into a file `ticks.json`:

```json
{
  "platform": {
    "instructions_per_tick": 100
  }
}
```

and run:

```
./pydrofoil-riscvnew --config-override ticks.json program.elf
```

The emulator checks the configuration when it starts, first against the JSON
schema (`--print-config-schema` prints it), then with the checks that the Sail
model itself contains. `--validate-config` only does the checks and exits:

```
$ ./pydrofoil-riscvnew --config-override pmp.json --validate-config
invalid configuration:
  memory.pmp.count: must be one of 0, 16, 64, not 100
```

The JSON can contain `//` and `/* */` comments. An object can't contain the
same key twice. The emulator warns about settings it doesn't know, they are
most likely misspelled.

A few settings can't be changed: they set the width of values that have to fit
into a machine word for the emulator to be fast, e.g. `base.xlen` and
`memory.physaddr_bits`. They are fixed when the IR of the model is made, and
the files `riscvnew/config/fixed_RV64.json` and
`riscvnew/config/fixed_RV32.json` list them. A configuration with other values
for them is invalid. All other settings, including the vector length, can be
chosen when the emulator starts.

## Booting Linux

To boot Linux you need a firmware such as
[OpenSBI](https://github.com/riscv-software-src/opensbi), with the kernel as
its payload, and a device tree blob that describes the emulated hardware to
the kernel. The emulator prints the device tree source of its configuration,
which `dtc` (package `device-tree-compiler` on Ubuntu) turns into a blob:

```
./pydrofoil-riscvnew --print-dts > model.dts
dtc -o model.dtb model.dts
./pydrofoil-riscvnew --dtb-file model.dtb fw_payload.elf
```

Pass the same configuration options to `--print-dts` as to the run itself.
`--dtb-file` loads the blob to the address in `memory.dtb_address`, and the
model passes that address to the firmware.

## Options

- `--config <file>`: use this configuration instead of the default one
- `--config-override <file>`: override some settings of the configuration,
  can be given several times
- `--rv32`: use the default RV32 configuration instead of the RV64 one (also
  for `--print-default-config`)
- `--print-default-config`: print the default configuration and exit
- `--print-config-schema`: print the JSON schema of the configuration and exit
- `--validate-config`: check the configuration and exit
- `--print-dts`: print the device tree source of the configuration and exit
- `--dtb-file <file>`: load this device tree blob to `memory.dtb_address`
- `-l`, `--inst-limit <n>`: stop after `n` instructions
- `--jit <options>`: set options of the JIT compiler (`--jit help` lists them,
  `--jit off` turns it off)

## Scripting with PyPy

The emulator can also be used from Python, as a module of the
[PyPy](https://pypy.org) interpreter. To build a PyPy that contains it:

```
make pypy-c-pydrofoil-riscvnew
```

Translating it needs a lot of memory, more than 14 GB. The result is a normal
PyPy executable, `pypy-c-pydrofoil-riscvnew`, with an additional built-in
module `_pydrofoil`. **The API is experimental and may change.**

The classes `_pydrofoil.RISCV64` and `_pydrofoil.RISCV32` each represent an
emulated hart with its memory:

```python
import _pydrofoil

m = _pydrofoil.RISCV64("rv64ui-p-addi.elf")
m.step()                               # execute one instruction
print(m.disassemble_last_instruction())  # jal x0, 0x4c
print(m.read_register("pc"))           # bitvector(64, 0x000000008000004C)
m.run()                                # run until the program ends
print(m.read_register("htif_done"))    # True
```

The constructor arguments are all optional:

- `elf`: the file name of an ELF file to load. Without it, the hart starts at
  the beginning of the first memory region of the configuration.
- `dtb`: the file name of a device tree blob, loaded to `memory.dtb_address`.
- `config`: a complete configuration, as JSON text. The default configuration
  for the class is used if it isn't given.
- `config_overrides`: a list of JSON texts, each overriding some settings of
  the configuration, like `--config-override`.
- `callbacks`: a `_pydrofoil.Callbacks` object, to handle memory accesses in
  Python (see below).

An invalid configuration raises `ValueError`. This also happens for unknown
settings, and if `base.xlen` doesn't match the class:

```python
m = _pydrofoil.RISCV64(
    "program.elf",
    config_overrides=['{"platform": {"instructions_per_tick": 100}}'],
)
```

The methods:

- `step()`: execute one instruction.
- `run(limit=0)`: execute `limit` instructions, or until the program ends if
  `limit` is 0. This is where the JIT compiler is used, so it's much faster
  than calling `step` in a loop.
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
  where `kind` is `"read"`, `"read_executable"` or `"write"` (experimental).
- `disassemble_last_instruction()`: the assembly of the instruction that was
  executed last.
- `device_tree_source()`: the device tree source of the configuration, to
  compile with `dtc` and pass as `dtb`.
- `set_term_fd(fd)`, `get_term_fd()`: the file descriptor that the console
  output of the emulated program is written to.

Two attributes give access to the Sail model itself. `lowlevel` contains all
functions of the model, called with Python values:

```python
>>>> ast = m.lowlevel.ext_decode(_pydrofoil.bitvector(32, 0x00a00593))
>>>> ast
ITYPE(bitvector(12, 0x00A), bitvector(5, 0b00000), bitvector(5, 0b01011), 'ADDI')
>>>> m.lowlevel.assembly_forwards(ast)
'addi x11, x0, 0xa'
```

`types` contains the structs and unions of the model, to create values of
these types, e.g. `m.types.ITYPE(...)`. Enum values are strings, like `'ADDI'`
above.

With `callbacks`, Python functions replace the memory of the model.
`_pydrofoil.Callbacks` takes them as keyword arguments, in one of two forms:

- `mem_read_intercept(address, num_bytes)` returns the value as a bitvector of
  `num_bytes * 8` bits, `mem_write_intercept(address, num_bytes, value)` stores
  it. `address` and `value` are bitvectors.
- `mem_read8_intercept(index)` returns the 8-byte word with this index (the
  address divided by 8) as a 64-bit bitvector, and
  `mem_write8_intercept(index, value)` stores one. Smaller accesses are made
  from these.

## Not implemented yet

- Counting events with the HPM counters (`mhpmevent`): the counters exist,
  but no event increments them.
- RVFI-DII and the GDB server of sail-riscv's emulator.
- Traces of the executed instructions, register writes and memory accesses
  (the `--trace` options of sail-riscv's emulator).
