# RISC-V

Pydrofoil builds an emulator for RISC-V from the [Sail model of
RISC-V](https://github.com/riscv/sail-riscv), release 0.17.1. It emulates one
hart, RV64 or RV32, with machine, supervisor and user mode, the hypervisor
extension and a long list of other extensions. What exactly the hart supports
is set by a JSON configuration when the emulator starts, in the same format
that sail-riscv's own emulator uses.

## Building

The Sail model is the `sail-riscv` submodule of the Pydrofoil repository.
[Building Pydrofoil](building_pydrofoil.md) lists what you need to install
first. To build the emulator, run this in your Pydrofoil checkout:

```
make pydrofoil-riscv
```

The first build uses Sail to turn the model into an intermediate
representation (IR), together with the JSON schema of its configuration. That
takes a few minutes for each of RV32 and RV64. Then the emulator is translated
to C and compiled, which takes about ten minutes. After changing Sail or the
model, rebuild the IR with `make regen-riscv-ir-files`.

To run the [riscv-tests](https://github.com/riscv-software-src/sail-riscv-tests)
that sail-riscv uses (they are downloaded the first time):

```
make riscv-tests
```

## Running programs

The emulator takes an ELF file and runs it until the program signals its end
through the HTIF device (by writing to the `tohost` symbol), or until it has
executed the number of instructions given with `-l`/`--inst-limit`:

```
$ ./pydrofoil-riscv rv64ui-p-addi
Entry point: 0x80000000
SUCCESS
288 instructions
```

The emulator contains a model for RV64 and one for RV32. The `base.xlen`
setting of the configuration chooses between them. By default, the emulator
uses the RV64 configuration, `--rv32` switches to the default RV32 one:

```
$ ./pydrofoil-riscv --rv32 rv32ui-p-addi
Entry point: 0x80000000
SUCCESS
284 instructions
```

An ELF file for the other width is rejected:

```
$ ./pydrofoil-riscv rv32ui-p-addi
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
./pydrofoil-riscv --print-default-config         # RV64
./pydrofoil-riscv --rv32 --print-default-config  # RV32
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
./pydrofoil-riscv --config-override ticks.json program.elf
```

The emulator checks the configuration when it starts, first against the JSON
schema (`--print-config-schema` prints it), then with the checks that the Sail
model itself contains. `--validate-config` only does the checks and exits:

```
$ ./pydrofoil-riscv --config-override pmp.json --validate-config
invalid configuration:
  memory.pmp.count: must be one of 0, 16, 64, not 100
```

The JSON can contain `//` and `/* */` comments. An object can't contain the
same key twice. The emulator warns about settings it doesn't know, they are
most likely misspelled.

A few settings can't be changed: they set the width of values that have to fit
into a machine word for the emulator to be fast, e.g. `base.xlen` and
`memory.physaddr_bits`. They are fixed when the IR of the model is made, and
the files `riscv/config/fixed_RV64.json` and
`riscv/config/fixed_RV32.json` list them. A configuration with other values
for them is invalid. All other settings, including the vector length, can be
chosen when the emulator starts.

## Booting Linux

To boot Linux you need a firmware such as
[OpenSBI](https://github.com/riscv-software-src/opensbi), with the kernel as
its payload, and a device tree blob that describes the emulated hardware to
the kernel. The emulator prints the device tree source of its configuration,
which `dtc` (package `device-tree-compiler` on Ubuntu) turns into a blob:

```
./pydrofoil-riscv --print-dts > model.dts
dtc -o model.dtb model.dts
./pydrofoil-riscv --dtb-file model.dtb fw_payload.elf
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
[PyPy](https://pypy.org) interpreter: to run programs step by step, to read
and write registers and memory, to call the functions of the Sail model, and
to handle memory accesses in Python. To build this PyPy:

```
make pypy-c-pydrofoil-riscv
```

[Scripting API](scripting-api.md) describes how to use it. The directory
`riscv/plugin` contains two tools that are built on it: `pyrudder`, which adds
callbacks for every step and memory access, and `gdb_pydrofoil`, a gdb server.

## Not implemented yet

- Counting events with the HPM counters (`mhpmevent`): the counters exist,
  but no event increments them.
- RVFI-DII. Instead of sail-riscv's gdb server, there is `gdb_pydrofoil`
  (see above), which runs on the PyPy with the emulator.
- Traces of the executed instructions, register writes and memory accesses
  (the `--trace` options of sail-riscv's emulator).
