# The new RISC-V model

Pydrofoil can build an emulator for the RISC-V model of [sail-riscv release
0.17.1](https://github.com/riscv/sail-riscv/releases/tag/0.17.1). Unlike the
older model that `pydrofoil-riscv` is built from, this model is configured
when the emulator starts, with a JSON file, the same way as sail-riscv's own
emulator. The new emulator will replace `pydrofoil-riscv`.

## Building

The model is the `sail-riscv` submodule of the Pydrofoil repository. To build
the emulator, run this in your Pydrofoil checkout:

```
make pydrofoil-riscvnew
```

The first build uses Sail to make the IR of the model and the JSON schema of
its configuration (a few minutes for each of RV32 and RV64), and then
translates the emulator (about 10 minutes). After changes to Sail or to the
model, rebuild the IR with `make regen-riscvnew-ir-files`.

To run the [riscv-tests](https://github.com/riscv-software-src/sail-riscv-tests)
that sail-riscv uses (the tests are downloaded the first time):

```
make riscvnew-tests
```

## Running programs

The emulator takes an ELF file. It stops when the program writes to the
`tohost` symbol (the HTIF device), or after the number of instructions given
with `-l`/`--inst-limit`:

```
$ ./pydrofoil-riscvnew rv64ui-p-addi
Entry point: 0x80000000
SUCCESS
288 instructions
```

The binary contains a model for RV64 and one for RV32. The `base.xlen` setting
of the configuration chooses one of them. `--rv32` uses the default RV32
configuration instead of the RV64 one:

```
$ ./pydrofoil-riscvnew --rv32 rv32ui-p-addi
Entry point: 0x80000000
SUCCESS
284 instructions
```

An ELF file that doesn't match the model is an error:

```
$ ./pydrofoil-riscvnew rv32ui-p-addi
32-bit ELF not supported by RV64 model.
```

## Configuration

What the emulated hart supports (extensions, the memory regions, the number of
PMP entries, the behavior where the specification gives a choice, and much
more) is set by a JSON configuration, the same format that sail-riscv's
emulator uses. The format is described by the comments in the default
configuration:

```
./pydrofoil-riscvnew --print-default-config         # RV64
./pydrofoil-riscvnew --rv32 --print-default-config  # RV32
```

The default configurations are the ones sail-riscv uses by default,
`rv64d_v256_e64.json` and `rv32d_v256_e64.json`. There are two ways to change
the configuration:

- `--config <file>` uses a complete configuration of your own instead of the
  default one, e.g. a changed copy of the output of `--print-default-config`.
- `--config-override <file>` changes some settings. The file contains only the
  settings to change, with the same structure as the configuration. It can be
  given several times, later files override earlier ones. Overrides can only
  change existing settings, not add new ones.

For example, to tick the clock every 100 instructions instead of every 2, put
this into a file `ticks.json`:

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

The emulator checks the configuration when it starts: first against the JSON
schema of the model (`--print-config-schema` prints it), then with the checks
of the model itself. `--validate-config` only checks the configuration and
exits:

```
$ ./pydrofoil-riscvnew --config-override pmp.json --validate-config
invalid configuration:
  memory.pmp.count: must be one of 0, 16, 64, not 100
```

The JSON may contain `//` and `/* */` comments, like sail-riscv's
configuration files. An object can't contain the same key twice. Settings that
the model doesn't know are most likely misspelled, the emulator warns about
them.

A few settings are fixed when the IR of the model is made, because they decide
the width of values that otherwise wouldn't fit into a machine word, e.g.
`base.xlen` and `memory.physaddr_bits`. They are in
`riscvnew/config/fixed_RV64.json` and `riscvnew/config/fixed_RV32.json`. A
configuration with different values for them is invalid. Everything else,
including the vector length, can be configured when the emulator starts.

## Booting Linux

To boot Linux, you need a firmware like [OpenSBI](https://github.com/riscv-software-src/opensbi)
with the kernel as its payload, and a device tree blob that describes the
configured hardware. The emulator can print the device tree source of its
configuration, which `dtc` (package `device-tree-compiler` on Ubuntu)
compiles:

```
./pydrofoil-riscvnew --print-dts > model.dts
dtc -o model.dtb model.dts
./pydrofoil-riscvnew --dtb-file model.dtb fw_payload.elf
```

Use the same configuration options for `--print-dts` as for running the
emulator. `--dtb-file` loads the blob to `memory.dtb_address` and the model
passes its address to the firmware.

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
- `--jit <options>`: set JIT options (`--jit help` lists them, `--jit off`
  turns the JIT off)

The options of `pydrofoil-riscv` for the old model (`--ram-size`,
`--instructions-per-tick`, `--enable-...` etc.) don't exist, they are
configuration settings now.

## Scripting with PyPy

There is a PyPy plugin for the new model too, see [the scripting
API](scripting-api.md) for how to use it. To build PyPy with it:

```
make pypy-c-pydrofoil-riscvnew
```

Translating it needs a lot of memory (14 GB when it contained only the RV64
model, more now). The API is the same as for the old model,
with these differences:

- The constructors of `RISCV64` and `RISCV32` take the configuration:
  `config` is a complete configuration as JSON text (the default one is used
  if it isn't given), `config_overrides` a list of JSON texts that override
  some settings. An invalid configuration, also one with unknown settings,
  raises `ValueError`. The `base.xlen` setting must match the class.
- `dtb` is the file name of a device tree blob. The new method
  `device_tree_source()` returns the device tree source of the configuration,
  to compile with `dtc`.
- Without an ELF file, the hart starts at the beginning of the first memory
  region of the configuration.
- There is no reset vector at 0x1000 any more: `reset()` resets the registers
  and goes back to the entry point.
- `set_verbosity` doesn't exist, the new model has no tracing of instructions,
  registers and memory accesses yet. `_set_sail_memory_bounds`,
  `_set_htif_tohost` and `_set_instructions_per_tick` don't exist either,
  these are configuration settings now.

## Not implemented yet

- Counting events with the HPM counters (`mhpmevent`): the counters exist, but
  no event increments them.
- RVFI-DII and the GDB server of sail-riscv's emulator.
- Tracing of instructions, register writes and memory accesses (sail-riscv's
  `--trace` options).
