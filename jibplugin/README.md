# jibplugin

This is a small plugin for Sail that writes the JIB IR of an instruction set
architecture specification into a file, which Pydrofoil then reads.

It started as a copy of `isla-sail` from
[Isla](https://github.com/rems-project/isla), commit `e9b5d94`. See `LICENCE`
for its authors and the license.

To build it, run `make jibplugin/plugin.cmxs` in the main directory. Sail
doesn't have a stable API, so the plugin only works with the version of Sail in
`opam-state.export`. When updating Sail, it's useful to check what was changed
in `isla-sail` for that version.

## Usage

```
isla-sail <file1.sail> ... <filen.sail> -o <out>
```

compiles the Sail files into the file `<out>.ir`.
