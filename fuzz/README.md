# Lunox fuzz targets

The isolated package keeps libFuzzer out of the runtime dependency graph.
The source target checks lexer and parser agreement and exercises lowering
when available. The chunk target checks canonical encoding and recursive
debug stripping. Neither target executes input programs.

Run `seed.lua` from this directory with the reference Lua 5.5.1 interpreter
to create the binary seeds from the checked-in source fixtures. The script
compiles only the four named fixtures and never calls the resulting functions.
Use the standard little-endian 64-bit Lua configuration.

With a nightly Rust toolchain and cargo-fuzz installed, these are the CI
commands from the repository root:

```sh
mkdir -p fuzz/corpus/chunk
(cd fuzz && ../target/reference/lua-5.5.1/src/lua -E seed.lua)
cargo +nightly fuzz run source -- -max_len=65536 -runs=10000
cargo +nightly fuzz run chunk -- -max_len=65536 -runs=10000
```

Keep generated artifacts and newly discovered corpus entries local until
they have been reviewed. Add minimized, project-owned regression cases to
the normal test suite.
