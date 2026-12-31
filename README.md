# Lunox

A safe Rust interpreter for trusted, portable Lua 5.5.1 programs.
The [release guide](docs/release.md) describes the candidate profile,
per-revision checks and limits. Use trusted source and bytecode only.
The interpreter does not provide a sandbox.

## Local development

Use [Ohm](https://github.com/astral-experiments/ohm-rust) for development
builds. Install mold on GNU/Linux. The repository config selects it via the
system compiler driver. Use upstream Rust and Cargo for CI and release builds.

```sh
ohm build
ohm test
./target/debug/lunox -e 'local function square(x) return x*x end print(square(7))'
```

For a standalone x86-64 GNU/Linux executable, `ohm linux-cli` builds
a static PIE with mold. `bash scripts/linux-dynamic.sh ohm` builds
a dynamically linked one that starts from a small C main. See the [release guide](docs/release.md) for
the two linking profiles and benchmark controls. The
[C adapter](docs/c-host.md) uses its own optimized profile.

The library accepts bytes as input and returns Lua values. Output produced
by print is buffered until the host drains it.

```rust
use lunox::{Lua, Value};

fn main() -> Result<(), String> {
    let mut vm = Lua::new();
    vm.set_budget(Some(10_000));
    assert_eq!(vm.run(b"return 6*7")?, vec![Value::Int(42)]);
    Ok(())
}
```

The [Rust embedding guide](docs/embedding.md) includes runnable examples
for [callbacks and binary arguments](examples/embed.rs) and
[recovery after quotas and guest exit](examples/recover.rs).

On Linux, put `--limits=256,5000` first to run a separate worker with a
256 MiB address-space limit and a five-second deadline. See the
[worker contract](docs/embedding.md#enforce-process-limits-on-linux).

The default Unix CLI uses the safe API of signal-hook for SIGINT.
Use `ohm build --no-default-features` for a dependency-free runtime
without signal handling. The first SIGINT raises an error at a VM
checkpoint. Another SIGINT before that checkpoint uses the OS default.
`--pattern-work=N` overrides the default matching work limit of 8,000,000.

## Checks

Run the official Cargo commands in the CI workflow with stable Rust, Clippy,
mold and nextest. For local comparisons with upstream Lua, build both
release binaries and the codec example first.

```sh
ohm build --locked --release
ohm build --locked --release --example roundtrip
bash scripts/reference.sh
python3 scripts/compat.py
python3 scripts/bytecode.py
```

Both upstream archives are SHA-256 checked and extracted under target.
The comparison corpus is separate from the upstream test suite. Run
`python3 scripts/upstream.py` for the official basic suite in a disposable
directory and `python3 scripts/upstream.py --large` for the full-size
constructor tests. Lunox does not link the Lua C runtime.

## Current boundaries

Source text and `load` are lowered to register instructions before
execution. Tables and closures live
in a VM-owned heap. Allocation-triggered collection and explicit GC steps do not
provide a hard memory limit. An evaluation budget does not bound native callbacks, allocations
or all parsing work. Use only trusted inputs.

The library targets portable Lua. An optional [native host](docs/virtual-files.md#trusted-host-capabilities)
loads trusted C modules out of process. In the other direction the optional
[Linux C adapter](docs/c-host.md) exports the Lua 5.5.1 embedding symbols
in-process through a shared library. Each independent state owns a VM thread. Debug information, coroutines, GC timing and
platform-specific behavior may differ. The collector marks atomically and
sweeps in batches. Kani checks selected Rust functions. Verus covers
abstract models, executable kernels and a register-machine simulation.
See the [proof scope](verification/README.md). Whole-interpreter correctness remains open.

The separate `lunoxc` binary emits Lua 5.5 bytecode for supported source
constructs. The register VM accepts compatible binary chunks. See the
[porting map](docs/porting.md) and [verification notes](verification/README.md)
for limitations and open obligations. Qualify text and binary chunks on the deployment revision.

For trusted scripts, the CLI option `--allow-files` enables unrestricted
file reads through `loadfile`, `dofile` and the Lua module searcher.
Embedded callers can install a reader with `Lua::set_file_loader`.
Without a reader, modules can still be provided through `package.preload`.

The portable CLI clock measures monotonic elapsed time. Calendar operations
use UTC and the C locale. The file loader provides read-only snapshots with opaque
userdata handles. Use `Value::bytes(vec)` to construct a byte string. Standard output uses the VM output buffer. Debug support
includes call/return hooks, table metatables and partial function inspection.

Use `--temp-files` for a per-VM writable in-memory workspace. Combine it
with `--allow-files` to read host files while keeping script writes in memory. The
[virtual file guide](docs/virtual-files.md) describes filename limits,
callbacks and the distinction between CLI and embedding permissions.
Call `Lua::close` to run outstanding finalizers and retrieve trailing output.
Dropping the VM does not run Lua callbacks.

Use `-l alias=module` or `-l module` to require modules in command-line
order. Lua `warn` messages are silent until `-W` or `warn("@on")`. The CLI ignores
Lua startup environment variables by default. With `--allow-env`, it
reads LUA_INIT, LUA_PATH and LUA_CPATH, preferring the corresponding
`_5_5` variants. Only use this option with a trusted environment. A startup
file also requires `--allow-files`. The `-E` switch disables these variables
regardless of option order. With
`--allow-files`, the debug console can read host stdin. An embedding can
supply a separate input and output with `Lua::set_debug_console`. Only
connect trusted input. Each line runs in the current global environment.
See the [Rust embedding guide](docs/embedding.md) for exit recovery
and the [virtual file guide](docs/virtual-files.md) for command callbacks
and I/O capabilities.

For validation commands, result interpretation and current qualification limits, see
[release qualification](docs/release.md).
