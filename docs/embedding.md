# Embedding Lunox in Rust

Use Lunox with trusted scripts. Its budgets
limit specific operations and cannot enforce a process-wide memory limit,
a timeout, or complete isolation.

## Run the examples

From the repository root, run these commands with the local Ohm toolchain.

```sh
ohm run --example embed
ohm run --example recover
ohm test --test embedding
```

[embed.rs](../examples/embed.rs) prints `demo.lua` and `42` separated by a
tab. [recover.rs](../examples/recover.rs) prints `bye` during shutdown.
The [integration tests](../tests/embedding.rs) execute both programs and
also check exit recovery after a binary chunk. CI uses Cargo.

To use a checkout from another Rust project, add a path dependency. This
example assumes the projects share a parent directory.

```toml
[dependencies]
lunox = { path = "../lunox" }
```

## Call Lua and receive values

Create a `Lua` for each independent set of globals. Calls on one state share
globals, loaded modules, output and remaining budgets. A script error can
leave earlier assignments in place. Create a new state if a failed job must
not affect the next one.

```rust
use lunox::{Lua, Value};

fn main() -> Result<(), String> {
    let mut lua = Lua::new();
    lua.set_budget(Some(10_000));
    let values = lua.run(b"print('ready'); return 6 * 7, nil")?;
    assert_eq!(values, [Value::Int(42), Value::Nil]);
    assert_eq!(lua.take_output(), b"ready\n");
    let trailing = lua.close();
    assert!(trailing.is_empty());
    Ok(())
}
```

* `run` takes source bytes. Use `run_bytecode` for trusted compatible Lua
  binary chunks. Neither API reads a script from disk.
* `run_script_named` supplies varargs and a source label. Use a short
  `=job` label for diagnostics. Call `set_args` separately to populate
  Lua's global `arg` table. Its script index becomes `arg[0]`.
* Lua strings contain arbitrary bytes, including zero and invalid UTF-8.
  Use `Value::bytes` to construct them. Decode them only at a text boundary.
* `set_function` installs a Rust closure receiving a borrowed slice of
  arguments. Return scalar values or a string error that Lua can catch
  with `pcall`. Keep object handles inside their originating VM. Validate
  argument types and bound work performed by the callback itself.

## Manage returned object lifetimes

When a source or bytecode chunk returns a table, function, thread or userdata
handle to Rust, Lunox keeps that object reachable for the lifetime of the VM
by default. Dropping the returned vector or running `collectgarbage()` does
not release this root. Repeatedly returning fresh tables can therefore keep
entire object graphs alive.

For repeated jobs, extract scalar results inside Lua. Here the temporary
table can be collected even while Rust keeps the integer and byte string.

```rust
use lunox::{Lua, Value};

fn main() -> Result<(), String> {
    let mut lua = Lua::new();
    let values = lua.run(br#"
        local row = { count = 3, label = "ok" }
        return row.count, row.label
    "#)?;
    assert_eq!(values, [Value::Int(3), Value::bytes(b"ok".to_vec())]);
    Ok(())
}
```

If a job must export objects, discard **all** previously returned object
handles and every clone before calling `lua.clear_exported_values()`. This
releases all export roots together. Object IDs can be reused, so old handles
must never be passed back to the VM. Clearing exports runs no finalizers
and leaves Lua globals intact. A later collection can reclaim objects that
have no other roots. To request one explicitly, use
`lua.run(b"collectgarbage('collect')")?` after clearing the exports.

## Configure resource limits

All four setters accept optional limits. `None` removes the corresponding
host-configured limit. The temporary filesystem has separate built-in
limits described in the [virtual file guide](virtual-files.md).

| Setter | What it counts | Recovery |
| --- | --- | --- |
| `set_budget` | Remaining VM evaluation steps across calls | Set a fresh allowance before executing more code |
| `set_allocation_budget` | Remaining guest table and function allocations, including reused slots | Replenish both counters as needed |
| `set_output_limit` | Bytes in the VM output buffer | Drain the buffer with `take_output` |
| `set_io_limits` | Open cursors and byte limits for live cursor data, temporary storage and reader input | Close handles, remove temporary files or raise the relevant limit |

A rejected file write can return nil and an error to Lua. Check the result
even when `run` succeeds. The [I/O tests](../tests/io_limits.rs) exercise
denied callbacks, repeated writes, iterator lifetimes and interrupted reads.
Budget exhaustion does not undo host callback effects. Host callbacks,
external output streams, parsing and individual Lua values need separate
resource policies.

### Account for guest allocations

`lua.set_allocation_budget(Some(100), Some(20))` allows 100 guest table
slots and 20 guest function slots across subsequent chunks. Collecting an
object frees its slot for reuse. Reusing it spends another unit. A failed
operation can consume a slot before a later reservation fails. Installing
libraries, setting arguments and registering host functions are outside
these counters.

Each independent `Lua::new()` has its own counters. A single table can
grow to hold millions of entries while using only one table unit. Account
separately for string payloads, table storage, compiler temporaries, host
callbacks and the collector's own working memory. Use a
[limited worker](#enforce-process-limits-on-linux) for a process-wide ceiling.

### Plan for large tables

Lunox stores dense positive integer keys in an array. Other keys use an
entry vector and a separate hash index. Dense appends grow the array to
the next power of two. When space runs out in a mixed table, Lunox counts
integer keys in successively larger ranges. It can move entries in either
direction, choosing an array range with at least one occupied slot per
three positions. A rebuild can temporarily hold both sets of storage.
Deleting entries alone need not release capacity.

Source constructors reserve space for the known list and keyed fields
before evaluating them. A final call or vararg expression can add more
results. Binary chunks supply size hints in `NEWTABLE` and can extend
the array with `SETLIST`. The same reservation path serves
`table.create(array, hash)`. It rounds a nonzero hash hint up to a power
of two and rejects a combined initial reservation above 16,777,216 slots.
For example, three hash entries count as four slots in both source and
bytecode. This limit applies to initial reservations only.

The entry count alone gives no byte ceiling. Repeated keys and nil
values can leave much of a reservation unused. A high list offset can
require initializing all intervening array slots. For large inputs,
bound the hints and batch size before constructing the table. Prefer
returning scalar aggregates when possible.

### Test allocation pressure

For trusted tests only, `enable_test_api()` installs the Lua `T` library.
`T.alloccount(n)` and `T.totalmem(limit)` inject failures at instrumented
guest allocations. Reset them with `T.alloccount()` and `T.totalmem(0)`.
`T.totalmem()` estimates guest storage. The estimate excludes allocator
metadata and many temporary allocations. Child states made by
`T.newstate()` have separate globals and share the injection limits.
Each state handle and `T.newuserdata` object consumes one table slot
in its creator. `T.querytab(t)` reports array capacity, sparse entry
capacity and initialized array length. These are implementation details
and can differ from `#t` or the number of live keys.

Run the [guest allocation tests](../src/test_memory.rs) and
[table storage tests](../src/storage.rs) with the local Ohm toolchain.
The [Linux worker tests](../tests/limits.rs) also exercise actual address
space exhaustion under `prlimit`. They check that `pcall` can catch a
failed result-buffer reservation in `string.rep`, `table.concat` and
`..`. Other allocation failures can still terminate the process.

```sh
ohm test --lib vm::test_memory
ohm test --lib vm::storage
ohm test --test limits
```

## Handle exit and cleanup

Calling `enable_os` installs clock and calendar functions and `os.exit`.
A guest exit unwinds execution and returns an error to the host. Inspect
`exit_request()` to distinguish it from an ordinary script error. The
request contains an integer status and the guest's requested close flag.
The library never terminates the embedding process.

* To reuse the state, call `take_exit_request()`. This clears the pending
  request. Start a new chunk and replenish exhausted budgets if needed.
* To honor a requested shutdown, call `close()`. It consumes the state,
  runs pending finalizers and returns all undrained output, including bytes
  written during cleanup. Leave enough execution and output budget for them.
* Use `close_with_exit()` to receive the buffered bytes and any new exit
  request from a finalizer. The CLI gives this request priority over the
  original exit status. A false close flag stops the remaining finalizers.
* Dropping the state without calling `close` runs no guest finalizers.

Use `set_warning_handler` and `enable_warnings(true)` to receive warnings,
including finalizer failures. The handler receives raw message bytes.
Buffered output remains readable after an ordinary error.

## Grant host access explicitly

Start with `Lua::new()`. To enable isolated file operations, call
`enable_temp_files()`. For an application-owned namespace, provide
`set_file_loader` and optionally `set_file_writer`. Avoid granting
unrestricted CLI file access to embedded scripts by accident.

The [virtual file guide](virtual-files.md) covers file capabilities,
virtual environments, standard error routing and optional command
callbacks. For a trusted external Lua 5.5 host, install a reader and call
`enable_native_host` before loading modules. See the
[host contract](virtual-files.md#trusted-host-capabilities).

## Enforce process limits on Linux

Use a fresh worker for jobs that need a ceiling across compilation, guest
execution and shutdown. The first CLI option takes a virtual address space
limit in MiB and a wall-clock deadline in milliseconds.

```sh
lunox --limits=256,5000 -e 'print(6 * 7)'
lunox --limits=256,5000 program.lua
```

The parent starts the same interpreter through util-linux prlimit. Both
soft and hard RLIMIT_AS include the loader, code, stack and heap. Core
dumps are disabled. RLIMIT_CPU adds a fallback if the parent cannot run.
The deadline includes startup and I/O. The parent checks at intervals of
up to 5 ms, kills an overdue worker, waits for it and exits with 124.
Scheduling and blocked kernel operations can delay observation and cleanup.

Normal guest exit codes are preserved. Signal deaths return 128 plus the
signal. An allocation failure can abort the worker without running Lua
finalizers. A signal or nonzero status alone does not identify the cause.
Guest exit codes can overlap the supervisor codes. Missing prlimit,
unsupported hosts and invalid options fail before script evaluation.
These limits apply to the child process. In-process callbacks and the Rust
embedding API retain their existing budget semantics. Use trusted scripts
and separately control access to files, input and output.
