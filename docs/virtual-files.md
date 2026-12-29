# Virtual files

Lunox does not open host files for Lua code by default. The CLI reads the
script selected on its command line. Explicit capabilities control
subsequent file access from that script.

* `--allow-files` gives a trusted script unrestricted reads with the caller's
  permissions. Used alone, it installs no writer.
* `--temp-files` alone creates a fresh in-memory workspace. The workspace disappears
  when the VM is dropped. No reads or writes fall back to the host filesystem.
  Virtual stdin is empty. The virtual environment exposes an empty `PATH`
  because this environment has no executable commands. Other names return nil.
* `--allow-files --temp-files` lets trusted scripts read host files and stdin.
  All file mutations stay in memory. The virtual environment remains isolated.
  Neither switch enables shell commands.

## Read-only host overlay

With both switches, virtual files take precedence over host files for a flat
name or its `./name` read alias. A write creates a private shadow. Opening
for update or append initially copies the readable host contents. Removing
the shadow reveals the original host file. Removing or renaming a host-only
file fails. Renaming a virtual file over a host name shadows that name.
Temporary names skip collisions with existing host and virtual entries.
These rules never modify, move or delete a host file. Host reads retain
the caller's full permissions, so use this combination only for trusted code.


For example, run a script with `lunox --temp-files script.lua` to use the
following operations without creating a host file.

```lua
local path = os.tmpname()
do
  local out <close> = assert(io.open(path, 'wb'))
  assert(out:write('return ', 42))
end
assert(dofile(path) == 42)
assert(os.remove(path))
```

The temporary store accepts single filenames up to 255 bytes. Separators,
colons, embedded zero bytes, and the special names `.` and `..` are rejected.
The store holds at most 4096 files and 64 MiB of file data in total. These
limits exclude snapshots held by handles, temporary buffers and Lua objects.
Callers should enforce their own memory and runtime limits.

## Embedding

Use `Lua::enable_temp_files()` for an isolated workspace or
`Lua::enable_cli_overlay()` for the read-only host overlay. For a custom backend
install `Lua::set_file_loader` first, then `Lua::set_file_writer`. Installing a
new loader disables the previous writer and closes its named handles.
`Lua::set_virtual_environment` takes a complete map or sequence of byte-string
pairs. No process environment is consulted.

The writer receives a `FileChange` for every requested mutation. Validate both
names in a rename and reject changes outside the permitted namespace. A
`Create` must fail if the name exists. `Write` supplies a full replacement
snapshot. Opening for update or append can submit the current snapshot for
authorization. A denied write returns an error and leaves the cursor unchanged.
Use an explicit close, a to-be-closed local, or flush when buffering is enabled.

## Resource limits

Embedders can set `Lua::set_io_limits(Some(handles), Some(bytes))`.
Both limits are optional. The handle count includes open data cursors,
including those retained by line iterators, unnamed files and virtual pipes.
Closing a file or releasing the final reference to a cursor returns its quota.
The byte ceiling applies independently to each of the following.

* Combined logical size of live cursor data
* Combined stored bytes in the temporary workspace
* Each file supplied to a Lua loader and each buffer assembled by `load(reader)`

Reducing a ceiling retains previously allocated data. A write that exceeds a
limit leaves the cursor and file contents unchanged. Existing workspace and
per-file limits still apply. These counters exclude spare capacity, temporary
allocations during an operation, Lua string values and host callback memory.
Hosts should enforce read limits in their loaders before allocating snapshots.

`Lua::set_output_limit(Some(bytes))` limits buffered output separately.
An oversized `print` or `io.write` rolls back bytes from that call. Draining
the output with `Lua::take_output()` makes space for later writes.

## Compatibility boundaries

* Named handles have independent snapshots. Concurrent writes, renames and
  removes do not provide host file descriptor semantics. Read-only handles can
  refresh the snapshot on seek or on another read at the end of a file.
  Explicit `io.open` handles start unbuffered. For an uncapped virtual
  workspace, `io.output(path)` batches writes in an 8 KiB buffer.
  File finalization attempts to flush pending changes. Use explicit
  flush or close to observe errors. Collecting a write pipe never submits
  a pending command to the host.
* Embedded VMs capture both standard streams in the output buffer unless
  `Lua::set_stderr` supplies a separate writer. The CLI uses process stderr
  for `io.stderr` and warnings. An external writer has its own resource limits.
  File operation error codes are portable approximations. These virtual
  files do not provide host device access or start processes.
* The temporary workspace reserves two write-only stream names. `/dev/null`
  discards bytes, while `/dev/full` reports insufficient space on flush.
  Both streams are implemented in memory. No host paths are resolved.
  They accept write and append modes only. Custom callbacks retain full
  control of their own namespace.
* `io.tmpfile()` creates an unnamed, private read/write buffer whose contents
  are discarded on close. It consumes no named slot in the temporary store.

## Guest termination and command callbacks

`Lua::enable_os()` exposes `os.exit`. An exit request unwinds execution and
returns a VM error. Inspect `Lua::exit_request()` for the status and close
flag, then use `Lua::take_exit_request()` to acknowledge it before running
another script. The embedding process always remains in control. Calling
`Lua::close()` explicitly runs pending finalizers. The CLI converts the
status to its low eight bits and honors the close flag.

The CLI and new VMs leave `os.execute` and `io.popen` disabled. Embedders
can install `Lua::set_command_handler` to provide virtual commands. The VM
passes raw, untrusted command names and starts no processes. Accept only
explicitly supported operations. The callback returns a `CommandStatus`
and a byte buffer or a denial message.

* `CommandRequest::Execute` sends the returned bytes to the VM output buffer.
  A no-argument `os.execute()` reports that a handler is installed.
* `CommandRequest::Read` provides a snapshot for a read pipe. Closing the
  handle returns the saved exit or signal status.
* `CommandRequest::Write` delivers the buffered bytes when the script closes
  the pipe explicitly or leaves a to-be-closed scope. Authorization happens
  at close. The VM discards any returned output. Dropping an unclosed pipe
  discards the buffer without invoking the handler.

For streaming writes, install `set_write_pipe_handler` after the command
handler. The host opens a `WritePipe` immediately. It owns the resources
and must clean them up on drop even when Lua never closes the file. The
optional `install_pipe_nonblocking` hook requests nonblocking mode.
The buffered pipes do not support seeking. Replacing the command handler
invalidates open pipes. Unless the native host is explicitly enabled,
`package.loadlib` returns nil, a diagnostic and the reason `absent`.

## Trusted host capabilities

Use `--allow-files --allow-writes` only in a private working directory.
This permits real data loss, including overwriting, renaming and deleting
regular files in that directory. Paths must be flat UTF-8 names.
The check against symlinks does not protect against concurrent directory
changes or hard links. Never share the directory with an untrusted writer.
The option cannot be combined with `--temp-files`.

The optional `--native-host=PATH` takes an absolute path to a trusted
Lua 5.5 executable. It requires `--allow-files`. With `--temp-files` the
overlay additionally accepts nested virtual module paths. A separate
persistent interpreter loads shared libraries with its own C ABI,
registry and garbage collector. **Native code has the caller's OS rights**,
including file writes and process execution, regardless of Lua-level
capabilities. Use only trusted binaries, dependencies and scripts.
Do not rely on worker limits to terminate a native host's descendants.

The host accepts scalar arguments including binary strings. It returns
scalars, callable function handles and acyclic table snapshots. The
protocol also forwards changed top-level globals with string keys. Shared
identity across heaps, mutations inside existing tables, userdata,
callbacks into the Rust VM and coroutine suspension are unsupported.
The 16 MiB frame limit is a transport limit. A module can still block,
allocate memory or disrupt the protocol by writing to standard output.
Function handles live until the host exits.

## Portability

The CLI ignores Lua startup and module path variables unless explicitly
enabled by `--allow-env`. The `-E` switch takes precedence. Calendar functions use UTC and the C locale. Host file
reads take byte paths on Unix and UTF-8 paths on other platforms. Lua module
name expansion uses the first character of `package.config` as the platform
separator unless the caller supplies an explicit directory separator.
Virtual filenames are byte strings and reject both slash styles.

When reading a source script, `lunox` and `lunoxc` use its basename for the
main chunk label. Runtime errors shorten absolute file labels, including
drive and UNC paths. Lunox capability switches are consumed before constructing the
Lua `arg` table. Raw debug labels from user-provided chunks and paths returned
by file searchers can still include directories supplied by the caller.
