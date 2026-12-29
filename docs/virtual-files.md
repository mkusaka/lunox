# Virtual files

Lunox does not open host files for Lua code by default. The CLI reads the
script selected on its command line. Two switches control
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

## Compatibility boundaries

* Named handles have independent snapshots. Concurrent writes, renames and
  removes do not provide host file descriptor semantics. Read-only handles can
  refresh the snapshot on seek or on another read at the end of a file.
  Buffering is opt-in for named files. Garbage collection alone does not
  flush pending changes.
* Standard output and standard error share the captured output buffer.
  File operation error codes are portable approximations. These virtual
  files do not provide host device access, subprocesses or pipes.
* The temporary workspace reserves two write-only stream names. `/dev/null`
  discards bytes, while `/dev/full` reports insufficient space on flush.
  Both streams are implemented in memory. No host paths are resolved.
  They accept write and append modes only. Custom callbacks retain full
  control of their own namespace.
* `io.tmpfile()` creates an unnamed, private read/write buffer whose contents
  are discarded on close. It consumes no named slot in the temporary store.
