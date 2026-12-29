# Embedding Lunox from a Lua 5.5 C client

The optional Linux client exports the 156 public functions declared in the
Lua 5.5.1 headers and the lua_ident data symbol. Behavioral coverage depends
on the operations and host assumptions below. A C
program links to a small client library that starts one Rust worker per
state. All Lua execution and GC occur in the worker. The default Rust
build has no dependency on C, a Lua installation or the worker. The
client is separate C code subject to the C compiler and Lua API's
pointer and lifetime rules. Rust code continues to forbid unsafe code.

## Try the same object file with both implementations

Use little-endian Linux with glibc 2.34 or newer, the standard 64-bit Lua
integer and double configuration, mold and a C compiler. Keep standard
descriptors 0, 1 and 2 open. Run from the repository root.

```sh
bash scripts/reference.sh
ohm build --locked --features c-host --example c_host
bash scripts/c-host.sh
LUNOX_UBSAN=1 bash scripts/c-host.sh
```

The script compiles each consumer once against the official headers and
links it twice. Only the reference executable links the upstream VM.
Both executables must pass the same assertions and print identical output.
The declaration list from preprocessing the headers, shared library exports
and references from the three object files must also match. These checks
establish symbol coverage. A reference to a function does not exercise
every argument combination or error path.

* [compare.c](../c-host/compare.c) checks state isolation, library selection,
  callback upvalues, error objects, binary chunks, reader and writer
  callbacks, debug events, close methods, buffers and allocation lifetimes.
* [extra.c](../c-host/extra.c) exercises library entry points, userdata
  and auxiliary APIs.
* [threads.c](../c-host/threads.c) transfers values across stacks, yields
  from Lua and C, resumes nested calls and checks protected errors.

To use an existing compatible client, link it with
`-Ltarget/c-host -llunox-host`, make the shared library available to the
loader and set `LUNOX_WORKER` to the absolute path of your trusted
`c_host` executable. Build the worker and adapter from the same revision.
The client exposes the symbols defined in [client.c](../c-host/client.c).
Inspect them with `nm -D --defined-only target/c-host/liblunox-host.so`.

## Boundaries

* Use trusted client programs and scripts. The worker inherits the
  caller's OS privileges and environment. It communicates on standard
  input and output using a private synchronous protocol. No operation
  timeout is imposed. Use a supervisor for an unresponsive host or worker.
* Use one OS thread per session. Open libraries explicitly with
  `luaL_openlibs`, `luaL_openselectedlibs` or individual open functions.
  The worker enables OS and temporary file capabilities. Keep warning
  handlers non-reentrant. Asynchronous hooks and yielding from hooks
  are outside the tested profile.
* Custom allocation functions control client storage only. They do not
  account for Rust allocations or determine the worker's hash seed.
  The client owns userdata payloads and external strings. Lua values
  crossing the process boundary use handles or copied bytes. External
  string reclamation can be deferred until state close.
* Light userdata and callback addresses stay in the client. The worker
  receives integer handles. C function pointer lookup is available for
  callbacks originating in this client. Built-in Rust functions have no
  callable C address. Pointer identity, buffers and host callbacks do not
  survive closing a state.
* Strings returned to C retain stable storage until close. Repeated
  identical data shares storage. Distinct strings, dumps, userdata and thread handles can grow
  client memory even when Lua has released them. Use short-lived states.
  A single request or response payload is limited to 16 MiB. Stack
  resizing and result requests are limited to one million slots.
* Observe normal Lua stack preconditions. Unprotected errors invoke the
  panic callback and abort if it returns. Transport failure, allocation
  failure in the client or oversized frames can abort the client.
  `lua_pcall` protects guest errors, not transport errors.
* Debug frame layouts, error wording, GC counts and the timing of
  finalization can differ. The adapter does not support arbitrary shared
  memory or provide an in-process replacement for liblua. Test client
  code against both implementations before deployment. Stack operations
  incur process round trips. For Rust workloads use
  [direct embedding](embedding.md).
