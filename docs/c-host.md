# Embedding Lunox from a Lua 5.5 C client

The optional Linux client implements a subset of the Lua 5.5 ABI. A C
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
```

The script compiles [compare.c](../c-host/compare.c) once against the
official headers. It links the object separately with the reference archive
and the Lunox client library and compares output and exit status. The
consumer asserts results for independent states, pre-open globals,
nested calls, mutable upvalues, binary strings, registry references,
metatables, reader/writer callbacks, error identity, error-handler failure
and finalization. Only the reference executable links the upstream VM.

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
* Create states with `luaL_newstate`. Call `luaL_openlibs` from the outer
  client before using the libraries. The adapter supports opening all
  libraries together. It uses the VM's default host capabilities.
* Light userdata and callback addresses stay in the client. The worker
  receives integer handles. C function pointer lookup is available for
  callbacks originating in this client. Built-in Rust functions have no
  callable C address. Pointer identity, buffers and host callbacks do not
  survive closing a state.
* Strings returned to C retain stable storage until close. Repeated
  identical data shares storage. Distinct strings and dumps can grow
  client memory even when Lua has released them. Use short-lived states.
  A single request or response payload is limited to 16 MiB. Stack
  resizing and result requests are limited to one million slots.
* Observe normal Lua stack preconditions. Unprotected errors invoke the
  panic callback and abort if it returns. Transport failure, allocation
  failure in the client or oversized frames can abort the client.
  `lua_pcall` protects guest errors, not transport errors.
* The adapter does not provide arbitrary shared memory, full userdata,
  custom allocators, yieldable C continuations, thread migration, the
  entire debug API or every auxiliary function. It cannot replace
  liblua for arbitrary precompiled applications. Do not use it to
  estimate interpreter throughput. Each stack operation can require
  a round trip. For Rust workloads use [direct embedding](embedding.md).
