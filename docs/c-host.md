# In-process Lua 5.5.1 C ABI

On little-endian Linux the optional shared library exports the 156 public
functions and `lua_ident` declared by the default Lua 5.5.1 headers. It
uses 64-bit Lua integers and double precision numbers. A C or C++ client
can link against `liblua.so` or load the matching SONAME `liblua.so.5.5`.
Use the Lua 5.5 headers and their default structure layout and extraspace.
Distribution-specific symbol versions, alternate number layouts and private
Lua internals are outside this ABI.

## Build and run

Use a C compiler, GNU binutils, mold and the reference headers prepared by
the reference script. Run these commands from the repository root.

```sh
bash scripts/reference.sh
ohm rustc --locked --profile c-host --lib --features c-host --crate-type staticlib -- -C link-dead-code=yes -C symbol-mangling-version=v0
export LUNOX_ARCHIVE=target/c-host/liblunox.a
bash scripts/build-host.sh
cc -fuse-ld=mold -Itarget/reference/lua-5.5.1/src c-host/extra.c -Ltarget/c-host -llua -o target/example-host
LD_LIBRARY_PATH=target/c-host target/example-host
```

Use the optimized `c-host` profile for embedding. ThinLTO in the regular
release profile removes the entry before the C linker can reference it.
For a debug build omit `--profile c-host` and unset `LUNOX_ARCHIVE`.
The script finds the unique v0 entry symbol in the same build, links the
Rust archive privately and exports only the C facade. The link flags
retain the entry without an unsafe Rust export attribute. The Lua
reference VM is never linked into this library. The ordinary Rust crate
and CLI do not require the C facade.

Each independent state has one joinable thread in the host process.
The Rust VM lives on that thread. The calling thread owns the C stack,
runs callbacks and handles errors and yields. No longjmp crosses a Rust
frame. A private Unix socket pair carries synchronous stack operations.
The startup callback passes ownership of a descriptor to C. No worker
executable, child process or standard stream is used for this channel.
Closing the state joins its thread. Lua coroutines share that thread.
The VM requests a 32 MiB stack reservation and retries with 16 MiB
and then 8 MiB. The comparison forces both fallback paths and checks
recursive C calls, protected continuations, and recursion alternating
between Lua and C. A C callback or a Lua closure entered by a nested C
call can cross the usual 64-level interpreter recursion guard on a
measured downward-growing worker stack of at least 8 MiB. Deep Lua
closures use heap frames. Each extra entry checks for at least 4 MiB of
headroom. Mixed reentry has a separate VM frame limit so an API call can
use both a Lua frame and a C callback while counting once toward the
200-level native call limit. The comparison reaches Lua's overflow
boundary after 199 alternating callbacks, including calls redirected
through one or two callable tables. The same comparison runs on both
fallback stack sizes. An extra protected Lua call in each iteration
reduces that count to 99. A round trip through a C `__tostring`
method also reaches 99, including tail calls and `print`. Adding
`pcall` around the conversion reduces it to 66. The same 66-entry limit
holds when a protected call goes through a replacement function in
`string.gsub`, a `table.sort` comparator, the `math.min` ordering method,
an `ipairs` index method or a `pairs` method. The comparison checks that
only one protection boundary catches the overflow and that the outer C
call succeeds with the original stack height on all three worker sizes.
When an intermediate Lua closure holds a to-be-closed guard, the
library calls reach 99 C entries without inner protection and 66 with
it. The comparison also covers a replacement table in `string.gsub`,
both math ordering functions, and length, comparison, lookup and
assignment metamethods in the table library. In the first case every
guard receives the overflow during unwind. In the second case the
innermost catch sees all 66 guards still live, and they close normally
in reverse order. The interpreter counts the additional library and
Lua frames separately and checks the available worker stack before
exceeding the ordinary depth limit.
A table of 46 callback sites in `c-host/alloc_test.inc` records the status,
message and number of C entries at overflow. It covers metamethods, library
callbacks, `lua_load` readers, `lua_dump` writers, warnings,
hooks, finalizers and operations called through the C API. Both fallback
stack sizes must match the reference. An `xpcall` whose handler recurses
into itself is left out because the reference does not finish either.
The same table then runs with a client allocator that refuses each request
during the callback in turn, along with its immediate retry. The source
and binary forms of every row must match the reference in status, visible
slots, finalizer order, the refused request and three later collections.
The script normalizes two inactive slots in the pre-collection C call hook.

* C and guest loaders reserve the main prototype after its closure
  and before requesting more input, for source and binary chunks. The comparison refuses that allocation
  and retries the load. C text loads reserve the source name after the
  main prototype and before the initial 32-byte lexer buffer. The lexer
  buffer is released at the protected load boundary. The short and long
  source name tests cover allocator retry, a nested load, collection from
  a reader and the published function's debug source. The main text
  prototype reserves its initial 16-byte instruction vector followed by
  its 4-byte line-info vector and 64-byte `_ENV` descriptor vector for
  C and guest loads before reading the first token. The comparison covers
  contiguous and streamed input, terminal refusal and a successful retry.
  Streamed inputs verify that emergency collection reclaims a reader's
  temporary userdata before retry and terminal refusal prevents a reader
  refill. Guest text loads also reserve the first scanner-anchor rehash
  before refilling the reader.
  Streamed C and guest text loads reserve each child prototype header
  on entry to its body, before parsing the parameter list. The comparison
  refuses the second child allocation and checks whether the reader
  refills, including a successful allocator retry. The parser attaches
  these reservations to their parent prototypes. Guest retries use the
  constructor acknowledgment path. A variadic child reserves its initial
  16-byte instruction vector and 4-byte line-info vector for `VARARGPREP`.
  The quota matrix covers C and guest loads with contiguous and split
  input. A second refusal prevents a reader refill for the function body.
  An empty variadic child shrinks its instruction vector from 16 to 8
  bytes and its line-info vector from 4 to 2 bytes after consuming
  `end`. The matrix covers both reallocations for contiguous and split
  C and guest loads. It checks emergency reclamation before retry, release
  of the original block after a second refusal, and retention of a resized
  block while the child closure survives. The split reader provides the
  token after `end` before either reallocation and reaches EOF only
  when both succeed. A single-line child with only a variadic parameter
  and a return of two small integers fills both initial vectors. After
  consuming `end`, its implicit return grows them from 16 to 32 and 4 to
  8 bytes, then closing the prototype shrinks them to 20 and 5 bytes.
  The quota matrix compares all four reallocations with Lua 5.5.1 for
  contiguous and split C and guest loads, including a successful retry,
  permanent refusal and the child closure's lifetime. A single-line main
  chunk returning two small integers makes the same four reallocations
  for its implicit return at EOF. The main prototype fixture compares
  allocator ordering for C and guest buffer and reader loads. It checks
  that the reader finishes before either growth, emergency collection
  reclaims a temporary userdata before retry, and the loaded closure
  retains the resized vector until it is collected.
  C and guest text loads resize the lexer
  buffer when scanning an identifier, numeral, quoted string, long string
  or long comment beyond its capacity. Long strings count delimiter bytes
  and normalize newlines. Long comments count scanned delimiters and reset the buffer
  after a newline. Quoted strings count both quotes and temporary escape
  bytes, then keep only decoded bytes in the buffer.
  A numeral also reserves its terminating NUL after reading the next
  byte. The loader matrix checks lengths that grow the buffer from 32
  through 48 and 72 to 108 bytes. It checks contiguous inputs and split
  readers, emergency reclamation before retry, and release of the old
  buffer after a second refusal. Under a custom allocator, C and guest
  text loads reserve a parent's child-prototype pointer vector before the
  new child header. Each parent shrinks its vector when parsing its body
  finishes. The loader matrix checks initial growth, header failure
  after growth, and final shrink for main and nested parents with
  contiguous and streamed input. It also checks growth from four to
  eight slots, retry after emergency reclamation, permanent refusal,
  and cleanup. A parent prototype and every closure instantiated from
  its child retain that child's allocation. The loader matrix tracks
  allocator frees across collections with a surviving child, grandchild,
  and two closures that share a prototype. Guest child-count limit diagnostics, instruction-vector
  growth, and other scanner allocations remain open.
  Ordinary and fixed C binary loaders reserve the anchor array for the
  first saved string before requesting more input. The comparison
  checks allocator refusal and retry for streamed and contiguous
  buffers.
  For the short chunks in `alloc_test.inc`, the `load-reader` and
  `api-reader` rows compare the complete traces in order for source and
  binary input. This covers the successful runs and every refusal,
  including ordinals, request sizes and counts, visible slots and
  finalizer order. The guest parser reserves the initial 32-byte lexer
  buffer and 48-byte main constant-cache table header after the source
  name and before growing the scanner anchor. A refusal of these allocations
  or the anchor growth runs emergency GC before retry. The parser releases
  the buffer when the protected load finishes. The cache becomes collectible.
  The quota fixture checks the cache remains live across collections in the
  reader and that the retry can reclaim the first reader's discarded userdata.
  The C parser also reserves the main cache and adds it to the scanner
  anchor with the cache itself as the key and value. A successful parse
  removes the entry. After a syntax error, the entry survives while a
  reader holds the anchor. The matrix checks nested reads, contiguous
  buffers, both outcomes of a retry, and heap balance. For C and guest
  readers it checks reclamation before retrying the 48-byte anchor growth.
  The main prototype reserves a 64-byte descriptor vector for `_ENV`.
  On C and guest text loads whose main code fits in the initial vectors, closing the
  parser resizes code and line info to the lowered instruction count and
  shrinks the descriptor vector to 16 bytes. The final vector fixture
  verifies immediate success, reclamation of userdata before retry, permanent
  refusal and heap balance. Guest coverage includes a contiguous source
  and a reader that drops the userdata at EOF. Under a custom allocator, C and
  guest text and binary loads reserve each 40-byte closed upvalue cell
  after parsing. The allocator matrix refuses the sole source cell or
  the second binary cell. It compares recovery, permanent refusal, and
  reclamation of the first binary cell on a later sweep. The same matrix
  joins the loaded closure's cell to a surviving closure, collects the
  donor, and checks that the shared cell remains allocated until its last
  owner disappears.
  At runtime, creating a Lua closure first anchors the child in the
  destination register. The first capture of a live stack slot allocates
  a 40-byte open cell. Later captures share it while the parent is active
  and inherited upvalues reuse it after the parent returns. The source and
  bytecode comparisons refuse the second new cell, check reclamation
  before retry, and confirm that a collection preserves both open cells
  after the first capturing closure is dropped.
* `lua_gettop` in a C call hook on a Lua function counts its registers in
  Lua, including stale values. In the `api-hook` row these are the
  global `string` table and the string type's metatable, left on the
  stack by `luaL_openlibs`. A full collection clears them in Lua. Lunox
  always shows nil. The `api-hook` row drops these two slots.
  The `api-hook-after-gc` row collects before the protected call and
  compares the complete success and refusal traces with the slots intact.
  A separate test replaces a fixed parameter through lua_replace
  and lua_setlocal from a C call hook. A full collection finalizes
  the displaced userdata during the hook and preserves the replacement
  until after Lua returns it. Both source and binary functions run
  through the same checks.
  The `hook_window` fixture parks a different integer and userdata at
  the same inactive offsets on the main thread and a coroutine. Both
  implementations expose the selected thread's pair during a direct
  protected call or initial resume of a fixed-arity Lua function. Full
  collection in the hook finalizes the other thread's userdata, and a
  later collection finalizes the selected thread's userdata. Replacing
  the exposed userdata with nil lets both finalize during the hook.
  Pre-collection clears both windows before hook entry. The fixture
  checks source and binary closures, consecutive pops, and a caller
  slot below the protected function. Before entering the hook, it also
  calls `lua_rawlen`, `lua_rawequal`, `lua_iscfunction`, `lua_tocfunction`,
  or `lua_topointer` on the closure and checks that the two slots remain
  available.
  An allocation refusal matrix compares the raw hook traces for direct
  calls, initial resumes, and calls from a C callback. It checks the
  identity of the exposed userdata, preservation of the untouched slots
  when `lua_settop` writes nil, and the shifted window when pushing a
  second copy of the function. It checks success, emergency retry,
  permanent refusal, and finalization on both threads for source and
  binary closures. The fixture also compares the first two slots after
  an empty library selection with a plain registry. It covers a missing
  preload table, a non-table entry and reuse of an existing table. Reusing
  the table leaves the second slot intact and keeps its userdata alive
  during collection in the hook. Creating the preload table in a fresh
  registry also exposes the `_PRELOAD` key and registry table in slots
  three and four. A registry with spare hash capacity leaves those slots
  nil in the fixture. Full collection before the call clears all four
  slots. The cached `luaL_openlibs` fixture
  covers a repeated open with plain registry, loaded and global tables.
  The first three slots contain the preload table and two copies of
  the last library. The fourth slot retains its userdata through a full
  collection, while userdata displaced from the third slot finalizes
  during that collection. The fixture compares source and binary
  closures. A fresh string-only selection exposes eight scratch slots.
  A single fresh coroutine, debug, OS, table, or UTF-8 library exposes
  six, including the last field stored by its initializer when the
  loaded table has spare hash capacity. These comparisons use the
  default allocator, plain empty globals and loaded tables, and
  incremental collection stopped between cycles. The fixture installs
  the hook after opening the library. It checks four combinations of
  spare hash capacity, retained values beyond the written slots, and
  clearing by full collection, with source and binary closures and an
  optional caller slot. The first full library open from an empty state
  with collection stopped leaves `_PRELOAD`, four copies of the UTF-8
  table, `utf8.charpattern`, the string table, and the string metatable in
  the next eight slots. A direct C call hook on a source or binary closure
  checks these identities before allocation and after emergency retry.
  The fixture covers default and wrapped allocators during library open
  and verifies that explicit collection before the call clears all eight
  slots. With incremental collection running during the first full open,
  the string initializer leaves the same table and metatable in slots seven
  and eight. The direct hook fixture checks both identities, their survival
  after emergency retry, and clearing by explicit precollection. A fixed
  Lua frame can also carry the two deepest values into
  a C callback that calls a second Lua function. The nested fixture parks
  a two-slot caller prefix so the hooked function exposes the string table
  and metatable at physical slots seven and eight. It compares their
  identities, explicit precollection, overwriting both cells, and
  allocation retry for source and binary input. The nested comparison
  runs the first library open with incremental GC running or stopped.
  The root function is prepared before opening libraries, so the
  comparison isolates the nested transfer from later loader scratch
  writes. One automatic-GC route loads the C function through a raw
  environment lookup and reads an existing string argument in the
  callback. A second route registers the C function once in the plain
  global table after opening libraries. The light C function uses the
  first slot. A slow assignment can write the name and the global
  table into the next two slots. The saved string table and metatable
  are deeper in the stack. A separate case creates and pops a single
  named metatable after opening libraries. The plain registry lookup,
  table push, and field writes preserve the two deep slots across the
  nested call. The userdata route allocates two finalizable userdata
  and attaches their metatable above the two caller slots. Those API
  operations preserve the deeper pair. The nested hook compares their
  identities and allocator retries in source and binary form. Explicit
  collection before entry clears the pair and runs both finalizers.
  A successful readerless load of a contiguous text or
  binary buffer uses an anchor and one temporary slot. The fixture loads
  and pops a second closure above the two-slot caller prefix. The anchor
  and temporary use physical slots three and four, and the nested call
  still exposes slots seven and eight. The stripped binary dump case
  adds a writer that only copies bytes. Its string anchor uses slot
  four and leaves the two deep identities available after the dump
  and pop. A successful direct call of a straight-line setup chunk with
  no arguments can also preserve the deep slots. In the source and
  binary fixture, the function occupies slot three, the vararg
  prologue copies it into slot four, and the two registers fit in slots
  five and six. The caller verifies the result before popping it.
  An index metamethod invalidates
  the saved suffix because it can write above the caller's registers.
  Other fresh library opens can leave deeper scratch values from
  table growth and library initializers.
  A scalar integer push followed by a pop preserves an already saved inactive
  suffix in both the base C call window and a nested C-to-Lua call window; the
  fixture checks its marker, userdata root and finalizer timing. Each native
  frame has a separate saved suffix, so an inner resize cannot overwrite the
  outer frame's inactive registers.

The run also refuses new call records at every depth of a recursion through
plain calls, tail calls, metamethods, coroutines, `pcall`, `string.gsub`
and `pairs`. Each function acquires its record on entry, and a refusal
raises the memory error in the caller. Status and depth match the reference.
Three related cases differ and are not part of the comparison.

* Lua also trims unused records when a guest `pcall` catches an error.
  Lunox trims them only in `lua_pcall` and collections. A later call can
  therefore reach one or two levels deeper before a refusal.
* Records from before a client replaced the default allocator are assumed to
  be available. Lua trims some of them after an error.
* A Lua function that outgrows the stack raises a memory error in Lua when
  the allocator refuses the larger stack. Lunox requests stack space only
  for C callbacks and finalizers, so the same call succeeds.

With the default allocator, `collectgarbage("count")` also leaves out the
call records of Lua and library functions.

The client supplies its own callback
stack, so recursive C code still needs sufficient space on that thread.

Both `coroutine.create` and `coroutine.wrap` allocate the C thread handle
and copy the main state's extraspace during creation. If the client
allocator rejects this handle, the creating call raises a memory error.
The standalone `c_host` example remains a separate protocol driver for
testing.

## Verify the ABI

```sh
bash scripts/c-host.sh
LUNOX_UBSAN=1 bash scripts/c-host.sh
```

The script compares preprocessed API declarations, exported symbols and
test object imports. It also runs three consumers against the original
archive and Lunox with matching assertions and output.

* [compare.c](../c-host/compare.c) checks state isolation, library selection,
  callback upvalues, error objects, binary chunks, reader and writer
  callbacks, debug events, close methods, buffers and allocator lifetimes.
  Its [library probes](../c-host/library_test.inc) also exercise cold
  startup, allocator denial, repeat opens and replacement globals.
* [extra.c](../c-host/extra.c) checks library entry points, userdata and
  auxiliary APIs. Native function pointers can cross independent states.
  Calling one directly preserves the result count and topmost results.
  Temporary slots below the results may differ. Separate invocations check
  the process status and finalizer output for both forms of `os.exit`.
* [threads.c](../c-host/threads.c) transfers values across stacks, yields
  from Lua and C, resumes nested calls and checks protected errors.

The [replacement test](../c-host/replace.c) links one executable and one
[plugin](../c-host/module.c) against a test-only official shared library.
The loader runs those same binaries against both libraries. The test
checks the loaded path, a binary string exceeding 16 MiB, callbacks with
thread-local state, extraspace, concurrent independent states and absence
of child processes. UBSan instruments the C facade and consumers.

[host_bounds.c](../verification/host_bounds.c) checks the arithmetic
in the same [header](../c-host/bounds.h) that the C facade compiles.
Run from the repository root with CBMC 6.11.0, also bundled with Kani
0.69.0.

```sh
cbmc verification/host_bounds.c --unsigned-overflow-check --conversion-check --verbosity 5
cbmc verification/host_reply.c --unsigned-overflow-check --conversion-check --verbosity 5
cbmc verification/host_readbox.c --unsigned-overflow-check --conversion-check --verbosity 5
cbmc verification/host_hooks.c --unsigned-overflow-check --conversion-check --unwind 5 --unwinding-assertions --verbosity 5
```

The checks cover positive reader chunks with a valid current buffer,
formatted and auxiliary buffer capacities, offsets of source bytes that
alias a growing buffer, catalog growth for four- and eight-byte pointer entries, handle encoding
and decoding, separation of external and copied string handles from the
empty, absent and memory-error sentinels, explicit stack allocation sizes up to the default limit,
load frame lengths, and userdata alignment and payload overflow for up to
65,535 user values. [host_hooks.c](../verification/host_hooks.c) checks
one publication and consumption with arbitrary initial slot occupancy
and valid published indices, using the [C hook helpers](../c-host/hook_updates.h).
The four-slot loops have unwinding assertions. These checks exclude
allocator internals, concurrent interleavings, transport, signal delivery
and control flow through callbacks.

## Operating limits

* Use trusted scripts and clients. A fault in the host or the adapter
  affects the entire process. There is no isolation or operation timeout.
  Serialize access to a state. Use independent states for parallel work.
  Do not reuse an open state after fork.
* `lua_load` keeps a parser anchor table above the caller's prefix for
  the duration of reader callbacks. If the allocator refuses this table,
  the load returns `LUA_ERRMEM` without entering the reader. Text loads
  reserve a closure after the first reader block. Binary loads wait for
  the header and upvalue count. A refused reservation prevents further
  reader calls. Parser errors and reader exceptions release unpublished
  reservations. With a
  custom allocator, guest `load` and `loadfile` report allocation failures
  for the anchor or resulting closure as nil and an error message.
  A guest text reader stops after its first block when the allocator
  refuses the parser closure. A guest binary reader stops after the block
  that completes the header and upvalue count. The comparison splits the
  binary header on both sides of that count, collects between reader
  blocks, and executes the resulting closure after a retry.
  Short identifiers and debug names are interned on load. A live
  prototype keeps its short names available across a collection.
  Source and binary loads reserve ordinary string literals, including
  nested function constants, before publishing the function. A Lua reader
  that installs a custom allocator before returning its first block also
  subjects the loaded closure and its literals to that allocator. A reader
  raising the interned memory message returns `LUA_ERRMEM`. An external
  string containing the same bytes gives `LUA_ERRRUN`.
  Ordinary binary readers in Lua and C stop after the first complete
  prototype without requesting an extra block for EOF. They may split
  instruction vectors and long strings across callbacks. Header checks
  wait for the complete field and report the chunk name and the specific
  mismatch, including the numeric width or format.
  C loaders accept fixed binary mode `B`. A fixed reader can split a
  header, but each instruction array, line array and long string must
  fit within a single reader block. Keep those blocks unchanged while
  any loaded functions or constants are live. Long literal constants
  retain their original C addresses. Both `lua_dump` and `string.dump`
  preserve the fixed flag on every prototype. Reloading in ordinary mode
  clears it, regardless of the encoded flag. The internal `luaL_loadfilex`
  scratch buffer is copied. The worker keeps decoded values in owned
  storage. The [CBMC harness](../verification/host_bounds.c) checks
  literal offsets including the trailing NUL. Mode
  rejection reads at most one nonempty reader block. Lua's `load` and
  `loadfile` reject `B` before invoking a reader. Lua's `load` converts
  a numeric source, mode and name in that order before validating a
  reader. A failed conversion exposes the earlier edits. The C helper
  `luaL_loadfilex` reopens named binary inputs and skips the BOM and
  first-line comment again. Standard input is read in one pass.
* `lua_dump` presents the writer with individual serialized fields and
  keeps a temporary string index on the stack. A nonzero return stops
  further callbacks. A successful dump ends with a null pointer and
  zero bytes. A non-null, zero-byte line block can precede this marker
  when stripping debug data. The [CBMC harness](../verification/host_bounds.c)
  checks callback ranges and the private trailer containing block offsets.
* Open libraries explicitly. A fresh state has no string metatable.
  Direct non-base `luaopen_*` calls construct fresh export tables.
  `luaL_openselectedlibs` reuses truthy registry entries, including
  entries set by the host. Module and global registration observes
  `__index` and `__newindex`. Mixed preload and load requests run in
  library mask order. An empty selection creates the preload table
  without installing the loaded-module table or standard output.
  Each package opener creates five C closures. The four searchers and
  global `require` each have their own upvalue holding the package table.
  A subsequent opener leaves previous closures bound to their original
  tables. A host can replace the table with `lua_setupvalue` or rebuild
  a closure from its C entry and a table. Calls read the loaded and
  preloaded module caches from the current registry. A cache miss can
  run an `__index` metamethod. If it redirects the closure's package
  upvalue, that same call searches the replacement package.
  Searchers and loaders can inspect and change the live C temporaries
  of `require`. The cache and searchers use the name through the first
  NUL. The loader receives the full checked argument, including any suffix.
  Each nested search has its own client-side `luaL_Buffer`. Longer error
  lists promote its placeholder to a closeable userdata allocated by
  the caller. No buffer pointer crosses into the worker.
  A failed `lua_resume` of `require` can expose the cache, searchers and
  accumulated diagnostic below the error. A rejected searcher also leaves
  its attempted receivers and the module name. An unprotected `error`
  or `assert` inside a Lua searcher or loader retains its caller's live
  slots for `debug.getlocal` and `debug.setlocal`. A promoted buffer stays
  open until reset, which closes the current value in the marked slot.
  The fixtures check these cases separately from caught failures.
  When a Lua loader requires another Lua module, an explicit error or
  integer division by zero leaves the closeable locals of both loaders live until reset.
  The inner scope closes first and may replace the error seen by the
  outer one. An intervening pcall closes the inner scope immediately.
  The regression exercises both routes as source and with debug and
  stripped loaders, including a collection before reset.
  A failing native callback called directly or through a Lua helper
  inside a nested loader can also own a
  closeable slot. On an unprotected error the C slot closes before both
  Lua guards at reset. Changing either Lua guard through the debug API
  changes which value closes. With a protected inner require the C slot
  and inner guard close immediately, and the outer loader can return.
  If the callback enters another Lua function through synchronous
  `lua_call`, the inner Lua guard closes before the C guard on an
  explicit error, integer division by zero, or indexing nil. The
  nested-loader test edits all four guards in source and dumped code,
  collects between edits, and checks error replacement during cleanup.
  A hook-free two-argument `setmetatable` on a plain table preserves
  the temporary closure above its arguments for post-error inspection.
  The recursive fixture checks depths one, two, three, five, eight,
  twelve and sixteen,
  including protected failures and editing every pending guard before
  resetting the coroutine. At depths three and twelve a Lua helper
  separates two C calls. The test edits both C slots and the Lua
  guard between them, then checks the close order after collection.
  Deep unprotected loader errors retain the
  heap frames above their native callers. Explicit errors retain the
  editable close slots with the native error frame. This also covers
  an error inside a Lua index method and a failed assertion inside
  a length method called by the index method.
  For a non-callable local, the diagnostic
  follows the actual arguments, including an open result list.
  On Linux an unprotected call restores the overlap between
  a returning Lua frame and the direct caller before
  transferring results, including calls between heap frames. The fixture
  checks the identity of two temporary
  references to a guard on arithmetic, length, comparison and assignment
  errors, including stripped code.
  Hidden varargs leave the cleared fixed slots, the extra arguments
  and the function copy below the relocated register window.
  A successful return hook can replace a result before transfer,
  including deep protected and unprotected calls. The
  caller sees that edit in the overlapping slot while a distinct copy
  of the old value in the next register remains unchanged.
  A C call hook needs `LUA_MINSTACK` spare slots above its visible Lua
  registers. A fixed-arity function reached through direct Lua calls
  also needs the caller slots below its registers. Hidden varargs
  relocate the function and fixed arguments above the original
  arguments. Tail calls keep the position of the function they
  replace in the caller. The comparison refuses growth before the
  initial hook or between hooks for fixed, hidden-vararg, named-vararg
  and tail calls. The call returns `LUA_ERRMEM`, and a retry enters the
  hooks in order. Hidden argument preparation checks stack space
  before the hook reserves its own room. With 16 arguments and seven
  caller slots, the comparison refuses the 1040-byte request before
  either library can enter the hook. A 320-case comparison across
  arities and caller prefixes matches the refused allocation sizes,
  statuses, hook events and visible tops.
  `c-host/loader_matrix.lua` runs the same client on both libraries for
  every combination of Lua, C and alternating loaders at depths 1, 2, 3
  and 16, five kinds of failure, protection at the inner loader, at the
  outer call, by a reset or not at all, and kept or replaced close slots.
  All 480 transcripts of frames, slots, close order, errors and released
  guards match, including the unnamed registers left by an earlier call.
  The worker records overlapping registers from direct non-variadic Lua
  calls in this path. It keeps the values outside the live register roots
  and publishes the unwritten slots when a Lua frame fails. The comparison
  clears stale references to edited guards before collecting. A separate
  case collects between the returning call and the failed call and checks
  that the inactive reference neither prevents finalization nor reappears.
  Another case checks that a short returning call leaves an earlier
  temporary beyond its register range visible when the next call fails.
  C package openers take default paths from the client's Lua headers.
  Versioned `LUA_PATH` and `LUA_CPATH` variables take precedence over the
  corresponding unversioned variables. A truthy registry `LUA_NOENV`
  disables these overrides. Only the first `;;` inserts the default.
  A path never grants filesystem access outside the VM's configured reader.
  The opener creates or reuses the registry's `_CLIBS` table before
  constructing the module and interns `require` on publication.
  `package.loadlib` matches Lua's generic build with dynamic loading disabled.
  A non-null userdata cached under a path in `_CLIBS` satisfies a
  load-only request. Named symbol lookup reports `init` for such a
  registration and `absent` for missing entries. The worker never
  opens the path or dereferences a client pointer.
  The allocator tests reject each closure in turn, collect partially
  built modules and check sparse C closures through 255 upvalues.
  Each math opener creates separate random and seed closures sharing
  one 32-byte userdata. Each pair owns an independent stream. Once its
  address is exported, the adapter synchronizes the words on each call.
  Each IO opener publishes fresh `luaL_Stream` userdata and the
  registry's `FILE*`, `_IO_input` and `_IO_output` entries. Standard
  output and error writes and flushes go to the matching C streams.
  Each opener captures the current standard `FILE*` values. Reassigning a
  process stream affects later openers and leaves existing wrappers bound
  to the original stream. Keep that stream open while its wrappers remain
  usable.
  Reads, writes and seeks use the C stream's actual access mode, including
  standard streams redirected to update files or nonseekable pipes. Standard input reads
  and flushes share the host cursor. A read can block waiting for input.
  It requests at most 1024 bytes per transfer and preserves
  the next byte after numeric conversion.
  The C-locale scanner consumes up to 200 candidate bytes after leading
  whitespace. An unfinished exponent remains consumed on conversion failure.
  On Linux `io.tmpfile` uses an anonymous `memfd_create` descriptor
  with close-on-exec. Lua and C read, write, seek and flush the same
  `FILE*`. Observe the usual stdio synchronization rules when mixing
  descriptor and stream operations. The descriptor closes with the file,
  including at collection or state shutdown. A retained iterator keeps
  the file alive. A guest write past the 64 MiB bound fails before
  writing. If native code extends the file past that limit, guest reads
  fail until the file is shortened. Direct descriptor calls from native
  code are outside the guest quota. Leading `./` components refer to the same flat workspace file on read,
  write, rename and removal. Other directories remain unavailable.
  Named workspace files remain virtual
  and expose an unbuffered `luaL_Stream` via `fopencookie` without a
  descriptor. Named handles retain their workspace file across rename
  and removal. A flush publishes bytes to other handles for that file,
  including handles to a displaced file after a rename. Its workspace
  slot and stored bytes remain charged until the final handle closes
  or is collected. A new file with the same name has separate contents.
  No host path is resolved. A missing workspace input
  reports the caller-supplied name and ENOENT. Like `io.open`, guest
  `loadfile`, `dofile`, `os.remove` and `os.rename` use the bytes up to the
  first NUL for workspace lookups and diagnostics. For a missing file,
  `loadfile` returns nil and an error string. The same error is raised by
  `dofile`. A write to a read-only handle reports EBADF and a zero byte
  count on its first nonempty
  argument. Empty writes still return the file. Keep the userdata rooted while
  using the stream on the state owner thread. Close it through Lua or
  its `closef`.
  A C client can store a `luaL_Stream` at the start of its own userdata
  and assign the IO library's file metatable through `lua_setmetatable`
  or `luaL_setmetatable`. Populate both fields before exposing it to Lua.
  The close callback may reenter Lua, return multiple values or raise.
  The adapter clears `closef` before calling it. Merely assigning the
  metatable through Lua's debug library does not register native pointers.
  Native read, write and seek callbacks on registered caller streams
  can use balanced API calls and protected Lua calls on the active state.
  Return normally to libc. Do not yield, raise across a stdio frame or
  modify the active file while it is in use. Each argument reaches the host in one
  `fwrite`. The adapter sends up to 1024 bytes inline. For longer strings
  it checks a handle and length against the live C copy or external
  storage before invoking the writer. A non-owning wrapper can borrow a named
  workspace stream. Root the original userdata, for example in a user
  value of the wrapper, and detach the wrapper before closing the owner.
  Explicit methods on captured standard files use the same nested
  callback support. During native I/O a callback sees the receiver on a
  method call and the appended registry file on a default-stream call.
  Linux `string.unpack` checks for two free slots per option, including
  padding and byte-order changes. A refusal keeps earlier decoded fields
  on the failed thread and precedes variable-length content checks.
  A line iterator preserves its first control argument and closure slots.
  When a child accesses a caller stream, a callback inspecting the parent
  sees the coroutine argument of `coroutine.resume`. A wrapper exposes
  its thread upvalue. During closure the parent retains the original
  `coroutine.close` arguments or the failed wrapper's error object.
  Earlier read results remain visible during later conversions. Inside
  a descriptorless native read callback the inline `luaL_Buffer` is a
  light-userdata stack slot. Its address is valid only during the read.
  The buffer identifies the running coroutine even when Lua resumes
  that coroutine from another thread's C API call.
  A rejected pointer-catalog extension raises before consuming input.
  When the buffer grows, callbacks see the same full userdata box
  across blocks. It carries the auxiliary buffer metatable. Lua takes
  ownership of the bytes at publication and clears the box. A retained
  reference keeps the empty box alive, including after a growth failure.
  Do not resize, replace or close an active read buffer from a callback.
  `print` uses the current process stdout independently of `io.output`.
  A balanced native callback can inspect the original arguments and the
  current converted string through the tab and value writes. A conversion
  failure preserves earlier output without emitting a trailing separator.
  The newline and flush run with the original arguments on the stack.
  The [CBMC harness](../verification/host_bounds.c) checks reply sizes
  against C read buffers and progress of successful writes.
  An invalid write argument leaves the valid prefix written on native
  and named workspace files. A short native write returns the byte count across earlier arguments and
  the completed prefix of the failing argument as the fourth result.
  When a native callback signals failure with errno unset, Lua receives
  `"(no extra info)"` and integer zero.
  Line iterators expose their file, format count, auto-close flag and
  formats as C closure upvalues. Invalid formats are checked when reached,
  so a previous EOF suppresses them. Reconstructing an iterator with
  `lua_pushcclosure` shares the file cursor with the original.
  Standard `setvbuf` requests reach the matching C stream. Virtual files
  buffer Lua writes in the VM. Line mode exposes complete lines and keeps
  a partial suffix pending. The [line tail proof](../verification/host_input.rs)
  checks the split bounds given the last newline index. A custom allocator
  can refuse `io.open` before the path is opened or truncated.
* The OS library offers UTC calendar functions
  and uses the [virtual workspace](virtual-files.md) for named files. Opening
  the OS library exposes `os.exit`, which **terminates the embedding process**
  even under `lua_pcall`. A truthy second argument requests state closure
  first. The Rust embedding API handles exit requests separately.
* The default C libraries do not install `os.execute` or `io.popen`.
  Their two absent keys affect the ordinary string census. When all
  ten libraries are open, the default state can cross a 20-object sweep
  boundary one step earlier than Lua. A host can assign its own C
  functions to these fields after opening the libraries. The sweep
  fixture compares object counts with identical fields on both sides.
  It never invokes the handlers and does not establish shell behavior.
* Warning callbacks can inspect the arguments of warn, reenter Lua and
  raise a protected error. Numeric arguments convert in order even when
  the sink is disabled. Failed initial validation emits no partial warning.
  If a callback changes a later argument to a number, conversion runs
  again before delivery. Earlier callbacks have already completed.
  Forwarding the resulting text does not charge the client allocator
  for a copy. The quota fixture rejects all client allocations between
  warning parts, including a long and an empty part.
  Line and count hooks may yield
  zero results without a continuation. The hook must return after
  requesting a yield. On Linux a signal handler may call lua_sethook to
  interrupt a running script. The setter publishes the latest update for
  that coroutine using lock-free atomics. The VM checks at instruction
  and loop-batch boundaries. Only the caller runs hooks. Keep the target
  rooted and the state open until the handler has been removed. Serialize
  setters apart from a single signal interrupting ordinary execution.
  This cannot interrupt a blocking native operation.
* The custom Lua allocator covers C storage. Rust uses its own allocator
  and hash seed. The client owns userdata payloads and external strings.
  State creation reserves the registry and global table addresses, the
  registry array for a custom allocator, a 128-bucket string table, the memory-error string and the 49
  fixed metamethod names, environment name and reserved words. The last
  49 share an ordered manifest with the Rust worker. Their addresses
  survive a collection without requiring another allocation. On the
  default Linux LP64 build a fresh guest reports 5,001 bytes including
  the main state, stack and registry. The allocator test separately checks
  56 requests totaling 5,001 bytes, including a 1,624-byte main block.
  A child adds a 216-byte thread and a 720-byte stack. Shared fields
  reside after the main thread, including eight inline chains per handle
  catalog and a small debug arena. Each thread keeps its own extraspace.
  Private library templates are
  excluded. This is a guest layout count, not the worker's resident size.
  A refusal releases already acquired blocks before returning a null state.
  On 64-bit Linux userdata uses one client allocation for the handle,
  aligned user-value reservation and payload, including zero-byte payloads.
  The VM keeps user-value references separately. Denied userdata,
  ordinary and external string, object identity and table capacity
  allocations between requests are retried once after emergency collection.
  This can free unreachable objects while ordinary GC is stopped.
  It defers guest finalizers and skips collection during a finalizer.
  A C request for such a collection inside a finalizer postpones the
  remaining finalizers to the next incremental cycle, as in Lua. Closing
  the state still runs all of them. An ordinary
  string export first drains its reply and discards the failed copy ID.
  Direct `lua_newthread` retries the child wrapper and its initial stack
  after emergency collection through the parent. The child stays rooted
  on the parent stack. In-flight coroutine constructors retry locally
  because the VM is waiting for the client acknowledgement.
  Table and closure constructors in source and bytecode obtain stable
  C addresses before publishing their results. The client acknowledges
  each constructor locally. If it cannot allocate after one local retry,
  it releases partial reservations and reports a memory error to the VM.
  This exchange cannot enter the collector while a constructor is pending.
  C closures with upvalues reserve space for the captured slots.
  With a custom allocator, the same local retry and acknowledgement
  apply to fresh results of `string.rep`, `char`, `sub`, `reverse`, `lower`,
  `upper`, `format`, `pack`, `unpack`, `find`, `match` and `dump` in the string
  library, plus `utf8.char`, `table.concat`, `debug.traceback`, `os.date`,
  `os.getenv`, `os.tmpname`, `package.searchpath` and file searchers.
  This includes string captures after numeric results and search diagnostics
  after a nil result. A custom allocator also disables in-place loop
  transforms and direct string calls that could skip a refusal. The client
  stores completed bytes before the call succeeds. Intermediate Rust
  buffers remain independent. The same checks apply to strings returned
  by `io.read`, `file:read` and line iterators. A failed allocation stops
  a multi-format read before it consumes the next field.
  A count above the 1024-byte inline limit reserves the auxiliary box
  and its data before advancing the cursor. The client shrinks the buffer
  to the bytes read plus a terminator and transfers it to an external
  string. The [read buffer harness](../verification/host_readbox.c)
  checks the actual transfer and cleanup code for counts 1025 through
  3072, arbitrary short reads, a full handle catalog and a refusal at
  any allocation step. It assumes a reliable transport. Line and
  read-all modes reserve each additional 1024-byte block before consuming
  it. The same harness checks their first three preparations through
  a 4095-byte result, including a refusal after a partial read. For a box
  registered before the native read, it checks that the header survives
  publication or rollback with an empty payload until a later sweep.
  Registration and nested callbacks are exercised by the C tests.
  Substitutions charge for captures passed to a function or used as a
  table key and for a new result. An unchanged `string.gsub` result keeps
  its original string. `tostring` also preserves a string supplied by its
  caller or a metamethod and charges for newly rendered values. If
  conversion fails in `tostring` or `print`, a resumed thread exposes the
  arguments and any temporary metamethod result or `__name` field.
  For object labels the client formats the same address as `luaL_tolstring`.
  Long `__name` values use the formatter's scratch storage without
  requiring a userdata allocation in `luaL_tolstring`.
  The `%p` conversion in `string.format` uses the same object address as
  `lua_topointer`, including ordinary and external strings. Lua formats
  null pointers as `(null)` for this conversion. The standalone VM keeps
  opaque IDs. For tables, threads and functions, the default `tostring`
  suffix agrees with `%p` in each mode. A string `__name` stops at the
  first zero byte. A string returned by `__tostring` can contain zero
  bytes. Only the printable address returns to the worker. Avoid showing
  those diagnostic strings to untrusted audiences.
  `coroutine.wrap` returns a native closure with one mutable thread
  upvalue. A closure rebuilt from its C entry and that upvalue resumes
  the same coroutine but has independent upvalue storage. Replacing the
  thread before or after suspension redirects subsequent calls.
  A `string.gmatch` iterator exposes its source, pattern and 576-byte
  state as three upvalues on 64-bit Linux. A C closure made from that
  function and those upvalues shares the cursor. Captures are charged
  after the cursor advances. The userdata is opaque. Rust retains the
  cursor and does not interpret writes to its C storage.
  Tables returned by `os.date("*t")` and `debug.getinfo` also reserve
  client storage. C `lua_getinfo` can inspect a descriptor without a
  guest allocation. The `S` option reuses published source labels and
  writes short descriptions directly into the caller's record. Its `L` option reserves the active line table for a
  Lua function and returns nil for a C function.
  For table constructors, `table.create`, `table.pack` and explicit
  `lua_createtable` capacity hints,
  a custom allocator reserves Lua-sized hash and array
  blocks before Rust commits storage. A refusal releases partial reservations
  and raises a memory error. Successful reservations last until sweep or
  close. They consume additional memory alongside Rust storage. The default
  allocator skips these duplicate blocks. The same checks apply to the
  export tables requested by standard library openers. Checked writes
  to tables with host identities, including C raw writes, request replacement
  blocks before a rehash. The client retains the old layout until the VM
  confirms migration, and reuses an unchanged array. A refusal leaves the
  original keys and address intact. This path retries locally without
  collecting. The checks also cover library registration, rawset, table.move
  and reference slots. A final call or vararg in a table constructor can exceed the
  original array hint. The VM requests the final list size before
  storing those results. Counted loops split dense writes at the next
  allocation boundary so a refused resize preserves completed writes.
  Internal library objects and tables without host identities can still
  grow using only the Rust allocator.
  Objects without a constructor reservation can allocate on first pointer
  lookup.
  Each independent state holds `2 * LUA_MINSTACK` distinct C functions
  and as many light userdata pointers before catalog growth. Its threads
  share the same indices. The client stores initial callback addresses in
  the first 320 bytes of the main stack reservation. Even a reset retains
  416 bytes. Lookups use the current stack address after a resize.
  Pushing a known address reuses its handle.
  Handles and copied bytes cross the channel. Returned strings retain
  stable storage while live. Converting a numeric C upvalue through
  `lua_tolstring` restores the number on allocation failure. On success
  a finalizer can inspect and replace the converted string. The API
  reads the slot again after collection to return its current pointer
  and length. After sweep the next response frees discarded
  userdata, external strings and exported ordinary strings without remaining
  VM references. Repeated reads of an exported string reuse its pointer
  without asking the client allocator for memory. Equal ordinary strings
  of up to 40 bytes share an export. Longer strings use allocation identity.
  An ordinary empty string has a 25-byte allocation with a stable
  identity across table resizes. An external empty string keeps its
  own handle. Both can be reclaimed when unreachable.
  Each new short export checks the intern table's load. Doubling
  or halving the pointer array preserves string addresses, including
  after a refused resize. Direct full collections and completed C steps
  check for shrinkage. Resizes are reflected on the next host request.
  Guest-only strings without client copies do not advance this counter.
  Zero-terminated pushes and field/global names share a per-state 53-row,
  two-entry cache. Explicit-length pushes bypass it. Collection clears
  entries whose only owner is the cache. For `lua_concat`, an ordinary
  empty string preserves the opposite string's address, while an external
  empty string participates in copying. Both interpreter paths and the C
  API request custom-allocator storage for fresh concatenation results
  before returning. Both guest execution paths and the C API group
  adjacent strings and numbers into one result allocation, preserving
  empty-string shortcuts at the right edge. Numeric operands request
  their own interned strings in right-to-left order. Concatenating zero
  operands also checks the allocator for the ordinary empty string.
  The same check applies to `luaL_where` and `luaL_traceback`. For threads
  of one state the traceback moves to the caller before this check, so a
  refused allocation raises on the caller and preserves the inspected stack.
  For independent states the caller's buffer receives the trace directly.
  The inspected state does not need to allocate a C string. Traces
  longer than the inline buffer reserve closeable userdata on the
  caller, including when both threads share one state.
  The guest memory count includes ordinary exports until sweep. For
  example, two equal 40-byte strings share one 65-byte allocation. Two
  independent 41-byte strings consume 148 bytes while both survive.
  Inserting the exported value into a preallocated table does not
  duplicate that charge.
  Short external string keys (up to 40 bytes) are copied into ordinary
  strings on insertion. Values and longer keys retain their external
  owners. The guest count includes the header, excluding client storage.
  A growing `luaL_Buffer` replaces its light-userdata placeholder with
  closeable userdata. The client resizes its bytes directly, releases them
  on unwind, or transfers them to an external string at publication.
  If the external string header cannot be allocated, the client
  releases the payload.
  Results above 1024 bytes from `string.rep`, `string.reverse`,
  `string.lower`, `string.upper` and `string.char` reserve
  a box and payload before publishing an external string. The ordinary
  buffer metatable is visible at `_UBOX*` in the registry. If the
  final shrink fails during a resume, the box retains its original
  payload until reset or close. A protected call closes it on unwind.
  If promotion fails inside `utf8.char`, the character crossing the
  inline limit stays on the stack. A later failure during publication
  leaves the box without that character.
  For `table.concat`, an element that crosses the limit similarly
  stays on the stack. A separator crossing the limit leaves no element.
  For changed `string.gsub` results, a position capture or a value
  returned by a replacement table or function can occupy that slot.
  Literal template bytes are copied directly without an operand.
  A malformed substitution or an invalid replacement value closes a
  promoted buffer containing the bytes appended before the error.
  When no replacement changes the subject, `string.gsub` returns the
  current first argument, normally the original string. A callback can
  change this argument or the next replacement via `debug.setlocal`.
  The client reserves a large temporary buffer for
  the scanned prefix without shrinking it or allocating a new string.
  Before entering a replacement callback with a promoted prefix, the
  worker reserves the box and exposes its editable stack slot. The same
  userdata survives growth and nested replacements. An unchanged result
  or thrown value leaves the scanned bytes available to its closer.
  A limit or anchor may shorten this prefix. A promoted buffer runs
  the registered `__close` method before returning. For an unchanged
  subject the box still owns the scanned bytes. After publication of
  a new string the box is empty. A replacement closer can raise an
  error or delegate to the original method in either case. The closer
  can edit both pending results for an unchanged substitution. For a
  changed substitution only the new string is present until close ends.
  If `string.pack` rejects a field after emitting more than 1024 bytes,
  the partial buffer holds the prior bytes. A protected failure closes
  it immediately. An unprotected failed resume keeps its editable slot
  until reset or close. A throwing `__tostring` is evaluated once and
  keeps the original error value unless a closer replaces it.
  During conversion, `debug.getlocal` can inspect the current placeholder
  or buffer. Changing that slot redirects the closer. Nested formatters
  retain separate storage handles, including across collections. Each
  conversion reads the current argument, including a replacement made
  with `debug.setlocal` by an earlier `__tostring`.
  `table.concat`, `utf8.char`, `string.dump`, template-only `string.gsub` and
  `string.pack` use one reservation based on the final byte count.
  `os.date` also accounts for its last 250-byte conversion window.
  Lua can grow these buffers in several stages, so the size and timing
  of allocator calls can differ.
  `string.format` reserves 120 bytes before checking each conversion
  and 418 before validating `%f` modifiers. Quoted strings grow the
  buffer in stages as escapes accumulate. For nil and booleans, `%q`
  uses `luaL_tolstring` semantics, including any `__tostring` method,
  and appends the entire result verbatim. Numbers and strings bypass
  that method for `%q`. The worker roots the box across callbacks.
  The client keeps the active handles in call order outside
  the payload and verifies the innermost handle on growth and release.
  Conversion errors leave registered bytes for the closer. Publication
  resizes to the actual length plus a terminator, including a one-byte
  growth when the result filled the buffer exactly. The
  dump writer records the first index of each distinct saved string
  in its scratch table. If publication fails, the table is visible
  below the buffer on the failed thread.
  Finalizers may resurrect objects. Deleted table keys may keep bytes alive
  until compaction. Dump buffers are released after the writer returns
  or raises an error. Keep a Lua reference to every coroutine in use.
  A raw C pointer is not a GC root. Unreachable coroutines release their
  C handles and suspended continuations on sweep. Debug metadata may
  remain until close. The C allocator does not bound total process memory.
* A new C state starts in incremental mode. Explicit incremental steps
  account for byte requests between atomic marking and sweep. A zero or
  negative signed request forces work. The user stop flag survives a step.
  Explicit C steps seed primitive metatables in Lua tag order, then
  process the gray list in reverse discovery order. This visits the
  metatables, registry and their reachable objects before
  the main thread and its stack. The work queue charges table capacity
  once per identity, including cycles. The comparison client checks
  repeated cycles, array reservations, global and stack roots, and the
  20-object sweep boundary. Reachability still uses an atomic trace.
  Ordinary objects, registered finalizers and pending finalizers each
  occupy a separate sweep list. Each callback costs ten work units.
  If a callback exhausts the budget, the transition to pause waits
  for another step. A failed stack reservation leaves the callbacks
  pending for another collection.
  On entry to sweep the VM releases the dead suffix of recorded table
  and userdata allocations. Interleaved allocations of other object
  types can affect where Lua finds the first live object.
  Sweep estimates deduplicate short strings by content and long shared
  strings by allocation. Userdata with no user slots marks its metatable
  immediately. Other userdata costs one unit plus its declared slot count,
  including nil slots. A C closure charges for all upvalues and traces
  their contents in order. A light C function has no sweep entry.
  A new child thread charges its visible stack and private function
  position. Loading a Lua closure adds its prototype tree and upvalue
  cells. The first sweep after a successful text load also accounts for
  the scanner anchor and one constant cache per parsed function.
  Closures instantiated from the same nested function share a prototype
  charge. Separate loads of identical code have distinct prototypes.
  The LP64 count includes each distinct prototype header and its arrays.
  In fixed mode the instruction and line vectors are charged to the caller.
  See [closure memory reports](porting.md#closure-memory-reports) for
  the limits of the source estimate.
  Strings fixed at state initialization do not consume ordinary sweep
  slots. Suspended frames and external strings can still affect timing.
  Mutations between steps, weak keys, function captures, allocation
  charges and finalizers can also change cycle lengths.
* Respect stack preconditions and the one-million-slot ceiling.
  On Linux, `string.byte`, `utf8.codepoint` and `table.unpack` reserve
  result slots before decoding or reading elements. UTF-8 uses the byte
  count of the requested interval as an upper bound. A refused growth
  raises the library's runtime error and leaves the arguments visible.
  `lua_checkstack` reserves Rust slots and counts the private function
  position. On LP64 the guest count includes 216 bytes per child state
  and 16 bytes per stack slot including five extra slots. Explicit growth
  and reset update this count only after successful allocation.
  Direct calls account for the caller prefix and function position.
  Ordinary native callbacks reuse 64-byte call records per thread.
  With a custom allocator, Lua and library functions acquire a record
  too. The worker requests missing records before a library function
  runs and before the next guest allocation or callback.
  A suspended C continuation keeps its record until resumption or
  cancellation. The record stores the continuation in the space used
  for the return header on ordinary calls. A callback can therefore
  yield after its allocator starts refusing new allocations. Host
  boundaries without a call record still use a separate allocation.
  A plain yield also keeps its record. The worker releases it after
  the return and any suspended closing calls complete, or at reset.
  It forwards only the new resume arguments without invoking a
  synthetic C continuation.
  Explicit closes, stack shrinking and synchronous C returns expose
  the original stack to each close method. A later closing slot can
  replace an earlier one through the debug API before it closes. The
  return transfer reads the edited suffix after the last close.
  When an implicit close yields, its caller slots stay editable across
  suspension. After a plain yield, the resume arguments occupy the
  return slots following the saved prefix.
  A failed callback reports whether it owned a call record. When the
  worker defers that frame for an unprotected failure, the client keeps
  its record until reset. A protected caller can reuse the record once
  it has caught the error.
  An explicit full collection visits each surviving thread, keeps
  its first unused record and frees every second unused record.
  A protected error applies this same reduction to the current
  thread before returning from `lua_pcall` or invoking its recovery
  continuation. Successful and yielding calls keep the spare records.
  When an explicit C collection reaches pending finalizers, the client
  first shrinks unused main-stack space from earlier callbacks, then
  reserves two spare call records and at least 40 free stack slots.
  A finalizer therefore observes the reduced size even in the first cycle.
  Failure defers the batch and preserves successful allocations. The
  allocator test refuses each of the three allocations in turn and
  checks the next two collections. Pending objects are marked before
  the next separation. Both collection and shutdown process older
  batches first, newest registration first within a batch. The order
  test defers three pairs and then adds a seventh object.
  A Lua `collectgarbage` call running on the thread of an active C API
  call also reserves the finalizer records and stack before dispatch.
  The allocator test refuses this stack growth and checks that the next
  collection runs the deferred finalizer exactly once. A C
  `lua_newuserdatauv`, `lua_createtable`, string pushes and numeric
  `lua_tolstring` conversions also check whether an automatic step is due
  after rooting the result. Tables wait for the C identity and initial
  capacity. Copied strings wait until the client allocator has published
  the returned bytes. An external string charges only its header.
  When numeric conversion fails after the allocation retry, the
  original numeric slot is restored before raising the memory error.
  The comparison covers successful allocation, a transient refusal and
  permanent refusal for both number kinds and owned and borrowed strings.
  A finalizer can reenter C on these paths without recursively collecting.
  During an explicit collection or step and during automatic allocation
  checks, a finalizer can inspect and edit the calling C frame through
  the debug API. Its edits survive the return to that frame. The tests
  distinguish preallocation slots from a newly published result.
  The checkpoints for `lua_newthread` and `lua_load` run before creating a
  child or opening the parser. The comparison observes finalizer order
  before both the Lua reader and parser-anchor allocation, including
  when the allocator refuses the new thread or anchor. Nonempty
  concatenations and C closures with upvalues check GC after producing
  their results. C closure creation reserves its backing memory before
  consuming upvalues, so a refusal leaves the original slots intact.
  C concatenation updates numeric operands from right to left as their
  conversions succeed. If a later allocation fails, the failed frame
  retains those converted slots, the untouched operands and its prefix.
  A concatenation metamethod can inspect and edit the caller's live
  temporaries across a nested GC or finalizer. The comparison checks
  those edits on return and error, and distinguishes ordinary empty
  strings from borrowed and owned external empties.
  Length and arithmetic callbacks share this view. Unary arithmetic
  also exposes the duplicate operand that Lua pushes before dispatch.
  Comparison callbacks keep both operands on the stack and return a
  separate truth value. During indexed access, integer keys occupy no
  temporary slot. A field setter keeps its value below the string key,
  while a table setter keeps the key below the value. The tests edit
  a prefix slot, run a nested finalizer and check both return and error.
  The format APIs run the checkpoint after releasing
  their temporary buffer. In the allocation-refusal comparison,
  `lua_pushvfstring` returns NULL and `lua_pushfstring` raises a memory
  error. A refused temporary buffer can still allow the variadic-list
  API's checkpoint to dispatch finalizers. When publication of the
  result is refused, the next collection runs the finalizer. Shutdown
  has a separate entry point.
  A direct call on a child selects its callback pointer, running thread
  and debug state, and restores the caller on success or error.
  During the call, the child can read and write the parent's C stack
  and upvalue cells. Caller values remain in the thread root set across
  nested collections. Tests include edits followed by a child error. The test compares six nested
  callbacks and four collections with the reference. Hook dispatch,
  suspended continuations and Lua frames have separate representations.
  After a callback grows the stack, an explicit full collection on the
  main base frame can release the excess. The host retains earlier
  base-frame reservations and retries a refused shrink on the next cycle.
  The allocator reserves the initial stack before publication
  and resizes it on explicit growth or thread reset. Stack reallocations
  never trigger an emergency collection. A refused shrink preserves the
  previous capacity until another reset, sweep or close. This does not account
  for hidden frames on the Rust stack. Unprotected
  errors invoke the panic function and abort if it returns. A protected
  callback can return `LUA_ERRMEM` after the client allocator refuses
  a request. A failed `lua_resume` retains that status through
  `lua_status` and `lua_closethread`. In a chain of direct C callbacks
  made with `lua_call`, the innermost failed frame remains below the
  error object. For a runtime error, clearing the entire frame before
  reset exposes the failed function as the error object.
  Failed arithmetic, indexing and call instructions can expose the
  register frame and an operand description below the error.
  C arithmetic, concatenation and table operations retain the failing
  operands until the operation succeeds. Integer-key access passes the
  key separately, without adding it to the visible stack. An unprotected
  C metamethod exposes its own failed frame and keeps its pending close
  methods until reset.
  Reset also honors slots marked with `lua_toclose` on the base stack
  before a thread starts. They close after pending callback slots,
  including on a self-close, and can replace the error.
  Once the close methods finish, self-close and the Lua library's
  `coroutine.close` reset the same C backing stack as `lua_closethread`.
  A refused shrink keeps the previous allocation and capacity. The
  private self-close signal incurs no guest diagnostic allocation.
  A failed `error` or `assert` retains the thrown value, plus the
  original text when Lua adds a source location.
  Pending closers in those frames run on reset and
  can replace the original error and its status.
  When a C callback closes its own coroutine, nested protected C calls
  unwind without returning. The first close method receives one argument.
  A close error reaches the remaining methods and is visible both at the
  reset base and as the error result of `lua_resume`.
  A main thread entered by `lua_resume` can yield, and its base remains
  yieldable after resume or reset. Its hooks stay installed, and failed
  frames remain available to `lua_getstack` until reset.
  When a child queries its caller with `lua_isyieldable`, it sees the
  enclosing `lua_call` boundary even after a previous resume or reset.
  `lua_close` unwinds pending main-thread
  close methods with an initially clean status, leaving child threads alone.
  The initial function of a Lua-created coroutine is visible to C. Lua
  can resume a thread prepared by C, including a caller prefix below the
  function. `coroutine.status` accounts for an empty or refilled base
  stack and for inactive main threads.
  With a custom allocator, opening libraries registers module and field
  names for reuse. Type names, coroutine status and locale results request
  string storage only when their interned text is missing.
  A fresh VM diagnostic also requests string storage when a custom
  allocator is installed. If that request fails, the memory error bypasses
  the message handler and replaces the missing diagnostic.
  For `error` and `assert`, the default message, source location,
  concatenated text and nil replacement are separate allocation points.
  A failed resume exposes only those temporaries already constructed.
  Argument errors in base, coroutine, table, math, string and UTF-8
  functions can leave a type description, a module lookup when the
  name is unknown, and a caller location. If the diagnostic formatter
  returns NULL, concatenation uses the two remaining operands.
  A number used for a string field
  in `string.pack` changes to a string only after conversion succeeds.
  `string.unpack` and `utf8.codepoint` retain results decoded before
  a later field or character fails. Failed calls to `math.random`
  consume the initial draw even if allocating the diagnostic fails.
  Rejected explicit seeds leave the stream unchanged.
  When `math.min` or `math.max` calls `__lt`, the caller's C temporaries
  are writable. Each later pair reads the current arguments and the
  selected slot supplies the result. A native comparison has no Lua
  instruction naming the metamethod. A direct C comparator that throws
  on an unprotected resume keeps its operands and pending close slots.
  If a later pair has incompatible primitive types, the ordering
  function owns the error and exposes the edited arguments.
  A `coroutine.wrap` closure keeps the original error below the result
  of closing the child. It reserves the location and decorated message
  separately and skips decoration for memory errors from either stage.
  A non-callable resume target leaves the base prefix, attempted function,
  implicit receivers, arguments and diagnostic on the failed thread.
  Refused resume attempts leave the result count untouched. If the
  allocator denies a fresh refusal message, both `lua_resume` and
  `coroutine.resume` raise in the caller. An inactive target resets
  before the throw and keeps the final error from its close methods. A memory error inside the body
  instead returns the usual false and error object.
  During synchronous `lua_call` and `lua_pcall`, the callee can edit
  the calling C frame through the debug API. The caller retains these
  changes on return or protected failure. A handler in the caller prefix
  follows its absolute stack position, so replacing the selected slot
  takes effect even if a second slot held the same function.
  For `lua_pcallk`, replacing the handler also takes effect while the
  protected call is suspended. The collector follows the current slot
  contents during callbacks, so replacing the last reference can release
  an external string or finalize a table before the callback returns.
  This includes popped arguments and edits made from a callback on
  another thread. A second reference in a stack slot or the registry
  still keeps the object alive.
  When a direct C callback yields or fails, its stack slots are visible
  through the thread and debug APIs. An edited to-be-closed slot uses
  its replacement value on resume or reset. On that exposed frame,
  `lua_settop`, `lua_toclose` and `lua_closeslot` update which slots
  remain to be closed. While a callee is suspended, debug local reads
  and writes to the saved `lua_callk` or `lua_pcallk` caller reach the
  slots that its continuation will receive. The caller's prefix stays rooted
  until it reappears on return or the thread is closed.
  During a yieldable call the active and parked debugger views share
  the same cells. The parked stack retains slot positions without a
  second copy of the old external string. Replacing its last reference
  allows the next collection to release it before resumption.
  On resume the continuation takes ownership of its arguments, saved
  prefix and results. Popping one of these values can release its last
  reference before the continuation returns.
  Transport failure and process-wide exhaustion can still
  abort the process. The adapter distinguishes the interned memory-error
  message passed to `lua_error` from an external string with the same bytes.
  See [formatting under allocation failure](porting.md#formatting-under-allocation-failure)
  for the pinned behavior of `lua_pushvfstring`.
* Symbol and binary compatibility do not establish identical diagnostics,
  GC counts, exact stack frames, allocation behavior or finalization time.
  Validate the application with the intended host. The synchronous calls
  add overhead. Rust applications can use [direct embedding](embedding.md).
