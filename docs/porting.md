# Lua 5.5.1 port status

Use trusted inputs only. This map tracks responsibilities
in the [upstream sources](https://github.com/lua/lua/tree/v5.5.1) and the Rust
implementation. A mapped file does not imply behavioral equivalence. The table below lists evidence and remaining differences for M1–M6.

Text chunks flow through `lexer`, `compiler` and `codegen`, which lowers the
syntax tree to register instructions for `bytevm`. The separate `lunoxc` path
serializes the same lowered form with `chunk`. Binary chunks also run in
`bytevm`. Test text and binary chunks separately, since their debug metadata
and ownership differ.

For source text, use `codegen::compile_chunk` to retain the parser's lexical
checks. The lower-level `codegen::generate` accepts a `Block` directly and
is not a verifier for hand-built or modified ASTs. The emitter independently
rejects a goto that would enter a local in the declaring block, even when the
jumping child has enough live registers to reach that local's slot.

## Source map

| Lua 5.5.1 | Lunox under `src/` | Current approach |
| --- | --- | --- |
| `lobject.c`, `lstate.c`, `ltable.c`, `lstring.c` | `vm.rs`, `storage.rs`, `ops.rs` | Rust enum values, byte strings, dense arrays and sparse hash indexes and VM-local IDs |
| `llex.c`, `lctype.c`, `lparser.c` | `lexer.rs`, `compiler.rs` | Byte lexer, lexical binding checks and expression tree |
| `lcode.c`, `lopcodes.h` | `codegen.rs`, `opcode.rs` | Register allocation, jump patching, opcode fields |
| `ldump.c`, `lundump.c`, `lzio.c` | `chunk.rs`, `validate.rs` | Buffered binary codec for little-endian instructions, i64 and f64, plus prototype checks |
| `lvm.c`, `ldo.c`, `lfunc.c`, `ltm.c` | `bytevm.rs`, `vm.rs`, `ops.rs`, `meta.rs`, `diagnostics.rs` | Register execution, calls, shared closure bindings and table metatables |
| `lgc.c`, `lmem.c` | `gc.rs`, `vm.rs` | Root tracing, incremental sweep, tenuring and table finalizers |
| `lapi.c`, `lauxlib.c`, `linit.c`, `lbaselib.c` | `lib.rs`, `vm.rs`, `host_api.rs`, `stdlib.rs` | Rust embedding, library registration and base functions |
| `ltablib.c`, `lmathlib.c`, `lutf8lib.c` | `table.rs`, `stdlib.rs`, `random.rs` | Sequence operations, numbers, random generator and UTF-8 |
| `lstrlib.c` | `stdlib.rs`, `format.rs`, `pack.rs`, `pattern.rs` | Byte-string operations, formatting, packing and patterns |
| `lcorolib.c`, `ldblib.c` | `coroutine.rs`, `debug.rs` | Suspended register frames, hooks and function inspection |
| `liolib.c`, `loslib.c`, `loadlib.c` | `reader.rs`, `writer.rs`, `files.rs`, `io.rs`, `os.rs`, `package.rs` | Explicit host capabilities, portable calendar and Lua searchers |
| `ltests.c` | `inspection.rs`, `test_api.rs`, `test_stack.rs`, `test_hooks.rs`, `test_stats.rs`, `test_memory.rs` | Trusted diagnostic library for internal programs, closures, fault injection, userdata, hooks and state isolation |
| `lua.c`, `luac.c` | `main.rs`, `bin/lunoxc.rs` | Interpreter, interactive input, single-chunk compiler and listing |

## Compatibility evidence and residual differences

| ID | Implementation and limitations | Checks for each candidate |
| --- | --- | --- |
| M1-01 | `tests/identity.rs` covers file userdata, closures, threads and byte strings, including weak roots across collection. Numeric IDs are local to one VM. | Identity, GC lifetime and cross-VM isolation tests for each value type. |
| M1-02 | Array growth and hash iteration can differ from Lua. `tests/lua/table-border.lua` covers array hints and contiguous hash tails. `tests/lua/numeric-edges.lua` exercises mixed comparisons. The property runner also compares binary64 encodings for hexadecimal input. | Compare table borders, integer/float keys, conversions and boundary arithmetic. Do not require a specific `next` order. |
| M2-01 | The official goto and locals tests cover labels, jumps and scope exits. `tests/lua/xpcall-close.lua` checks handler ordering. The parser limits nesting and expression chains. | Positive and negative grammar cases, scope-exit tests and upstream limit comparisons. |
| M2-02 | Prototype tests exercise debug records and stripped chunks. Compiler register requirements and instruction counts can differ. | Run emitted chunks in Lua and Lunox, inspect debug lines and upvalues with upstream `luac`. |
| M3-01 | Opcode probes and the differential corpus exercise dispatch, closing and tail calls. They cannot establish equivalence for all instruction sequences. | Per-opcode execution tests covering normal and error paths, plus deep tail recursion and close ordering. |
| M3-02 | The validator checks register ranges, open result lists, paired instructions, loop back edges and variadic frame layouts. It does not track register initialization across all paths. | Check instruction boundaries, register ranges, control flow and nested function metadata before execution. |
| M4-01 | Marking remains atomic. Minor cycles conservatively rescan tenured objects. Exported objects stay pinned until the host clears all exports or destroys the VM. Memory counts are approximate. | Run upstream GC tests with collection during calls and verify reachability across suspended frames. |
| M4-02 | Coroutines use resumable register frames. Non-yieldable host boundaries reject suspension. Hook counts can differ with the generated instruction sequence. See `scripts/hooks.py` for comparable traces. | Compare yield, resume, protected-call errors and traceback behavior across both execution paths. |
| M5-01 | `scripts/cli_cases.py` exercises standalone options, startup variables, errors and interactive behavior. Diagnostic wording, locales and signals remain platform dependent. An optional subprocess hosts native modules. The [C client](c-host.md) exposes all public symbols in-process with a dedicated VM thread and documented behavioral limits. | Inventory base, package, I/O, OS, debug and coroutine APIs. Test script arguments, diagnostics and CLI exit codes. Track C-specific cases separately. |
| M6-01 | The curated differential corpus and binary round trips cover selected cases. No complete upstream pass is claimed. | Record results for every basic, complete and internal upstream test. Identify required C helpers, Rust equivalents and justified exclusions. |

### Callback depth and protected errors

The differential corpus exercises direct recursion in sort and math
comparisons, protected recursion inside library callbacks, and a blocked
yield caught by the innermost protection boundary. The iterator and library
error cases edit native slots, collect during the handler, and check that
weak references clear after recovery. In a nested `__pairs` and
`ipairs` iterator failure, both native frames retain edited slots during
the handler and their overwritten extra arguments can already be
collected. The depth probe sees 194 recursive protected calls in the
iterator callback and 193 in the handler, both reduced by one after a
coroutine resume. The differential case also runs from stripped bytecode.
For table sequence metamethods,
the resumed `xpcall` handler observes the failing native call depth
while the table function's frame is still visible. The admission model in
`verification/handler_frames.rs` checks the saved runner flag and result
propagation. Physical worker stack usage and arbitrary combinations of
nested callbacks remain open.

In a generic `for` loop, the caller retains the generator, state and
closing value while the iterator runs. The differential corpus checks that
the old control value becomes collectible when the Lua iterator edits its
argument, including a callable generator and a suspended iterator. Previous
extra results also become collectible before the next iterator returns.
The source compiler still keeps loop-variable names active at `TFORCALL`,
so `debug.getlocal` can expose a loop-variable slot during the iterator call.

In a resumed coroutine, recovery from recursive `pcall` overflow within
`__pairs` restores the resumer's native depth. If the method then throws,
the outer `xpcall` handler can enter 195 recursive protected calls, or
193 when the method throws before an inner recovery. When recursive
`__pairs` calls themselves overflow, the handler can enter 18 more
`pcall` calls before receiving `error in error handling`. This holds in
both the main thread and a coroutine.
If `__pairs` enables a return hook after editing its caller's native
arguments, the hook sees the edited arguments followed by exactly four
results. The differential fixture checks the transfer offsets and edits,
including an edit made by the resumer while the coroutine is suspended.
An `xpcall` that reaches the native depth limit runs its message handler
before returning the overflow, even though its target never started.

Standalone `string.gsub` keeps pending function and table replacements
in the register dispatch loop. In the recursive replacement test,
`pcall` catches `C stack overflow` after 196 replacements on the main
thread and after 195 in a coroutine, matching Lua 5.5.1. The test also
checks editable substitution slots and closing order after a failure 96
callbacks deep. Other synchronous library callbacks can still reach
the interpreter recursion limit before consuming their Lua native budget.
The standalone `ipairsaux` iterator parks its `__index` call in the
same dispatch loop as substitution. Direct iterator recursion, iterator
recursion through a table's `__call`, and chains alternating with
`string.gsub` in either entry order reach 196 callbacks on the main
thread and 195 in a resumed coroutine. The pending lookup owns the
editable arguments and incremented index. A successful return uses the
edited index and the first lookup result. A nil lookup result
leaves the index visible to the return hook. A hook installed by the
lookup also sees the edited arguments below the result and can clear
their only references before collecting. The C host and the test API
still use their synchronous callback path.

Standalone `math.min` and `math.max` hold the winning index and editable
argument slots in the same loop while `__lt` runs. Direct recursion,
callable comparison methods, callable extrema and chains alternating with
`string.gsub` in either order reach 196 callbacks on the main thread and 195
after resuming a coroutine. A comparison releases its native level before
the scan continues. The C host and test API use the synchronous path.

The mixed-callback regression exercises both entry orders for
`ipairsaux`, `table.sort`, `table.concat` and `math.min`, on the main
thread and after a yield and resume. At callback depths 1, 2, 11 and 12
and at depth 96 for `ipairsaux` and `math.min`, an error reaches the handler before any
closer runs. All pending close targets survive collection in the
handler and receive the transformed error in reverse activation order.
The targets become collectible afterwards.

In `table.concat`, the first sequence callback moves argument roots into
the editable native slots. The differential test replaces an extra
argument from `__len` or `__index`, collects the original during the
callback, and checks that the replacement survives through later lookups
and becomes collectible after return. Alternating substitution with
`table.sort`, `table.concat` or `math.min` can still reach the interpreter
limit before consuming the Lua native budget.

In `table.insert`, the length callback can overwrite a temporary table
argument and collect the original. The value installed by the shifting
write stays live through a protected error handler. The main thread and a
resumed coroutine recover the prior native depth after the error.

A yieldable `xpcall` in a resumed coroutine runs its message handler
while a synchronous library callback's failing frames are live. Pending
close targets then return to the coroutine recovery loop. The resumed
library close regression checks that a nested protected error in a
closer resets the native depth before the closer rethrows. It also
checks a closer that yields, ordered error replacement, and collection
of the close targets after recovery.

A `coroutine.resume` or wrapper call made by a coroutine body runs from heap
frames and reaches Lua's levels. It still takes a Rust level under the C
host, under the test API, through `__call`, and from a synchronous library
callback: under the C host a coroutine that resumes a new coroutine from its
body stops after 62 levels, where Lua permits 198. A close method that closes
another coroutine from inside a reset stops after 28 levels, where Lua
permits 196.

The interpreter limit is 64 Rust levels. A recursive resume takes one, a
nested close two. On macOS arm64 a level takes 29.2 KiB of stack in a debug
build and 5.5 KiB in release for a resume, and 35.5 and 8.4 KiB per closed
coroutine. Reaching Lua's levels would take 6.8 MiB (close) in debug and
1.6 MiB in release. The library runs on the embedder's thread, whose stack
size it cannot learn (a Rust thread has 2 MiB by default, and 64 debug
levels already span 1.8 MiB), so the limit stays. Matching a nested close
needs the reset loop, a Rust loop that calls its close methods, to become a
resumable state like the run loop's.

A reset (`coroutine.close`, `lua_closethread`, a self-close or a failed
wrapper) calls its close methods one native level above its caller, as
`reset-close-depth.lua` and `c-host/boundaries.c` compare, including the
close lists of C functions parked by a yield or `lua_callk`.

Native calls fail at level 200 and at 220 or higher; message handlers
can use levels 201 through 219. `handler-reserve.lua` compares the call
counts and failure messages with Lua, including the `__index` chain in a
handler entered 196 `pcall` deep (17 calls; previously none in Lunox).

A close list of a parked C function that recovery runs after a resume leaves
one level more than in Lua (195 against 194 from the top).

A coroutine that fails without a recovery point keeps its frames, including
those inside a synchronous library callback such as a `require` loader, a
`table.sort` comparator, a `string.gsub` function or `__tostring`.
`debug.traceback(co)` lists them, and their `<close>` variables run only at
`coroutine.close`, in both source and register execution. Unnamed register
slots can read as nil where Lua still holds the value of a finished call.

In C-host, load `local f=false; return f(21,nil,98)` onto a new thread,
then have the custom allocator refuse all `LUA_TSTRING` requests before
calling `lua_resume`. Both VMs return `LUA_ERRMEM`. Pinned Lua 5.5.1
leaves six slots on the stopped thread; Lunox leaves seven, with an
additional string slot before the final error object.

When a failed `table.sort` comparator has two Lua <close> locals in
one frame, that frame can keep the newer target alive during the older
target's closer. Lua 5.5.1 can collect the newer target at that point.

Text readers for `load` and `lua_load` run when the parser needs their next
byte, at the native depth of its active frames. `load-reader-order.lua` and
`compare.c` compare reader calls, errors and that depth with Lua 5.5.1.
Readers that recursively enter `load` can still reach the interpreter
recursion limit first. In standalone Lunox, a recursion from the refill
after `return ` stops after 25 loads, where Lua permits 99. More active
parser levels lower this limit, since they share the same Rust stack.
With a custom allocator, the guest text parser grows its scanner anchor
from one hash node to two before asking the reader for more input.
The loader matrix checks the 48-byte reservation and emergency GC before
retry against Lua 5.5.1. A permanent refusal returns nil and `not enough
memory` before the next reader call. The main constant cache also reserves
its 48-byte table header before the scanner grows. The quota fixture checks
permanent refusal, a successful retry after emergency reclamation, and release
after loading. Later scanner growth and the constant caches for child
prototypes still lack matching reservations.

The first instruction, line-info and 64-byte `_ENV` descriptor
allocations match for both source reader entry points. The focused
matrix verifies that emergency GC reclaims a reader's temporary
userdata before retry and that hard refusal prevents further refills. The guest source
reader trace matches through the first token's scanner-anchor growth.
For the short C source reader fixture, all 24 requests match on the
successful load. Hard refusals at requests 21 through 24 compare the
final code, line-info and `_ENV` descriptor reallocations and allocation
of the 40-byte closed environment cell. The quota fixture verifies
reclamation of userdata dropped at EOF before retrying each request.
The C reservation follows the loaded closure's lifetime. Matching cell
ownership after upvalue joins and modeling cells for guest and binary
loads remain open. General instruction-vector growth during parsing and its final
reallocations remain open for C and guest loaders. Empty variadic child
functions match the final instruction and line-info reallocations in C
and guest source loads. A single-line variadic child with only a return
of two small integers also matches both growths for the implicit return
and both final reallocations. The same case matches at EOF for the main
prototype. The quota tests cover contiguous and streamed inputs,
allocation timing, retry after emergency collection and ownership after
success or permanent refusal.

With a custom allocator, C text loads use the cache as a key and value in
the scanner anchor. A reader that keeps the anchor can inspect the cache
during a refill and after a syntax error. A successful parse removes the
cache entry even when the reader keeps the anchor alive. The individual
cached constants remain outside this model.
The loader matrix compares allocator refusal while scanning quoted strings,
long string bodies and long comment delimiters in contiguous and split C
and guest loads. A quoted-string case triggers growth while temporarily
saving a hexadecimal escape and again while saving the closing quote.

The loader matrix also checks emergency reclamation on the guest text
parser's main `_ENV` descriptor shrink from 64 to 16 bytes. With automatic
GC stopped, the EOF reader drops an unfinalizable userdata. Both Lua
5.5.1 and Lunox free it between the first refusal and the retry, for a
successful retry and a second refusal. The same test also drops an empty
table in the EOF reader and checks its allocator release before the retry.
The worker delivers swept identities and userdata disposals at that point.
Reclaimed string copies and thread allocations still follow the ordinary
release boundary.
A return hook that observes the `debug.sethook` call installing it sees
one temporary table there, where Lua shows the arguments and two tables.
In the C host, a C function called from Lua code keeps its arguments
reachable through the caller's registers until it returns, even after it
removes them from its stack. Lua can collect them during the call.
Tracebacks now render `(...tail calls...)` for a live or directly captured
frame with the tail flag. Reconstructed failed frames do not retain that flag.

The standalone CLI exposes a failed frame's register bank, not Lua's
reused physical call window or the temporary strings pushed while
constructing the error. For example, this reproduces the difference
without a native tail call:

```lua
local function guard(n)
  local g = setmetatable({n = n}, {__close = function() end})
  return g
end
local function dive(n)
  local g <close> = guard(n, 37)
  if n == 0 then local x = {}; return x + 1 end
  local x = dive(n - 1)
  return x
end
local co = coroutine.create(dive)
assert(not coroutine.resume(co, 1))
local _, guard_at_error = debug.getlocal(co, 0, 2)
for slot = 4, 6 do
  local _, value = debug.getlocal(co, 0, slot)
  print(slot, type(value), rawequal(value, guard_at_error))
end
```

Lua 5.5.1 shows the same guard table in slot 4 and strings in slots 5
and 6. Lunox leaves the old argument `37` in slot 4 and exposes no slots
5 or 6. The named guard and the arithmetic error agree. This is separate
from storing a successful native tail reply at its actual destination.

The plain Cargo binary reports a write to a closed pipe and exits with
status 1, where `lua.c` ends by SIGPIPE. The binary from
`scripts/linux-dynamic.sh` follows `lua.c`. Both exit with status 1 when the
last flush of standard output fails, which `lua.c` ignores.
The standalone Rust `lexer::lex` API rejects unrecognized bytes directly.

An oversized numeric `for` reports a generic bytecode index error instead
of the parser span diagnostic. Reproduction for the lowering lane:

```lua
local _, message = load("local x=0; for i=1,1 do " .. ("x=x+1;"):rep(65536) .. " end", "=loop")
print(message)
```

Lua prints `loop:1: control structure too long near 'end'`; Lunox prints
`bytecode index out of range`. `numeric_loop` in `src/kernels/statement.rs`
propagates the failed 17-bit encoding without the parser location.

Two diagnostic differences to reproduce in the lowering lane:

- `debug.getinfo(assert(load("return function(a, ...)\n\nreturn a end")), "L").activelines[1]`
  is nil in Lua and true in Lunox. Both have line 3; `luac -l` shows
  `CLOSURE` at line 3 in Lua and line 1 in Lunox.
- `print(pcall(assert(load("local q = ''; return (false or q)()", "=name"))))`
  reports `name:1: attempt to call a string value` in both, but only
  Lua appends ` (local 'q')`. Lua folds the left operand away, leaving
  an unconditional `MOVE` from `q`. Lunox emits a `TEST` and jump past
  that move, so symbolic lookup cannot attribute the conditional write.

`luaL_dofile` on an absolute path reports errors with the file name
only, where Lua keeps the path as given. The standalone CLI also uses the
file name for a script passed with a relative directory. For example, a file
containing `for _ in error, nil, nil, {} do end` reports the same iterator
admission error in both executables, but Lua keeps the relative directory
in the diagnostic prefix.

## Reproduction and triage

Run from the repository root with Ohm, Python 3 and a C toolchain.

```sh
ohm build --locked --release
ohm build --locked --release --example roundtrip
bash scripts/reference.sh
python3 scripts/compat.py
python3 scripts/properties.py
python3 scripts/cli_cases.py
python3 scripts/hooks.py
python3 scripts/bytecode.py
python3 scripts/generated.py
python3 scripts/api_surface.py
python3 scripts/opcode_cases.py
python3 scripts/upstream.py --inventory
python3 scripts/upstream.py --compile-inventory
python3 scripts/upstream.py --large
python3 scripts/suite_matrix.py --mode dump --compare-reference closure locals
python3 scripts/upstream.py --individual math pm strings utf8 tpack literals bitwise sort
python3 scripts/upstream.py
```

The setup script verifies the source and test archive checksums. The compatibility and bytecode scripts use curated examples. Inventory
commands measure parsing and bytecode loading. The compile inventory loads
Lunox chunks in Lua and checks Lua chunks with and without debug data in
Lunox. It never executes the compiled tests. The large run executes
`big.lua` and `verybig.lua` at full size. Individual tests start fresh
VMs under portable settings. The last command runs the basic suite in order.

The API check compares direct entries and their Lua types in globals
and nine library tables under four CLI policies. The Lua 5.5.1 reference
has 153 entries including the argument table. The default CLI exposes
137, host file reads expose 146, and the virtual filesystem exposes 151
with or without host reads. The CLI intentionally omits shell execution
and pipes. The same check covers 35 nested entries in the reference
including searchers, metatables and stream methods. This measures names
and types only. The I/O and command integration tests exercise finalizer
timing, iterator reachability and exit statuses without launching a shell.
Environment initialization is opt-in. With `LUA_CPATH='prefix;;suffix'`,
`--allow-env -e 'print(package.cpath)'` expands `;;` with Lunox's empty
native search default; the reference inserts its compiled-in native paths.
Lunox accepts `-h` as a help option. Parse error wording and C stack frames visible to error-object
formatters can differ. The CLI comparison checks selected diagnostic
fragments where program names and stack frames vary.
The register boundary fixture checks the function slot, method receiver,
loop controls, local declarations and variadic frame setup. Temporaries
and compiler-specific constant folding can still affect large expressions.

Run `python3 scripts/cli_cases.py` for process-level comparisons of
argument handling, interactive prompts, warnings, diagnostics, startup
variables and exit codes. Run `python3 scripts/hooks.py` to compare hook
traces on identical C-generated chunks. Different compilers can select
different numbers of instructions from the same source.

For a raw table length, an integer `n` is a border when
`0 <= n <= math.maxinteger` and both conditions hold. Either `n == 0`
or `rawget(t, n) ~= nil`. Either `n == math.maxinteger` or
`rawget(t, n + 1) == nil`. A sequence has one border. With holes there
can be several, including a border larger than the number of live fields.
Tests for arbitrary holes should check both conditions.

The array search starts at the previous hint and examines up to four
nearby slots before a binary search. A resize resets the hint to half
the array capacity. When the array ends at a populated slot followed by
a populated hash key, the hash search uses the existing index's random
state to choose its probes. A deferred index can use the fallback. It leaves `math.random` untouched. Array
capacity, query history and random probes can change which border is
returned. If the preferred candidate fails the membership checks, the
fallback finds a hole at or below the live count plus one and bisects
toward a border. See `verification/README.md` for proof assumptions.

Calendar tables and timestamps preserve the mathematical year. On GNU
Linux, `os.date` follows glibc's signed 32-bit year for full-year and
century formatting and for ISO week calculations. Thus 2147483648 appears
as -2147483648 in `%Y`, while `%y` still gives 48. The ISO year can cross
that boundary on December 31 of the preceding year. Other targets use
the mathematical year for formatting as well.

On Linux, converting a number to text preserves the sign of a supplied
NaN. This includes numeric format arguments to `os.date`, concatenation
and the C API. The sign and payload produced by arithmetic can depend on
the processor, so the regression test supplies both signs as packed bytes.
On GNU Linux x86-64, `math.frexp` and `math.ldexp` set the quiet bit of a
signaling NaN and retain the supplied sign and payload. Other targets
keep their native floating-point behavior.

On GNU Linux, `string.format` follows glibc when rounding an alternate
`%g` or `%G` conversion changes fixed notation to scientific notation.
For example, `%#.2g` produces `1.e+02` for 99.9 and `1.0e+02` for 100.
Other targets keep the requested significant digits in both cases.

The seeded property runner adds 2,500 hexadecimal inputs to 500 general
programs by default. It compares exact packed floating-point bytes after
lexical conversion and after calling `tonumber`. Change `--seed`,
`--count` and `--hex-count` to extend the run. On the pinned amd64
reference at seed 551, `0x1.00000000000008p-1075` rounds to zero and
`0x1.00000000000018p-1023` to `0x0.8p-1022`; Lunox returns
`0x0.0000000000001p-1022` and `0x0.8000000000001p-1022`, respectively.
Both source literals and `tonumber` show the difference. The property
runner still reports it as a failure.

`python3 scripts/edge_cases.py` batches seeded library, scope and VM edge
cases in the C locale and UTC. Use `--count 1024 --batch 32` for 1,024
cases per family and `--binary` to run identical reference instructions in
both VMs (always used for hook traces). The probes compare actual local
names and transfer offsets, not raw object addresses, unspecified sort
traces, collector phase or libc's unspecified `tm` fields after a failed
`mktime`.

The opcode check compiles a large constant table, arithmetic with
metamethod fallback and a named variadic function with both compilers.
It inspects instruction tags and runs all four compiler/VM combinations.
Compiler output need not be identical. For example, Lunox uses registers
where Lua can use immediate or constant operands. A successful primitive
skips its arithmetic helper. If conversion fails, the helper can trigger
a separate count or line hook. A hook can change the operands before
metamethod lookup, including when both values become integers. Neither
engine keeps a line for every token, so line hooks can miss a line inside
a multiline expression, constructor or `elseif` condition. The differential corpus under
`tests/lua` also checks weak references across suspension, error objects
held until close, resurrection, and yielding close handlers.

`opcode_cases.py` also checks left numerals and strings against pinned
`luac`, including register fallback, an exhausted short constant pool,
and expressions based at registers 250 and 254. Lua 5.5.1 rejects 250
lexical locals at its limit of 200; the high-register cases reach those
slots with call arguments. Both compilers reject the tested expressions
that need more than 255 registers. Lunox may detect this during lowering and report
`bytecode operand overflow` rather than Lua's parser diagnostic.

A register equality comparison of distinct tables with missing
`__eq` fields uses raw identity even when the metatables are themselves
indexed by a metamethod. The comparison fixture checks that neither
raw field probe calls it. `raw_eq_on_method_miss` connects this path
to the paired branch and checks that it preserves the native charge.

For comparisons with an indexed left operand, a small right numeral stays
in the comparison instruction. The opcode matrix checks integer and float
numerals, folded parentheses and line records with only register 254
available. The runtime fixture round-trips both debug and stripped
chunks and checks the numeric type passed to the order metamethod. Indexed equality
also uses a short constant-pool index for larger numerals, strings, booleans
and nil, including parenthesized literals. When the pool is full, booleans
and nil use their dedicated load instructions. The second register fits
from register 253 and exceeds the frame limit from register 254.

On Unix, `python3 scripts/bench_compile.py` compares compiler process
time, child CPU time and stripped bytecode size for five upstream files.
It includes startup and input/output. Each warmup result must load in
reference Lua. Run on an idle host before interpreting wall-time ratios.

The matrix command compares test outcomes under both engines. Only joint
success counts as a pass. With `--mode stripped`, tests expecting local
names, source lines or hook events may fail on both engines. Compare the
diagnostics before attributing a failure to either implementation.
See the [official test instructions](https://www.lua.org/tests/) for the
separate upstream runs.

For each mismatch retain a minimal chunk, upstream release and build settings,
both observed results, the relevant manual section and a regression test.
Classify it as a port defect, unspecified behavior, intentional divergence or
suspected upstream defect. Confirm suspected upstream bugs against the pinned
interpreter before deciding compatibility policy. A skipped case stays open
until its disposition is documented.

## Non-soft and internal qualification

After building release binaries and running `bash scripts/reference.sh`,
use `python3 scripts/full_suite.py` for the portable run with
`_port=true` and `_soft=false`. This runs the original `all.lua` twice,
each time in a fresh directory. A joint success requires both programs
to exit successfully, reach the final marker and visit the expected files
in order. The runner reports file transitions separately from skipped
assertions. An isolated check such as
`python3 scripts/full_suite.py --individual coroutine errors` uses the
driver's source or dump/load mode but has no earlier test state.
Run `python3 scripts/test_full_suite.py` for runner regressions.

Use `--nonportable` to probe platform-specific branches of `strings.lua`,
`attrib.lua`, `gc.lua` and `math.lua`. An additional labelled probe uses
a temporary copy of `files.lua` with its subprocess block disabled,
without changing the original suite. The `--complete` audit includes
the portable run, these probes and the three internal-only files. This
audit returns a failure while any required capability is unavailable.
It cannot certify a complete upstream pass on standard builds.

| Scope | Remaining prerequisite |
| --- | --- |
| `api.lua`, `code.lua`, `memerr.lua` | The Unix audit enables the C reference test module and the corresponding Rust diagnostics in separate processes. Other files in the standard portable run still skip `T`-guarded sections. |
| `attrib.lua` platform branch | Writable nested module paths such as `libs/P1` and native test libraries including `lib2-v2`. The standard reference build omits those libraries. The opt-in native build supplies these libraries and enables nested virtual paths. |
| `main.lua` and parts of `files.lua` | Shell, subprocess and signal tests. The default runner disables these operations. The Unix host checks below exercise child processes and real signals. |
| Locale-specific assertions | Host locale data such as Brazilian Portuguese. The runner starts in the C locale. |

The driver uses `tracegc.lua` and `bwcoercion.lua` as helpers.
The separate `python3 scripts/heavy.py` audit runs the unmodified active
table-growth case in `heavy.lua` under a 48 MiB Linux address space limit.
Both implementations must catch the allocation failure, report a nonempty table and
finish with `OK` for source and both compilers' chunks. Table capacities
can differ. The commented-out exhaustion experiments remain disabled. A timeout, missing marker or failure shared by both
engines never counts as a successful comparison.


## Complementary Rust checks

After preparing the reference files, run `ohm run --locked --example upstream_modules`
on Linux. This executes the original nonportable `attrib.lua` as source and
as a register chunk. A Rust host supplies nested in-memory files and a
copying byte-string callback for `lib2-v2.newstr`. This checks string contents,
table keys and module resolution. The native loader and C allocator remain
outside this test. The CLI audit still records its own limitations.

Run `ohm run --locked --example upstream_files` to execute the original
nonportable `files.lua` using 22 virtual command requests. This covers the
pipe and status assertions with scripted host responses. It never launches
a shell, delivers an OS signal or executes the C-only nonblocking probe.

| Upstream dependency | What can be checked through the Rust API |
| --- | --- |
| C stack and API hooks | `tests/embedding.rs` and `tests/identity.rs` cover host values, state isolation, callbacks, cleanup and object lifetime. |
| Internal constant and code inspection | `tests/prototype_invariants.rs` inspects prototypes, typed constants, result counts, closures, debug records and validated control flow in both dump modes. |
| Native library fixtures | `tests/module_tree.rs` covers a nested module tree using explicit in-memory callbacks, environments, error propagation and caching. `tests/package.rs` checks search behavior when dynamic loading is unavailable. |
| Process control | `tests/commands.rs` checks exit and signal statuses using host-provided results. `scripts/cli_cases.py` drives real interpreter processes directly. |
| Allocator control | `tests/limits.rs` compares the same allocation under two Linux address-space limits, checks deadline enforcement and confirms ordinary status propagation. |

These checks exercise corresponding Rust behavior. They do not execute
the C test module or imply binary compatibility with the Lua C API.

## Native Linux tests

Only run these commands on a trusted checkout in a disposable environment.
The first script fetches checksum-pinned sources for Lua 5.5.1 test libraries.
The Unix driver launches local child processes, writes temporary files and
sends signals to its own children. Its Python launcher uses an absolute
host binary and a private directory. The pattern work limit is raised for
the long-running interrupt test. The executable defaults are unchanged.

```sh
bash scripts/native-reference.sh
ohm build --release --locked --bins --example live_files --example inspect_code --example internal
python3 scripts/native_cases.py --internal api code memerr --portable
python3 scripts/standalone.py --native-dir target/reference/native
python3 scripts/full_suite.py --complete --native-dir target/reference/native
```

The native tests cover symbol lookup across shared objects, module name
suffixes, C function arguments, binary strings and loader error recovery.
The C debug host uses the release line interval for compatibility with
externally produced bytecode. The C host loads all 34 files compiled by Lunox and
checks stripped and unstripped redumps. Its portable runs on source and
Lunox bytecode exercise the real C test module. They measure compiler
interoperability. The eleven checks in the complete audit count the
portable comparison, five platform probes, three internal programs and two
host integrations separately.

### Formatting under allocation failure

The Lua 5.5.1 manual entry for `lua_pushvfstring` says an error pushes a
message and returns `NULL`. In `c-host/alloc_test.inc` a C callback starts
with the integer 77 on its stack, refuses all allocation growth and formats
a string of `2 * LUAL_BUFFERSIZE - 1` bytes with `%s`. The pinned Lua 5.5.1
library returns `NULL` with the stack still containing only 77. Lunox
follows this observed behavior. The same callback then restores allocation
and checks that formatting succeeds again.

The formatter uses an inline buffer of `LUA_IDSIZE + LUA_N2SBUFFSZ + 95`
bytes. A larger fragment adds its full length to the buffer capacity.
Numeric conversions use a fixed array, so an interned short result can
be reused without allocating temporary numeral strings. The client frees
dynamic workspace on both success and failure, including when the final
string allocation is refused.

### Rust test library

Only trusted test hosts should call `Lua::enable_test_api()`. The default
CLI and library leave `T` unset. The `internal` example runs pristine
`api.lua` and `memerr.lua` on the Rust VM. Stack commands use the same
call, metamethod, close, error and collection paths as ordinary programs.
`inspect_code` runs `code.lua` against the generated prototypes.
Run `python3 scripts/native_cases.py --internal api code memerr --portable --diagnostics gc gengc events strings calls nextvar sort coroutine errors --rust-suite`
after building the Linux reference and release examples. The nine diagnostic
comparisons start a fresh state on each side. They include the closing
finalizer marker for `gc.lua`. The separate `--rust-suite` run keeps one
Rust state for the full portable driver with `T` enabled. It checks the
file sequence, completion marker and absence of internal-test skips. The
C runs use the native test module on both source and Lunox bytecode.
Like the upstream test configuration, enabling this mode reserves
`global` in declarations and adds the legacy math functions, including
`atan2` as an alias of `atan`. Ordinary VMs retain contextual `global`
and the standard math library. The diagnostic hash uses a deterministic
seed for byte strings. It does not expose the host table hasher or
reproduce randomized C bucket positions.
The API covers the commands used by these programs. Other upstream files
can request additional debug commands. The interpreter does not export
C symbols or give guest programs raw pointers.

An oversized expansion in the error handler can still differ if
Lua shrinks the reserve during automatic collection:

```lua
local f = assert(load("return function(...a) a.n=1000001; return ... end", "=stack"))()
print(xpcall(f, f))
```

The pinned reference can print `false, error in error handling` with
its default collector; Lunox keeps the reserve and prints `false,
stack:1: stack overflow`. Stopping automatic collection keeps Lua from
shrinking the reserve while the handler runs; both then return the
original overflow message.

VM stack boundaries still depend on the register layout and live call
windows emitted by each compiler. The value-stack bound is separate
from the native call limit.

For standalone GC, enter generational mode, stop automatic collection,
then fill a table with `for i=1,4096 do rawset(t,i,i) end` and call
`collectgarbage('step', math.maxinteger)`. Lua returns false after a minor
step; Lunox returns whether its sweep queue emptied (true here), not
whether the Lua collector entered `GCSpause`. Returning false for every
generational step would also differ: with `minormajor` set to 1 and a
retained batch of 2,048 new tables, the reference reports both false and
true on consecutive steps. Matching the signal needs Lua's promotion
and minor-to-major phase accounting, not a different sweep-queue test.

For an eligible optimized integer loop, interrupt checks can be up to
1,024 iterations apart. Budgeting or an active hook disables batching.

The Lua 5.5.1 test library has a discrepancy in `ltests.c`. On failure,
`coresume` leaves the thread argument on the caller's stack. As a result,
`T.resume(co)` returns `false, co` even though its comment describes an
error message. Lunox preserves this result for the diagnostic function.
Ordinary `coroutine.resume` still returns the error object on failure.

The diagnostic allocator accounts for guest storage and selected growth
operations. Its failure injection cannot reproduce every Rust allocation,
allocator overhead or operating-system failure. Counts may differ from C.
The fixed-buffer load mode accepts binary input through the validated
decoder. It uses owned prototypes. For fixed chunks the C guest count excludes
the instruction vector, line deltas and absolute lines, as in Lua.
That accounting convention cannot establish zero-copy loading.
The string census uses a retained scratch index and stack measurements
refer to real Rust frame buffers. GC marking is atomic, so the diagnostic
mark boundary represents completed tracing before sweeping.

The nonblocking file example checks actual OS pipe capacity and partial
writes. Only fixed test child modes are available. No arbitrary Lua
command string is passed to a shell by the Rust example.

### Guest table memory reports

In the default 64-bit Lua 5.5.1 layout, a dense 1,000-element table
built by repeated appends reserves 1,024 slots. The C implementation
charges a 48-byte header, a four-byte length hint and nine bytes per
array slot. The resulting change to `collectgarbage("count")` with
collection stopped is 9.05078125 KiB. Earlier builds reported the
physical Rust vector and header (24.109375 KiB). The guest count now
uses the C table layout for both array and hash parts. Host resource
checks and allocation limits continue to track Rust storage.

The differential suite checks the original append loop and combinations
of table.create capacities across zero, the lastfree threshold and hash
rounding boundaries. Kani checks split tag/value storage calculations.
The reference build checks the layout constants against the C headers.
String and closure storage, the timing of reclamation, plus stack and
code allocations still prevent equality of absolute memory readings.

### Closure memory reports

The guest count includes the 32-byte Lua closure header, eight bytes
per Lua closure upvalue pointer and sixteen bytes per embedded
C closure slot. A light C function has no separate allocation. The
reference build checks both offsets and slot widths. The differential
case allocates 32 distinct capture-free functions in a preallocated table.
The census charges a 40-byte UpVal once per distinct captured slot.
The active chunk’s environment is already allocated. The parser propagates each resolved outer binding through the intervening
functions. Closures retain only those cells. This lets weak tables release objects referenced only by unused locals. A probe creates three closures with four references to two cells
(208 bytes) and then adds another reference in a fourth closure (40 bytes).
Both standalone and hosted counts include each distinct loaded prototype
using the LP64 Lua 5.5.1 layout. A 128-byte header precedes the charges
for child pointers, constants, debug locals, upvalue descriptors and,
unless fixed, code and line records. Repeated closures over one
prototype share the charge. Independent loads do not. Source estimates
depend on successful lowering and can differ when instruction selection
or debug metadata differs. The active source chunk contributes its nested prototypes before
any of their closures are instantiated. These figures do not set host limits.

### Strings held by tables

Count short strings once by content across table keys and values. Count
ordinary long strings once per backing allocation. The reference probe
checks a repeated 40-byte value and two distinct 41-byte strings, one
of which has a second reference. The increase is 213 bytes. This table census
does not include string-table resizing or strings reachable only from
frames. The census visits prototype names and constants. Long source labels retain the parser's shared owner.
For executable chunks each long debug string retains the wire definition
it references, including backreferences to constants. Standalone debug
vectors in the public Proto remain owned copies. Source-local names with
no retained owner remain estimates.

In direct standalone calls to `pairs`, `ipairsaux`, `math.min` and `math.max`,
the editable native slots take over temporary string arguments. After a
callback overwrites an unaliased 257-byte string and collects, the
reported count drops by 290 bytes, including its header. The regression
covers that drop, the charge for a replacement string and the case
where a caller local still holds the original string.
