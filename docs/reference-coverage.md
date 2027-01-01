# Lua reference branch coverage

The coverage target is the pinned Lua 5.5.1 reference, not Lunox. This measures
which instrumented paths produced a result used in a differential check; it
is not runtime coverage of Lunox or a proof of semantic equivalence.

On amd64 Linux, with GCC/gcov and Python 3.10 or newer:

```sh
bash scripts/reference.sh
cargo build --locked --release --bins --example roundtrip
cp target/release/lunox target/release/lunox-plain
bash scripts/linux-dynamic.sh
python3 scripts/reference_coverage.py
```

The script builds fresh from a copy of `target/reference/lua-5.5.1`; it does
not modify that tree. `target/reference-coverage/summary.tsv` has a `*` row
per C file and rows per gcov function, including branch arcs as well as
executable lines. `compared/`, `setup/` and `upstream/` hold the raw
`gcov -bj` reports, which identify each source line and its outgoing arcs.
The script keeps the reports even when a comparison fails; inspect its
exit status and suite logs, not only the hit counts.

| Driver | Included in compared counters | Kept separate |
| --- | --- | --- |
| `compat.py`, `generated.py`, `properties.py` | Lua execution against Lunox source or bytecode | Identity checks and `string.dump` chunk preparation |
| `bytecode.py` | `luac` chunks against the Rust codec, source results against Lunox VM cases | Reference-to-reference execution, including the padded chunk checks |
| `hooks.py`, `opcode_cases.py` | Execution traces against Lunox, or the same expected `OK` in both VMs | Preparing chunks to execute |
| `edge_cases.py` | Source and binary modes of the seeded comparisons | Identity checks and preparing chunks to execute |
| `entry_cases.py`, `cli_cases.py`, `api_surface.py` | Existing status, output, trace, and API checks with their normalizations | Lunox-only cases don't start the reference |
| `upstream.py` | None | Compile inventory is setup; the basic suite checks assertions and a completion marker |

The upstream-only columns are the basic suite's hits minus the compared hits,
not contributions to the compared totals. Denominators are for the reference's
`generic` build and GCC's `-O2` graph, not all preprocessor configurations.
A process killed by a signal cannot flush gcov counters. Some GC and hash
paths vary with the reference's seeds and process layout, even with fixed test
inputs and deterministic compared outputs.

## Coverage-driven fixtures

Baseline: `05bcf6c`, GCC/gcov 13.3, amd64 Linux. For an individual library,
“with fixture” is the union of the baseline counters and that fixture's
separately profiled source and generated-binary comparisons.

| File | Lines, before → with fixture | Branch arcs, before → with fixture | Remaining |
| --- | --- | --- | --- |
| `lbaselib.c` | 267/278 → 278/278 | 91/109 → 109/109 | None in this graph |
| `lstrlib.c` | 667/821 → 820/821 | 367/586 → 577/586 | One line and nine arcs, classified below |
| `ltablib.c` | 175/182 → 182/182 | 96/115 → 115/115 | None in this graph |
| `lmathlib.c` | 136/205 → 205/205 | 39/66 → 66/66 | None in this graph |
| `lutf8lib.c` | 111/129 → 128/129 | 63/120 → 118/120 | Decode bound (71), oversized slice (131–132) |
| `loslib.c` | 117/137 → 126/137 | 43/50 → 46/50 | Shell capability, temp-name refusal and unreachable returns |
| `liolib.c` | 104/323 → 310/323 | 25/139 → 131/139 | Pipe capability, temp-file refusal and unreachable growth |
| `lcorolib.c` | 94/100 → 95/100 | 31/37 → 33/37 | Stack and allocation refusal, unreachable status default |
| `ldblib.c` | 235/245 → 241/245 | 91/106 → 101/106 | Stack refusal, C userdata slots and external hooks |
| `loadlib.c` | 155/216 → 214/216 | 49/82 → 81/82 | Successful native root search unavailable in generic build |
| `lvm.c` | 857/916 → 907/916 | 720/1011 → 948/1011 | C API, size and bytecode guards; remaining dispatch/GC arcs |
| `ldo.c` | 428/459 → 433/459 | 170/210 → 174/210 | Stack and allocation limits; C-only calls, continuations and hooks |
| `ldebug.c` | 372/417 → 410/417 | 243/296 → 268/296 | Yielding C hook and wide-instruction name inference; residual debug-state arcs |

`base-coverage.lua` reaches the conversion failures and signed radix paths,
finalizer GC rejection, loading modes and environments, and the `dofile`
continuation and syntax error. Its virtual missing-file probe and
`base-file-errors.lua` compare both `loadfile` and `dofile`: the loaders
share the open diagnostic (filename and errno text) and the read diagnostic
(filename only, since Lua clears errno). Rust host callbacks retain their
own policy error messages.

`string-pack-coverage.lua` reproduces two consequences of the same bound:
`string.pack` reported Lunox's buffer limit instead of Lua's `result too long`
argument error, and `string.packsize` could report a later invalid option
instead of the earlier `format result too large`. For example, use `"b" ..
string.rep("x", 8) .. "c9223372036854775799"` with `string.pack`, `1` and
`"a"`: the fixed widths sum to one past `math.maxinteger`, and Lua reports
argument 2 without allocating the huge field. The shared `pack_field_fits`
runs before processing each field; Lunox's smaller allocation cap is unchanged.
The fixture also checks the exact limit and alignment crossing it, without
allocating those strings.

Remaining `lstrlib.c` counters in this build:

- 146: total length of the input string and separator would have to exceed
  `MAX_SIZE`; the fixture separately reaches repetition-count overflow.
- 174–175: slicing at least `INT_MAX + 1` bytes would need a multi-gigabyte
  input string, outside the test allocation budget.
- 431: compiler arcs at `tolower` and the switch. Both callers pass an
  unsigned byte; all explicit character classes and the default are tested.
- 1133: buffer growth for the opening quote cannot occur: `str_format`
  has just reserved `MAX_ITEM`. The fixture reaches growth inside the quote
  and in its closing delimiter instead.
- 1176: replacing a non-dot radix point requires a locale with that radix;
  the comparison uses the C locale.
- 1636 and 1797: unused switch defaults. The option parser supplies only
  the handled `KOption` values or raises an error.

`table-coverage.lua` checks read-only, write-only and full sequence proxies,
argument and result-count errors, and a deliberately imbalanced sort. The
sort compares the resulting sequence, not libc-dependent pivot choices.
`math-coverage.lua` covers the scalar routines and the PRNG's argument,
float and rejection paths. It compares seeded draws exactly; only the
return types of the unspecified default seed are checked.
`utf8-coverage.lua` checks strict and lax decoding, iterator failure, and
position bounds. After rejecting lead bytes at or above `0xfe`, the decoder
has at most 31 payload bits, so the value cannot exceed `MAXUTF`. The slice
size guard needs at least `INT_MAX + 1` bytes, beyond the test allocation
budget.

`os-coverage.lua` compares UTC/date range errors and virtual file moves and
removals. Missing files keep the real errno through the writer; Lua's
`os.remove` includes the filename, whereas `os.rename` omits it. Lines
143–152 require shell execution, an opt-in embedding capability unavailable
to the standalone comparison. Temp-name failure (176–177) needs host
resource or permission failure. Line 290 follows `luaL_argerror`, and the
false arm at 404 and return at 405 cannot be reached with a valid state.

`io-coverage.lua` compares file handles, numeric scanning, buffered reads
and writes, line iteration, and failures. Open errors keep their errno and
use the appropriate return tuple or raised diagnostic. Reads and writes on
incompatible handle modes use the existing device-error paths in both
standalone and C-peer VMs, preserving validation order and the write count.
Missing counters: 283–298 require the opt-in pipe capability, 306 requires
`tmpfile` failure, and the newline append at 535 cannot grow the buffer:
the line reader reserves a block and encounters the newline before filling it.

`coroutine-coverage.lua` checks closing the main thread and a normal parent,
argument errors, and forwarding a non-string wrapper error. Remaining
counters at 35–45 are stack-capacity refusals during result or argument
transfer; 84 needs `LUA_ERRMEM`; the default at 179 follows the exhaustive
status cases (self-close does not return).

`debug-coverage.lua` compares cross-thread active lines, upvalue identities
and joining errors, and the debug console at EOF. The CLI syntax-error
probe sends a separate console input stream. The remaining counters are
stack-capacity refusal (37–38), success with userdata uservalue slots
(70–83, only C-created with slots) and a C-installed hook (408–409).

`package-coverage.lua` compares Lua loading failures and default results,
path substitution, and the generic native-loader outcomes. The CLI probes
exercise default path expansion at both startup buffer boundaries. The
native root search success arm (591, 599–600) needs an actual resolved
symbol; the generic build can only return an error there.

`vm-coverage.lua` compares register and constant arithmetic with and
without a hook, mixed comparisons, metamethod fallbacks, and numeric for
limits. `luaV_lessequal` (577–580) is the C API path, whereas Lua bytecode
uses inlined order dispatch. A single-operand `luaV_concat` (691) is also
for the C API; 711–713 require an oversized string. `EXTRAARG` (1970)
is consumed by paired instructions, not dispatched from valid bytecode.
Residual dispatch and GC arcs still need individual triage.

`do-coverage.lua` compares dead-thread resumes, yielding closes and library
continuations, mode errors, and the call-metamethod chain boundary. Remaining
error paths include allocator refusal (113–114, 231–233, 342–345), panic
outside a protected entry (126–144), stack growth/capacity (363–425, 700–763),
C close-return flags (586–609, 841–843), and a C hook or `lua_yieldk`
continuation (927–938, 1023–1035).

`debug-core-coverage.lua` checks debug line tables for regular, variadic and
stripped functions, names of metamethods, hook and finalizer calls, and
upvalue operand diagnostics. The residual lines are the `LOADKX` name
lookup (528, requiring a wide constant at a debug-sensitive site) and the
C hook-yield path (953–954, 972–975); a Lua debug hook cannot yield there.

## Compiler and VM fixtures

Baseline: `a940666`, GCC/gcov 13.3, amd64 Linux. After counts are the
union of the baseline and the separately profiled fixture comparisons.

| File | Lines, before → after | Branch arcs, before → after | Remaining | Differences |
| --- | --- | --- | --- | --- |
| `llex.c` | 305/310 → 308/310 | 235/243 → 241/243 | Lexical element and line-count limits | Trailing backslash at EOF, fixed |
| `lparser.c` | 1064/1070 → 1066/1070 | 434/468 → 450/468 | Invariants, emergency GC, build configuration, constructor size and loop span | Loop span diagnostic, reported to lowering lane |
| `lcode.c` | 754/788 → 787/788 | 373/424 → 401/424 | Jump span, allocation failure, compiler graph invariants | None in passing comparisons |
| `lundump.c` | 196/219 → 203/219 | 76/115 → 99/115 | C-only fixed buffers and allocation/color invariants | None |
| `ldump.c` | 130/130 → 130/130 | 41/42 → 41/42 | Nonzero C writer status | None |
| `lobject.c` | 225/259 → 234/259 | 147/193 → 167/193 | C API, locale, assertion, allocation and size limits | Existing local `strtod` differences confirmed |
| `ltable.c` | 453/470 → 466/470 | 294/314 → 307/314 | Table size limits, allocation failure and resize invariant | None |
| `lfunc.c` | 152/159 → 159/159 | 60/69 → 65/69 | Fixed buffers and live-stack/color invariants | Close diagnostics fixed; deep frame cap reported |
| `ltm.c` | 161/162 → 162/162 | 89/97 → 97/97 | None in this graph | None |
| `ldebug.c` | 372/417 → 411/417 | 244/296 → 290/296 | Allocation failure and yielding C hooks | Tail name fixed; two lowering diagnostics reported |
| `lvm.c` | 860/916 → 907/916 | 735/1011 → 992/1011 | C comparison API, allocation/size limits and opcode invariants | Operand attribution after index redirects fixed |
| `ldo.c` | 428/459 → 437/459 | 170/210 → 186/210 | C callbacks, allocator failures and stack reserve | Two stack-limit reproductions reported |
| `lgc.c` | 704/719 → 707/719 | 447/512 → 472/512 | C API, emergency collection and marking invariants | Native closure debug metadata reported |
| `lstring.c` | 146/161 → 151/161 | 71/88 → 74/88 | Allocation failure, size limits, C userdata and fixed headers | None |
| `lzio.c` | 28/35 → 28/35 | 12/16 → 12/16 | C-only fixed buffer cursor | None |
| `lapi.c` | 575/628 → 588/628 | 280/384 → 319/384 | C API, allocation and entry invariants | Registry default fixed; memory-error and GC-step signals reported |
| `lauxlib.c` | 465/541 → 475/541 | 189/241 → 205/241 | C API, allocation/stack limits and file/output policies | Tail marker fixed for flagged frames; file and stack errors reported |
| `lstate.c` | 218/222 → 218/222 | 38/50 → 40/50 | Allocation failure and C callback/close API | None |

`llex-coverage.lua` compares the EOF errors inside `load` in both source
and binary runs. `load('return "' .. string.char(92), '=lexer')` reported
`unfinished escape near <eof>` instead of `unfinished string near <eof>`.
The lexer now uses the same EOF diagnostic for both paths. The remaining
`save` limit (66–67) needs a token whose buffer approaches `MAX_SIZE`,
beyond the test allocation budget; `inclinenumber` (171–172) needs
`INT_MAX - 1` newline events, beyond the test input/time budget.

`lparser-coverage.lua` compares upvalue const errors, long diagnostic
names, nested global declarations, pending gotos and table/index assignment
conflicts. The remaining parser counters:

- 319: the merged test receives a name only from declared const locals,
  upvalue descriptors or the string key of a read-only global; none is null.
- 398, 780, 821: a captured name is already anchored by the declaring
  prototype (or fixed for `_ENV`); black child prototypes do not introduce
  a new white binding name. `addprototype` installs a freshly white child.
  `open_func` sees that child white or gray, or reassigns the main proto's
  existing source pointer (which a black proto cannot keep white).
- 1050: constructor field count limit at `INT_MAX / 2`; out of test budget.
- 1653–1654: reachable long loop, diagnostic difference under
  [porting.md](porting.md); not counted as a passing comparison.
- 2055, 2094–2096: `LUA_COMPAT_GLOBAL=1` leaves `global` as `TK_NAME`,
  which takes the contextual keyword dispatch instead of `TK_GLOBAL`.
- 2163, 2180, 2182: fixed `_ENV` cannot be white; no ordinary GC step
  between initial parser closure/prototype allocations and their barriers
  (or the startup barrier at 821). Allocation refusal is a separate lane.

`lcode-coverage.lua` compares constant conversion, arithmetic and bitwise
folding refusal, materialized and indexed varargs, and both large table
list and constant operands. It compiles the wide constant list without
calling its 131072 dead-branch call sites. The remaining code counters:

- 46: the formatting helper's null result is an allocation failure.
- 62, 65: `tonumeral`'s remaining out-of-line callers pass a destination;
  GCC inlines the null-destination calls separately.
- 172–173: a signed jump displacement needs more than 16 million
  instructions to overflow; outside the test input/memory budget.
- 526, 1324, 1771: duplicated register-free checks. The global check,
  method receiver and concatenation operands are already in registers;
  constructed `VK` operands are not. The fixture exercises register and
  constant operands at the code-generation entry points.
- 729, 1106, 1232, 1701, 1721, 1793: assertion-only switch defaults.
  The expression tags come from `luaK_exp2const` or variable discharge;
  the unary and binary operator enums come from the parser, excluding
  the no-operator sentinel.
- 1034, 1266, 1274: short-circuit guard arcs in copies of the operand
  predicates. Suffix bases are discharged before indexing, and the
  constant-key and immediate operands in the relevant copies are
  jump-free after conversion or materialization. Pending jumps in other
  copies are exercised by the fixture.
- 1381: `luaK_indexed` receives a local table through
  `luaK_exp2anyregup`, which discharges it from `VLOCAL` to `VNONRELOC`.
  Constructor field stores pass the already materialized table register.
- 1599: GCC attributes the inlined `tonumeral` jump guard to the entry
  of `codecommutative`. `luaK_infix` has already materialized a left
  operand with pending jumps, so that copy cannot receive one.

`lundump-coverage.lua` compares rejected headers and fields without running
malformed bytecode, then loads a valid chunk through a split reader. A full
collection at the reader boundary exercises both string and prototype
barriers; the children and parent reuse a long source label. The remaining
loader counters:

- 76–81, 169–172, 190–192, 286–288, 298–300, 332–333: fixed buffers
  require mode `B` at the C API; the script-level `getMode` forbids it.
- 176, 256: the target of each barrier is a freshly allocated white
  object, with no intervening collection before assignment.
- 414: the closure is new and no normal GC step runs between anchoring it
  and installing its new prototype. An emergency collection on allocation
  refusal is outside this comparison.

`ldump.c:53` skips later writes only after a writer returns nonzero.
`string.dump`'s writer returns zero on every completed call; allocation
failure throws instead of returning a writer status. A C API writer or
`luac` file-output failure is needed, so no Lua fixture was added.

`lobject-coverage.lua` compares arithmetic folding, parameter saturation
and subnormals, decimal integer boundaries, and diagnostic buffers grown
twice in a single format. The remaining object counters:

- 98, 105, 107–108: GC parameter arithmetic only sees `100`, an encoded
  step size, or managed heap sizes; the overflow cases need heap sizes
  beyond the test budget even at the largest encoded multiplier.
- 117, 137: assertion defaults; only the corresponding integer or number
  operators can enter either switch.
- 158–162, 166, 178, 190–192: invalid raw arithmetic inputs need
  `lua_arith` through the C API. `constfolding` validates both constant
  operand types (including integer convertibility for bit operations)
  before calling `luaO_rawarith`; the VM does its own dispatch.
- 329–330: retry of a dot replacement can succeed only with a non-dot
  decimal locale. The comparison uses `LC_ALL=C` and the container has
  no non-dot numeric locale installed.
- 515–524, 539, 551, 554–558, 567–569, 668–669: formatter allocation
  failure or `MAX_SIZE/2` formatted-output limit, including operations
  after the first such failure.
- 602, 605, 626–629, 650–652: null `%s`, `%f` and unknown format letters
  require C formatting arguments not supplied by the script-facing
  callers. Lua `string.format` has a separate formatter.

The two existing hexadecimal subnormal mismatches also reproduce in a
standalone call to this container's C `strtod`: it returns bits 0 and
`0x8000000000000`, respectively; Lunox's exact conversion returns 1 and
`0x8000000000001`. The reference delegates hexadecimal input to `strtod`
in this build. This is not a newly found Lunox rounding defect.

`ltable-coverage.lua` compares light userdata keys, sparse-array shrink,
external and long string updates, and duplicate source-line hash writes.
The sparse length test follows the reference's selected hash probes to the
integer limit while asserting the specified border property in both VMs;
there is no mandated single length for a table with holes. The remainder:

- 455, 495, 611–612, 720–721: maximum array/hash sizes, including
  overflow of the unsigned power-of-two search. These need arrays or
  hash parts beyond the test budget on this 64-bit build.
- 569: `resizearray` enters the erasing arm with `oldasize != newasize`
  and `newasize == 0`; the inlined `concretesize(oldasize)` cannot return
  zero there.
- 577, 733–735: allocation refusal and hash rollback after a failed
  array allocation.

`lfunc-coverage.lua` compares close registration errors, collection of two
open upvalues from a suspended thread, and a to-be-closed value beyond a
65535-slot delta. Both explicit and iterator registration now use the
instruction error location and the stripped `'(temporary)'` name. Wide
frames keep the delta test below Lunox's separate frame cap (see
[porting.md](porting.md)). The remaining arcs:

- 56: closed upvalues are freshly allocated white before the barrier.
- 132: the checked value is in a live stack slot; `luaG_findlocal`
  supplies its declared name or `'(temporary)'`, not null.
- 276, 286: `PF_FIXED` comes only from C API mode `B`.

`ltm-coverage.lua` compares custom, non-string and absent userdata names,
false and truthy order results, and virtual vararg string keys. Repeated
materialization under incremental GC reaches the vararg allocation check.

`ldebug-coverage.lua` compares debug information for active, inactive,
stripped and C functions, metamethod and hook attribution, and symbolic
names including constants beyond `LOADK`'s index limit. Disabling hooks
within a long count callback exercises the out-of-range old-PC repair.
The remaining counters are formatter allocation failure (862) and hook
resumption (917, 952–954, 971–975): Lua hooks run by `debug.sethook`
cannot yield over the library's `lua_call`; yielding requires a C hook.

The runtime `call_name_requested` contract in `debug_indices.rs` verifies
that a located frame can be attributed only if `n` was requested and it
was not entered by tail call. It takes frame flags as inputs, not a proof
of how the VM sets them. Reversing its tail-call test makes Verus reject
the postcondition. The two lowering reproductions are in
[porting.md](porting.md).

`lvm-coverage.lua` compares arithmetic and order combinations, NUL-delimited
string order, userdata and table equality, for limits, fast and slow table
paths, and resumption of concatenation and scope close. The `lvm.c` row
also includes the wide constant under a count hook in `ldebug-coverage.lua`.
The remaining VM counters:

- 525–526, 577–580: `lua_compare` is the sole caller of out-of-line
  `luaV_lessequal`; the VM handles two integers before calling `LEnum`.
- 700: the first operand already passed the string-or-number test, so
  `tostring` cannot return false.
- 711–713: total string size approaching `MAX_SIZE`, outside the test
  allocation budget.
- 853: the installed closure is new and no regular collection runs
  during upvalue binding; only emergency allocation recovery can run.
- 1451, 1455, 1459, 1464, 1468, 1472, 1477: the arithmetic `K` opcode
  has a numeric constant by construction. Its register operand may be
  nonnumeric; the fixture covers that fallback.
- 1970–1972: `EXTRAARG` is consumed by its preceding opcode and may not
  be dispatched as an instruction; the standalone arm asserts.

With `a = setmetatable({}, {__index = false})`, `a[1]` used to append
`(local 'a')` to the error about a boolean. The analogous assignment via
`__newindex` and accesses through upvalues had the same issue. The shared
error path now names only the failing original operand. The runtime
kernel `name_index_operand` proves the decision given a terminal index
type error and a redirect flag: no guest handler has executed when this
error is returned, so a handler on the original receiver implies a
redirect. It does not prove the chain implementation. Mutating either
kernel independently (reversing its tail-call or redirect test) gives
41 verified and one failed postcondition in `verification/debug_indices.rs`;
the unchanged shared source gives 42 verified and zero errors.

`ldo-coverage.lua` compares dead-thread results, mode rejection, protected
continuation with many results, a native return hook after buffer close,
and stack growth and reserve behavior. The row includes the callback
that disables hooks in `ldebug-coverage.lua`. Remaining counters:

- 113–114, 231, 233, 342–345: allocator refusal in error construction,
  call-info reservation or stack reallocation.
- 126, 131–144, 151: panic or base-level throw without a protected entry;
  script execution and script-created coroutines have a protected entry.
- 368–369, 424: stack-limit gates. A second raising growth inside the
  message handler diverges (see [porting.md](porting.md)). The `stackinuse`
  calculation adds one to the last live address, so the remaining shrink
  guard needs a live top at `MAXSTACK` or in the overflow reserve.
- 763: this `checkstackp` runs only when `getCcalls(L) >= LUAI_MAXCCALLS`,
  and it grows only if `top >= stack_last` at that entry. This combined
  C-depth/value-stack limit is not the ordinary `__call` growth reached
  at 700 and 743. Lunox's independent stack accounting is reported above.
- 841–843, 927–933, 936–938, 980, 1023, 1029–1035: native closers
  yielding on return, yielding C hooks, `lua_yieldk` with a continuation,
  or `lua_resume` with null `from`. Lua's `coroutine.resume` passes its
  caller and `coroutine.yield` passes no continuation.
- 1136, 1139, 1142: Lua's loader enters a reserved C frame, anchors the
  table before reading, and starts with an empty `ZIO`; fixed mode `B`
  requires the C API.

`lgc-coverage.lua` compares retained weak strings, ephemeron convergence,
replaced open upvalues, minor and full cycles, and finalizer handling.
The incremental probes vary the step boundary while keeping the observable
retention and finalizer results independent of the hash seed. The remainder:

- 115, 157, 164, 341, 610, 731, 838, 1622, 1749, 1790: default
  arcs excluded by GC object tags, the four weak modes and the GC enums.
- 132, 170–173, 358, 631–637, 731–733, 863: nonzero userdata uservalue
  storage requires `lua_newuserdatauv` through C. The built-in file,
  buffer, random and match userdata use zero uservalue slots.
- 258: the incremental sweep barrier arm cannot observe a mutator in
  `KGC_GENMINOR` sweep; minor collection finishes synchronously.
- 443–444, 1553: full marking starts with the main thread and registry
  as roots; the registry is always a collectable table, already found
  during root marking. Lua can edit its entries, not replace the root.
- 520: `gcvalarr` returns null for noncollectable entries, otherwise
  the tagged collectable pointer is nonnull. Nil and scalar array
  entries in the fixture exercise the former path before the test.
- 674, 700, 709, 936: partially constructed closure/thread or disabled
  maintenance can be observed on emergency allocation collection.
- 1070: `luaC_checkfinalizer` is called only with a nonnull metatable.
- 1296, 1670: finalization refused for lack of C stack/CallInfo reserve;
  the fixture exercises scheduled calls, not allocator refusal or an
  exhausted C call budget inside collection.
- 1694–1699: the normal collector passes `fast=1` and GCC specializes
  those calls; the remaining out-of-line paths require the GC phase
  control in the C test library.

`lstring-coverage.lua` reads short and long contents into an oversized
buffer. It compares external-to-interned equality in both operand orders
and both string-key normalization paths. Remaining counters:

- 102–104, 327–329: allocation refusal, including rollback on string
  table shrink and freeing an external buffer when its header fails.
- 201–206, 254–255: string count or size near `INT_MAX`, `MAXSTRTB`
  or `MAX_SIZE`; beyond the test allocation budget.
- 290–298: explicit userdata sizing and nonzero uservalue arrays need
  the C API; built-in userdata sizes and slot counts are fixed.
- 313: the protected out-of-line header constructor is for an allocated
  external buffer. The fixed-header caller is inlined separately.

`lzio.c:79–88` implements the zero-copy cursor requested only by the fixed
undumper (`lundump.c:getaddr_`). `lbaselib:getMode` rejects `B` at the
script boundary; ordinary readers, including the split
readers above, use copies. No separate Lua fixture was added.

`lapi-coverage.lua` compares live upvalues and barriers, primitive
metatable access, builtin table moves, protected result growth, GC
parameter/charge handling and the load environment. Its row includes
`lgc`, `lvm`, `ldebug`, `ldo` and `lstring` fixtures' API calls. The source,
binary and reader defaults now use registry slot 2, read at completion;
an explicit nil environment is still respected. Remaining API counters:

- 76–95, 197–199, 206, 260–261, 320–322, 329, 356–361, 439–442,
  455–466: C pseudo-indices, stack truncation with a registered close slot,
  userdata raw length, `lua_tocfunction`, invalid comparison indices and
  comparison opcodes not used by Lua libraries. `lua_closeslot` and
  `lua_toclose` in buffer handling pass negative actual indices only;
  built-in userdata have zero uservalue slots (including at 466, 1368).
- 566, 602: the external header is always long; the variadic formatting
  error requires allocation refusal.
- 673, 713, 745, 782–788, 838–844, 863, 886–899, 945–958, 1011–1015:
  C raw pointer access, table setters and userdata slots, and fast paths
  for operand shapes excluded by built-in callers. In particular,
  `gsub` passes a table to `lua_gettable`; registry helpers use valid
  tables; the built-in `lua_rawseti` caller initializes package searchers
  with collectable closures in a new table.
- 1107: the continuation arm is yieldable, unlike a Lua debug hook called
  by `lua_call`; it cannot save a disabled allow-hook state from that hook.
- 1126, 1137: built-ins pass a chunk label; when a new main upvalue is
  black, the collectable default environment was already marked from
  the registry. Noncollectable registry values are compared separately.
- 1179: undefined GC operation enum is only a C API case.
- 1264–1265: `lua_error` recognizes the reserved interned memory error;
  the explicit Lua error reproduction diverges (see [porting.md](porting.md)).
- 1289, 1302–1309, 1328, 1335–1340, 1375: positive close-stack indices,
  empty-count `lua_concat`, allocator access/replacement, and calling
  `getupvalue` on a non-function bypassing `ldblib`'s type check.

`lauxlib-coverage.lua` compares traceback buffers and non-string module
keys, argument and method errors, optional numbers, and successful or
partial BOM reads. It reaches the tail marker through a suspended thread;
Lunox now appends the marker for a frame already flagged as a tail call.
The row includes file and buffer calls from `lapi`, `lstring` and `ldo`.
The remaining auxiliary-library counters:

- 174–175, 213, 445: the Lua argument checker has a current C frame;
  the closing braces follow nonreturning error calls.
- 258–260, 774–782, 835–857: failing OS I/O with a filename, failure
  without `errno`, binary reopen failure and stream read failure.
  The temp workspace's missing-file diagnostic differs; see
  [porting.md](porting.md). The unnamed `EINVAL` path is compared.
- 291–303: wait statuses and shell/process failures require host process
  execution outside the deterministic workspace comparison.
- 318, 702–738, 889–890, 1023, 1032, 1052–1058: extension registration,
  reference lists, C string loading and substitution helpers are C API
  or startup-only. Lua's `require` uses a different function.
- 387–391: stack reservation failure. Lua's string slice reaches the
  named diagnostic but Lunox does not charge the same stack slots (see
  [porting.md](porting.md)); the null-message entry is C-only.
- 419: length-returning default string callers pass nonnull defaults.
- 492–494, 561–564, 1199: allocation refusal and output too large for
  the buffer representation.
- 768: an optimized-out glibc fortified `fread` branch. GCC lowers the
  call to `__fread_alias` with count 8192 because `lf->buff` contains that
  many bytes; the other fortified arm cannot be selected with this buffer.
- 1077–1083, 1209–1212: unprotected C API panic and incompatible linked
  C types or versions. Neither is an ordinary script entry.

`lstate-coverage.lua` compares stderr warnings from finalizer errors
with a non-string error, a long string and warnings disabled. Remaining:

- 74–76, 178, 254, 262–263, 346, 387–389: allocator refusal and cleanup
  of a partially initialized thread or state.
- 332: only a C caller can pass null `from` to `lua_closethread`.
- 405: `warn('@off')` changes the installed callback to one that
  suppresses output, not to null; a null callback requires the C API.

### Residual counter index

The IDs below enumerate the gaps in the measured fixture unions, not new
coverage claims. Each source line points to its classification above.
`line[arc,…]` uses zero-based positions in gcov's `branches` array on
that line. Ranges in the line column include only unhit executable lines.

| File | Unhit lines | Unhit branch arcs |
| --- | --- | --- |
| `llex.c` | `67,172` | `66[0] 171[0]` |
| `lparser.c` | `1654,2094–2096` | `319[1] 398[2] 780[3] 821[0,2,3] 1050[0] 1653[0] 2055[8] 2163[0,2,3] 2180[0,2,3] 2182[0,2,3]` |
| `lcode.c` | `173` | `46[0] 62[1] 65[0] 172[0] 526[1,3,7,9,15] 729[6] 1034[2] 1106[7] 1232[4] 1266[3] 1274[3,17] 1324[1] 1381[0] 1599[1] 1701[3] 1721[6] 1771[1] 1793[12]` |
| `lundump.c` | `76–81,170–172,191–192,287–288,299–300,333` | `79[0,1] 169[0] 172[0,1,2,3] 176[3] 190[0] 256[3] 286[0] 298[0] 332[0] 414[0,2,3]` |
| `ldump.c` | — | `53[1]` |
| `lobject.c` | `107–108,162,192,330,516–517,519–521,523–524,555–558,568–569,626,628–629,650–652,669` | `98[1] 105[1] 107[0,1] 117[12] 137[8] 158[3,7] 166[3,7] 178[3,7] 190[0] 329[0] 515[0,1] 520[0,1] 539[1] 551[1] 554[0] 567[0] 602[4,8] 605[0] 668[0]` |
| `ltable.c` | `612,721,734–735` | `455[1] 495[1] 569[1] 577[0] 611[1] 720[0] 733[0]` |
| `lfunc.c` | — | `56[3] 132[0] 276[1] 286[1]` |
| `ltm.c` | — | — |
| `ldebug.c` | `953–954,972–975` | `862[0] 917[0] 952[0] 971[0] 972[0,1]` |
| `lvm.c` | `526,577–580,712–713,1970,1972` | `525[0] 578[0,1,2,3] 700[2] 711[0] 853[0,2,3] 1451[11] 1455[11] 1459[11] 1464[11] 1468[7] 1472[7] 1477[11] 1972[0,1]` |
| `ldo.c` | `114,131–137,140,142,144,343–345,369,843,931–933,938,1030,1035` | `113[0] 126[1] 135[0,1] 140[0,1] 151[1] 231[2] 233[2] 342[0] 344[0,1] 368[0] 424[1] 763[0] 841[0] 927[0] 936[0] 980[1] 1023[1] 1029[0] 1136[0] 1139[0] 1142[1]` |
| `lgc.c` | `157,170,173,631,633–637,733,1694,1699` | `115[8] 132[0] 164[5,6] 258[1] 341[4] 358[1] 443[1] 444[1,3] 520[1] 610[4] 633[0,1,2,3] 634[0,1] 635[0,1,2,3] 674[1] 700[1] 709[1] 731[1,6] 838[9] 863[0] 936[1] 1070[3] 1296[3] 1553[1,2] 1622[8] 1670[3] 1697[6,7] 1749[2] 1790[3]` |
| `lstring.c` | `103–104,202–204,255,291,298,328–329` | `102[0] 103[0,1] 201[0] 203[0,1] 206[1] 254[0] 290[0,2] 292[0] 297[0] 313[0] 327[0]` |
| `lzio.c` | `79,81,83,85–88` | `81[0,1] 83[0,1]` |
| `lapi.c` | `83,199,261,320–322,360–361,442,455–459,782,787–788,843–844,886,891–894,896–897,899,945,947–949,1014–1015,1265,1308–1309,1335,1337–1338,1340` | `76[1] 79[1] 95[1] 197[2] 206[0] 260[0] 261[0,1,2,3,4,5] 329[1,3] 356[0,2] 357[2,3] 439[2,4] 457[0,1] 458[0,1] 465[2] 466[0] 566[0] 602[0] 673[1] 713[1] 745[0,1] 838[3] 863[1] 892[0,1] 893[0,1] 894[0,1,2,3,4,5] 958[1,2,4,5] 1011[0] 1015[0,1,2,3,4,5] 1107[1] 1126[0] 1137[4] 1179[10] 1264[2] 1289[0] 1302[1] 1328[1] 1368[0] 1375[2]` |
| `lauxlib.c` | `175,213,260,291–293,298,300–303,388–389,391,445,493–494,562,702,704–706,708–710,714–715,717–720,723–725,729–732,734–736,738,774–778,780–782,856–857,889–890,1052,1056–1058,1077–1081,1083,1210,1212` | `174[0] 258[1] 259[0] 292[0,1,2,3] 318[1] 387[0] 388[0,1] 419[1] 492[0] 561[0] 564[1] 704[0,1] 709[0,1] 718[0,1] 730[0,1] 768[1] 777[0,1] 835[0] 845[0] 855[0] 1023[1] 1032[1] 1080[0,1] 1199[1] 1209[0] 1211[0]` |
| `lstate.c` | `75–76,263,389` | `74[0] 75[0,1] 178[1] 254[1] 262[0] 332[1] 346[0] 387[0] 405[1]` |

## Full baseline

The last two columns are unique hits from the upstream basic suite, not
comparisons. Per-function counts and individual arcs are in the raw reports.

| C file | Compared lines | Compared arcs | Upstream-only lines | Upstream-only arcs |
| --- | ---: | ---: | ---: | ---: |
| `lbaselib.c` | 267/278 | 91/109 | 10 | 14 |
| `lstrlib.c` | 667/821 | 367/586 | 148 | 186 |
| `ltablib.c` | 175/182 | 96/115 | 4 | 11 |
| `lmathlib.c` | 136/205 | 39/66 | 69 | 27 |
| `lutf8lib.c` | 111/129 | 63/120 | 17 | 48 |
| `loslib.c` | 117/137 | 43/50 | 8 | 1 |
| `liolib.c` | 104/323 | 25/139 | 205 | 102 |
| `lcorolib.c` | 94/100 | 31/37 | 1 | 2 |
| `ldblib.c` | 235/245 | 91/106 | 6 | 6 |
| `loadlib.c` | 155/216 | 49/82 | 11 | 4 |
| `lvm.c` | 857/916 | 720/1011 | 50 | 213 |
| `ldo.c` | 428/459 | 170/210 | 7 | 11 |
| `ldebug.c` | 372/417 | 243/296 | 36 | 37 |
| `ltm.c` | 161/162 | 89/97 | 1 | 2 |
| `lobject.c` | 223/259 | 145/193 | 11 | 19 |
| `lfunc.c` | 152/159 | 60/69 | 7 | 5 |
| `ltable.c` | 453/470 | 294/314 | 12 | 6 |
| `lundump.c` | 196/219 | 76/115 | 2 | 15 |
| `ldump.c` | 130/130 | 41/42 | 0 | 0 |
| `lparser.c` | 1064/1070 | 434/468 | 2 | 8 |
| `lcode.c` | 754/788 | 373/424 | 28 | 23 |
| `llex.c` | 305/310 | 235/243 | 2 | 5 |
| `lapi.c` | 573/628 | 277/384 | 15 | 25 |
| `lauxlib.c` | 465/541 | 189/241 | 18 | 13 |
| `lgc.c` | 704/719 | 447/512 | 3 | 14 |
| `linit.c` | 8/11 | 3/6 | 0 | 0 |
| `lmem.c` | 39/53 | 10/22 | 0 | 0 |
| `lopcodes.c` | 7/7 | 6/7 | 0 | 0 |
| `lstate.c` | 218/222 | 38/50 | 0 | 0 |
| `lstring.c` | 146/161 | 71/88 | 3 | 1 |
| `lua.c` | 275/284 | 140/160 | 0 | 0 |
| `luac.c` | 50/255 | 36/318 | 0 | 0 |
| `lzio.c` | 28/35 | 12/16 | 0 | 0 |

The baseline passed 276/276 source cases, 276/276 generated cases, 15/15
bytecode cases, 21/21 entry cases, 63/63 CLI cases, all API policies, 6/6
hook probes and all three opcode probes. Both basic suites passed independently
and compile inventory cross-loaded 34/34 files. On this amd64 container the
property runner reported two distinct hex rounding disagreements, at
`0x1.00000000000008p-1075` and `0x1.00000000000018p-1023` (four batches);
the other families passed. The `edge_cases.py` from lane/hunt exists at
`3a0bd8b` but is not in the `05bcf6c` baseline tree.

## Lunox paths reached by comparisons

On amd64 Linux, install `cargo-llvm-cov` and the matching Rust
`llvm-tools-preview` component. With the pinned reference already built,
run `bash scripts/lunox-coverage.sh`. This uses the same Rust coverage tool
as the verification workflow, on release artifacts rather than unit tests.

The C-entry executable and Rust roundtrip codec are profiled. Compiler
preparation uses an uninstrumented `lunoxc`; the entry suite runs only cases
with a Lua peer. The upstream self-check, Rust tests, and the C or test API
harnesses are not included. A comparison can contribute counters even if it
finds a difference. A process terminated by a signal may not flush counters.
The denominator is the default release configuration, not uncompiled
feature-gated code or standalone compiler preparation.

`target/lunox-coverage/summary.tsv` reports LLVM line and region totals per
file. `uncovered.tsv` lists source spans with no hit in any emitted
instantiation, and `coverage.json` retains the raw per-instantiation counts. Logs record each comparator's exit status. The script removes
its instrumented build and counters on exit and keeps the reports.

### amd64 baseline and fixture delta

Baseline: `109f987` merged at `1ffd39a`, with the additional
`close-diagnostics.lua` regression. Candidate: the same instrumented
objects, with counters from seven independently compared fixtures added.
Each fixture matched stdout, stderr, and status on source, reference
chunks, and Lunox chunks. No unit-test profiles were merged. Across 137
reported files, lines went from 21,573 to 21,612 of 25,960 and regions from
26,118 to 26,187 of 33,296. The recorded `after-summary.tsv` and
`after-uncovered.tsv` in `target/lunox-coverage/` retain every file and
remaining zero-hit span, including files not listed in the table.

| File | Lines before → after | Regions before → after |
| --- | ---: | ---: |
| `examples/cli_entry.rs` | 3 → 3 / 3 | 4 → 4 / 4 |
| `src/bytevm.rs` | 886 → 892 / 952 | 1,063 → 1,074 / 1,183 |
| `src/vm.rs` | 1,874 → 1,878 / 2,135 | 2,204 → 2,214 / 2,634 |
| `src/debug.rs` | 1,083 → 1,084 / 1,168 | 1,349 → 1,351 / 1,499 |
| `src/storage.rs` | 735 → 743 / 849 | 847 → 856 / 1,017 |
| `src/gmatch.rs` | 250 → 250 / 373 | 262 → 262 / 429 |
| `src/pattern.rs` | 463 → 464 / 479 | 524 → 525 / 566 |
| `src/format.rs` | 353 → 353 / 384 | 464 → 464 / 505 |
| `src/stdlib.rs` | 462 → 462 / 511 | 593 → 593 / 724 |
| `src/vm_format.rs` | 134 → 140 / 145 | 180 → 198 / 209 |
| `src/pack.rs` | 253 → 255 / 278 | 307 → 311 / 355 |
| `src/gc.rs` | 760 → 764 / 889 | 831 → 835 / 986 |
| `src/gc_observation.rs` | 0 → 0 / 85 | 0 → 0 / 93 |
| `src/kernels/arguments.rs` | 15 → 18 / 19 | 17 → 21 / 22 |
| `src/kernels/dispatch.rs` | 350 → 350 / 360 | 552 → 552 / 670 |
| `src/kernels/finalization.rs` | 39 → 39 / 39 | 38 → 38 / 38 |
| `src/kernels/pattern_capture.rs` | 33 → 33 / 33 | 44 → 44 / 45 |
| `src/kernels/selection.rs` | 31 → 35 / 35 | 46 → 52 / 55 |
| `src/kernels/string_batch.rs` | 31 → 31 / 31 | 37 → 37 / 38 |
| `src/coroutine.rs` (report only) | 1,355 → 1,355 / 1,667 | 1,552 → 1,552 / 1,976 |
| `src/codegen.rs` (report only) | 515 → 515 / 556 | 579 → 579 / 673 |
| `src/kernels/emitter.rs` (report only) | 198 → 198 / 210 | 253 → 253 / 280 |
| `src/kernels/expression.rs` (report only) | 496 → 496 / 532 | 731 → 731 / 887 |
| `src/kernels/statement.rs` (report only) | 590 → 590 / 623 | 789 → 789 / 947 |

These are comparison-run coverage counts, not passing-only coverage.
`properties` failed four batches on two hexadecimal literals. Both
`edge_cases` runs matched 472/512 hook cases and 512/512 in every other
family. `close-return-hook.lua` holds the reduced case, fixed since then.
The other eight comparison drivers exited 0. The combined LLVM report warned of mismatched function profile
data, so the counts do not establish completeness for every instantiation.

The single amd64 full gate exited 1: nextest passed 798/800, failing
`enforce_limits_and_preserve_guest_status` and
`oversized_string_buffers_are_catchable_inside_the_guest`; the seeded
properties also failed as above. Every other gate command passed,
including C-host with and without UBSan, the native suite with
`--rust-suite`, and the full upstream suite. CI runs
`edge_cases.py` since the return-hook fix. No new Verus or Kani
claim was made by the coverage fixtures.

### Runtime region triage

These are source-region dispositions, not proofs that the rest of each
file is reachable or unreachable. Optimized-away code and code eliminated
by `cfg` are not counted as uncovered runtime paths. In particular,
LLVM can emit regions from a Rust object that the final C link discards.

| File | Newly exercised by a compared Lua fixture | Other checked regions |
| --- | --- | --- |
| `src/bytevm.rs` | `bytevm-coverage.lua`: `bind_arguments` with a long nil prefix; `step_frame_inner` after removing `__close`. | `run_bytecode_with_args` is a Rust entry point (the CLI calls `run_bytecode_values`). Hook suspension and arithmetic retry require a yielding hook from `T.sethook` (`Lua::enable_test_api`) or the C hook API. `take_destination`'s no-call guard rejects a resume without a saved destination; its error also has a direct Rust test. |
| `src/vm.rs` | `vm-load-coverage.lua`: mode/name validation, numeric mode, reader error, non-string return, and binary rejection before parsing. | `register_close` and `close_scope` serve the `T.testC` API; `register_close` also serves C `lua_toclose`. Callback dispatch requires `Lua::set_function`; the embedding quotas use `Lua::set_allocation_budget`, `Lua::set_output_limit`, and `Lua::set_budget`. |
| `src/debug.rs` | `debug-transfer-coverage.lua`: call-hook transfer from a fixed function with a missing argument and from a variadic function. | Test hook varargs require `Lua::enable_test_api`. Writing userdata user values needs a userdata source such as the C API `lua_newuserdatauv` or `T.newuserdata`; ordinary tables do not enter the userdata arm. |
| `src/storage.rs` | `storage-coverage.lua`: resume `next` inside a dense integer range and then delete entries and traverse the materialized table. | `query` is `T.querytab`; `growth_bytes` supports test-memory accounting enabled through `Lua::enable_test_api`. Boot installation assertions rely on unindexed destination tables and unique static definitions; migration assertions rely on capacity reserved before `adopt`. |
| `src/format.rs`, `src/stdlib.rs` | No line/region gain from these fixtures. | The tested format entry is `Lua::string_format` → `apply_converting`; `apply` and its `apply_with` adapter also have direct Rust tests. The hex rounding discrepancy is reached by both lexical conversion and `tonumber`. |
| `src/pattern.rs`, `src/gmatch.rs` | `pattern-runtime-coverage.lua`: iterator initialized beyond end of subject and missing closing bracket in a frontier set. | `gsub_shared_with` handles the inline callback path used for a C-host peer; standalone table/function replacements go through `SubstitutionFrame`. Low pattern-work limits can be exercised with `Lua::set_pattern_work`. |
| `src/vm_format.rs`, `src/pack.rs` | `format-coverage.lua`: invalid argument kinds, preservation of an invalid high-byte format option, the `X!` rejection, and NUL termination. | `pack`/`unpack` convenience wrappers are called by unit tests; the VM calls `pack_with`/`unpack_into`. The `Value::Bytes` destructure after successful `argument_string` is defensive: the helper converts numeric values in place and rejects other types. |
| `src/gc.rs`, `src/gc_observation.rs` | `gc-coverage.lua`: parameter get/set and errors, and incremental stepping with zero step size. | `observe`/`test_gc` serve the `T` library; `Lua::close` is a Rust API (the CLI uses `close_with_exit`). `emergency_collection` is called from C allocation retry and test-memory accounting, not ordinary Lua GC requests. |
| `src/kernels/arguments.rs` | The sparse-vararg case in `bytevm-coverage.lua` reaches `argument_gap`. | The kernel consumes a prefix already checked against the argument slice. The zero-prefix threshold and capacity contracts remain checked separately from differential tests. |
| `src/kernels/selection.rs` | Sparse argument selection in `bytevm-coverage.lua`. | `select_offset`'s magnitude conversion can fail only on narrower `usize`; `extra_index` rejects negative integer keys; `selector_prefix` checks that the call includes a selector. |
| `src/kernels/string_batch.rs` | `pack_field_fits` and most `repeat_overflow` branches already hit. | The exact `repeat_overflow` maximum with an empty separator is a script-reachable boundary, not a demonstrated invariant. |
| `src/kernels/dispatch.rs` | Covered through the tested VM operations, not by running Rust tests. | Paused arithmetic retry requires the test or C hook API. Unhandled opcode arms are guarded by the VM's dispatch split (`CALL`, `RETURN`, `SETLIST`, `VARARG*` are handled outside `execute`). |
| `src/coroutine.rs`, `src/codegen.rs`, lowering kernels | Report only; no implementation edits in this pass. | Zero-hit spans are retained in `uncovered.tsv`; the owning lane should resolve them against its VM and compiler tests. |

In `bytevm.rs`, `Frame::new`'s parameter-width guard is covered by the
loader's `max_stack >= num_params` descriptor check for loaded chunks.
The fetch, extra-word, register and constant-index errors are defensive
for compiler-produced instructions, but are not proved unreachable for
arbitrary input bytes: `chunk::validate` does not validate every operand.
A Lua `load` call can supply bytes, so those errors must not be classified
as Rust-API-only or deleted based on this inventory.

The raw inventory still contains spans that have not been classified or
covered by a reduced fixture. A zero count alone is not grounds for deleting
code; this pass found no confirmed dead code among the dispositions above.
