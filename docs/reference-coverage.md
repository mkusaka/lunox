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
