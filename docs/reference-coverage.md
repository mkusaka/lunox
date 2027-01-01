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

`base-coverage.lua` reaches the conversion failures and signed radix paths,
finalizer GC rejection, loading modes and environments, and the `dofile`
continuation and syntax error. The different diagnostic when a virtual file
cannot be opened is recorded in [porting.md](porting.md); the fixture compares
an actual chunk syntax error, exercising `luaB_dofile`'s failure return.
