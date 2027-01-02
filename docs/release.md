# Release qualification

The intended initial target is Rust embedding and CLI execution of trusted
Lua 5.5.1 programs. An explicit subprocess host provides native module calls. The optional [C adapter](c-host.md) checks all public symbols and selected behaviors against Lua 5.5.1. See
[the source map](porting.md) for the language and library work in M1–M6.

## Candidate profile

Use trusted programs in a single-threaded VM. Validate the host with
representative inputs before rollout. The reference comparison uses
little-endian Lua 5.5.1 with 64-bit integers and binary64 floats on Linux.
macOS and Windows CI check Rust behavior. They do not repeat the Linux
reference, process-limit or performance runs.

- Use the default capability policy unless scripts require specific host
  resources. Review [file access](virtual-files.md), startup variables
  and [embedding limits](embedding.md) before enabling them.
- Require both portable suites, the differential corpus and Rust integration
  checks. Require all eleven checks in `--complete --native-dir target/reference/native` on Linux. Its
  [exclusions and substitute tests](porting.md#complementary-rust-checks)
  cannot support a claim of full native Lua equivalence. Require the
  [test-library runs](porting.md#rust-test-library) on the same revision
  to cover internal assertions in both fresh and shared states.
- Check diagnostic wording, stack depth, debug events, time, locale, GC
  pauses and memory headroom against the application. Retain the last
  working binary and source programs. Roll back together if outputs,
  resource use or callback behavior regress. Recompile cached chunks
  when changing the interpreter or target architecture.
- Review raw measurements against deployment requirements. The report
  checks matched dynamic speedups and explicit outstanding obligations.
  Check absolute latency, memory and coverage separately. Mutation testing targets
  `src/ops.rs` and `src/opcode.rs`. See the
  [proof scopes](../verification/README.md) for model assumptions.

## Running the checks

Use Ohm for local builds and tests. CI uses upstream Cargo with the
checked-in lockfile and mold on Linux GNU. Keep the same Rust profile
and toolchain on both sides of any performance comparison. Follow the
[build and reference setup](porting.md#reproduction-and-triage) before
running the local differential and benchmark scripts.

| Work | Command or workflow | Evidence required |
| --- | --- | --- |
| M7 compatibility and properties | `ohm nextest run --locked --workspace --all-features`, `ohm test --doc`, `ohm clippy --locked --all-targets --all-features -- -D warnings` | Unit and integration results, properties, minimized regressions, no unexplained skips |
| M7 differential execution | `scripts/compat.py`, `scripts/generated.py`, `scripts/bytecode.py`, `scripts/upstream.py` | Separate direct execution, bidirectional chunk loading and official suite results |
| M8 test strength | Extended checks for fuzz, coverage and all three shards each of opcodes and operators | Preserve reproductions, inspect surviving mutations and uncovered branches |
| M9 verification | Kani on the Rust crate and Verus on the [models and arithmetic kernels](../verification/README.md) | Record each harness, domain and assumption separately. Recheck after changes |
| M10 performance | `python3 scripts/bench.py --samples 21` | Paired medians, command output equality, build flags and reference version |
| M11 operational tests | `ohm run --release --example soak -- 100000` and `python3 scripts/upstream.py --large`, `python3 scripts/heavy.py` | Repeated invocations, error recovery, memory high-water mark and GC latency |
| M12 release | `python3 scripts/check-release.py REVISION REPORT.json` | Same-revision evidence, manual review, platform results and known differences |

The release report contains a full Git SHA in `revision` and a `checks` map.
Each name in `REQUIRED` in the script needs a boolean `passed` and an
`evidence` string identifying the reproducible result. This command checks
the report structure only. It cannot establish the truth of the entries.
A scheduled build on a different commit cannot qualify a new release.
Check the SHA of [Extended checks](../.github/workflows/verification.yml)
and dispatch it manually on the candidate revision if needed.
Changes under `src/` trigger it on push. The workflow and the release
commands use 21 measured samples per interpreter, excluding a warmup pair.
Omitting `--samples` selects 11 samples for a shorter local run.
Use `python3 scripts/bench.py --samples 21 --registers` to compare
execution through dump and reload, including compilation and startup.

Run `python3 scripts/bench.py --paths --cpu --samples 21` on POSIX to
measure the optimized cases and their fallbacks. Repeat with `--registers`
to compare the same workloads after dump and reload. Use `--lunox PATH`
to select a candidate or a baseline executable. Each sample starts a new
process. The CPU columns report median user plus system time for each
interpreter. Speedup uses the ratio of reference to Lunox wall medians.

The separate `--paths` group keeps the original five-case mean comparable.
The integer loops run 100,000 iterations each. Identity, literal,
duplicate-parameter and increment returns exercise the loop
optimization. The nested case composes two pure calls. The counter
case updates one captured integer before returning its argument. Both
can run through guarded loops. An active hook, execution budget,
or an unrecognized side effect keeps ordinary evaluation. The string
case retains copy-on-write semantics. Repeated transforms can reuse
a completed major mark only while the traced graph remains unchanged.
Weak tables, possible guest finalizers, callbacks, additional threads and
instrumentation keep the ordinary collector path. Dense tables now store
one value per array slot, reconstructing integer keys during iteration.
For a fresh array with no reserved hash slots, writes of consecutive
keys and matching integer values starting at one keep just a logical
length and reserve the same capacity as scalar insertion. Reads and
iteration compute the implied integers. Incompatible writes materialize
the prefix in the reserved storage. Garbage collection can skip the
prefix because its keys and values cannot reference other objects. Repeated string transformations use reversal
parity or ASCII idempotence up to the next collector checkpoint.

The unpack pair reads identical sparse intervals four times,
directly and through an `__index` proxy. Both check holes, cardinality and
the last entry. After evaluating length, sparse reads can scan up to
eight tables in order. Raw values in nearer tables win. Cycles, functions
and chains beyond the scan budget use ordinary lookup. Each timed output must match direct C Lua execution.
Compare individual rows between builds on the same host. Small workloads
can be dominated by startup, and contention can distort wall time.

### Standalone Linux CLI

On x86-64 GNU/Linux with static libc development files, run
`ohm linux-cli` after the ordinary release build. This replaces the
release executable with a static PIE. The CI equivalent is `cargo linux-cli`.
This profile reduces loader work for short commands and increases binary
size. Rebuild for libc updates. It does not apply to the Rust library or
the shared C adapter. Run the same two standard benchmarks again.

For a second control, link the exact same reference objects with
`cc -fuse-ld=mold -static-pie lua.o liblua.a -lm -ldl -o lua-static`
inside the reference source directory. From the project root add
`--lua target/reference/lua-5.5.1/src/lua-static` to both commands.
Keep the ordinary and static comparisons separate.

A non-interactive CLI closes the VM immediately after the last script.
It omits the redundant post-script trace only when all remaining
finalizers are the built-in no-ops for stdout or stderr. Guest finalizers,
replacement stream handlers and interactive sessions retain collection.
The VM still runs its normal close path.

## Interpreting the results

- The official basic suite runs in order with `_U=true`. This enables
  portable, reduced-resource execution and omits internal C tests. It also
  dumps and reloads many chunks. Standalone tests start with fresh globals,
  so passing those alone does not establish a basic suite pass.
- The extended workflow also runs `scripts/full_suite.py` on both
  interpreters with `_port=true` and `_soft=false`. Its file order check
  and final marker guard against silent early exit. See the
  [coverage notes](porting.md) for the separate complete audit.
  The full-size constructor tests explicitly run outside reduced mode.
  The native audit adds real C test modules and Rust diagnostics. A failed expectation in both interpreters should be
  recorded with the source and options before treating it as an upstream defect.
- Logical budgets cover VM operations, selected guest allocations and
  buffered output. They do not impose process memory or wall-clock bounds.
  Host callbacks, compilation and operating-system I/O have independent
  costs. On Linux the [worker](embedding.md#enforce-process-limits-on-linux)
  applies process limits across loading, compilation and execution. Test
  missing or malformed settings, timeouts, allocation failure and healthy
  invocations with `ohm nextest run --test limits`.
- The soak test alternates source and stripped bytecode on a single VM.
  It creates cyclic tables, suspends a coroutine, throws protected errors
  and periodically exhausts and restores the execution budget. Its times
  include entering the VM and parsing the explicit collection command.
- The VM is single-threaded and uses Rc. Coroutine tests exercise
  cooperative scheduling. Run `ohm test --locked --manifest-path
  verification/loom/Cargo.toml` for the separate C hook publication model.

## Historical measurements

The [extended run on 749a97a](https://github.com/mkusaka/lunox/actions/runs/52481064340)
executed 100,000 soak cycles in 10.062 seconds with peak RSS 5,024 KiB.
Collection calls measured 12,559 ns median, 19,960 ns p99 and 75,904 ns
maximum. The five process benchmarks gave a geometric mean throughput
ratio of 0.189 relative to C Lua. Line coverage was 90.81%. Kani passed
three harnesses. The basic suite failed on that revision. These values
describe a single hosted run and are not release thresholds.

## Assemble a candidate report

Download the job lists from the two completed runs on the candidate
revision. Keep the original JSON files for independent review. The report
retains public job URLs and copies manual evidence text verbatim.
Use public-safe references and descriptions in the review.

```sh
gh api "repos/mkusaka/lunox/actions/runs/$CI_RUN/jobs" >ci.json
gh api "repos/mkusaka/lunox/actions/runs/$EXTENDED_RUN/jobs" >extended.json
python3 scripts/qualify.py "$SHA" ci.json extended.json review.json >report.json
python3 scripts/check-release.py "$SHA" report.json
```

The review input has the same revision and checks format as the output.
It must cover the following decisions. A missing decision fails the
corresponding check. Do not commit private reviewer notes or raw job logs.

| Key | Inspect before recording a decision |
| --- | --- |
| in-process-abi | Compare unchanged embedders and plugins, failures, callbacks, pointer lifetimes and allocation behavior. Include an explicit `open` array of outstanding differences. |
| vm-refinement | Link implementation behavior to Lua semantics, including effects, errors, suspension and memory. Include an explicit `open` array of outstanding obligations. |
| matched-dynamic | Link the matched dynamic job and supply the three paired runs described below. |
| language | Syntax, execution, suspension, closures, errors and hook comparisons across both execution paths |
| stdlib | Capability policy, library inventory, file lifetimes, clocks, host callbacks and platform differences |
| official-suite | Basic and unreduced portable outcomes, all skips, complete audit and reasons for non-applicability |
| resource-limits | Which host enforces the limits, resource accounting, failure recovery and subprocess behavior |
| assumptions-reviewed | Bounds and assumptions of each Kani harness and Verus model, plus unverified components |
| documentation | Runnable examples, configuration and known differences for this revision |
| licenses | Lua notices, project license, shipped dependencies and retained attribution |
| upstream-policy | Regression cases and decisions for every observed upstream discrepancy |

Record the full reviewed commit SHA in the `revision` field of each
`in-process-abi`, `vm-refinement` and `matched-dynamic` decision. Updating
only the top-level revision leaves those reviews stale. Recheck each
decision against the new implementation and its evidence.
Both `open` arrays must be present and empty to qualify. Preserve open
items when evidence is incomplete. Copy the complete JSON after `Matched dynamic evidence` in the upstream
job into the `matched-dynamic` decision and add an `evidence` link.
The join verifies its revision, run ID and attempt.
Preserve the `wall_ns` object alongside the ratios. Its mode, round and
case keys mirror `rounds`. Each case contains two lists of 21 timed
nanosecond measurements, first Lua then Lunox. Exclude warmups and the
untimed oracle. Both checks recompute each ratio from the two medians. CI records unrounded
speedups and warns on a miss so later checks still run. Qualification
rejects that result. The `matched-dynamic` decision needs
a `rounds` object with `source` and `registers` arrays. Each contains the
three consecutive matched rounds in log order as objects mapping
`startup`, `sum`, `table`, `calls` and `strings` to the reported numeric
wall speedups (reference time divided by Lunox time). In each mode,
the median of the three geometric means and each individual case median
must exceed one. Do not substitute static measurements or path workloads.
Manual evidence still needs review against the logs and proof sources.

The join requires the expected jobs on main, one run and attempt per
workflow, and exact repository, revision and job links. Cancelled, skipped,
pending or unsuccessful jobs cannot provide positive evidence. The input
JSON still has to come from a trusted source. The join does not verify
signatures, infer semantic equivalence or authorize publishing.

### Matched Linux dynamic builds

On x86-64 GNU/Linux with glibc 2.36 or newer, run
`bash scripts/linux-dynamic.sh ohm`. It writes `target/release/lunox`.
The script builds the ordinary CLI as a static library and links it behind
the C main in `c-host/cli.c`. That skips the Rust runtime entry, which reads
the process's memory map at every start. The matched benchmark measures this
binary, not the output of `cargo build`. A plain Cargo build has no C code of
ours and stays supported. The two differ as follows:

- Writing to a closed pipe ends the process with SIGPIPE, as in `lua.c`.
  The plain binary reports the error and exits with status 1. With
  `--native-host` both report it.
- A native stack overflow ends with SIGSEGV at the guard page, as in C Lua.
  The plain binary prints a message and aborts.

The script also groups the functions in `scripts/startup-functions.txt`,
so that starting a VM maps fewer code pages. `scripts/startup-functions.sh`
regenerates that list with valgrind from a one-line script and its reloaded
chunk, read from a file and from stdin. An outdated list costs startup time only.

`python3 scripts/entry_cases.py --plain PATH` compares both with C Lua.

The executable uses PIE, packed relative relocations and GCC's compiler
support archives for unwinding and numeric conversions. It still loads
libc and libm dynamically. Inspect the interpreter with `readelf -lW`
and dependencies with `readelf -dW`. The CI comparison requires the
same NEEDED libraries as the reference executable, runs the compatibility
corpus and repeats both standard benchmark modes three times. Compare
the medians across rounds and keep individual results for noise analysis.
The first pair of measurements uses the ordinary Cargo release binary
with the platform's default compiler support linkage.

For a separate GNU/Linux profile-guided experiment install the matching
`llvm-tools-preview` component (or set `LLVM_PROFDATA`) and run
`python3 scripts/profile_cli.py --pgo` after building the reference.
The optional CI marker is `[pgo-cli]`. The standalone experiment uses fat
LTO, panic unwinding and cold code splitting. Only the compatibility corpus
feeds the profile. The trained binary repeats compatibility and ELF checks
before any timings. Neither the C adapter nor the qualification binary
inherits these settings. These results cannot replace a qualifying round.

### Linux startup diagnostics

Run `python3 scripts/profile_cli.py` after building the reference, or
include `[profile-cli]` in the CI commit message. This compares the control,
fat LTO, size optimization and safe identical code folding in separate
target directories. Each candidate must pass compatibility, match the
reference's dynamic dependencies and retain PIE, immediate binding, full
RELRO and packed relative relocations. The separate `pgo-unwind` experiment
retains the same protections. Earlier logs labeled `pgo` used panic abort.

The additional probes run after timing. `Diagnostic launches` records all
four ABBA cycles for each invocation, with 0 for Lua and 1 for Lunox.
Each row reports wall and child CPU microseconds, minor and major faults,
then voluntary and involuntary context switches. The version banners
differ, so use `-v` only to inspect the cost before running a script.
`Diagnostic footprint KiB` samples a child waiting for stdin, with and
without a preceding `-e` chunk. Restricted runners may report null.
Private dirty memory can include recently written executable pages.
Check the anonymous portion of a file mapping when estimating private
copies. The GNU RELRO segment size alone does not measure those copies.

In [run 52708116439](https://github.com/mkusaka/lunox/actions/runs/52708116439/job/163123403992)
on `936af99`, startup was the only matched case below parity. These are
historical measurements rounded after taking the medians over three rounds.

| Mode | Geometric mean | Startup | Sum | Table | Calls | Strings |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Source | 1.0923 | 0.9104 | 1.1770 | 1.1196 | 1.1009 | 1.1736 |
| Registers | 1.0617 | 0.8933 | 1.1369 | 1.0809 | 1.0824 | 1.1426 |

The empty-stdin median was 83 minor faults for Lua and 112 for Lunox.
The control's code mapping at the stdin probe occupied 196 KiB and
1,028 KiB respectively. Fat LTO reduced Lunox's code residency to
788 KiB while its startup ratios fell to 0.8823 and 0.8656. Compare
wall times as well as memory before selecting a profile.

## Outstanding implementation work

The OPEN ledger in [check-release.py](../scripts/check-release.py) records
known unresolved ABI and proof obligations. Both commands use the ledger
from the checkout being assessed. Run them in the candidate revision.
Qualification merges outstanding items into the review. The release
validator independently rejects green reports while entries remain.
Record additional findings even if they are absent from the ledger.
When closing an item, link the implementation and verification evidence
in the corresponding ABI or verification notes and update the ledger
in the same change. Timing regressions are computed from the candidate's
individual observations on each run.

Each entry closes only on the evidence listed here, at one revision with
completed CI and Extended runs. Split an entry before starting on it if the
work found is larger than its row.

| OPEN entry | Known remaining work | Closing evidence |
| --- | --- | --- |
| Allocation refusal | The parser and call hook differences listed in [c-host.md](c-host.md#operating-limits). The short reader and recursion cases match | The `alloc_test.inc` table matches without normalizing the hook slots, and targeted differential fixtures match the remaining parser allocation paths |
| Compiler refinement | Source has one execution path, the register VM. Most lowering rules have tests or partial models only | One stated theorem per lowering rule |
| Register dispatch composition | A table of the 85 tags that names, for each, the step theorem of the simulation and, for calling tags, the composition of call, return delivery and failure. Empty cells are the remaining work | The register simulation covers all 85 tags including the calling cases |
| Suspension, protection and reentry | Steps of `any_sequence` and `heap_sequence` that the proof unit still writes out itself: pushing and popping Lua and substitution frames, the loop of `finish_close`, the charge of a coroutine's close method, the effects of each arm in `follow_step` and `after_return`, and the loop that parks and takes children with its thread table | Transition proofs whose inputs come from shared kernels |

Both proof entries close on their criterion plus a list of what stays
assumed, as the heap entry did: trait contracts that only tests check
(`Cells`, `ScopeSlot`, `Closing`) and claims about the rest of the VM, such
as hooks and collection between steps. A simulation of the whole concrete
VM is not part of either entry.

The compiler entry closes when each of the 90 lowering rules has a theorem
on the shared lowering that ends in the source meaning of the construct.
These premises may stay, by name, in any rule:

- syntax: the parser builds the stated tree from the tokens. Name
  resolution, attributes and labels are not part of this premise;
- replies: calls and metamethods answer as a `world` that may change the
  heap. A reply neither observes nor changes a fresh table unreachable
  from its operands, outside cells, globals, and the existing heap. The
  dispatch entry covers how replies are requested and delivered;
- closing: leaving a scope runs its close methods under the `Closing`
  contract. The suspension entry covers their execution;
- numbers: conversion between decimal text and binary64 is exact, and a
  binary64 operation is a fixed function of its operands. The folder and
  the VM must be shown to call the same one. Source evaluation may select
  the numeric primitive and operand order using an explicit syntax-only
  rule that agrees with pinned Lua 5.5.1;
- resources: allocation succeeds and a new table is fresh;
- observers: line records, local names and hooks change no value. Tests
  compare what they report.

Unwritten registers in the innermost Lua frame after an unprotected
loader failure closed on `cc74ba06806ac88678fc4d92b17ec63ce6b0d640`.
The [Linux CI job](https://github.com/mkusaka/lunox/actions/runs/53092559890/job/164411567145)
ran the [loader matrix](../c-host/loader_matrix.lua) in the normal and UBSan
C ABI tests. Both runs compared all 480 transcripts directly against
Lua 5.5.1, including the unwritten register values.
[Extended checks](https://github.com/mkusaka/lunox/actions/runs/53092559797)
passed on the same revision. The [register windows](../src/host_windows.rs)
preserve overlapping slots from direct non-variadic calls and clear
inactive values during collection. The matrix also checks collection
between return and failure, and a short intervening call that leaves an
older temporary visible.

Callback depth on the fallback worker stacks closed on `6014284`. The 46-row
table in `alloc_test.inc` matches the reference on both stack sizes in its
[CI run](https://github.com/mkusaka/lunox/actions/runs/52967998719), and its
[Extended run](https://github.com/mkusaka/lunox/actions/runs/52967998887) passed.

Heap reachability, allocation failure and finalization closed on `0fe2f01`,
with completed [CI](https://github.com/mkusaka/lunox/actions/runs/53074373797)
and [Extended](https://github.com/mkusaka/lunox/actions/runs/53074373901) runs.
`collect` marks exactly what the enumerated root lanes reach, every lane
queues its objects through a shared kernel, and `staged` and `offer` cover
refused growth and refused finalizers. `collector_safe` composes the steps on
a model whose list effects come from those kernels. The sweep list and ageing
clauses of its mark step are restated, not derived. This is no proof of the
whole collector: the trait contracts of `src/gc.rs` are tested, and the claims
about the rest of the VM listed under
[Collector transitions](../verification/README.md#collector-transitions) are
assumed.

All five matched dynamic cases exceed parity in both modes on `9f84b56`,
with completed CI and [Extended](https://github.com/mkusaka/lunox/actions/runs/53016793300)
runs. This measures the binary from `scripts/linux-dynamic.sh`. Startup has
the smallest margin, at 1.043 for source and 1.014 for registers. The other
cases are at least 1.236.
