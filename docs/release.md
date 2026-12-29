# Release qualification

The intended initial target is Rust embedding and CLI execution of trusted
Lua 5.5.1 programs. Native extensions require a separate implementation
decision. This project does not provide a drop-in C ABI. See
[the source map](porting.md) for the language and library work in M1–M6.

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
| M8 test strength | Extended checks for fuzz, coverage, opcodes and operators | Preserve reproductions, inspect surviving mutations and uncovered branches |
| M9 verification | Kani on the Rust crate and Verus on the [models](../verification/README.md) | Record each harness, domain and assumption separately. Recheck after changes |
| M10 performance | `python3 scripts/bench.py --samples 21` | Paired medians, command output equality, build flags and reference version |
| M11 operational tests | `ohm run --release --example soak -- 100000` and `python3 scripts/upstream.py --large` | Repeated invocations, error recovery, memory high-water mark and GC latency |
| M12 release | `python3 scripts/check-release.py REVISION REPORT.json` | Same-revision evidence, manual review, platform results and known differences |

The release report contains a full Git SHA in `revision` and a `checks` map.
Each name in `REQUIRED` in the script needs a boolean `passed` and an
`evidence` string identifying the reproducible result. This command checks
the report structure only. It cannot establish the truth of the entries.
A scheduled build on a different commit cannot qualify a new release.
Check the SHA of [Extended checks](../.github/workflows/verification.yml)
and dispatch it manually on the candidate revision if needed.
Changes under `src/` trigger it on push. The workflow uses the benchmark
default of 11 samples. The manual command above uses 21 for a longer run.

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
  Lua's native test module, platform-specific commands and full suite remain
  separate obligations. A failed expectation in both interpreters should be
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
  cooperative scheduling. There is currently no shared-memory protocol
  for Loom to explore.

## Historical measurements

The [extended run on 749a97a](https://github.com/mkusaka/lunox/actions/runs/52481064340)
executed 100,000 soak cycles in 10.062 seconds with peak RSS 5,024 KiB.
Collection calls measured 12,559 ns median, 19,960 ns p99 and 75,904 ns
maximum. The five process benchmarks gave a geometric mean throughput
ratio of 0.189 relative to C Lua. Line coverage was 90.81%. Kani passed
three harnesses. The basic suite failed on that revision. These values
describe a single hosted run and are not release thresholds.
