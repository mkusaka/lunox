# Working on Lunox

- Use Ohm locally. Run official Cargo in CI and for release builds. On GNU/Linux use mold.
  Docs write `ohm <command>`. If Ohm is only linked as a rustup toolchain, run `cargo +ohm <command>`.
- Run the Python scripts with 3.10 or newer. The macOS system Python is too old.
- Forbid unsafe Rust throughout first-party code. Keep upstream C in the reference test build only.
- Keep source text and binary chunks consistent. Add regression tests and compare deterministic behavior with Lua 5.5.1. Track divergences and upstream bugs in docs/porting.md.
- Preserve evidence boundaries between executable tests, bounded checks, model proofs and proofs of the implementation. Re-run relevant checks after optimization.
- Keep workflow actions pinned to full commit IDs. Run pinact run -u after editing workflows and review the diff.
- Keep private data, machine-specific paths, generated binaries and local build directories out of commits.

## Orientation

- Source text and binary chunks run in the register VM (`src/bytevm.rs`).
  `src/codegen.rs` lowers source first. `src/vm.rs` holds the VM state,
  library dispatch and loading.
- Native Lua frames that would recurse in Rust are parked on heap frames
  (`src/coroutine.rs`). Depth accounting must match Lua's C call limit.
- The C ABI is `c-host/` (C facade) plus `src/host_*.rs` (VM thread).
  It builds and runs only on Linux.
- `docs/release.md` holds the open work table and closing evidence,
  `docs/porting.md` the known differences, `docs/c-host.md` the ABI limits.
  `verification/README.md` is long. Search it by heading.
- Only the pinned reference built by `scripts/reference.sh` is an oracle.
  Never compare with a system Lua.

## Working order

1. A failure on main comes before new edge cases, proofs or tuning.
   Look at the last *completed* CI and Extended runs. Cancelled or pending
   runs say nothing about the revisions they covered.
2. Then unresolved entries in `OPEN`, smallest closable item first.
3. Before starting an item, name the test, proof unit or CI job that
   closes it. Split items phrased as "arbitrary" or "all" into finite
   cases or one stated theorem. Record new differences you find in
   `docs/porting.md` instead of widening the current item.

## Checks by changed path

| Changed | Run before landing | Needs |
| --- | --- | --- |
| Any Rust | fmt, clippy with `-D warnings`, affected nextest filters | any host |
| `src/` semantics | `compat.py`, `bytecode.py`, `generated.py`, `upstream.py` | reference build |
| `c-host/`, `src/host_*` | `scripts/c-host.sh`, again with `LUNOX_UBSAN=1` | Linux |
| Calls, coroutines, GC, `src/test_*` | `native_cases.py` with the CI arguments, including `--rust-suite` | Linux |
| A kernel or `verification/` | `check_proof_bodies.py`, the affected Verus unit or Kani harness | Verus, Kani |
| `scripts/` | the matching `scripts/test_*.py` | any host |
| Workflows | `pinact run -u` | any host |

A Linux container covers every row on other hosts. Keep its `target`
separate from the host's. Rerun a timeout alone before calling it a failure.
Compare with the reference on x86-64, in the Ubuntu release CI uses. On arm64
the reference itself fails `c-host.sh` and the `script-missing-type` case.
Under Rosetta `tests/limits.rs` fails because the translator runs out of
address space. Run that file natively.

## Landing changes

- Use hosted runners for the heavy checks of a topic branch. A push runs
  CI, which covers the reference comparisons, the C ABI, macOS and Windows.
  `gh workflow run verification.yml --ref <branch> -f suite=verus` adds the
  proofs. Keep local runs to the unit or test being edited. Delete the
  remote branch after it lands. A single suite is not release evidence.

- When hosted runners are backed up, land on the checks above run locally
  at the merged revision. Do not wait for CI. This permits landing only.
  `OPEN` entries, performance results and release evidence still need
  completed CI and Extended runs on one revision.
- Batch finished work into one push. Each push queues over twenty jobs and
  replaces the pending run, so frequent pushes leave no revision verified.
- Measure performance on the hosted x86-64 runner. Local timings can
  only guide an investigation.

## Proof scope

- Prefer Kani on the production function, or a pure kernel shared by the
  runtime and Verus. Both check code that runs.
- Put new pure kernels in `src/kernels/`. The runtime and Verus compile the
  same file there, with contracts the normal build erases. See the top of
  `verification/README.md`.
- `check_proof_bodies.py` still compares text for the kernels that could not
  move. A pinned call site proves nothing about behavior and breaks on every refactor. Do not add one where a
  kernel or an executable test can cover the property.
- State what a new theorem adds to an `OPEN` entry. Skip models that
  do not bring one closer to closing.

## Completion checks for the Lua port

This section addresses whoever coordinates the port. A worker assigned
one stream finishes that stream, reports its evidence and leaves pushes,
`OPEN` and this file to the coordinator.

- Resume from the current main revision and the last unresolved obligation.
  Maintain four independent work streams when available. Refill an idle
  stream from open implementation, proof, differential or performance work.
- Keep an explicit list of outstanding ABI behaviors, proof obligations
  and performance regressions. Check docs/c-host.md, verification/README.md,
  docs/porting.md and the latest benchmark logs before declaring completion.
  A green workflow or a passing release evidence index alone cannot close
  these obligations. When one remains, continue with its next actionable
  step. A status request does not suspend ongoing work.
- Read OPEN in scripts/check-release.py on every restart. Keep it in sync
  with unresolved implementation and proof work. Retire a specific entry
  only with a verifiable resolution. Passing jobs cannot retire entries.
- Match the in-process Lua 5.5.1 ABI against unchanged clients and plugins.
  Check allocator behavior, lifetimes, callbacks, errors and threading
  in addition to exported symbols. Retain reproductions for differences.
- Verify the implementation against the specification. List assumptions,
  counterexamples and missing refinement steps. Do not promote a model
  theorem, harness count or finite test into a whole-VM proof.
- After verification, compare the dynamically linked executables on the
  same runner with the unchanged five-case benchmark. Check source and
  register results separately. Use three matched rounds of 21 samples.
  For each mode require the median of the three geometric means and
  each of the five individual case medians to exceed 1.0. Keep every
  failing mode and case open and investigate reversals. Keep static
  results separate. Recheck correctness after each optimization.
- Before reporting completion, check all of the above against the same
  revision along with the actual outcomes of CI and Extended checks.
  Preserve open work across handoffs and record external blockers precisely.
