# Working on Lunox

- Use Ohm locally. Run official Cargo in CI and for release builds. On GNU/Linux use mold.
- Forbid unsafe Rust throughout first-party code. Keep upstream C in the reference test build only.
- Keep source and register execution consistent. Add regression tests and compare deterministic behavior with Lua 5.5.1. Track divergences and upstream bugs in docs/porting.md.
- Preserve evidence boundaries between executable tests, bounded checks, model proofs and proofs of the implementation. Re-run relevant checks after optimization.
- Keep workflow actions pinned to full commit IDs. Run pinact run -u after editing workflows and review the diff.
- Keep private data, machine-specific paths, generated binaries and local build directories out of commits.

## Completion checks for the Lua port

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
