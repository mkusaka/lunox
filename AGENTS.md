# Working on Lunox

- Use Ohm locally. Run official Cargo in CI and for release builds. On GNU/Linux use mold.
- Forbid unsafe Rust throughout first-party code. Keep upstream C in the reference test build only.
- Keep source and register execution consistent. Add regression tests and compare deterministic behavior with Lua 5.5.1. Track divergences and upstream bugs in docs/porting.md.
- Preserve evidence boundaries between executable tests, bounded checks, model proofs and proofs of the implementation. Re-run relevant checks after optimization.
- Keep workflow actions pinned to full commit IDs. Run pinact run -u after editing workflows and review the diff.
- Keep private data, machine-specific paths, generated binaries and local build directories out of commits.
