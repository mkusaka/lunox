# Evidence and open obligations

Kani harnesses check the implementation. See src/opcode_proofs.rs
for field extraction, typed dispatch and signed operands, src/ops_proofs.rs
for shifts and small-domain division, and src/numeric_loop.rs for distance
and decrement, and src/integer_body.rs for the six modular integer operations. The validator harnesses in src/validate_proofs.rs compare frame intervals,
signed branch destinations and biased JMP decoding with widened arithmetic.
CI runs `cargo kani --lib --no-default-features` to omit the process-wide
signal handler. The Verus models are
independent of the crate and require a separate verifier invocation per
file. Run `verus --crate-type lib verification/instruction.rs` for the
instruction encoding model.

No proof result is claimed without a successful verifier run on that revision.
Open work includes proving program-counter and frame bounds across instructions,
upvalue lifetime, GC reachability with weak references and finalization,
compiler preservation of multiple results and side effects, and the relation
between the Lua source semantics and the VM. Host callbacks and system libraries
are outside the current model. No shared threaded VM state is modeled by Loom.

Run `verus --crate-type lib verification/floor.rs` for the abstract division
adjustment lemma. It assumes a valid truncating quotient/remainder pair and
models unbounded integers. The wrapping machine operation needs separate
checking. The Kani harnesses are compiled with the production crate, while
the Verus models are standalone and not a refinement proof.

Run `verus --crate-type lib verification/border.rs` for the table length
search model. It proves that the returned integer is zero or present, and
its successor is absent, even with holes. The caller provides a witness
that at least one key in 1..=upper is missing. The runtime uses one more
than the number of live keys for this bound. The model does not prove
storage bookkeeping or the refinement from hash lookups to a boolean slice.

Run `verus --crate-type lib verification/loops.rs` for integer FORPREP.
The increasing and decreasing lemmas prove that the last value selected by
the quotient stays inside the bound and one more step crosses it. Their
premises exclude empty loops and assume a rounded limit. A separate Kani
harness checks the full-width distance and signed counter decrement. Neither
covers floating conversion, debug writes or preservation by the compiler.
The signed division Kani harness covers pairs of i8 widened to i64.

Run `verus --crate-type lib verification/mark.rs` for the abstract marking
model. Rounds propagate strong edges from marked objects and ephemeron
values only when both table and key are live. The proofs establish
monotonicity, root preservation, containment in every closed superset of
the roots and leastness at convergence. For any finite enumeration covering a closed heap containing the roots,
each changing round strictly decreases its unmarked position count.
This proves convergence within the enumeration length even with duplicate
positions. Concrete
worklist refinement, resurrections and finalizer ordering remain open.


The loop model also proves deferred write-back equivalent to repeated
writes to the same slot for every finite sequence of indices and total
binary operation. It assumes a pre-resolved destination, no intervening
observers and the same index sequence in both evaluations. It does not
prove that the AST classifier rules out every observer. The fast path
declines budgets, enabled hooks, pending GC work, globals, nonintegers
and expressions that may call user code. tests/integer_body.rs compares
it with budgeted execution. Kani checks the operations against widened
integer arithmetic followed by conversion to signed 64-bit values.

Run Verus separately on `verification/frame.rs` and `verification/control.rs`.
They check arithmetic for register spans, fixed CALL and TFORCALL ranges,
and forward and backward branches from the post-fetch instruction pointer.
The validator applies the corresponding Rust predicates. This does not
prove reachability or register initialization across the control-flow graph.

The `verification/store.rs` model proves the last value at each table and
integer-key pair and preservation of untouched addresses. Splitting a batch
at a polling boundary preserves the result when execution resumes unchanged.
The model assumes resolved addresses and values and no intermediate observers.
It does not establish metatable guards or concrete storage correctness.

In `src/integer_body.rs`, the batch harnesses check iteration conservation
across the full unsigned residual range, a one-step store and a bounded
nine-term sum. They do not establish the soundness of resolving every
candidate AST or the effects of asynchronous process signals.

## Compiler operands and frame sizes

The four Kani harnesses in `src/codegen_proofs.rs` call production helpers
from `src/compiler.rs` and `src/codegen.rs`. They are included by
`cargo kani --lib --no-default-features`. Each obligation quantifies over
the full Rust input types on the selected target.

- Constant indices through 255 fit an inline operand. For a valid register
  (0 through 254), a constant load uses LOADK through index 131071, then
  LOADKX followed by EXTRAARG through index 33554431. The check decodes
  the emitted words, including opcode numbers and destination, and checks
  rejection outside both bounds.
- One register reservation must preserve the previous frame size or extend
  it exactly to the requested register plus one, with no wrapped size.
- The direct call bound compares hidden slots, function and argument slots,
  and live locals with 255 using a widened sum. If the number of bindings
  bounds the number of live locals, a successful check with that upper
  bound permits skipping the exact count.
- A signed immediate and its original metamethod operand must both fit the
  biased byte representation. The check includes negation, for which 128
  is a valid input operand but −128 cannot be encoded.

These checks assume a supplied constant index. They do not prove interning,
pool membership, the classification of locals, register lifetimes across
instructions, or equivalence of the chosen arithmetic and metamethod
operations. The Rust boundary tests run separately from the verifier.

## Diagnostic stack

Two Kani harnesses in `src/test_stack.rs` call the implementation used
by the opt-in API interpreter. They cover signed 64-bit indices and
rotation counts with 0–68,000 live slots and 0–255 upvalues. The first
checks resolved stack and registry-relative addresses against their
original indices. The second checks that the rotation of a nonempty
suffix normalizes to an in-range shift congruent to the requested count,
and that an empty suffix or excessive count is rejected. They leave token
parsing, slot lifetimes, calls and GC to independent runtime checks.
