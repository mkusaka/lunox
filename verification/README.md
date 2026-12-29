# Evidence and open obligations

[Verification CI](../.github/workflows/verification.yml) runs
`cargo kani --lib --no-default-features` on the selected Rust target,
omitting the optional process-wide signal handler. Each Verus file is a
standalone model. Run a model with a command such as
`verus --crate-type lib verification/instruction.rs`. Check the verifier
logs for the exact revision before reporting a property as verified.
Adding a harness or passing a Rust test alone provides no verifier result.

## Instructions and validation

| Kani source | Inputs and assertions | Outside the check |
| --- | --- | --- |
| [opcode_proofs.rs](../src/opcode_proofs.rs) | All 32-bit words. Reconstruct fields, check signed biases, accept tags 0–84 and preserve the tag in the decoded enum | Opcode implementation and mapping of each tag to its Lua name |
| [validate_proofs.rs](../src/validate_proofs.rs) | Target-width register ranges, signed 64-bit branch offsets, and encoded jump destinations with an in-bounds instruction pointer | A destination being a valid instruction boundary, paired instructions and open result flow |
| [ops_proofs.rs](../src/ops_proofs.rs) | All signed 64-bit values and counts for the shift helper. Division of signed 8-bit pairs widened to 64 bits, including zero divisors. Every signed 64-bit dividend with divisor −1, including the wrapping minimum | Dispatch through metamethods and general full-width signed division |

The [instruction model](instruction.rs) covers partitioning a word and
reconstructing register field A. Encoding and decoding a word leave
the semantics of the resulting VM transition open.

## Arithmetic and runtime models

Run `verus --crate-type lib verification/floor.rs` for the abstract division
adjustment lemma. It assumes a valid truncating quotient/remainder pair and
models unbounded integers. The separate Kani check for divisor −1 requires a zero
remainder and checks that the minimum signed dividend wraps to itself.

Run `verus --crate-type lib verification/border.rs` for the table length
search model. It proves that the returned integer is zero or present, and
its successor is absent, even with holes. The caller provides a witness
that at least one key in 1..=upper is missing. The runtime uses one more
than the number of live keys for this bound. The model does not prove
storage bookkeeping or the refinement from hash lookups to a boolean slice.

Run `verus --crate-type lib verification/loops.rs` for integer FORPREP.
The increasing and decreasing lemmas prove that the last value selected by
the quotient stays inside the bound and one more step crosses it. Their
premises exclude empty loops and assume a rounded limit. The Kani harness in
`src/numeric_loop.rs` calls `Control::prepare` and, for nonempty loops,
`Control::advance` once. It checks all signed 64-bit endpoint pairs for
steps 1, −1, 2, −2 and the minimum signed integer against widened arithmetic.
It checks the initial count, the transition decision and the resulting
index and counter, including a failed advance. Rust tests additionally
exercise steps 3, −3 and the largest signed integer at selected endpoints,
and rejection of a zero step. Arbitrary steps, floating conversion, debug
writes and preservation by the compiler remain outside this harness.

Run `verus --crate-type lib verification/mark.rs` for the abstract marking
model. Rounds propagate strong edges from marked objects and ephemeron
values only when both table and key are live. The proofs establish
monotonicity, root preservation, containment in every closed superset of
the roots and leastness at convergence. For any finite enumeration covering
a closed heap containing the roots, each changing round strictly decreases
its unmarked position count.
This proves convergence within the enumeration length even with duplicate
positions. Concrete worklist refinement, resurrection and finalizer
ordering remain open.

## Loop optimizations and frame bounds

The loop model also proves deferred write-back equivalent to repeated
writes to the same slot for every finite sequence of indices and total
binary operation. It assumes a pre-resolved destination, no intervening
observers and the same index sequence in both evaluations. It does not
prove that the AST classifier rules out every observer. The source VM
checks for a step budget, active hooks, a due GC step, call depth and
allocation fault injection before attempting this optimization. It can
resolve certain local leaf calls and indexed stores. An indexed store
can grow a table and fail. [Integer loop tests](../tests/integer_body.rs)
and [store tests](../tests/loop_stores.rs) compare selected cases with
ordinary evaluation. Kani checks six operations against widened integer
arithmetic followed by conversion to signed 64-bit values.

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

Two further Kani harnesses in `src/test_api.rs` exercise the resumable
diagnostic calls. For every signed context index and combination of
suspension and failure, the first checks whether to return directly,
continue the same program, or select a continuation. A protected error
takes precedence over a prior yield. The second checks result counts
against a widened sum for the 68,000-slot limit. It covers fixed and
multiple results and preserves the error object even when the caller
requested zero results. These checks cover the transition helpers only.
They leave scheduler ordering, register restoration, closer execution,
upvalue sharing and GC reachability to separate tests and proofs.

## Table capacity arithmetic

Three Kani harnesses in `src/table_growth.rs` exercise the scalar helpers
used by `src/storage.rs`. They compare target-width calculations with
`u128` arithmetic over all input words for the selected target width.
Each target needs its own verifier run.

- The initial reservation accepts at most 16,777,216 slots in total
  after rounding the nonzero hash hint up to a power of two. A zero
  hash hint stays zero. The harness compares admission for the raw
  hint and its rounded representation whenever both fit the target.
- Growth rounds up to the smallest representable power of two, including
  a quarter of the entry count as extra space after deletions. The helper
  rejects requests above the largest representable power of two.
- A candidate array prefix must add keys and have one occupied entry per
  three slots or better. Accepted partitions preserve the total number
  of entries, including the key being inserted.

The last check assumes the caller supplies histogram counts. It tests one
candidate at a time. Selecting the largest eligible prefix, constructing
the histogram, moving entries, allocation success and peak resident memory
remain outside these obligations. A randomized Rust test compares updates
and iteration with a `BTreeMap` model. See the
[allocation pressure tests](../docs/embedding.md#test-allocation-pressure)
for checks that exercise actual reservations.

## Next checks against the runtime

These are open obligations. Each item identifies an observable failure
that the current arithmetic checks and abstract models can miss.

1. **Table migration.** Exercise insertion and deletion across a resize
   with a bounded set of integer and string keys. Compare lookup,
   iteration and live counts with an independent map after each step.
   Inject failure before migration and check that the old entries survive.
   Check that constructor emission and decoding supply the expected
   hints, including a final expression with a variable number of results.
2. **GC and close ordering.** Compare a small concrete heap with the
   closure computed by the marking model. Include suspended registers,
   shared upvalues and weak keys. Check that weak values clear before
   resurrection, that live IDs never enter the free list, and that a
   finalizer cannot deliver debug hooks while it runs. Check hook
   restoration after both successful and failing finalizers.
3. **Bytecode control flow.** For short validated instruction sequences,
   check every successor against the actual dispatch step. Include
   jumps around `EXTRAARG`, skipped comparisons, open calls and variable
   result counts. Require the consumer to see the producer's stack top.
4. **Machine arithmetic.** Extend the first-step check to arbitrary
   nonzero steps and establish a repeated-step invariant. For signed
   divisors other than zero and −1, verify the floor division identity
   and remainder bounds over the full machine range.

End-to-end equivalence between source execution and generated bytecode
remains open, including side effects, error objects, yielded calls and
multiple return values. Host callbacks and system libraries are outside
these models. There is no Loom model for a shared threaded VM.
