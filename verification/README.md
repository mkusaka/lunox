# Evidence and open obligations

Six Kani harnesses check the implementation. See src/opcode_proofs.rs
for field extraction, typed dispatch and signed operands, src/ops_proofs.rs
for shifts and small-domain division, and src/numeric_loop.rs for distance
and decrement. CI runs cargo kani --lib. The five Verus models are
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
the roots and leastness at convergence. They assume convergence. Concrete
worklist refinement, resurrections and finalizer ordering remain open.
