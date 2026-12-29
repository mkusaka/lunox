# Evidence and open obligations

The Kani harnesses in src/opcode.rs and src/ops.rs exercise the Rust
implementation of layout extraction and signed-count logical shifts.
Run them with upstream Rust and cargo kani. The Verus file models the
instruction encoding independently. Passing the lemmas alone would not
establish correspondence with executable code.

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
these two Verus models are standalone and not a refinement proof.
