# Evidence and open obligations

[Verification CI](../.github/workflows/verification.yml) runs
`cargo kani --lib --no-default-features` on the selected Rust target,
omitting the optional process-wide signal handler. Each Verus file is a
standalone verification unit. Before running Verus, use
`python3 scripts/check_proof_bodies.py` to compare the executable kernels
with the runtime after stripping common leading indentation. This checks
the named Rust signatures and complete bodies against the marked portions
of their Verus counterparts. It is a source consistency check. It does
not prove the extraction script, the compiler, or the surrounding dispatch.
Run an individual unit with a command such as
`verus --crate-type lib verification/instruction.rs`. Check the verifier
logs for the exact revision before reporting a property as verified.
Adding a harness or passing a Rust test alone provides no verifier result.

## Instructions and validation

| Kani source | Inputs and assertions | Outside the check |
| --- | --- | --- |
| [opcode_proofs.rs](../src/opcode_proofs.rs) | All 32-bit words. Reconstruct fields, check signed biases, accept tags 0–84 and preserve the tag in the decoded enum | Opcode implementation and mapping of each tag to its Lua name |
| [validate_proofs.rs](../src/validate_proofs.rs) | Target-width register ranges, signed 64-bit branch offsets, and encoded jump destinations with an in-bounds instruction pointer | A destination being a valid instruction boundary, paired instructions and open result flow |
| [ops_proofs.rs](../src/ops_proofs.rs) | All signed 64-bit values and counts for the shift helper. Division of signed 8-bit pairs widened to 64 bits, including zero divisors. Every signed 64-bit dividend with divisor −1, including the wrapping minimum | Dispatch through metamethods. The separate Verus kernel covers full-width signed division |

The [instruction model](instruction.rs) covers partitioning a word and
reconstructing register field A. A separate proof connects decoded
operands to register transitions for the fragment below.

## Register transition simulation

Run `verus --crate-type lib verification/register.rs`. The [register
model](register.rs) executes a word stream against a vector of independent
registers and a constant pool. The reference semantics uses immutable
sequences. For every initial state and finite instruction count for which
the reference trace is defined, `execute` succeeds and returns the same
program counter and register contents. Code and constants are unchanged.
The proof relates each step to a functional update and uses the remaining
trace as the loop invariant. Backward branches are allowed. The count
measures dispatched instructions, so a consumed helper word or skipped
instruction does not count as another dispatch.

The simulation admits 38 primary opcode tags under these conditions.

| Family | Admitted transitions |
| --- | --- |
| Transfers | MOVE, LOADI, LOADK, LOADKX followed by EXTRAARG, LOADFALSE, LOADTRUE and LFALSESKIP |
| Integer arithmetic | ADD, SUB, MUL, their constant forms and ADDI, with signed 64-bit wrapping |
| Bit operations | BAND, BOR, BXOR, their constant forms, SHL, SHR, SHLI and SHRI on integers |
| Control | JMP, TEST, TESTSET and the nil check and backward jump of TFORLOOP |
| Integer comparisons | EQ, LT, LE, EQK, EQI, LTI, LEI, GTI and GEI with integer operands and no floating immediate |
| Assertions | ERRNNIL when the register is nil |

The trace requires valid indices and in-bounds branch targets. Comparisons
and tests consume a paired JMP or skip it, with both successors in bounds.
Arithmetic and bit operations consume a following MMBIN, MMBINI or MMBINK
word without invoking a metamethod. The model represents other values
by opaque identities when only copying or testing truth. It models
right-shift counts by wrapping subtraction from zero.

The source checker compares the complete `branch_target`, `primitive_integer`
and `shift` bodies. It also checks wire numbers, ten operand method bodies,
the truth expression and eight dispatch arm groups in [bytevm.rs](../src/bytevm.rs)
starting at Move, Loadi, Loadk, Loadkx, Loadfalse, Jmp, Test and Tforloop.
These checks cover the selected text. The model supplies its own frame
accessors and decoding for the admitted tags. It specializes arithmetic
and comparison dispatch to integer inputs. It does not prove that the
validator establishes the trace preconditions, that shared runtime cells
refine the vector representation, or that every opcode dispatch, error,
hook, collection or suspended call agrees with Lua.

## Arithmetic and runtime models

[`floor.rs`](floor.rs) verifies the signed `floor_pair` kernel from
[`src/ops.rs`](../src/ops.rs) on every pair of `i64` values. Zero divisors
return `None`. The minimum dividend with divisor −1 returns the minimum
and a zero remainder. In every other case the postcondition uses mathematical
integers to check the quotient identity, the remainder sign and the strict
bound on its magnitude. The proof derives truncating division from Euclidean
division and verifies the sign-mask test and that the adjustment fits.
Kani independently checks the error wrapper on a small domain and every
dividend with divisor −1.

Run `verus --crate-type lib verification/border.rs` for the table length
search model. It proves that the returned integer is zero or present, and
its successor is absent, even with holes. The caller provides a witness
that at least one key in 1..=upper is missing. The runtime uses one more
than the number of live keys for this bound. The model does not prove
storage bookkeeping or the refinement from hash lookups to a boolean slice.

Run `verus --crate-type lib verification/loops.rs` for integer FORPREP.
The increasing and decreasing lemmas prove that the last value selected by
the quotient stays inside the bound and one more step crosses it. Their
premises exclude empty loops and assume a rounded limit. The executable
`integer_remaining` contract also covers empty ranges and all signed
endpoints with any nonzero signed step. It establishes a live-loop
invariant over the current index, signed step, rounded bound and unsigned
remaining count. The `integer_next` transition preserves that invariant
and strictly decreases the residual count, or terminates exactly when
the next index would exceed the bound. The mathematical candidate past
the last iteration need not fit in `i64`. These proofs assume successful
numeric conversion, no external writes and intact counter bits across
register transfers. The Kani harness in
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
positions.

The queue proof in the same file replays any finite expansion order
that processes only previously queued objects. Each pop discovers
ordinary successors, values waiting on this key, and entries whose key
was already marked when their table was expanded. This includes a table
used as its own key. When the sets of expanded and discovered objects
coincide, the result equals the fixed point of the round-based model.
The proof uses sets and permits redundant pops. It leaves concrete
queue storage, iteration order, and finalization to other checks.

Two Kani harnesses in [`src/gc_edges.rs`](../src/gc_edges.rs) check the
runtime's entry classifier on symbolic table IDs, both weakness flags,
key liveness and absent or present object endpoints, and the two-way
index translation between a finite table/function arena and the sweep
bitmap when its size is representable. Threads have no bitmap position.
Tests compare the collector with a synchronous three-node reference
closure for 2,048 combinations of roots, strong links, optional entries
and weak modes. A suspended coroutine test checks a key retained and
then cleared through a shared upvalue. These checks do not establish
completeness of root discovery in arbitrary programs.

Run `verus --crate-type lib verification/bitmap.rs` to verify the executable
`entry_edges`, `slot` and `object` helpers. The first checks key retention
and value admission for each object variant against the weak flags and
the supplied marked-set lookup contract. It leaves correctness of the
lookup and subsequent queue processing to separate checks.
For representable arena sizes and valid IDs,
the helpers preserve each slot and non-thread object on a round trip.
Tables precede functions, distinct objects never share a slot, and threads
are excluded. The checker compares the Object and Target variants and all three
kernel bodies with the runtime. Arena bounds, bitmap allocation and the contents
of the mark and free sets remain caller obligations.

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
ordinary evaluation. The projection lemmas require one copy with no
intermediate observers, reading either the index, an invariant input or
the destination itself. The last case is idempotent. No lemma establishes
that every AST selected by the optimizer meets these assumptions.
Kani checks six operations against widened integer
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

Three further Kani harnesses in `src/integer_body.rs` check iteration
conservation across the full unsigned residual range, one step of
`run_batch` and a nine-term sum. The one-step check compares the result
with `Source::eval` and verifies the next operand and termination. It
does not execute the destination write. The checks leave AST selection
and the effects of asynchronous process signals open.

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

Three Kani harnesses in `src/test_stack.rs` call the implementation used
by the opt-in API interpreter. They cover signed 64-bit indices and
rotation counts with 0–68,000 live slots and 0–255 upvalues. The first
checks resolved stack and registry-relative addresses against their
original indices. The second checks that the rotation of a nonempty
suffix normalizes to an in-range shift congruent to the requested count,
and that an empty suffix or excessive count is rejected. The third checks
that freezing a valid negative index before pushing arguments preserves
its address, as does adjusting it by the number pushed. They leave token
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

Four Kani harnesses in `src/table_growth.rs` exercise the scalar helpers
used by `src/storage.rs`. Each target needs its own verifier run.

The `implicit_table_keys_round_trip` harness checks `slot_key` and
`array_offset` in both directions. Slot indices are restricted to
`i < isize::MAX`, which includes every allocated array slot. Keys range
over all signed 64-bit integers. Nonpositive keys and keys that do not
fit in `usize` have no array offset. The harness does not model sparse
lookup, allocation, migration or GC.

The other three checks compare capacity calculations with `u128`
arithmetic over all input words for the selected target width.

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

## Register loops

Run `verus --crate-type lib verification/batch.rs` to check the
`Update::batch` kernel against a sequence of ordinary integer updates.
The contract covers every length from 1 through 1,024, all signed 64-bit
initial values, start indices, steps and operands, and all four update
variants. Each visit uses the corresponding index and reduces its result
modulo 2^64. Induction relates those visits to the closed form and checks
the wrapping calculations in the executable method. The source checker
compares the enum variants and method signature and body with
`src/register_loop.rs`. Dispatch, alias checks, hook scheduling and
preservation of side effects remain outside this proof.

The [Kani register batch harness](../src/register_loop.rs) compares
`AddIndex` and `Index(0)` with widened arithmetic modulo 2^64 for a full
1,024-visit batch. The initial value, start and step range over all signed
64-bit integers. A separate Rust test exercises those same two updates
at every length on selected inputs. Neither the Kani check nor the Verus
kernel proves loop recognition, writes to captured variables, table stores,
cancellation of paired string reversals or the handoff to ordinary dispatch
for the final iterations.

## Register helper checks

Six Kani harnesses in [bytevm_proofs.rs](../src/bytevm_proofs.rs) call
the production scalar helpers.

- `result_end` consumes an open top exactly once. A fixed count preserves
  the saved top and detects end-position overflow.
- `split_range` partitions a valid range into fixed registers and spill
  positions without changing the length or the position of any argument.
- `select_offset` computes a suffix for a signed integer selector when
  the borrowed tail contains the entire suffix. The tail length is
  assumed to be at most the full argument count.
- Numeric and generic loop destinations use the post-fetch PC. The
  harness assumes paired Bx fields and an in-bounds loop tail.
- The add and subtract forms use arbitrary signed 64-bit operands.
  A separate multiplication harness checks MUL and MULK with an
  arbitrary signed 64-bit accumulator and a factor from 0 through 255.

These properties concern scalar positions, arithmetic and branch
destinations. They leave copying, aliasing and the dispatch guards open.

## Open register results

The fixed frame proofs leave variable-length results open. The
[frame tests](../src/bytevm.rs) exercise range bounds, expansion of the
scalar tail into register slots and tracing after a collectable value
enters the tail. The [register tests](../tests/register_loop.rs) compare
budgeted and unbudgeted execution of stripped and unstripped chunks.
Cases include open calls, varargs, constructors and debug hook access.

The source and register evaluators can use `select_tail` for a native
`select` count or a suffix available in the borrowed tail. Tests cover
positive and negative positions, a count, an empty suffix and a rebound
callee. The Kani and Verus checks do not prove tail storage, hook
visibility, GC reachability or equivalence of this shortcut to a call.

## Next checks against the runtime

These are open obligations. Each item identifies an observable failure
that the current arithmetic checks and abstract models can miss.

1. **Table migration.** Exercise insertion and deletion across a resize
   with a bounded set of integer and string keys. Compare lookup,
   iteration and live counts with an independent map after each step.
   Inject failure before migration and check that the old entries survive.
   Check that constructor emission and decoding supply the expected
   hints, including a final expression with a variable number of results.
2. **GC and close ordering.** Extend the queue invariant to the concrete
   pending map and the second mark pass. Prove the finalization and hook
   ordering currently exercised by the resurrection, weak-key, suspended
   upvalue and failed-finalizer tests.
3. **Bytecode control flow.** For short validated instruction sequences,
   check every successor against the actual dispatch step. Include
   jumps around `EXTRAARG`, skipped comparisons, open calls and variable
   result counts. Require the consumer to see the producer's stack top.
4. **Machine arithmetic.** Connect numeric coercion and floating-limit
   rounding to integer preparation and prove preservation of the count
   bit pattern across all frame moves and conversions.

End-to-end equivalence between source execution and generated bytecode
remains open, including side effects, error objects, yielded calls and
multiple return values. Host callbacks and system libraries are outside
these models. There is no Loom model for a shared threaded VM.

## Sparse unpack

`verification/unpack.rs` checks the offset calculation shared with
`src/table.rs`. Its separate finite-chain model relates filling holes in
source-first order to ordinary lookup, treating only absence as nil.
The Kani harness in `src/unpack_proofs.rs` also checks both index-to-slot
directions for all admitted signed intervals, including ranges spanning
zero. These proofs assume a stable sequence of tables. The runtime
resolves the chain after evaluating length and retains per-key lookup for
cycles, non-table fallbacks, large scans and budgeted execution.
`tests/unpack_proxy.rs` exercises those dispatch choices and reentrant
callbacks. The seeded differential tests compare overlapping layers,
false values and both extremes of the signed index range.
