# Evidence and open obligations

[Verification CI](../.github/workflows/verification.yml) runs
`cargo kani --lib --no-default-features` on the selected Rust target,
omitting the optional process-wide signal handler. Three jobs read the
pinned compiler's library proof inventory after code generation. Each
runs every third fully qualified name in sorted order with exact filters.
[The shard runner](../scripts/kani_shard.py) compares the actual starts
with its assigned names and requires success. Shard zero also checks the
C harnesses. Release evidence requires all three jobs in one attempt.
Each top-level Rust file in this
directory is a Verus unit. The register unit includes the modules in
`fragments/`. Most kernels are one file that both the runtime and Verus
read, see [Shared kernels](#shared-kernels). Before running Verus, use
`python3 scripts/check_proof_bodies.py` to check the link for the rest.
It compares their Rust signatures and complete bodies with the marked
portions of the Verus copies and pins selected call sites. It is a source
consistency check. It does not prove the script, the compiler, or the
surrounding dispatch.
Run an individual unit with a command such as
`verus --crate-type lib verification/instruction.rs`. Check the verifier
logs for the exact revision before reporting a property as verified.
Adding a harness or passing a Rust test alone provides no verifier result.

## Shared kernels

Files in [src/kernels](../src/kernels) are compiled by the runtime and read
by Verus. There is no second copy. A unit includes its kernel with
`#[path = "../src/kernels/<name>.rs"] mod kernels;` and holds the spec
functions and lemmas that the contracts name. The contracts sit on the
Rust functions as `#[cfg_attr(verus_keep_ghost, verus_spec(...))]`, on
loops as the same attribute with `invariant` and `decreases`, and proof
steps as `#[cfg(verus_keep_ghost)] proof! { ... }`. Only Verus sets
`verus_keep_ghost`. An ordinary build drops all three before name
resolution, so it stays on stable Rust, needs no Verus crate and compiles
the plain function. Attributes on a loop must be in statement position.

A kernel takes the types it names from `super` under Verus. When a unit
declares a smaller projection of a runtime type, the body is shared but
the theorem is about the projection. `check_proof_bodies.py` requires a
contract on every kernel function and loop, a unit that includes every
file and no `external`, `assume` or `admit`. Verus silently ignores a
function that lacks the attribute. For the shared functions the script
otherwise pins call sites only. It still compares the bodies of the rest,
which are mostly methods on VM types.

## Source punctuation

The [lexer](../src/lexer.rs) harness
`punctuation_is_the_longest_matching_prefix` checks every byte prefix of
length zero through three, the maximum Lua symbol width. It compares the
production byte patterns with independent single, paired and triple
punctuation rules and checks the exact spelling returned. An exhaustive
short-input test also compares the previous ordered symbol scan.
The [prefix scanner proofs](lexer.rs) check the executable loops on
arbitrary byte slices. The identifier ends at the first invalid byte.
Every consumed byte is ASCII and a digit can occur only after the first
byte. The literal run stops before the first delimiter, escape, CR or LF,
including when both stop bytes coincide. The source checker also anchors
the identifier split before keyword lookup. Tests compare both loops
with independent scans over every two-byte prefix followed by `_0`.
Keyword classification, escape decoding and complete token sequencing
remain outside these proofs.

## Instructions and validation

During reference setup, [check_wire.py](../scripts/check_wire.py) generates
C11 static assertions from the Rust opcode list. These check all 85 names
and numbers, field offsets and widths, signed biases and word size against
the pinned Lua headers. Kani checks the Rust accessors for arbitrary words.
Neither comparison verifies the behavior of the C handlers.

The dense-write harness in [storage.rs](../src/storage.rs) covers
arbitrary initial indexes and counts. It assumes a representable vector
with length at most capacity and verifies slot bounds, run endpoints and
the fallback condition. Allocation, table mutation and actual signal delivery are tested
separately.

| Kani source | Inputs and assertions | Outside the check |
| --- | --- | --- |
| [io.rs](../src/io.rs) | For any limit and representable line length, a direct print to an empty sink accepts exactly when separate text and newline checks would both pass | Rendering, hook scheduling, writer failure and flushing |
| [opcode_proofs.rs](../src/opcode_proofs.rs) | All 32-bit words. Reconstruct fields, check signed biases, accept tags 0–84 and preserve the tag in the decoded enum | Opcode implementation and mapping of each tag to its Lua name |
| [validate_proofs.rs](../src/validate_proofs.rs) | Target-width register ranges, signed 64-bit branch offsets, encoded jump destinations, branch-entry restrictions and open-list adjacency for arbitrary pending bases | Whole-prototype reachability and initialization of every operand |
| [ops_proofs.rs](../src/ops_proofs.rs) | All signed 64-bit values and counts for the shift helper. Division of signed 8-bit pairs widened to 64 bits, including zero divisors. Every signed 64-bit dividend with divisor −1, including the wrapping minimum | Dispatch through metamethods. The separate Verus kernel covers full-width signed division |

The [instruction model](instruction.rs) covers partitioning a word and
reconstructing register field A. A separate proof connects decoded
operands to register transitions for the fragment below.

[flow.rs](flow.rs) verifies the Rust bodies of `top_flow`, `advance_top`
and `check_entry` for every u32 word and every pending base.
The model groups opcodes with the same default flow and branch behavior
and erases the diagnostic text from the underlying opcode decoder. Kani
independently checks the real decoder. A loop over the stream of
instruction starts accepts exactly when each open consumer is preceded
by an open producer at or above its first input and no earlier open
output is skipped. This covers empty lists, simultaneous consumption
and production and a terminal tail call. The scan assumes a separate
structural check for instruction widths, jump target arithmetic and fallthrough.
Branch admission rejects orphan open consumers, arithmetic and EXTRAARG
suffixes, TFORLOOP and VARARGPREP.

The source-checked `fetch_word`, `fetch_extra`, `fetch_arithmetic`,
`jump_pc` and `paired_jump` bodies cover arbitrary PCs and slice lengths,
including failed fetches, malformed suffixes and out-of-bounds jumps.
Errors use static strings in this model. The conditional edge proof
composes skip or paired jump with target admission. The loop proof
derives both post-fetch destinations from `loop_matches` for a matched
header and tail with an in-bounds exit, including an empty body.

[prototype.rs](prototype.rs) also checks the parser's lexical register
budget. The source-linked `live_registers` loop counts ordinary mutable,
read-only and named vararg bindings, excluding globals and folded
constants. `binding_space` proves the length-only shortcut and fallback
equivalent to the exact count plus hidden slots and requested temporaries.
The model preserves binding tags and abstracts name and string contents.
It assumes the parser supplies the intended scope slice and counts.
The loader's `parser_advance` models charging a batch of parser calls
without crossing Lua's native depth limit or its error-handling reserve.
Source checks pin the active statement and expression calls, flattened
concatenation links, assignments and global initializers. This assumes
the caller's native depth and excludes the independent Rust syntax
nesting guard and the timing of lexical errors in unread source.
`constructor_room` subtracts hidden slots, live bindings and the prefix
including the table itself. The shared `constructor_batch` selects Lua's
SETLIST thresholds and `list_field` checks one pending item. The
`constructor_prefix` loop tracks arbitrary list lengths, preserving
the sum of flushed and pending items, with room for another item after
each flush. It abstracts record-field assignments as preserving this
prefix and excludes nested field evaluation. `constructor_commit`
models a flush for an arbitrary positive integer
key. A record assignment remains visible until its key is overwritten
by a pending list field. A complete batch commits immediately, while
a final open list can span more than one batch. The model assumes
successful reserve and stores and the supplied live register count.
The evaluated-call fixture compares delayed writes at 49, 50 and 51
entries in a fresh main chunk. Ordinary `eval` allocates table identities
without passing a result register to the constructor or its fields.
`table_expression_at` connects that evaluation to the emitted words
when the source flush width agrees with each reached NEWTABLE. This is
an explicit layout correspondence, not a consequence of the allocation
succeeds premise. `lowering-constructor-context.lua` shows why the width
matters: the same list and record fields yield `1` with no parameters but
`record` with 180. Deriving the width independently from source layout
and covering replies that write captured locals are separate obligations.
The source-linked
`register_overflow` check uses a projected scope with at most 200 live
slots and checks the 55-slot shortcut against exact occupancy.
Agreement with Lua's temporary allocation
for arbitrary expression trees remains outside this proof.

[prototype.rs](prototype.rs) checks the Rust descriptor and child
capture predicates. Its projected tree walk accepts exactly when every
node through depth 100 has a nonempty body, valid argument layout,
at most 255 upvalues, and every child capture refers to a parent slot
or a parent upvalue in range. Root upvalues can come from the caller.
The `vararg_register` check and `variadic_slot` theorem use the same
descriptor predicate. They establish that table expansion and indexed
hidden reads name the reserved slot after all fixed arguments. Bulk
hidden reads ignore B. The guards keep register-range checks ahead of
storage checks. The compiler and validator share `vararg_adjustment`
for RETURN and TAILCALL. `encoded_adjustment` establishes that every
valid descriptor yields an exact one-byte C operand, bounded by the
frame size, including 254 fixed parameters plus a hidden slot.
Other operands and the variadic prologue can still reject a structurally
valid tree.

Kani checks the width against symbolic opcode families for arbitrary pairs
of 32-bit words. It also checks the arithmetic event, left operand and
right operand against the wire numbers, including both sign-reversed
immediate forms. This does not prove the result of a guest metamethod.

The source-checked `instruction_width` accepts only valid starts,
reports the encoded width and requires the exact extension tag for a
two-word operation. `checked_scan` derives the local contract for
`scan_raw` for arbitrary operand-check decisions. A zero width models
rejection. The model materializes these decisions while the validator
visits instruction starts only. The proof derives global suffix ownership and shows that
skipping suffixes preserves open-list acceptance over all raw words.
This covers extended SETLIST and NEWTABLE without assuming that any
other instruction passes the structural validator.

The projected `validate_tree` composes descriptor and body checks on
every descendant. `nested_trace` follows any existing child index path
and applies the top proof to that exact code slice. The path must exist
and the trace must follow the numeric offsets encoded in the words.
The induction over executed prefixes derives PC bounds and excludes
auxiliary words at each step, including after a backward jump. It uses
the source-checked `needs_successor` to exclude a final fallthrough.
Kani checks this classification against the decoded opcode over all words.
The scanner calls the source-checked `verify_edges` and `target` kernels.
A comparison checks its skip and the presence of JMP. `compose_edges`
uses validation of that adjacent JMP to cover the other outcome. The
same proof covers loop transfers, skips and direct jumps. It derives
the target-entry property before applying `run_tops`. These checks assume
successful operand validation and do not prove callback control flow.

The unbatched control-flow projection `dispatch_pc` computes the next
PC from a validated body and one branch decision. It uses the
validated extension tag to select `fetch_extra` or `fetch_arithmetic`.
The proof derives that the shared fetch and jump kernels reach an
instruction start or stop at a return or frame transfer. `drive` constructs a trace
from an arbitrary finite sequence of branch decisions and result counts
that leave space for an eight-bit base. `drive_tops` applies the top
invariants directly to that trace. Guest decisions and result counts are
inputs. This does not establish value semantics or loop acceleration.

The same unit verifies `run_tops` for arbitrary finite traces of raw PCs.
No visited PC can be an arithmetic or EXTRAARG suffix. Edges may fall
through by one or two words or transfer from a skip, conditional, jump
or loop to any target accepted by `check_entry`, including earlier PCs.
At every open consumer the source-checked `result_end` consumes exactly
the top from the previous dynamic producer's `open_top`. The range length
is the fixed prefix plus the previous result count, including zero. This
assumes representable stores, complete resumptions and the stated edge
discipline. It does not prove that every dispatch path respects this
discipline or that register contents match.

The validator and [frame.rs](frame.rs) share `register_span`.

The same file checks `slot_prefix`, `root_slots` and the collector's
`mark`, `frame` and `restore` methods. A mark snapshots all three lengths.
Reusing it clips each vector independently, even if intervening calls
already shortened the roots. Extra arguments and objects are modeled
as opaque identities and slot aliases are preserved.
For arbitrary register and upvalue windows, refreshing a frame leaves
the precise caller prefix, then each register and each capture in order,
including aliases. It models `Rc::ptr_eq` as equality of immutable cell
identities, assumes a valid caller boundary and sufficient capacity to
allocate, and does not model payload mutation or reachability. The
collector methods are compared as text. A Rust regression covers detached cells holding equal values,
aliased captures, mutations and removal of temporary roots.

For parked close targets, `restore_parked` calls the checked
`parked_suffix` and applies a descending induction over the selected
rows. Every row below the boundary keeps its previous snapshot. On
failure an intact saved row replaces precisely the matching prefix,
including repeated cell identities, even if the later store differs at
every alias. A short target slice or a successful return keeps the live
values. The checker also guards the capture, copy and replay sites.
The model assumes intact parked intervals, independent allocation of
each detached cell and one row per frame with snapshots for detached
rows. It projects values at restoration and excludes subsequent writes
to the new cells.

## C ownership notifications

Two Kani harnesses in [host_lifetime.rs](../src/host_lifetime.rs) check
the signed wire encoding over every i64, and zero or one release across
two successive sweeps with arbitrary owner counts. The assertions cover
the actual handle constructor, encoder and retention predicate. They
assume valid ownership counts. C allocation, Rust reference counting,
callback behavior and the channel are outside these proofs. The C tests
exercise equal external strings, resurrection, paused coroutines and
nested close of an independent state.

[copies.rs](copies.rs) covers ordinary strings exported by
[host_copies.rs](../src/host_copies.rs). The four source-checked
helpers decide the 40-byte sharing threshold, allocate monotonic IDs
starting at 2, classify weak owners and release empty entries. Exhaustion
at the largest i64 cannot wrap or reuse an ID. The map model compares
nonempty short strings by bytes and long strings by allocation identity.
It assumes a live allocation has immutable contents. For one export and
every finite sequence of owner-count vectors and matching short-string
alias flags, the model queues exactly one notification at the first
sweep with neither live owners nor an alias, and none before or after.
Alias discovery considers ordinary table keys and values, the active
C stack, suspended threads, register roots, captured cells and
bytecode prototypes. Completeness of that traversal, hash map
iteration, reference counts, empty-string ID 1, transport and C
deallocation are outside this model.

[hook_mailbox.rs](hook_mailbox.rs) models one reader, a setter and an
interrupting setter under sequential consistency. Reservation, publication,
acquisition and release preserve exclusive ownership. A writer starting
from idle has a free slot in the snapshot. When both notifiers are
quiescent, an undrained update implies a pending flag. The model does
not verify C compilation or refinement, signal delivery or fairness.
[host_hooks.c](host_hooks.c) checks the actual C publication and
consumption helpers sequentially with CBMC. It does not cover concurrent
interleavings.

[host_entries.rs](host_entries.rs) verifies that `native_handle` accepts
exactly the 256 C trampoline indices, disjoint from positive callbacks,
and that the C and Rust decoding expressions invert the mapping.
The checker guards the C array extent and registration sites.
The executable `search_thread` proof checks that a nested module search
uses exactly the signed LP64 thread IDs that round-trip to the VM.
The slot model proves last-write semantics for any sequence of edits.
Searcher changes to slots 1 and 3 select the loader argument and the
next searcher table. The loader receives the initial data while edits
to slots 2 and 5 select the eventual cache and returned data. No edit
changes the original cache key. Popping a nested search after arbitrary
edits to its own frame preserves the suspended frames. The model assumes
independent live cells and does not prove stack introspection, allocator
effects or the C buffer lifetime.
A separate sequence model shows that two package openers allocate
five distinct cells apiece with matching entry addresses and independent
package references. Cloning then redirecting one cell leaves its alias
and all other cells unchanged. A cache-hit projection skips the package
lookup. A miss observes any redirection of the active closure made by
a cache metamethod. Overwriting a unique target removes that target from
the projected capture roots. The checker guards the two callback paths
and the order of cache and upvalue reads. A second projection checks
EOF cleanup on line iterators. With the post-read flag and owner,
only an auto-closing iterator at EOF selects a file and it selects the
current owner. This assumes fresh function identities,
stable catalog order and successful allocation. It does not prove
pointer equality, collection, callback execution or registry lookup.

[host_upvalues.rs](host_upvalues.rs) checks that `next_upvalue` issues
positive IDs disjoint from negative C handles. Both representations
round trip through signed and unsigned conversion. The Rust weak-entry
model proves stable filtering by liveness and preservation of the
one-to-one address-to-token mapping. A known live cell keeps its ID
even at exhaustion. New cells get a strictly increasing token or report
exhaustion. The checker guards the weak lookup and update order. The
model assumes a valid initial catalog, stable cell identities, a live
target and a representable insertion. Weak pointer and C catalog
lifetimes remain outside these results.

[host_threads.rs](host_threads.rs) verifies the production `resume_count`
helper. Refused entries return the sentinel that preserves the caller's
count. A yield reports its result suffix and a completed call counts the
entire visible frame. The helper rejects oversized counts and suffixes
longer than the frame. For a failed direct entry, `direct_failure` appends
the target and arguments to the caller prefix. An ordinary failure keeps
the generated diagnostic on that frame. An allocation failure skips it.
Both paths append the reported error and count the complete result.
The model takes the allocation outcome as input.
For callbacks, `retain_callback` distinguishes the first failed frame from
outer frames forwarding an error. In the innermost frame, only the
client's memory jump result (−5) removes a temporary transport slot.
A direct throw of the same interned string keeps its real stack slot
even if another failed thread holds that identity. The source checker
pins the request status, client jump and callback result. A self-reset retains just frames with close work.
`expose_callback` swaps the innermost frame with the supplied base,
preserves the other frames and appends the error result before counting.
`failed_callbacks` composes these two executable steps for any number of
unprotected callers, each forwarding one error slot. It recovers every
caller prefix in unwind order and returns one visible error above the
inner prefix on transport failure, or two on an explicit throw of the
same value. The `shared_memory_throw` fixture exercises two concurrent
failed frames retaining the same interned message before either closes.
`resumed_calls` checks arbitrary nested unprotected callbacks above a
resumed C frame. Given one debug identity per activation and a nonempty
installed prefix through the resumed frame, unwinding records just the
nested calls. Replaying those identities in reverse restores the original
stack, including repeated functions, without duplicating the prefix.
A suspended `lua_callk` retains a return depth and no longer catches
errors. It projects to `Other` in the protected stack model. Its marker
preserves the parent row for collection and local access. Only a resumed
`lua_pcallk` can intercept a propagated error. An abandoned continuation
releases its exact handle before the caller closes. The C tests retain
the inner error and inspect every parent through three levels, then
exercise reset or recovery through another yield.
A new C call uses the depth before the function push. A resumed call
subtracts its installed function slot. The checker pins both depth
scopes, nested increment and decrement, save and restoration order. The model assumes balanced debug push and pop.
`callback_result` composes these steps for an innermost callback.
A direct throw keeps the top slot even with a memory marker, whereas
a reported memory failure contributes only the final error value.
The model assumes the thread and protection boundary have matched,
a handler is installed and no intervening operation edits the frame.
A separate sequence model verifies that exposing
the callback frame and yielded suffix keeps the caller prefix separate,
preserves root membership and splits edited slots from new arguments on
resume. The model assumes correct enumeration of the prefix and visible
frame. Frame construction and the C write are tested separately against
Lua 5.5.1.

The Kani harness `host_random_state_roundtrips` in [random.rs](../src/random.rs)
checks both conversions between four native words and 32 userdata bytes
for arbitrary bit patterns. It checks word order separately. This covers
serialization, leaving C pointer writes and the generator sequence to
the differential tests.

The C `closure_extent` helper is checked for all unsigned 64-bit
slot counts and kind tags by [host_reply.c](host_reply.c). For Lua
and C closures through 255 slots the harness checks the same costs as
`closure_cost` in [guest_layout.rs](guest_layout.rs). A light C function
costs zero. Larger counts or unknown kinds return zero and the worker
constructor rejects them. Allocator retries and lifetime are tested
separately.

[host_reply.c](host_reply.c) uses CBMC to compare C frame validation
against an independent numeric specification for arbitrary signed tags,
lengths, values and pending resize IDs, and an unsigned size ceiling.
A pending transaction accepts only its own commit or rollback. Module searches
and path initialization require a nonnegative thread ID. For every path
length and first-marker offset, `path_suffix` accepts exactly the
two-byte spans that fit. The prefix and suffix exclude both marker
bytes and leave room for the separators on either side of the inserted
default. This assumes the caller found the first marker in a stable
copy and does not prove memory allocation or environment lookup.
A stack reset after a self-close or library close carries a nonnegative
thread ID and an empty payload. The same CBMC harness includes the
production [reset operation](../c-host/reset_stack.inc). It checks
ordering of continuation cancellation and stack resize, clearing
the callback and base limits, and the resulting capacity. With an
existing backing block the allocator can refuse, resize in place or
move to a new address. Refusal preserves both pointer and capacity.
Success commits the 416-byte base allocation. The allocator and
continuation cancellation are modeled calls.
A begin-result request
carries one 64-bit thread word. Its result must exceed the inline
1024-byte block and leave room for a terminator under the payload
ceiling. When the ceiling fits a signed 64-bit word, the initial
auxiliary capacity is exactly the larger of 1536 and the result length
plus one. The two buffer operations
carry no payload and use exactly the append and finish selectors. The
fixed-literal and file-operation requests have distinct tags and payload
lengths. An accepted foreign write has a negatable handle and fits one
client receive block, so no trailing payload can be mistaken for a
nested API response. The [reply checker](../scripts/host-replies.py) regenerates the
header from the Rust discriminants and checks for collisions, missing
dispatch entries and stale headers. This evidence covers header routing.
It assumes complete transport and leaves payload contents and callback
effects to their respective checks.

[host_readbox.c](host_readbox.c) checks the ownership split at publication
for both ordinary reads and buffered results. If shrinking is refused,
only preservation mode with a registered box may retain the old payload.
The harness checks that its original size and pointer survive and the
header is marked for release. Two modeled close attempts using `drop_read`
leave the header registered with no bytes owned. Scheduling the actual
Lua close handler is outside this check.

[host_input.rs](host_input.rs) checks bounded requests, exact lookahead
encoding and reply lengths for every wire command. Its `callback_values`
proof checks the ordered argument frame for explicit methods, default
streams and iterator control arguments. Each Lua value has an opaque
token preserved by cloning. The proof assumes space for two additional
slots and a valid caller kind. Closure sharing, libc behavior and nested
stack operations are exercised by the C fixture. The promotion proof
bounds the copied prefix by the source slice. Only the first complete
1024-byte block can carry bytes when moving into a userdata box. Each
accepted growth reply leaves room for the next block. The CBMC reply
harness checks the corresponding C frame lengths and the non-wrapping
addition of each received block under the stdio count contract. A
buffered input request carries exactly two 64-bit words identifying
the file and active coroutine. The reply harness checks that width
and rejects a peek or pushback in this request class. The worker and
the C guard independently check the file's negative encoding and
nonnegative thread ID. Verus proves the encoder's inverse for all
representable IDs. CBMC checks decoding and signed negation on LP64.
The transport must preserve the two little-endian words in order.
The count-read proof
shows that a nonempty accepted chunk advances without exceeding the
requested length. For each write reply the checked worker accepts only
nonnegative progress within the requested size and a representable
cumulative count. Success requires a complete write. CBMC checks the
corresponding 1024-byte C block accumulator, including short writes.
For a longer argument Verus checks the encoder and its inverse over
representable string handles and LP64 lengths. CBMC checks the two-word
request, sentinel rejection, equality with the live string's length
and conversion of a bounded `fwrite` count. The C fixture checks single
dispatch, external storage identity and reentrant collection.
The C and Rust models check that Linux errno values 1 through 4095
survive a failure reply. A zero errno maps to wire code 4096 and
back to zero, distinct from successful transport and from the input
allocation-failure marker. The C fixture checks silent read, seek and
partial write failures, including a write through a published string.
Verus checks the signed length and tab flag for converted print arguments.
CBMC checks the matching binding and the distinct empty newline frame.
The C fixture covers callback stack visibility, external string lifetime,
nested collection, conversion failure and output redirection.
The same Verus file checks encoding and recovery of standard
stream and operation pairs for writes, buffer modes and seeks, reserving
seek command 9 for stdin flush. The [reply harness](host_reply.c) checks
the stream index and mode range derived from accepted headers. The
native buffer request defaults to 1024 bytes. The LP64 bit-vector proof
checks that converting a supplied signed size to an unsigned word
preserves the original bit pattern, including for negative arguments. The [CBMC harness](host_bounds.c) checks C decoding, including
rejection of every other signed command outside 0–9. These checks
assume correctly framed messages. Actual C I/O, redirected descriptors
and the number parser are covered by the shared cursor test.
The scanner proof checks every phase and input byte against an independent
C-locale transition table. For arbitrary finite slices it establishes the
consumed prefix, the first unconsumed byte and the 200-byte limit excluding
leading spaces. Buffered and host readers use the same transition.
The proof excludes the library's numeric conversion and the host transport.
The file-mode proof recognizes all default Linux Lua 5.5 modes through
the first NUL and returns the exact one- or two-byte access prefix.
The stock stream fixture covers accepted and rejected extensions.
This proof excludes filesystem behavior.

The `worker_room` kernel in [host_stack.rs](host_stack.rs) proves the exact
numeric interval test, including unknown bounds, addresses outside the
worker and machine limits. For an active synchronous dispatch,
`library_worker_limit` adds two interpreter slots per live library
callback to the mixed limit of 464, capped at 200 callbacks.
`library_worker_admission` proves that from depth 64 the extended limit
admits a new frame only with at least 4 MiB of measured room. The
checker compares the executable arithmetic and the runtime guards on
both call and expression entry. Native charges are unchanged.

`admit_mixed_call` covers the other Linux host VM
entries. Calls starting below depth 64 do not require the worker
guard. A positive C peer can use a VM limit of 200 if the guard passes.
Worker admission classifies a non-function receiver through the bounded
raw `__call` chain before applying the same limits as for a direct
function. The projection reads at most 15 redirects and accepts only a
resolved function identity. A native endpoint, a missing redirect, or an
exhausted chain does not grant a worker extension. Equal resolved
function identities give equal classifications under the same dispatch
tables and stack snapshot. A worker extension still requires the
physical room guard and the wider limit still requires native headroom.
The source checker pins the raw lookups and redirect bound. The proof
takes the lookup path and function classifications from the VM snapshot.

Direct entries into `tostring`, `print` and `string.format` can use
the mixed VM limit on a reentered worker with native headroom.
`admit_conversion` checks that additional case separately from the
receiver-chain model. `enter_conversion_callback` accounts for the
non-yieldable call into the conversion method, assuming both input
counters are bounded by the native limit. The checker pins the charge
and repayment and the common guard used by both invocation paths.

A reentrant Lua closure can use a VM limit of 464 if the native depth
is below 200 and the worker guard passes. A C peer can use that same
additional VM limit at VM depth 200 or deeper if it is reentrant,
the native depth is below 200, and a Lua frame is present. Reentry
requires more than one call-base record and the current thread owning
the last record. The separate native protected-call guard refuses a new
entry when incrementing native depth would reach 200, even when VM
depth remains available. The checker pins the runtime limit selection,
both depth guards, reentry predicate and pthread bounds handoff. The
[CBMC harness](host_bounds.c) separately checks the C-side interval
arithmetic and both worker sizes.
The proof assumes the pthread bounds identify the actual worker stack,
the marker address belongs to the active frame, and the stack grows
toward the lower bound. The 4 MiB threshold is an admission policy.
The proof does not bound generated frame sizes, client C stack use or
physical headroom during later callbacks, hooks or unwinding.

[host_stack.rs](host_stack.rs) checks explicit C API stack requests
against the one-million-slot limit, including the private function
position, 1.5× growth and byte accounting for five emergency slots.
The source-checked `reserve_stack` body attempts reservation exactly
for valid requests. Failure returns zero. A return of one fits the
current capacity and a larger reply covers the entire request within
the limit. The model admits capacities down to the 21 slots left by reset and
abstracts storage allocation as an arbitrary success or failure. It
does not assume the C allocator can commit the proposed growth.
`thread_prefix` scans outstanding calls backwards. The loop invariant
excludes the requested thread from the suffix already visited. The
returned prefix belongs to its most recent call or is zero if absent.
This assumes a balanced sequence of successful pushes and pops. A C
callback test reserves 4,000 positions through the parent while a second
thread is active and compares the actual allocation at three depths.
For a valid direct call, `enter_and_reserve` composes the caller prefix
with the callee reservation. The trailing error handler is removed from
the wire frame and the function slot stays below the visible arguments.
The check assumes a well-formed caller prefix and a direct call without
a suspended intermediate frame. The C shrink harness separately checks
that a proposed shrink preserves the current top and reserved positions.
The checked `callback_target` includes the function and the private
base slot in a C callback's 20-slot minimum. Equality causes growth
below the stack limit. In particular a reset followed by a no-argument
entry grows from 21 to 31 slots, and 18 visible arguments grow a fresh
40-slot stack to 60. `direct_entry` derives this boundary from the
direct call wire layout. `rejected_entry` reconstructs the unentered
base, arguments and memory error when a fresh resume cannot grow.
The tests cover direct and resumed callbacks with and without a
prefix and allocation refusal. This does not count hidden register
frames or verify the foreign allocator.
The checked `resumed_prefix` method counts the dormant function slot
and pre-resume arguments below the callback. `resumed_call` pushes the
result on the caller stack, finds it even over an older entry for the
same thread, computes the exact nested growth boundary and restores
the old stack. Its caller must provide a valid wire call and balanced
nested requests.
The same file checks the executable prefix calculation shared by C return
and yield. The sequence proof relates a saved prefix to the resumed
arguments and one-based result slots. The C hook test removes the
receiver's metatable and runs collection during callback entry, then
checks frame identities across suspension, continuation and return.
It also inspects argument and result slots through `lua_getlocal`.
The production census starts with one default stack per live thread and
one LP64 state block per child. Replacing a default cost with an approved
capacity preserves the sum and its bound, including on shrink. `census`
proves the resulting total for any ordering of unique overrides, even
when some thread IDs have died. Each live override replaces exactly one
default. This assumes the live-ID snapshot and membership tests agree,
each committed stack size is at most (MAX + 5) × 16 bytes and native
record charges fit a nonnegative signed wire value. The projection
keeps the stack and record charges separate across stack replacement.
[host_frames.c](host_frames.c) checks the actual shrink routine with
up to six records, including every possible active prefix and any
number of further records held by Lua and library activations. It checks
which records survive, the reported size and single releases. The
production recovery helper keeps the entire list on success or yield,
then runs this sweep on a protected error. The source guard anchors
the synchronous return and the error continuation paths. The same
harness passes each surviving list to the production reservation routine
with success or refusal of either allocation. It checks list order, the
exact charge including any partial pair, and reuse of existing spares,
assuming a valid acyclic list and an allocator that returns normally.
Each record in the live prefix may be executing, suspended with a
continuation or held pending a return or failure. The list
harness preserves the exact handler and signed handle of each survivor
for every pair of parking and retention masks. To avoid a nested list search per symbolic
record, `check_owner` separately proves the handoff for every positive
handle. Parking a matching head and clearing the departing scope gives
the negative handle and null handler used by the sweep. Unparking this
state releases exactly that head, with or without a linked successor.
The native matrix also unparks every suspended survivor in place,
clears all retained markers and checks that only active handlers remain busy.
A further check uses two ordered positive handles and distinct callback scopes.
It verifies that resuming the child preserves its parent and cancelling
newer continuations keeps the checkpoint alive. It checks the saved
payload and selection of a separate reply buffer while suspended.
The three-record recovery check places a retained cleanup record
between a protected continuation and a younger continuation. For all
ordered positive handles and every saved context, it verifies that
cleanup cannot pass the younger record until cancellation removes it.
Cancellation preserves both the retained marker and the protected
continuation. Cleanup then releases exactly the retained record, and
resuming the protected continuation consumes it once with its original
payload. This checks the production list operations on that topology
with the scopes already departed. The C boundary regression exercises
a related runtime path: a C addition method yields, raises the resumed
object, and enters a message handler that makes a nested protected call.
The transformed object reaches the pending close method and the outer
C continuation in the same order in source and stripped bytecode.
The bounded check assumes the supplied records and checkpoint describe
the unwind region. Guest execution, transport and root discovery are
outside the list check.
The two-record check also models successive failures of a child and
its caller. Neither failed record can be acquired as a continuation,
even across cancellation at the initial checkpoint. Reset makes both
records reusable. Before the first close method, `ResetFrames` discards
interrupted continuations and clears retained markers. It preserves the
backing stack capacity until cleanup finishes. The C regression checks
the record charge inside the closer on a failed call and on a yield with
or without a continuation, on both the main thread and a child. Plain yields and ordinary C returns awaiting implicit
close methods use the same marker. A suspended return transfers its
marker to the next closer. Completion or protected unwinding releases
the marker. The checker pins the transfer and the saved debug prefix
for unprotected continuation failures. The C tests check main and child
threads with one or two returning callbacks inside a protected
call or a direct resume. They inspect the error slots, original table
identity and record charges after collection and reset. Releasing a
completed return removes only the innermost marker and refuses to
skip a still-active callback. This assumes an ordered live prefix and
one retention notification per deferred native record.
Control transfers and hidden Rust frames remain outside these bounds.
The [C host checks](../docs/c-host.md)
also cover the shared C growth and index arithmetic with CBMC in
[host_bounds.c](host_bounds.c). The finalizer reservation check uses
the production stack target for arbitrary top positions and capacities
up to a million slots. It checks the exact 40-slot boundary, the cap
and the byte conversion. The reply harness checks the request shape.
Allocation failure, deferred execution and retry are differential tests,
outside those arithmetic and framing checks.

[host_load.rs](host_load.rs) checks the signed length fields, including
the two -1 sentinels for source reuse and absent mode. `load_splits`
rejects other negative values, overflow and oversized suffixes. The
accepted boundaries reconstruct the original bytes from the source,
name and mode slices, including empty fields. The executable `decode`
projection calls this helper and models both vector splits by taking
byte slices. It proves exact content for each returned field and
distinguishes a present empty string from either omitted field. The
source check guards the split order and alias fallback. Allocation
and the subsequent Lua parser are outside this proof. The corresponding
[CBMC harness](host_bounds.c) checks aggregate wire lengths on the C
side.

`writer_flag` proves that the 64 MiB writer bound keeps both marked
and unmarked offsets intact after encoding and masking. Given ordered
block ends with a trailing zero on each tagged block, `replay_literals`
checks the exact slice bounds, including empty strings and embedded
zeros. It proves one-based insertion order, no signed counter overflow
and the successful prefix on a failing callback. Untagged zero-width
blocks produce no insertion. The checker pins the fresh-string branch,
end recording, output bound, directory replay and scratch write.
Generation of a valid directory from an arbitrary prototype and
effects inside the callback are outside this projection.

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

The simulation admits 53 primary opcode tags under these conditions.

| Family | Admitted transitions |
| --- | --- |
| Transfers | MOVE, LOADI, symbolic LOADF, LOADK, LOADKX followed by EXTRAARG, LOADFALSE, LOADTRUE, LFALSESKIP and inclusive LOADNIL ranges |
| Integer arithmetic | ADD, SUB, MUL, their constant forms, ADDI and UNM, with signed 64-bit wrapping |
| Floor division | IDIV, IDIVK, MOD, MODK on signed integers with nonzero divisor, including the minimum divided by −1 |
| String length | LEN on byte strings whose lengths fit in signed 64 bits |
| Bit operations | BAND, BOR, BXOR, their constant forms, SHL, SHR, SHLI and SHRI and BNOT on integers |
| Control | JMP, NOT, TEST, TESTSET and the nil check and backward jump of TFORLOOP |
| Integer comparisons | EQ, LT, LE, EQK, EQI, LTI, LEI, GTI and GEI with integer operands and no floating immediate |
| Generic loop setup | TFORPREP with no pending closers, nil or false in A+3 and a TFORCALL target |
| Numeric loops | FORPREP and FORLOOP with integer inputs, nonzero step and batching disabled |
| Closing | TBC on nil or false and CLOSE without pending closers or observable suffix aliases |
| Assertions | ERRNNIL when the register is nil |

The trace requires valid indices and in-bounds branch targets. Comparisons
and tests consume a paired JMP or skip it, with both successors in bounds.
Binary arithmetic and bit operations consume a following MMBIN, MMBINI
or MMBINK word. For the admitted integer inputs, the runtime uses the
primary operation and skips helper execution even with a numeric
metatable. The proof assumes this dispatch decision. The model uses
opaque identities for values it only copies or tests for truth.
It models right-shift counts by wrapping subtraction from zero.

LOADF stores the decoded signed immediate with a distinct float tag.
The model does not verify conversion to IEEE 754 or numeric operations
on these symbolic values. LEN reads a supplied byte length, with no
proof that the token and length came from an actual string. TFORPREP
swaps the control and closing slots and jumps to the iterator call.
A scalar trace stops there. A mixed trace can execute TFORCALL and the following TFORLOOP.

The numeric loop transitions use the same integer kernels as
[loops.rs](loops.rs). They require both the jump target and control
registers to be in bounds. The count is stored as signed bits, then read
as unsigned on the back edge. A separate lemma checks this round trip
for every `u64`. The LOADNIL lemma checks every cell inside and outside
the destination interval.

`branch_target`, `primitive_integer`, `integer_remaining` and
`integer_next` are shared with the runtime. The source checker compares
the complete `shift` body. It also checks wire numbers, twelve operand method bodies,
the truth expression and eight dispatch arm groups in [bytevm.rs](../src/bytevm.rs)
starting at Move, Loadi, Loadk, Loadkx, Loadfalse, Jmp, Test and Tforloop.
These checks cover the selected text. The model supplies its own frame
accessors and decoding for the admitted tags. It specializes arithmetic
and comparison dispatch to integer inputs. It does not prove that the
validator establishes the trace preconditions, that shared runtime cells
refine the vector representation, or that every opcode dispatch, error,
hook, collection or suspended call agrees with Lua.

## Arithmetic helper operands

[fallback.rs](fragments/fallback.rs) checks the operand plan for MMBIN,
MMBINI and MMBINK separately from the primary opcode simulation. Given
the frame at helper execution, it checks the event index, register,
constant or signed-immediate selection and rejection of invalid events
or out-of-bounds reads. MMBIN always reads register A then register B,
regardless of K. MMBINI and MMBINK reverse operands when K is set.
The proof also checks restoration of the original signed operand when
ADDI encodes subtraction or SHRI encodes left shift, assuming the
pairing and negation conditions checked in
[validate.rs](../src/validate.rs). The runtime
shares the `arithmetic_operands` kernel. The source checker compares
the event list order and offset with [bytevm.rs](../src/bytevm.rs), plus the
operator-to-method mapping and operand priority in [meta.rs](../src/meta.rs).

[issued.rs](fragments/issued.rs) runs the register, immediate and indexed
emitters and passes their second word to `select_method`. It proves
selection for every emitted event and arbitrary current operands,
including after hook writes. The statement covers original argument
order and immediates even when the primary opcode uses negation.
It assumes that execution reaches the helper.

The lowering trace in [expression.rs](fragments/expression.rs) also
models an arithmetic fallback for a table operand without hooks.
`register_request`, `immediate_request` and `indexed_request` relate the
emitted helper to the ordered request `(event, left, right)`;
`answer_math` puts the first answer (or nil) in the primary instruction's
destination and continues after the helper with the answer's heap.
`binary_effect`, `math_operated`, `immediate_math` and `indexed_math`
connect this request to `eval` and to both expression result forms. A
primitive result wins when defined; with a table operand, the first
answer and its heap reach the enclosing expression. This still models
metamethod selection and invocation through `world`, not the callee or
hook execution. `unary_step` models UNM, BNOT and LEN on a table in the
same way, supplying the receiver twice and retaining only the first
result. A table length without `__len` is outside this expression model.

`select_method` composes those reconstructed operands with raw lookup in
the binding write log. Table metatables use individual slots, numbers
share a slot and opaque tokens here stand for functions. The first
non-nil field wins, even false. Deleting the left field reveals the
right method unless the metatable is shared, in which case both are
absent. This assumes an accurate metatable snapshot and interned event
keys in runtime order after any hook writes. The composed dispatch below
uses this selection on the helper path. Physical lookup, entering the
helper after the primitive attempt or hook, and callability remain
separate. No primitive arithmetic is retried by this model.

## Continuation delivery

[continuation.rs](fragments/continuation.rs) runs under `flow.rs`.
The source checker compares the destination, pause, suspension,
operation and step types, plus `pause_hook`, `take_destination`,
`evaluate` and `complete`. `at`, `error_argument` and `accept_return` are
shared with the runtime. The projection uses independent
register cells, tokens for all values other than nil and booleans, and
static error strings.

The named-call theorem preserves the callee, arguments, event and
metamethod label at suspension. A supplied result vector is consumed
once and a second delivery fails without changing the projected state.
Direct completion and delivery of the same single value agree for every
destination, including comparison branches. Ordinary hooks discard
their results before fetching the paused word. Arithmetic hook yield
followed by a second suspension in the metamethod consumes the helper
only once and delivers its first result, or nil, to the saved register.

For a validated comparison site, `compare_after_call` derives both
branch targets from the adjacent JMP and selects one using the first
returned value and the K bit. Empty results count as nil. The proof
applies the source-checked delivery path with no destination assumption.

For CALL, `resume_call` derives the result destination from A and C.
A synchronous native TAILCALL does not fetch the next word. An
interrupted native TAILCALL delivers an open list at A, regardless of
its trailer or encoded frame adjustment. The
proof preserves the fixed prefix and all received values, and connects
logical top to the validated next consumer.

The result model assumes an in-window store and the correct saved
destination. Result vectors, callee resolution, hook writes, debug stack
visibility, physical spill storage, unwinding and GC are outside this
theorem.

In [dispatch.rs](dispatch.rs), `return_local` and `tail_window` use the
runtime's `dispatch_word` match. With no pending closers, RETURN B=2
reads exactly local A for every encoded C. A resolved TAILCALL uses its
fixed or open B window for arguments; it either transfers that window
out or keeps the caller waiting at A with an open result count, never C.
Native tail calls retain their caller until the outcome is known. Both
paths store the reply open at A. Only an interruption converts the saved
destination so execution continues at the trailer.
[`retained_tail_return`](fragments/tail_delivery.rs) uses
`deliver_lua_return` (and thus `return_to` and `accept_return`), realizes
its destination with the shared stack kernel over the model `Cells`, and fetches
the matching open RETURN at the retained PC. The returned sequence is
the entire reply, even for an empty reply or a spill. For the exiting
branch, `tail_block` connects the selected callee, open or fixed argument
window, and reply to ordinary `block_run`. `replaced_tail_reply` in
[transitions.rs](transitions.rs) preserves the original activation below
the replacement; `exiting_tail_return` sends the whole reply to that
caller's saved destination, not the popped frame. Callee execution is
supplied by the replies premise, and hooks do not edit the values.

For a validated open CALL or native TAILCALL followed by a matching
open RETURN, `spilled_return` connects the selected PC, logical top
and returned range to the storage proof in `open_results.rs`. When
the incoming list fills the remaining registers and replaces the
entire active spill, the round trip preserves all value identities,
including nils and repetitions, and leaves earlier registers intact.
This assumes disjoint slots, a representable top, reuse eligibility
and no intervening mutation.

For an open CALL or VARARG feeding CALL or TAILCALL, `spilled_call`
uses the validated successor and the consumer's decoded A and B fields.
It derives the lower bound on the producer base from the bytecode
validator and consumes the logical top exactly once. Under the same
adoption assumptions, `collect_after_store` reconstructs the full
argument vector, including intervening fixed registers when the
consumer starts earlier. This projects register cells to their values
and does not require a particular allocation strategy for the result.

For shorter scalar overwrites, `receive_prefix` in
[selection.rs](selection.rs) proves that the visible range up to the
new top is the original fixed prefix followed by exactly the received
values. Slots above that top retain their old contents. The model
assumes disjoint registers and a valid count of leading nils. It
covers both compact and materialized spill buffers.
The `truncate_visible` theorem follows the next CALL boundary. For an
arbitrary earlier high-water mark, restoring a debug view exposes the
retained prefix and nils throughout the discarded suffix. It includes a
cut inside the compressed nil run and a cut beyond the stored tail.
`call_after_write` composes both results for an open CALL following a
scalar overwrite. The argument vector equals the intervening registers
followed by the producer's entire list. The caller view consists of the
untouched prefix, those arguments and nil padding to the wider extent.
It assumes no hook mutation between the write and CALL.

[arguments.rs](fragments/arguments.rs) verifies the production
`abc_bits` encoder for every seven-bit opcode and all operand bytes,
including both values of K. Its `emit_forward` theorem generates and
executes both word streams with this encoder. The caller uses CALL or
TAILCALL to enter a resolved hidden-vararg function running VARARGPREP,
VARARG and RETURN. An ordinary caller accepts the open list and returns
it with any preceding values. A tail caller transfers control directly.
Both fixed and open argument ranges come from the caller's registers
and current top. After any preceding values, the result is exactly the
argument suffix beyond the formal parameters. The compiler regression
`hidden_vararg_forwarding_matches_proof_words` checks the private
vararg position and the emitted CALL, TAILCALL and RETURN fields for
four concrete callers. The separate binding theorem checks nil padding, unused register initialization and
the optimized drain after moving arguments. `hole_prefix` and
`argument_gap` are shared with the runtime. The model requires both result windows to fit without spills.
It abstracts the physical drain, function lookup, argument callbacks,
debug visibility, heap effects and closure identity.

## Fixed calls and returns

The `invoke_fixed` theorem in [register.rs](register.rs) composes one
CALL, a finite trace in the 53-tag fragment and one fixed RETURN, RETURN0
or RETURN1. Both CALL counts must be nonzero. A CALL with fields B and C
passes exactly B − 1 arguments and requests C − 1 results. Applying this
model requires an already resolved callee with exactly B − 1 fixed
parameters, an independent, preallocated frame and no pending close
actions. The theorem checks slot bounds. It has no prototype metadata
from which to infer arity. Its callee is nonvariadic. A fixed RETURN
requires B greater than zero and C equal to zero, even for zero results.
The validator instead requires C equal to the fixed parameter count
plus one for hidden-argument functions, outside this theorem. RETURN0
and RETURN1 do not use C.

The executable model copies arguments, initializes the remaining locals
to nil and executes the callee from PC zero. On return, each caller slot
is checked against the requested result list and the pre-call frame.
Extra results are discarded, missing results are padded with nil, and dead
slots above the arguments stay cleared unless overwritten by results.
The caller resumes at the next instruction. Since the callee cannot
observe caller slots, the model combines clearing and result placement
into one pass. The runtime shares `result_end` and `split_range`. The proof excludes dynamic function resolution,
nested calls, upvalue sharing, yields, hooks, GC and open result lists.

## Shared cells and raw table access

[bindings.rs](fragments/bindings.rs) checks a straight-line fragment with
GETUPVAL, SETUPVAL, GETTABUP, GETTABLE, GETI, GETFIELD, SELF, SETTABUP,
SETTABLE, SETI and SETFIELD. Multiple register and upvalue addresses can
refer to the same mutable cell. The decoder selects registers, upvalues,
constants and byte immediates from instruction words. The simulation
relates a loop over the words to recursive state updates on sequences.

The raw table model accepts integer and interned text keys. A reverse
scan of a write log implements latest-write lookup, including deletion
by assigning nil. A store followed by a load through different bindings
for the same table and key returns the stored value. SELF saves the base
before writing the result, with both inputs read before either write.
The proof assumes valid addresses, successful allocations, stable table
identities and ordinary strong tables without metatables. It leaves the
actual hash and array storage, key conversion, collector and hooks open.
For validated bytecode, the key constants in GETTABUP, GETFIELD, SELF,
SETFIELD and SETTABUP must be byte strings of at most 40 bytes, as
required by [validate.rs](../src/validate.rs). The model identifies
strings by tokens paired with lengths. It does not enforce that limit
or verify interning.

## Closure captures and hidden arguments

[capture.rs](fragments/capture.rs) checks the cell selection loop of
CLOSURE. Each valid descriptor selects the parent's register
or inherited upvalue address, in descriptor order. A subsequent write
to any cell changes the observed value at a captured position exactly
as a read through that address would. This covers duplicate captures.
In mixed traces, CLOSURE checks a prototype index, builds the address
vector and allocates a fresh identity from a monotonic counter shared
with table allocation. Existing identities in cells, arguments, constants
and the table log precede this counter. A self-capture observes the
new closure after the destination write. With immutable descriptors
and address maps the model can recompute the vector from the prototype.
CLOSE excludes suffixes aliased by any descriptor. Invocation uses the
prototype index only for scalar bodies that never read captured slots.
Physical registration, reference counting, GC and arbitrary callback
lifetimes remain open.

[variadic.rs](fragments/variadic.rs) handles hidden arguments only.
VARARGPREP runs at entry without packing a table. VARARG with K clear
and C nonzero writes C − 1 results starting at A, padding with nil or
discarding excess values and preserving every other cell. GETVARG
requires B equal to the fixed parameter count. It reads an integer or
string key from C before writing A. The integer case uses one-based
indexing with nil for absent positions. A designated single-byte token
represents the string `n` and reads the count. Other strings yield nil.
The proof assumes a validated variadic frame, immutable hidden arguments
whose count fits in a signed 64-bit integer, and consistent text tokens.
It excludes float-key conversion, open result lists and packed tables.

## Table constructors

[constructor.rs](fragments/constructor.rs) extends the raw table model.
NEWTABLE consumes EXTRAARG, writes the next table identity into A and
advances the identity counter. At allocation, all table identities
present in cells, constants, hidden arguments and the log must be below
that counter. Induction over the log proves every lookup on the fresh
table yields nil. Existing log entries are preserved. These identities
are abstract and increase monotonically. The runtime allocator can
reuse a free slot. Relating successive occupants of that slot to distinct
model identities remains outside the proof.

SETLIST requires a nonzero six-bit count, a table in A and sufficient
source registers. The ten-bit low offset combines with EXTRAARG when
K is set. The proof checks that a loop of writes at successive integer
keys agrees with the reference log. A separate readback lemma checks
every address. The destination interval reads A+1 onward, including nil
for deleted entries. Other keys and other tables retain their values.
The source checker compares `vb` and `vc` with Rust. `list_key` is shared.

This model assumes valid extension words, successful reservations,
representable sizes and no observable callbacks. It omits the allocator,
hash and array sizing, capacity changes, failure paths, GC, weak tables
and open SETLIST inputs.

## Mixed register and binding traces

[interleave.rs](fragments/interleave.rs) composes eight executable
step functions in the same Verus unit. Any finite trace can interleave
53 register tags, 11 binding tags, three hidden argument tags, two
constructor tags, CLOSURE, CONCAT, four exact arithmetic tags and two continuing
call tags, provided each executed step meets its fragment's
preconditions. A single program counter follows
the actual branch and skip decisions of the model. The register window
must occupy distinct consecutive cells starting at zero. Upvalues can
alias those cells or one another, including in the remaining cells.
The register and binding fragments use the same constants.

For TBC on nil or false, the runtime does not register a closer. Both
TBC and CLOSE assume an empty closer stack. CLOSE additionally requires
that no upvalue in the layout refer to a register at or above A. The
`close_projection` lemma compares fresh copies of that suffix with the
old register window. Every readable register or upvalue retains its
value, and the equality relation on their cell addresses is unchanged.
The mixed trace can therefore keep its old layout. This excludes external
observers of cell identity and aliases hidden in other closures.

The proof checks that synchronizing the window preserves all cells
outside it and restores agreement after each step. Execution yields
exactly the cells, table write log, next table identity and program
counter specified by the
recursive transition on this common store. This is a simulation between
models. The runtime does not copy the register window this way. The
proof leaves the representation of shared runtime cells open.

### Mixed calls and exits

[calls.rs](fragments/calls.rs) uses a closure prototype or opaque token as an index
into a fixed set of resolved, nonvariadic function templates. Each
template has a register count, arity, constants, code and a fuel witness.
The call proof builds a fresh register window, executes the existing
53-tag scalar interpreter and checks the return instruction reached
after that many steps. The witness supplies no result values.

CALL takes B−1 arguments, discards excess arguments, fills missing
parameters with nil and requests C−1 results. Its writes specify the
value of every cell, including cleared dead temporaries in the caller
and untouched cells outside the window. TFORCALL passes A+1 and A+3,
keeps A+2 intact and writes C results starting at A+3. Both require
fixed lists. A subsequent TFORLOOP uses the new control value.

The `complete` theorem composes a mixed prefix with a terminal RETURN,
RETURN0, RETURN1 or TAILCALL. It checks the final list of values and
the accumulated table write log and allocation counter. A pure Lua
tail target forwards the entire result list, with no continuation in
the caller. There are no pending closers, open result lists, hooks,
observable retired slots, native targets or suspended continuations.
The callee cannot invoke another function or observe mutable caller
state. Actual closure lookup and physical stack reuse remain open.

### Exact arithmetic

[numeric.rs](fragments/numeric.rs) covers POW, POWK, DIV and DIVK
for integer and integral float operands in the interval [−2⁵³, 2⁵³].
It checks register and constant routing, arithmetic suffix consumption
and the float tag of the result. Division requires an exact integral
quotient and excludes division by zero and negative zero results. The
verified floor kernel supplies the zero remainder and quotient identity.
For nonnegative exponents the model proves repeated multiplication
equals the mathematical power with every intermediate value in range.
The correspondence to machine conversion and libm rounding on that
domain remains an assumption. The proof does not handle inexact or
non-finite results.

### Mixed concatenation

[strings.rs](fragments/strings.rs) reduces two or more strings right
to left. It joins actual bytes, locates the result by a verified linear
search through an immutable byte pool and checks the bytes and length
of every suffix in the window. All external cells and the rightmost
operand stay untouched. Input tokens index their contents, including
embedded zeros. The pool must contain each suffix. To model Lua string
identity, use unique tokens for equal contents throughout the trace.
This does not model interning by the runtime, allocation failures,
numeric conversions, yielding or user-defined concatenation.

## Frame dispatch kernel

Run `verus --crate-type lib verification/dispatch.rs`. The unit verifies
[src/kernels/dispatch.rs](../src/kernels/dispatch.rs), which the runtime
calls for every tag, and also for pending CONCAT reductions and a hook's
arithmetic continuation. `step_post` is one step theorem over the tags of
`execute`; SETLIST, CALL with TAILCALL, RETURN, VARARG and VARARGPREP have
`list_post`, `transfer_post`, `return_post`, `vararg_post` and `prep_post`.
They state which stack slots become the arguments, results and list items,
what is cleared, parked or recorded, and the modeled error exits. The
logical result-store effect uses the shared register transfer kernel below.
For the index, assignment, unary, comparison,
arithmetic and concatenation families it states which operation is selected
and in what operand order, that a metamethod call publishes the caller site,
parks the destination and writes no register, and that a failed selection
keeps only the effects before it (the SELF receiver copy, the shrunk CONCAT
window, hook edits) and which register or helper is blamed at which pc.
ERRNNIL and the call preparation have the same error statement. The branch
and loop tags state every exit, including the writes that precede a bad
jump target.

The kernel is the running code. The `Frame` and `Lua` it is checked
against are models. The header of [dispatch.rs](dispatch.rs) lists every
assumed method. Each either follows the contract of the kernel it calls or
returns a supplied answer. The primary arithmetic result or miss is an
explicit step input. Numeric loop preparation and advance remain
uninterpreted functions of their operands: the proof checks how every
answer is used, not that an ordinary numeric loop gets a successful answer.
The model distinguishes thread and upvalue-ID tokens from full userdata;
only tables and full userdata are eligible for distinct-object `__eq`
fallback. Runtime type-metatable lookup and the identity projection are
adapter contracts, not proved by these tags.

The register window of the model frame is joined to the transfer kernels of
the next section. The unit compiles the same
[fragments/stack_unit.rs](fragments/stack_unit.rs) with its own Value, and
`transfer_refines` connects `range`, `transfer_range`, the spill clip,
dead slot clearing, both result stores and spill materialization over any
`Cells` to the model's window. Materializing a larger physical extent
preserves the whole logical prefix and the original cell identities. The
proof assumes regs + extent + stored values fits in usize and that each
runtime `Frame` method is the indicated kernel call.

The model assumes that runtime adapters supply the actual raw and cached
fields, primitive answers, callable resolution, live cells, hook edits and
error objects. The shared selectors choose the log, operation and local
continuation from those answers. The unit does not prove GC, stack and
root publication, or the runtime implementations of those adapters.

`trace` checks frame invariants on the successful prefix of an externally
scheduled action list. Its `Resume` and `Retry` inputs do not establish
that a selected action actually resumes. `call_then_resume` starts at an
already selected metamethod and checks its first result (nil for an empty
return). Neither theorem is the call/reply composition. The matrix below
names the fetched-step and reply theorems separately. `accept_return`
consumes the destination even when completion fails; ordinary calls pass
the whole vector to the shared result store.

The register reads and order checks of CONCAT, SELF, CLOSE and TFORCALL may
differ from a plain reading of the opcode only on code that `validate`
rejects; `rejects_the_shapes_the_dispatch_kernel_assumes_away` in
src/validate.rs holds that assumption.
The separate mixed-interpreter coverage inventory below is not the
coverage matrix for this unit.

[unary-metamethod-errors.lua](../tests/lua/unary-metamethod-errors.lua)
checks that a rejected `__len`, `__unm` or `__bnot` target preserves
the initiating Lua frame and its error location in `xpcall`, including
a failed `__call` redirect, a non-UTF-8 type name and the redirect limit.
It also checks yield and first-result delivery for callable targets.
The differential and bytecode suites exercise the case with source and
chunks from both compilers. The dispatch proof assumes the outcome of
this runtime callability check.

`direct_geti_follow` checks that a raw hit or missing table field writes
its value or nil without entering a call, a non-table with no handler
raises the register-blamed failure, and a direct handler receives the
original receiver and integer key. The handler call advances past GETI,
publishes its caller site and parks the destination. `geti_native_reply`
applies an optional live register edit after native entry, then uses
`complete_call`: success writes the first result or nil over the edited
bank; error carries the original token and the edited, still-waiting frame
through the recovery pop. The lower stack prefix is preserved. Lookup
replies and callback edits are adapter inputs; native entry assumes a
clear charge and available depth. This does not prove protected unwinding.

After one redirection, `redirected_geti_hit` checks a terminal table raw
hit, and `redirected_geti_error` checks a terminal non-table without a
handler (with the original B operand blamed). `redirected_geti_native_entry`
checks that the handler receives the terminal receiver and original key;
`redirected_geti_native_reply` uses that entry and the same edited-register
completion route as direct GETI. The executable
[geti-metamethod-reply.lua](../tests/lua/geti-metamethod-reply.lua) checks
raw paths, native and Lua handlers, live edits and error identity. It
distinguishes the redirected receiver by returning its metatable or
raising the receiver as the error payload.

`resume_parked_geti` starts with a protected caller below the Lua frame
whose native `__index` yielded directly. It uses the shared thread
publication and resume kernels to recover the same two frames and their
saved destination. The resume arguments go through the ordinary Lua
return route. It consumes the destination, writes the first argument or
nil, and retains the protected caller and its handler identity. The
proof takes the stopped stack and yield values as inputs. It ends at
register delivery, before protected completion or error handling.
The GETI fixture resumes the protected read with no values and with
an extra value. It also checks that the protected caller catches the
same object when the resumed code later raises it.

### Register simulation closing matrix

The rows are in [wire order](../src/opcode.rs). The step column names a
fetched step or a step consuming its suffix or pending state, not 85
separate executor proofs. The call column covers the modeled selected
call and reply, not the callee's execution. The local column includes
selection and pre-call errors; it does not imply that a callee was
entered. A blank is an open proof obligation; `—` means not applicable
(at the validated operand boundary for malformed-code errors). Decoder,
validation, live identities and fitting lengths/counters are common
premises. The table does not qualify the release or prove the concrete
heap-loop placement, including delivery through non-Lua receivers.

Evidence and limits in [dispatch.rs](dispatch.rs) and its fragments:

- The old `trace` only preserved a frame invariant on success: setting
  `pc = 1` instead of advancing it verified (203/0). `register_step`
  now fetches at the current PC and runs the same `dispatch_word` as
  the runtime, relating the result to the fetched instruction. The same
  mutation in the shared fetch fails (205/1). `dispatch_word` expands the
  same match in the loop and the proof; bypassing its VARARGPREP arm
  fails (206/1). The earlier inline-function form increased Callgrind
  `step_frame_inner` instructions; expansion with a separate exit in
  each arm restores the exact count in all five source benchmark cases.
  The proof uses the Frame/VM models and a single code sequence carrying
  both raw words and their validated decoding. **S** is
  `register_suffix_step`: after the opcode fetch, the runtime `next_suffix`
  reads the word at the resulting PC. It consumes a present word even on
  a tag mismatch, leaves PC unchanged on missing suffix, and passes the
  actual MMBIN/MMBINI/MMBINK operands or EXTRAARG Ax to the consumer.
  LOADKX uses Ax as the constant index, NEWTABLE passes it to allocation,
  and wide SETLIST combines it with vC using the shared `list_offset`.
  `register_step` also covers rejecting standalone suffixes.
- NEWTABLE, TFORCALL and TFORLOOP now state failed suffix consumption,
  allocation failure, iterator rejection and missing operands, and
  success for a valid iterator loop target. Removing allocation,
  ignoring iterator rejection, or dropping the TFORLOOP branch fails
  the opcode postcondition (206/1 each). Successful TFORCALL preserves
  the prefix below A+3, takes its arguments from the old frame, clears
  the suffix and parks fixed results at A+3. `generic-iterator-gc.lua`
  covers collection of overwritten arguments and previous results.
- `compose_call` in [dispatch_calls.rs](fragments/dispatch_calls.rs)
  joins the selected step to `follow`, then consumes the admitted reply.
  `Overflow` carries the limit message and argument count;
  `InvalidCharge` preserves the already-held charge. Neither executes
  the callee, and both report the unused reply. `Return` uses `return_to`
  and `accept_return` on the parked Lua frame, including the shared
  result store for fixed and open lists. `Err(e)` enters the recovery
  projection with the same `e`; acceptance failure enters with the
  consumer's own error. The recovery projection runs through the shared
  `pop_frame`: with a Lua receiver it must remove that exact frame and
  preserve the prefix. This is the completed unwind, not a claim about
  when the runtime reaches it (e.g. after closing a failed coroutine).
  A supplied `Yield` exposes the unchanged parked stack and yield values;
  a supplied later completion uses the same receiver and routes.
  `example_call` checks an ordinary fixed CALL that yields then either
  returns a value and nil padding or raises a distinct object.
  `example_tail` checks the lower receiver's open list and its unwind;
  `example_refusal` checks both native-admission refusals on TFORCALL.
  Replacing the callee error with a raw token, skipping acceptance,
  dropping the later completion, retaining the departing tail frame,
  suppressing the recovery pop, and entering despite either Overflow
  or InvalidCharge independently fail Verus with one error each. On
  the audit revision, clearing the open top in the model result store
  and suppressing the production frame pop both passed dispatch (315/0
  each); the same changes now fail (353 verified / 1 error each).
  Independently making any one of R, H, K, D or T send an empty success
  vector instead of the supplied outcome fails that wrapper's targeted
  Verus check (0 verified / 1 error each). The direct open `select` path
  makes no callee request: `transfer_post` relates its supplied vector to
  the stored slots and open top. `example_select` checks both. Clearing
  top after that store passed on the audit baseline (315/0) but fails
  `call` now (353 verified / 1 error).
- **R** is `register_call_outcome` for the fetched word; **H** is
  `helper_call_outcome` acknowledging the hook's Discard destination
  before taking the actual arithmetic pause that `math_post` installs;
  `example_helper` checks the resumed call sees the hook's edited thread
  operand. **K** is `concat_call_outcome` taking
  the installed pending window; **D** is `closer_call_outcome` taking
  the pending close step (`register_close_outcome` links fetched CLOSE
  to D, and `example_close_error` checks the selected closer's error);
  **T** is `tail_call_outcome` for a fetched
  TAILCALL. `Leave` removes the departing frame but is not admission:
  a supplied downstream `DispatchRefusal::Overflow` or `InvalidCharge`
  keeps the lower receiver unchanged and preserves the unused reply.
  The downstream decision is an adapter answer. A bare Lua replacement
  does not take a named charge on the departing frame. If admitted, the
  leaving tail call uses the next
  Lua frame in the same modeled stack, or no receiver at the root. A
  retained tail call uses the original frame and still checks the
  downstream decision. `example_tail_refusal` checks both refusals on
  a fetched tail call to a callable object. Skipping the projected pop
  fails `recover_call`; bypassing the downstream decision after `Leave`
  or `Enter` fails `compose_call` (targeted checks, 0 verified / 1 error
  each). Admission charge is an outgoing decision. Callee execution,
  downstream admission checks, recovery boundary selection, intervening
  handlers and closes, repayment and concrete frame/stack mapping are
  not proved by this composition.
- `selected_call_resume` in [dispatch_live.rs](fragments/dispatch_live.rs)
  extends the fetch, arithmetic pause, pending CONCAT and pending closer
  routes to a finite transcript. Each yield records the selected target,
  call-site arguments, charge, edited caller and exact yield and resume
  vectors. `resume_live_call` takes an outstanding park token and uses the
  same transcript driver. Reply state can replace projected live cell
  contents and world answers, not the saved destination, registration
  indices, prototype or stack shape. The resume adapter alone converts a
  pending native tail into an open result destination. The destination
  sees the live caller and is consumed once. A local or downstream refusal leaves the
  whole offered transcript unused; recovery distinguishes a retained
  caller from the exact completed pop. Guest execution, alias-consistent
  adapter replies and selection of the recovery boundary are inputs.
- `departing_tail_receiver` runs fetched TAILCALL through `follow`. A Lua
  target drops its caller before entering; a synchronous native target
  stores its reply open at A on the retained caller and returns those
  same values without fetching the trailer. Normal results use the actual
  next activation and `return_to`. On a downstream refusal, guest
  error, or destination-acceptance error, recovery receives the original
  fault and the live stack before unwinding. It uses the supplied
  innermost boundary, not the immediate activation. The shared
  `protected_recovery_enabled` decision bypasses every catcher during
  self-close. Without a catcher, the fault goes out unchanged; completed
  recovery gives `[false, final_error]`, and pending recovery exposes the
  supplied next action and refusal status without claiming a return.
  Search, handler execution and unwinding stay external. The witnesses
  cover `tail-self.lua`'s immediate `xpcall` bypass, a deeper pending
  catcher, downstream refusal and destination-acceptance failure.
- `interrupted_native_tail` drives one or more yield/resume exchanges with
  `TAILCALL A; RETURN J 0` (`J <= A`), including the matching compiler
  trailer. The reply is stored open
  at A, and the fetched RETURN commits the live prefix `[J, A)` followed
  by that reply. Witnesses check `[5, 7, nil, 9]` at root and under a
  protected receiver, and check the synchronous path does not prepend
  `[5]`. [native-tail-departure.lua](../tests/lua/native-tail-departure.lua)
  compares patched RETURN, CALL and SETLIST trailers with pinned Lua.
  The proof models reply delivery and departure, not native execution,
  detection of yields, hooks or physical frame lifetimes.
- `unwind_native_tail` uses the supplied catcher and recovery outcome.
  The shared `rebase_native_tails` kernel converts every pending native
  tail below the catcher to open delivery at its own A and changes no
  other frame state. A pending recovery preserves the exact error, next
  action and refusal without committing a reply; an uncaught error
  leaves the stack unchanged. Completed recovery routes `[false, final_error]`
  to the immediate receiver, which need not be a native tail. If it is a
  rebased native tail, the proof also fetches its saved word. The witnesses
  compose three rebased RETURNs at root, under protection and into Lua,
  pass through an intervening ordinary CALL to an older tail, and feed an
  open CALL trailer. Catcher search, handler and closer execution, and physical frames
  are outside this proof. The three-tail fixture does not yield.
  [native-tail-count.lua](../tests/lua/native-tail-count.lua) checks that
  synchronous native completion also skips a matching trailer with hooks.
- `short_return_to_caller` fetches RETURN0 or RETURN1, removes the departing
  frame on success, and sends the exact vector through `return_to` and
  `accept_return` in the immediately lower Lua frame. RETURN0 supplies nil
  for scalar destinations and RETURN1 sends the selected register. An
  invalid RETURN1 preserves its error token and the lower stack without
  attempting delivery. This assumes the scheduler's Lua frame projection
  and no intervening effects during departure and delivery.
- `register_concat_outcome` fetches CONCAT, binds its A and B to the
  installed window `[A, A+B)`, and feeds that window on the same frame
  into `reduce_concat`. The latter consumes one supplied answer per
  checked reduction and relates the processed prefix to the exact
  sequence of register and call effects. Successful reductions shrink
  the window or produce the final value in A. A local or callee
  failure, refusal, or yield without a later completion stops at that
  edge, without consuming the remaining answers. An exhausted script
  reports the still-pending window, not a successful result.
  `example_concat` fetches CONCAT for three tables, reduces through two
  selected `__concat` calls, and checks both the final string and the
  second callee's original error. Skipping the saved smaller window
  fails `concat_step` (1 failing function, 2 diagnostics); treating a
  recovered error as an accepted result fails `can_reduce_next` (1 error).
  The old invariant-only `trace` still verified when it stopped after one
  action (315/0 on audit revision `74b01535`). Its corresponding early-stop
  change in the reduction driver, stopping after an accepted call, now
  fails `can_reduce_next` (353 verified / 1 error). Clearing the model's
  method answers in the shared step while another reduction is pending
  is a matched mutation: the targeted `concat_step` check passed on the
  audit revision (1/0) but now fails (0/1). Substituting a scheduler's
  `[0, 2)` window for the fetched window passed in the old `trace`
  (315/0); substituting it in `register_concat_outcome` fails the checked
  fetched-window equality (355 verified / 1 error).
  `live_concat` additionally runs each reduction against the world left by
  its predecessor's replies and supplies that reduction's own primitive
  answers. It takes the narrowed window from the live caller, preserves
  its left edge, and reports the value in the original A on completion.
  Failure, refusal or an outstanding park stops without taking any later
  answer. `witness_live_concat` uses A=3 and forces the second lookup of
  the same operands to call the replacement `__concat` handler.
- The binary fallback column names the step's local contract. `math_post`,
  `helper_selected`, `compare_post` and `concat_post` now use the running
  `binary_route`, `arithmetic_helper_operation` and `binary_fallback`.
  They constrain primitive vs. lookup routing, the original suffix
  operands (including flips), left-before-right raw field selection,
  admission before a call, and the local error or parked destination.
  Wrong routing, swapped helper operands, right-first lookup and a wrong
  suffix event offset each fail Verus (217/1). `example_primitive_add`
  fetches ADD and its MMBIN and consumes a supplied successful primitive
  answer without a call. The audit's always-miss mutation, replacing the
  model adapter and its contract with `None`, now fails `calculate` (352
  verified / 1 failing function, 3 diagnostics; 316/0 on the audit
  baseline). `example_helper` also checks the thread equality route;
  admitting a distinct-thread `__eq` fallback fails the shared selector
  (352 verified / 1 failing function, 3 diagnostics).
- `register_setupval` fetches SETUPVAL at PC, consumes it, and applies
  `setupval_post` to that word's A and B. It reports the same resolution
  error without writing, or writes the source value through the cell
  resolved for B. The Cells adapter
  supplies that remapped cell, including captured/joined bindings; if
  it aliases modeled register `k`, only `k` changes. A cell outside the
  register window is a requested write, not a modeled heap update.
  `example_setupval` uses B=1 with alias register 2 and checks success
  and refusal. Dropping the `set_upvalue` status in `execute` fails the
  targeted check (1 verified / 1 error); writing B instead of the
  resolved alias fails the dispatch unit (352 verified / 1 error). Both
  variants verified on the audit baseline (315/0 each).
- `read_post` uses `lookup_chain` for GETTABUP, GETTABLE, GETI, GETFIELD
  and SELF. It gives the first raw hit priority, resolves function-valued
  handlers with the current receiver and original key, and distinguishes
  absence on a table from a type error. At 2,000 redirects it permits only
  the last raw probe. Changing that hit to nil fails Verus (230/1).
  Constant-field materialization, normalization, raw field/metatable
  replies and error decoration are VM answers.
- `write_post` composes `assign_chain` for SETTABUP, SETTABLE, SETI and
  SETFIELD. A stored field bypasses `__newindex`. Otherwise the proof
  follows redirects to a setter, the missing-field write, or an error.
  At the limit it permits only overwrite or fast insert, not another
  handler or a slow insert (a slow-insert mutation fails, 272/1). Key
  normalization, negative-cache reads/updates and actual writes are
  VM adapters (`assignment-setters.lua`, `chain-capacity.lua`,
  `lowering-index.lua`).
- `unary_post` executes `unary_fallback` and `register_unary`. NOT selects
  the truth result directly; UNM, BNOT and LEN either finish a primitive,
  select a duplicated-operand metamethod call, or report a missing or
  rejected method at the original register. Wrong event selection and
  bypassing the admission check fail Verus. Primitive evaluation, raw
  fields, and diagnostic construction are tested adapters
  (`unary-metamethod-errors.lua`, `ltm-coverage.lua`).
- **E** is `register_follow`: it joins the indicated local contract to
  the runtime's `follow`. An `Err(e)` becomes `Follow::Raise(e)` without
  another token or a native level change. `helper_follow`, `concat_follow`
  and `closer_follow` route the analogous local errors of pending steps.
  These are local routes, separate from errors returned by selected
  callees. `follow_step` in [transitions.rs](transitions.rs) uses a
  different stack and error projection. Its catcher and unwind lemmas
  are not a refinement bridge from these register frames, nor a proof of
  the error object eventually delivered after a handler or failing
  recovery closer. `failed-thread-frames.lua` and
  `close_can_suspend_during_return_and_protected_error` exercise the
  runtime's retention on failed or suspended unwinds.
- `live_close` fetches CLOSE and drains the pending scope before another
  instruction is fetched. Each admitted reply carries live slot values and
  method answers to the next `advance_close` visit. Registrations below A
  stay in place, and qualifying slots are popped newest first. The first
  refusal, error or outstanding park leaves the remaining normal visits
  and replies untouched. `witness_live_close` changes a still-registered
  cell so the second closer sees a different object and method.
- `normal_close_step` takes a qualifying slot with `advance_close` and
  calls [the same `stack::materialize` kernel](../src/kernels/stack.rs)
  as [`Frame::materialize_spill`](../src/bytevm.rs), before requesting the
  method. It uses `commit_return` with A from the saved
  RETURN after the last closer. `return_with_closers` starts at the fetched
  RETURN and relates each visited slot to its actual reply and admission
  decision through D. For every supplied reply sequence, each successful
  visit preserves the original logical window, including yields with
  later success. If all visits succeed, the commit returns that entire window.
  A method error, missing method, admission refusal, or yield without a
  completion interrupts at that visit with its exact outcome and leaves
  the other replies and slots unvisited by the normal-return sequence.
  Recovery closers are separate. `CloseReply` supplies method, admission
  and callee outcome, not guest writes. `spilled_closer_return` covers
  the separate case of a nonempty list of admitted, successful closers
  that edit the live window. It fetches open RETURN and materializes the
  spill before the first callback. It visits the slots newest first,
  applies each supplied edit before discarding that closer's results,
  then commits the original interval with the edits in call order. This
  includes formerly spilled slots and repeated writes to one slot.
  `example_spilled_closer_edits` checks that the last write to an initially
  spilled slot wins, not either closer's return value.
  `live_return_with_closers` uses the same live-reply loop as CLOSE for
  every valid fixed or open RETURN interval after successful setup.
  It binds A from the fetched word and uses the pending count (`B - 1`
  or saved top minus A). The first visit preserves the logical window
  and existing model cell identities through materialization if needed.
  The commit reads the saved interval from the edited live bank, not the
  initial snapshot or the closer's reply values. On refusal, failure or
  outstanding park, the visit records the exact stop and leaves later
  normal slots and offers untouched. In addition to the spilled-slot
  witness, the in-bank `RETURN 1 3 0k` and `RETURN 1 0 0k` witnesses yield
  twice and return the edited 99 instead of 42. Actual alias projections,
  callback edits, handler lookup and scheduling are inputs.
  `example_open_return` checks `[7, 42]` after each of three closers (one
  yields) and at commit, with `42` initially in spill. It also checks an
  error, an outstanding yield, overflow and a missing method at the second slot, while the
  third remains unvisited. On `74b01535` the audit probe verified that the
  omitted materialization led to a raw error (317/0). The same closer
  call arm without materialization verifies on that revision (315/0),
  but now fails `normal_close_step` (353 verified / 1 failing function,
  2 diagnostics). Giving the closer an empty success vector instead of
  its arbitrary reply fails `run_close_reply` (353 verified / 1 error).
  Overwriting the last materialized slot with nil after a successful
  closer also fails `run_close_reply` (targeted check, 0 verified / 1 error).

- `vararg_post` passes the hidden list, or the successful named-table
  expansion, to the shared store. `example_vararg` checks the hidden
  list in open and fixed forms, including top and nil padding. Replacing
  the hidden vector by an empty one fails `store_varargs` (352 verified /
  1 error). Source-list binding, packing and expansion are VM adapters.

| Tag | Register step | Selected call / reply | Local selection / errors | Extra contracts and VM answers |
| --- | --- | --- | --- | --- |
| 0 MOVE | `register_step` | — | — | — |
| 1 LOADI | `register_step` | — | — | — |
| 2 LOADF | `register_step` | — | — | integer-to-float representation |
| 3 LOADK | `register_step` | — | — | constant materialization |
| 4 LOADKX | S | — | `step_post` + E | constant materialization |
| 5 LOADFALSE | `register_step` | — | — | — |
| 6 LFALSESKIP | `register_step` | — | — | — |
| 7 LOADTRUE | `register_step` | — | — | — |
| 8 LOADNIL | `register_step` | — | — | — |
| 9 GETUPVAL | `register_step` | — | `step_post` + E | Cells, upvalue read |
| 10 SETUPVAL | `register_setupval` (`register_step`) | — | `setupval_post` + E | Cells remaps B to the writable cell or supplies the resolution error |
| 11 GETTABUP | `register_step` | R | `read_post` + E | Cells, upvalue read, constant key, raw probes, blame |
| 12 GETTABLE | `register_step` | R | `read_post` + E | key normalization, raw probes, blame |
| 13 GETI | `register_step` | R, `geti_native_reply`, `redirected_geti_native_reply` | `read_post` + E, `direct_geti_follow`, `redirected_geti_hit`, `redirected_geti_error` | raw probes, callback edits, redirection, blame |
| 14 GETFIELD | `register_step` | R | `read_post` + E | constant key, raw probes, blame |
| 15 SETTABUP | `register_step` | R | `write_post` + E | Cells, upvalue read, normalized key, cache/storage replies, blame |
| 16 SETTABLE | `register_step` | R | `write_post` + E | normalized key, cache/storage replies, blame |
| 17 SETI | `register_step` | R | `write_post` + E | integer key, cache/storage replies, blame |
| 18 SETFIELD | `register_step` | R | `write_post` + E | constant key, cache/storage replies, blame |
| 19 NEWTABLE | S | — | `step_post` + E | allocation |
| 20 SELF | `register_step` | R | `read_post` + E | constant key, raw probes, blame |
| 21 ADDI | `register_step` | R, H | `math_post` | arithmetic answers (below) |
| 22 ADDK | `register_step` | R, H | `math_post` | arithmetic answers |
| 23 SUBK | `register_step` | R, H | `math_post` | arithmetic answers |
| 24 MULK | `register_step` | R, H | `math_post` | arithmetic answers |
| 25 MODK | `register_step` | R, H | `math_post` | arithmetic answers |
| 26 POWK | `register_step` | R, H | `math_post` | arithmetic answers |
| 27 DIVK | `register_step` | R, H | `math_post` | arithmetic answers |
| 28 IDIVK | `register_step` | R, H | `math_post` | arithmetic answers |
| 29 BANDK | `register_step` | R, H | `math_post` | arithmetic answers |
| 30 BORK | `register_step` | R, H | `math_post` | arithmetic answers |
| 31 BXORK | `register_step` | R, H | `math_post` | arithmetic answers |
| 32 SHLI | `register_step` | R, H | `math_post` | arithmetic answers |
| 33 SHRI | `register_step` | R, H | `math_post` | arithmetic answers |
| 34 ADD | `register_step` | R, H | `math_post` | arithmetic answers |
| 35 SUB | `register_step` | R, H | `math_post` | arithmetic answers |
| 36 MUL | `register_step` | R, H | `math_post` | arithmetic answers |
| 37 MOD | `register_step` | R, H | `math_post` | arithmetic answers |
| 38 POW | `register_step` | R, H | `math_post` | arithmetic answers |
| 39 DIV | `register_step` | R, H | `math_post` | arithmetic answers |
| 40 IDIV | `register_step` | R, H | `math_post` | arithmetic answers |
| 41 BAND | `register_step` | R, H | `math_post` | arithmetic answers |
| 42 BOR | `register_step` | R, H | `math_post` | arithmetic answers |
| 43 BXOR | `register_step` | R, H | `math_post` | arithmetic answers |
| 44 SHL | `register_step` | R, H | `math_post` | arithmetic answers |
| 45 SHR | `register_step` | R, H | `math_post` | arithmetic answers |
| 46 MMBIN | S + `math_post` | R, H | `helper_selected` + `helper_follow`; E for standalone | arithmetic answers; register helper |
| 47 MMBINI | S + `math_post` | R, H | `helper_selected` + `helper_follow`; E for standalone | arithmetic answers; immediate helper |
| 48 MMBINK | S + `math_post` | R, H | `helper_selected` + `helper_follow`; E for standalone | arithmetic answers; constant helper |
| 49 UNM | `register_step` | R | `unary_post` + E | primitive result, metatable fields, callable check, blame |
| 50 BNOT | `register_step` | R | `unary_post` + E | integer classification, primitive result, metatable fields, callable check, blame |
| 51 NOT | `register_step` | — | — | — |
| 52 LEN | `register_step` | R | `unary_post` + E | primitive result, metatable fields, callable check, blame |
| 53 CONCAT | `live_concat` (`register_step`, `live_reduce_pair`) | K | `concat_post` + `concat_follow` | binary answers, primitive run, text charge, blame |
| 54 CLOSE | `register_step`, `normal_close_step`, `live_close` | D | `step_post` + E, `closer_follow` | Cells, ScopeSlot, Closing, closer answers |
| 55 TBC | `register_step` | — | `step_post` + E | ScopeSlot, close registration answer |
| 56 JMP | `register_step` | — | — | — |
| 57 EQ | `register_step` | R | `compare_post` | binary answers |
| 58 LT | `register_step` | R | `compare_post` | binary answers |
| 59 LE | `register_step` | R | `compare_post` | binary answers |
| 60 EQK | `register_step` | — for validated constants | `compare_post` + E | equality answer and materialization as nil, boolean, number or bytes |
| 61 EQI | `register_step` | — | `compare_post` + E | equality answer and numeric immediate representation |
| 62 LTI | `register_step` | R | `compare_post` | binary answers |
| 63 LEI | `register_step` | R | `compare_post` | binary answers |
| 64 GTI | `register_step` | R | `compare_post` | binary answers |
| 65 GEI | `register_step` | R | `compare_post` | binary answers |
| 66 TEST | `register_step` | — | — | — |
| 67 TESTSET | `register_step` | — | — | — |
| 68 CALL | `register_step` | R | `transfer_post` + E (preflight) | Cells, callable/admission answers, downstream dispatcher refusal, select, blame |
| 69 TAILCALL | `register_step`, `departing_tail_receiver`, `interrupted_native_tail`, `unwind_native_tail` | R, T; synchronous departure, yield and protected unwind | `transfer_post` + E (preflight), `resume_native_tail`, `rebase_native_tails`, `accept_call` | Cells, suspension/unwind detection and frame lifetimes, supplied recovery search and outcome, blame |
| 70 RETURN | `register_step`, `normal_close_step`, `live_return_with_closers` | D; edited fixed, in-bank open and spilled open intervals | `return_post` + E, `closer_follow` | Cells, ScopeSlot, Closing, closer answers and modeled edits |
| 71 RETURN0 | `register_step` | `short_return_to_caller` | — | lower Lua receiver |
| 72 RETURN1 | `register_step` | `short_return_to_caller` | `step_post` + E | lower Lua receiver |
| 73 FORLOOP | `register_step` | — | `forloop_post` + E | conditional on the numeric advance: no proof the loop iterates |
| 74 FORPREP | `register_step` | — | `forprep_post` + E | conditional on numeric preparation, acceleration, blame |
| 75 TFORPREP | `register_step` | — | `step_post` + E | ScopeSlot, iterator close registration |
| 76 TFORCALL | `register_step` | R | `step_post` + E | Cells, iterator callability/admission |
| 77 TFORLOOP | `register_step` | — | — | — |
| 78 SETLIST | `register_step`, S when wide | — | `list_post` + E | Cells, list target/reserve/element writes |
| 79 CLOSURE | `register_step` | — | `step_post` + E | Cells, closure capture/allocation |
| 80 VARARG | `register_step` | — | `vararg_post` + E | Cells, hidden list projection or named-table expansion, blame |
| 81 GETVARG | `register_step` | — | `step_post` + E | hidden argument lookup |
| 82 ERRNNIL | `register_step` | — | `step_post` + E | global diagnostic |
| 83 VARARGPREP | `register_step` | — | `prep_post` + E | Cells, hook varargs, table packing |
| 84 EXTRAARG | S + `step_post` | — | E for standalone | allocation/list answers belong to the consuming tag |

The dispatch and transition units assume the following adapter contracts.
The named executable checks exercise them; they are not refinement proofs.

| Adapter contract | Executable coverage |
| --- | --- |
| Decoder/entry: wire operands match the decoded word, and entry supplies validated code and live registers. | `typed_dispatch_preserves_wire_discriminants`, `signed_operands_preserve_every_bit`, `table_fields_are_disjoint_and_decode_exactly`, `fallback_pairs_respect_wire_events`, `paired_test_jumps_over_a_complete_extended_load` |
| Cells/upvalues/spill: indexes denote distinct cells except for their captured aliases; spill publication and writes preserve the logical register range. | `deep_non_tail_calls_preserve_capture_and_unwind`, `pending_return_traces_only_live_temporaries_after_a_spill` |
| Constants and scalar VM answers: materialization, integer-to-float representation, scalar equality, float integrality/bitwise conversion, numeric loop control and acceleration agree with the concrete values and bounds. | `numeric-edges.lua`, `numeric-fallback.lua`, `for-errors.lua` |
| Field effects: normalize the original key, supply actual raw fields and metatables, implement negative-cache reads/updates and commit the selected write. | `metatable_chains_use_raw_access_and_preserve_identity`, `assignment-setters.lua`, `chain-capacity.lua`, `lowering-index.lua` |
| Allocation and table-list effects: table/closure creation, list target/reservation/element writes and closure capture return the actual result or error. | `allocation_budgets_cover_library_constructors_and_recycled_slots`, `open_results_cross_calls_varargs_and_table_constructors`, `deep_non_tail_calls_preserve_capture_and_unwind` |
| Primitive and metamethod answers: concrete arithmetic, unary, comparison and CONCAT results, primitive suffix reduction/text charge, raw method fields and callable resolution. | `ltm-coverage.lua`, `unary-metamethod-errors.lua`, `pending_concat_fits_every_instruction_and_its_reductions` |
| Variadics and select: the hidden list projects the actual arguments; packing, expansion, hidden argument lookup and select agree with the actual arguments and hooks. | `open_results_cross_calls_varargs_and_table_constructors`, `named_varargs_track_updates_across_both_execution_paths`, `select_open_suffix_and_rebound_callee` |
| ScopeSlot/Closing: registration, live slots, detach/mark effects, pending close state and method lookup reflect the actual frame. | `backward_goto_rebinds_locals_and_unwinds_close_handlers`, `removed_close_method_dispatches_nil_or_raises_a_new_error`, `failed_close_discards_the_return_and_unwinds_outer_resources_once` |
| Call driver: publish the caller site and live roots, retain the correct lower receiver, and supply actual downstream refusal decisions and callee/handler returns, yields, errors and effects. | `call_roots_follow_transfer_hooks_and_open_results`, `mutual_tail_calls_through_methods_reach_host_callbacks`, `protected_calls_preserve_error_objects_and_multiple_results`, `close_can_suspend_during_return_and_protected_error` |
| Diagnostics: construct the actual error object and message, including blame/site and global or local names. | `binary_close_error_names_the_offending_local`, `unary-metamethod-errors.lua`, `protected_calls_preserve_error_objects_and_multiple_results` |
| Surrounding VM: instruction hooks, intervening edits, budgets, GC and scheduling/repayment preserve the step and transfer adapter boundaries. | `hooks_and_budget_observe_each_iteration`, `band_helper_preserves_operand_order_after_count_hook_edits`, `resuming_an_arithmetic_hook_uses_live_operands_before_the_next_tick`, `cyclic_values_reachable_only_through_a_metatable_stay_live`, `protected_overflow_restores_the_full_caller_stack` |

## Register transfer kernel

Run `verus --crate-type lib verification/stack.rs`. The unit verifies
[src/kernels/stack.rs](../src/kernels/stack.rs), which holds the runtime's
spill and the bodies of `Frame`'s range, transfer, result store, spill
materialization and dead slot clearing. The stack it speaks about is the
registers followed by the spill's logical values. `range` returns the
requested slice. `transfer_range`, which passes CALL arguments and RETURN
results, returns the same slice and leaves a live caller's slots below the
end unchanged. `store_results` and `store_owned` either make the whole list
readable from its start and set top after it, or fill a fixed count with nil
padding, and keep everything below the start. Materializing the spill does
not change the stack.

`select_open`, the `select('#', ...)` and GETVARG pick from the open results,
returns what the pick from the whole logical list returns, also when it stops
at the materialized tail. It assumes of `Lua::select_tail` that a pick which
a suffix answers is the pick from the whole list.

The registers are behind the `Cells` trait. Its five contracts are assumed of
[src/cells.rs](../src/cells.rs): one value per index, and a write changes
only that index. `distinct` says no two indices share a cell. Writes, new
cells and truncation are assumed to keep it, and materialization, result
stores and dead slot clearing are proved to keep it because they use nothing
else. Who else holds a cell (an open upvalue, a parked root) is outside these
contracts. The unit does not cover the detachment of captured cells (next
section but one) or the callers that compute the bounds.

## Register cells and upvalues

Run `verus --crate-type lib verification/aliasing.rs`. A closure holds the
cells of the registers it captured, so a live register and the upvalue are one
value and no second register shares it (`alias`). The unit verifies
[src/kernels/detach.rs](../src/kernels/detach.rs), CLOSE, and
[src/kernels/detach_listed.rs](../src/kernels/detach_listed.rs), RETURN with
pending closers. Both give the chosen registers new cells with their old
values and change no existing cell, so no register holds a cell an earlier
closure took from a released position and writes on either side are not seen
by the other (`close`, `returning`, `separated`). The runtime releases one
child prototype after another, which `composed` adds up. Assumed: the
`Detach` contract of [src/cells.rs](../src/cells.rs), distinct register
cells at frame entry, and that a closure's cells are the ones `bind_slots`
returns. RETURN without closers releases nothing: the frame is dropped.

## Dispatch coverage and limits

Of the 85 [wire tags](../src/opcode.rs), 77 can start a continuing
mixed-model step and four can end it. Four suffix tags only execute as
part of another operation. Coverage below is conditional, not a
whole-VM refinement.

[metamethod_dispatch.rs](fragments/metamethod_dispatch.rs) uses the same
register window, shared cells, table log and allocation state as the
ordinary mixed trace. The arithmetic entry uses the helper's raw lookup
and the preceding instruction's A. Other entries start at a selected
call. The saved PC is after the primary and its helper, at the paired
JMP for a comparison, or after the single initiating word for index and
concat. SELF copies the original receiver to A+1 *before* the call.

The driver supplies arbitrary values, error objects and current store
contents; the layout and code are fixed and the register window still
exists. Yield returns the same pending continuation and its values,
without a result write or branch. Delivery commits only the first
returned value (nil if empty), or discards a setter's returns. A matching
test consumes its paired JMP, otherwise it skips that JMP. CONCAT writes
at the left of the rightmost pair and keeps the smaller pending window
when needed; no new instruction is fetched to continue that window.
`return_then_step` feeds the resulting store and PC into ordinary mixed
dispatch. An error instead preserves the reported effects and exits
without completing the destination. The modeled caller error site is the
last consumed word and the prototype's fixed register limit, except that
a pairwise CONCAT publishes the current window end. This is the caller
site, not a replacement location on the error object. This uses the
runtime's pair and visibility kernels and complements the shared return
delivery kernel checked in `flow.rs`. The actual scheduler,
protected unwinding, debug snapshot identity and GC are not proved by
this composition.

For every row, the common missing implementation lemma is that the
validated register frame refines the modeled cell layout at entry and
after hooks, GC polls and call or coroutine transfer (including tick,
hook and admission errors). The last column gives the remaining
opcode-specific lemmas; listing an excluded outcome is not a proof of it.

| Wire numbers | Tags | Composed outcomes and missing lemmas |
| --- | --- | --- |
| 0–10 | MOVE through SETUPVAL | Ready copies and loads, including LOADKX consuming EXTRAARG. Missing runtime cell/capture lookup and constant materialization refinement; validation must establish each checked operand and suffix bound. |
| 11–18, 20 | GETTABUP, GETTABLE, GETI, GETFIELD, SETTABUP, SETTABLE, SETI, SETFIELD, SELF | Raw ready path for supported table keys; return, error and yield after a selected method. Missing key normalization, actual raw hits, redirect chains and terminal probes, absent handlers, invalid assignment keys, allocation failure and index diagnostic refinement. |
| 19, 78 | NEWTABLE, SETLIST | Ready allocation and fixed-list writes. Missing reused table identity, checked capacity/allocation failure and open SETLIST consuming the live top. |
| 21–45 | ADDI through SHR | Ready integer or exact-number slices and helper continuations below. Missing primitive float rounding, numeric exceptions (including zero divisors), and primitive failure/hook selection of the helper with live operands. |
| 46–48 | MMBIN, MMBINI, MMBINK | Helper operands and raw selection, post-call return/error/yield at the saved A and PC. Missing hook-to-helper transfer in the mixed store, callable resolution and exact no-method/malformed-operand diagnostic refinement. |
| 49–52 | UNM, BNOT, NOT, LEN | Ready NOT, integer UNM/BNOT and string LEN. Missing other primitive numeric/table-length domains, unary method selection/admission and connection to scalar call completion, and pre-call errors. |
| 53 | CONCAT | Ready byte strings and a selected pair's return/error/yield. Missing conversion and allocation failures, primitive-run grouping interleaved with method selection, and actual callable/error refinement. |
| 54–55, 75 | CLOSE, TBC, TFORPREP | Empty close stack/no-op registration slice (including false and nil); loop preparation. Missing composition with close registration rejection, cell detachment with external aliases, callback yields and replacement errors through unwinding. |
| 56, 66–67 | JMP, TEST, TESTSET | Ready branch and conditional copy. Missing validator-to-branch-target/paired-word refinement for all runtime frames. |
| 57–65 | EQ, LT, LE, EQK, EQI, LTI, LEI, GTI, GEI | Ready integer slice plus return/error/yield after a selected comparison method. Missing general numeric/string equality and ordering, immediate typing and swapped argument routing, and ready/error/method selection before delivery. EQK and EQI cannot select `__eq` with a scalar operand. |
| 68–72, 76 | CALL, TAILCALL, RETURN, RETURN0, RETURN1, TFORCALL | Fixed pure Lua calls and four normal exits. Missing integration of open lists/spill and native or recursively effectful calls, tail redirects, failed call/unwind and resume, and return with pending close work. |
| 73–74, 77 | FORLOOP, FORPREP, TFORLOOP | Ready integer/nil-guarded loops. Missing float and convertible bounds, bad-step/bad-bound diagnostics, and bulk-loop acceleration with the same effects as successive steps. |
| 79 | CLOSURE | Ready capture/allocation. Missing runtime cell identity across escaping/reattached closures and allocation/GC failure. |
| 80–81, 83 | VARARG, GETVARG, VARARGPREP | Ready fixed hidden variadics. Missing open VARARG lists, packed table allocation/errors and GETVARG float-key conversion. |
| 82 | ERRNNIL | Ready nil and modeled non-nil rejection; missing error object/location and propagation through protected unwind. |
| 84 | EXTRAARG | Consumed by LOADKX, NEWTABLE and extended SETLIST; not independently dispatchable. Missing validator-to-dispatch lemma ruling out all direct entries and malformed suffixes. |

The `execute_not` specialization connects the validated NOT wire word
to one register update and one PC advance. It reads the source before
overwriting the destination when A and B coincide. The checker follows
the unary dispatch into its ready result, including the nil-or-false
truth predicate and the register write. The scalar projection assumes
distinct register indices have distinct live cells.

The `execute_primitive_unary` specialization uses the same ready
register path for integer UNM, integer BNOT and byte-string LEN.
It checks wrapping negation, bitwise complement, and byte length
respectively. The length input is representable as an i64. Each operation
reads the original B and writes only A, with a one-word PC advance.
The checker pins primitive selection and each numeric or length
operation. The projection uses subtraction from zero for the standard
library's wrapping negation. Other operand domains and metamethod
execution remain open.

The `execute_integer_arithmetic` specialization links successful
integer binary instructions to register, constant or signed immediate
operands and skips the paired arithmetic helper. It checks the
destination-only update and the two-word PC advance. Source checks cover
the add/subtract/multiply fast path and ready integer bitwise, shift,
quotient and remainder paths, including SHLI's reversed operand order.
The projection assumes integer operands, a validated suffix, and
nonzero divisors. Float results and metamethod dispatch remain open.

The `execute_register_condition` specialization connects integer
comparisons EQ, LT, LE, EQK and the immediate comparisons with TEST
and TESTSET. A ready result is compared against the instruction's
condition bit. A match takes the paired JMP without an independent
dispatch, and a mismatch skips it. Only a matching TESTSET copies B
into A. Source checks pin the operand forms, integer and truth
predicates, condition completion and paired jump. Float comparisons
and yielding metamethod comparisons remain outside this projection.

The executable `yielding-comparisons.lua` case checks a separate finite
slice. A callable comparison method yields its two operands under
`xpcall`. It resumes with nil, false, a truthy zero, or a raised object.
The case checks both EQ condition bits, register operand reversal for LT
and LE, and integer LTI and reversed float GEI. It checks that dispatch
uses the first returned value, that the method runs once per comparison,
and that the protected handler receives the identical error object only
on failure. It also distinguishes integer and float immediates, checks
left-before-right method selection on both operand orders, and checks
rejected and absent handlers. The compatibility corpus runs source and
generated chunks.

`eq_on_identical_userdata` composes a fetched EQ on two registers
holding the same userdata, with an __eq field present. The shared
fallback resolves identity before calling a handler. The register step
takes or skips the paired jump without changing the waiting destination,
publishing a call site, or charging native depth. The Lua fixture
installs a counting handler on userdata and exercises both comparison
polarities.

`immediate_order_reply` starts with a fetched LTI, LEI, GTI or GEI and
runs the comparison's shared binary routing and fallback kernels, the
heap admission step, and native reply delivery. When both probes miss,
the step sends the already-ordered operands to the diagnostic adapter
and raises its error without parking a test. This preserves number-first
diagnostics for GTI and GEI. For a selected direct native handler,
admission rejection raises its
decorated token before a caller site is published. An admitted call
publishes the comparison site and parks the branch test. A completed
reply consumes the saved test and either takes the paired JMP or skips
it according to the first result's truth value, with an empty result
treated as nil. A failed reply preserves the error token and leaves the
test parked for unwinding. The theorem assumes valid paired branch and
skip targets and room for the heap admission charge. Metatable probes,
admission and reply contents are VM inputs. The theorem stops before
protected unwinding and does not establish native callback selection or
execution in the concrete scheduler.
`scripts/bytecode.py` additionally runs Lua-produced debug and stripped
chunks on Lunox and Lunox-produced debug chunks on Lua. The Lunox
source run rejects a mutation that clears the condition bit of every
parked test destination. The Lua bytecode run rejects a compiler
mutation that drops the float bit from GEI. The remaining obligations
cover arbitrary lowering, method dispatch, and suspended and unwound
frames.


The `execute_register_load` specialization distinguishes signed
integer and float immediates, direct and extended pool operands,
boolean loads, and the inclusive LOADNIL range. A validated LOADKX
consumes its EXTRAARG without dispatching it. LFALSESKIP skips its
paired LOADTRUE. All other load forms advance one word. Source checks
pin the load arms, validated slot spans, pool access and EXTRAARG
decoding. The scalar proof abstracts literal materialization from the
pool and represents the exact signed input to the LOADF cast.

The `execute_integer_for` specialization connects FORPREP and
FORLOOP to the integer control kernels. FORPREP stores the count,
step and initial index or skips an empty loop. FORLOOP reads the
current control values, writes back only the decremented count and
next index when active, and selects the encoded back edge. The
checker pins conversion, slot order, validation and the guard that
can bypass acceleration. This projection assumes an admitted
instruction, all-integer controls, a nonzero initial step and that
FORPREP does not accelerate, for example when a budget is set.

ERRNNIL fetches one word and either continues for nil or raises the
non-nil declaration error without changing any register. TBC reads
the cell and value at A and passes both to close registration. The
registration model admits only increasing close positions, skips nil
and false, preserves the old lists on rejection, and saves the same
cell identity on success. The checker follows runtime validation,
dispatch, and the raw close-method gate. Diagnostics and execution
of the eventual closer remain outside this slice.

The `lower_and_execute_scalar` refinement assembles the compiler's
single word for nil, boolean literals, NOT of a scalar literal, or NOT
of an already-resolved local. It checks the ABC fields and then feeds
that word to the same modeled register dispatch. The result equals
the source expression's value, even when the local and destination
are the same register. The checker pins instruction emission and the
ABC constructor. The projection starts from the compiler's expression
classification and a valid one-byte register assignment.
[Expression lowering](#expression-lowering) covers the classification,
NOT of the other expressions, De Morgan lowering and double NOT.

The integer initialization and immediate addition refinement first
lowers an integer literal to LOADI in its biased signed range, or to
LOADK or LOADKX using a supplied interned index outside that range.
It then lowers addition of a signed-byte literal to a resolved
integer local as ADDI with its MMBINI suffix, including the original
operand-order flag. The model executes both fragments, checks
wrapping addition and proves the combined PC advance. The shared
expression kernel selects the load, local and immediate branches.
For LOADKX, the register simulation reads the encoded index and advances
past EXTRAARG using `next_suffix`, the same kernel called by the VM.
Constant lookup and the destination write still use the register model.
The projection assumes the expression still has a resolved local
at lowering time and that the interned index names the right
constant. Constant propagation, large-immediate arithmetic
fallbacks, and actual metamethod execution remain separate.

The local integer condition refinement follows the source compiler's
priority: use a signed-byte immediate when possible, otherwise use
a short pool operand for equality or inequality. It checks swapped
source operand order, the inequality polarity bit, and the patched
JMP displacement. The generated pair jumps over the body when the
source comparison is false and falls through when it is true, with no
register writes. The shared expression kernel selects the comparison.
The statement lowering theorem below covers the conditional body and
patching paths. A resolved local, legal jump
target and matching interned index are inputs. Scratch-register
fallbacks, float operands, and metamethod comparisons are outside
this optimized slice.

Captured scalar equality can use GETUPVAL followed by EQK for a
short pool index. The model covers nil, boolean, integer and string
pool operands, and proves the same layout and branch rule for float
pool operands given the ready numeric equality result. Signed-byte
integers and integral floats use the immediate family, including the
float type bit and swapped operand order. The immediate execution
model uses an integer capture and the exact value of the encoded
operand. Both optimized paths write only the capture scratch slot.
A pool index above 255 selects register lowering when no immediate
applies. The shared expression kernel makes the selection and the checker
follows the patched jumps.
The same branch proof unit checks the production jump-threading kernel
for each instruction in the current code snapshot. On success, a changed
word is a JMP to the endpoint of at most 100 original JMP transfers.
The walk stops at the first non-JMP or at the step limit, including cycles.
If the walk reaches its start, the original word is kept.
This local theorem does not prove whole-pass composition or preservation
of instruction counts, hook events, or execution budgets.
Pool interning, equality of text content tokens and resolved upvalues
are inputs to the refinement. Signed zero produced by unary minus
and NaN-producing division keep ordinary expression evaluation.
Compiler tests cover their comparison results through bytecode execution.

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

The register model imports this same file. For nonzero divisors the
model projects the quotient or remainder from the verified pair. The
floor proof runs both standalone and inside the register unit. Summing
Verus counts across units therefore counts these checks twice.

Run `verus --crate-type lib verification/border.rs` for the table length
search model. It proves that the returned integer is zero or present, and
its successor is absent, even with holes. The original `border` lemma takes a missing key as a witness.
The implementation proof `sparse_border` instead requires that the
number of occupied positive keys through `live + 1` is at most the live
count. Each successful downward probe preserves a strict deficit of
occupied keys, so the search stops above zero. The second loop narrows
a present-or-zero lower bound and a missing upper bound until adjacent.
The runtime shares the signed search. The body checker
pins its fallback call after the contiguous-array shortcut and
the guarded hint. It assumes faithful
membership snapshots, a correct live count and room for the upper bound
in an i64. The shortcut and concrete hash storage are separate obligations.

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

The `visit` lemma considers every offset from zero through the initial
remaining count. The mathematical index fits in the signed interval and
the residual count is exact. A wrapping index congruent to that visit
is therefore unique.
[loop_visits.smt2](loop_visits.smt2) checks both mathematical implications
independently, including offsets greater than the maximum signed integer.
The register loop publishes the index and residual count after each
batch of at most 1,024 back edges and leaves before the next batch when
a hook is active. Its regression tests exercise this schedule. No proof
covers it or the timing of hook installation by a separate host thread.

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
The extended proof uses a finite map from keys to sequences of waiting
values. Removing a key wakes precisely its bucket. Appending all
unresolved entries preserves the pending invariant regardless of order
and repeated values. A duplicate pop makes no change. For every drained
expansion trace, the second pass reuses both the marked set and pending
map and reaches the same closure as a fresh mark seeded with all ordinary
roots and unreachable finalizable objects together. In particular a
resurrected key in a previously marked ephemeron table keeps its value.
The LIFO step theorem recovers the discovered set as the union of the
marked set and the sequence of pending stack elements. Popping the last
element, appending its waiting bucket and then its ready successors
implements one abstract step. An empty stack implies a drained state.
For any finite trace of these steps starting with the root sequence
and ending with an empty stack, the marked set equals the stabilized
round result. The trace need not deduplicate the stack or the roots.
The lexicographic rank counts unmarked positions in an enumeration of
the finite heap, then stack length. A first visit decreases the former
even when it pushes many duplicates. A duplicate decreases the latter.
Given finite precise streams, the recursive construction supplies a
drained trace starting from roots. It also supplies one starting from
the finalizer batch and the old buckets. Both end at the least closed
superset of their respective root sets without a supplied round bound.
These results assume accurate edge enumeration for each expansion and
a fixed graph of strong and ephemeron edges during the atomic pass.
The model does not prove the BTreeMap implementation or enumerate roots.

[finalization.rs](finalization.rs) checks six runtime bodies. The
snapshot partition preserves registration order in each subsequence.
`combine_finalizers` prepends a fresh batch to deferred IDs and empties
the queue, including the swap when there is no new work. `attempt`
puts that exact sequence back on a busy or refused dispatch without
emitting an event. Once ready, it visits older work in reverse before
visiting the fresh batch in reverse. `collect_batch` composes this transition
with the live/dead partition. Its chronological history covers any number
of refusals, including empty batches. For every event reached, the offset
of a batch equals the number of IDs in earlier batches. Reservation outcomes
are inputs.

`post_atomic_step` applies the rounded sweep allowance and callback
selection in one request. It models the candidate vector by length,
as established by `release_objects`. For any positive work quota,
a request either pauses or strictly decreases at least one of the
remaining batch, candidate and callback counts. The strict pause
comparison includes the original sweep work, the selected reservation
outcome and the emptiness of the remaining candidate vector.

`scheduled_dispatch` uses the [same production budget helpers](fragments/host_budget.rs)
as the sweep proof. It composes the computed suffix length with
`dispatch_suffix` and the strict pause comparison. A successful
reservation with empty arena work signals pause exactly when the
available balance exceeds ten times the original queue length.
On refusal, any positive remaining balance suffices with empty work.

`dispatch_suffix` checks the incremental host path. Only the suffix
selected by the work quota is offered to `attempt`. On refusal the
entire original queue is restored. Otherwise the prefix remains and
the callback order is the reverse order of the selected IDs, including
the report that causes any early exit. This assumes the callback does
not enqueue additional work during the slice.

The finalizer model suppresses hooks, visits the pending IDs in reverse
order and restores the incoming busy state and pending error. Failures
emit warning events without shortening the batch. An exit without
closing stops the model immediately after its own event. Reports are
inputs and the model does not execute callbacks. For a strictly ordered
stack of paired registers and values, the verified pop operation and
drain loop remove exactly the suffix at or above the CLOSE threshold in
reverse order, preserving lower slots. The model represents a value
by an opaque token and assumes each pop completes.

The same model uses the production `standard_stream` and `plain_stream`
predicates to check arbitrary shutdown snapshots. Under the assumption
that the canonical FILE* handler is the native `reader.finish`, each
accepted receiver follows its immediate-return branch. Dispatch of an
all-success snapshot preserves the hook flag and pending error, with
no warning or early exit. Kani checks the receiver guards for arbitrary
IDs and metatable assignments. This does not model the map lookup,
signals or host callbacks. Tests cover mixed snapshots, a copied
handler under the wrong metatable, hooks and budgeted execution.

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

Run `verus --crate-type lib verification/generations.rs` to check
`Collector::finish_mark` on the production policy fields and a generic
`BTreeSet`. With a lawful key order and the counter invariant, the proof
checks the saturated growth and recovery comparisons, the mandatory major
after eight minors and the full-collection reset. The transition models
`clone_from` by assigning a clone under clone equality. It links the old set
to the ordinary mark snapshot via `gc_graph::tenured`. In `mark.rs`,
`tenure_after_atomic` shows that a minor preserves prior old roots and that
pending finalizers cannot enter that snapshot. The checker pins the ordering
of tenure and finalizer discovery. For the stable string loop, a fixed graph
with every registered finalizer rooted gives the same least mark set on
either pass. With that cardinality as the base, `stable_checkpoint` resets
debt, preserves the old set and schedules a major exactly at count eight.
The checker expands the two arguments read before mutably borrowing the
collector. These results assume the fast path established stability.
The graph and comparison assumptions
still require a faithful projection of runtime objects.

Run `verus --crate-type lib verification/bitmap.rs` to verify the executable
`entry_edges`, `endpoint_live`, `slot` and `object` helpers. The runtime no
longer calls `slot` or `object`; only the sweep models and their Kani
harness do. The first checks key retention
and value admission for each object variant against the weak flags and
the supplied marked-set lookup contract. It leaves correctness of the
lookup and subsequent queue processing to separate checks. The second
checks weak endpoint retention against a lookup contract. A verified
two-phase model removes unmarked weak values in previously discovered
tables before resurrection. Later discoveries use the final mark for
both keys and values. This distinguishes side data retained through a
resurrected weak key from a weak value cleared by the first mark.
For representable arena sizes and valid IDs,
the helpers preserve each slot and non-thread object on a round trip.
Tables precede functions, distinct objects never share a slot, and threads
are excluded. The Object and Target types and all five kernels are
shared with the runtime. The fifth kernel, `weak_mode`, searches
for key and value flags only before the first NUL byte. `enumerate`
composes this parser and `entry_edges` over each finite sequence of
entries, preserving the ready order and the ordered stream of deferred
key/value pairs, including duplicates. The checker compares `from_key`
and `from_value` bodies with Rust and checks both enum definitions after
erasing inline scalar payloads. Userdata shares the table arena while
function and thread IDs keep their tags. `table_edges` filters nil
array and sparse slots and checks the edge order against expansion of
the combined sequence. A compact identity range contributes no edges
in any weak mode. `edge_membership` checks the ready and deferred
projections separately against strong edges and ephemerons. A pair is
deferred exactly when its key was previously unmarked and differs from
the expanded table. `pending_projection` assigns disjoint integer
identities to table, function and thread objects. It discharges the
shared [pending-list predicate](fragments/gc_graph.rs) used by
`mark.rs` for the encoded pairs, assuming the table’s weak-edge row
matches its entries. `ready_projection` compares the ready stream with
the outgoing predicate used by `wake`, including the unconditional
metatable edge and immediate keys. The `enumeration` theorem proves
the shared `precise` condition for any immutable rows describing those
strong and weak relations. It constructs the key bits from the evolving
mark set and the current object. The executable model `scan_table`
takes initialized array and sparse slots, mode bytes and a slice of
previously marked objects. It filters holes, recomputes all key bits,
including self-keys, and checks both `outgoing` and `enqueues` for the
result. Its shared `gc_graph::scan` postcondition is the first-visit
premise of `pop_scan` in `mark.rs`. The encoding proofs retain the
metatable prefix and the order and multiplicity of both object streams.
A linear scan represents marked-set membership. This assumes
the supplied row describes the relevant heap edges and that the slices
match the live runtime state.

The executable models `scan_function` and `scan_thread` establish the same
`gc_graph::scan` contract without deferred edges. They project object
references in order from supplied slots. Functions visit the wrapper
thread, callback slots, bytecode upvalues and closure locals. Threads
visit peer values, then the failed function identities and deferred C
frames only for the failed callback’s own thread, then test and debug values. They visit the entry function for a new
thread or the error and activation values for a failed one. Suspended
threads visit activation values without an error prefix. The source
checker pins these dispatch sites and both frame visitors. `trace_stack`
constructs the activation sequence in order, including owner, registers,
direct captures, varargs, closers, API slots and protected
handlers. An owned Lua frame traces its owner and skips the frame's saved
capture slice. An unowned frame visits the entire slice. The owner supplies
the current captures through its function row. This assumes the supplied slices represent each borrowed
slot at traversal time and the graph rows describe those slots.

`read_debug` constructs the debug portion of both traces. Active
functions precede the protected roots. On a parked thread the functions
come last. The protected roots include the optional hook handoff,
staged operands in order across all depths, original hidden argument
prefixes and the bindings of pcall and xpcall. The frame traversal stops
at the shorter of the function and binding rows. This uses the supplied
classification of protected functions and snapshots of borrowed cells.
The source guard checks the shared visitor and both calling sites.
`active_debug_live` and `parked_debug_live` show that a collectable
value at any staged operand, original slot or protected binding in the
visited rows survives completed marking. The active proof uses the
snapshot root set. The parked proof needs a marked owning thread and
its strong edge row, and applies to each thread state.
`replaced_operand` proves that an edit retains the new object and
allows the old one to become unmarked. It assumes a root partition
into the staged operands and every other seed, no remaining alias in
either part and no incoming edge enabled by other marked objects.
Self-edges and ephemerons requiring the removed object do not force it
to stay live. The result concerns marking, before finalization or reuse.

`seed_stack` projects exported and explicit roots, flattened extras,
live slots, pending errors and debug values. It adds globals, primitive
metatables, the main thread, stdout, reader roots, registry, modules and
deferred finalizer IDs,
then the previous generation for a minor pass only. `put_readers`
flattens the optional file metatable, stdin, stderr, input and output
fields in order, including duplicate IDs. Every present reader ID is
in the graph's root set. Every deferred ID is likewise an ordinary root
on both full and minor passes. The checker pins `Readers::roots`.
The exact output
sequence satisfies `gc_graph::seeded`, the initial premise in
`drained_pass`, for a heap whose roots are the identities of these
snapshots. The checker compares root collection order and the minor
condition. Extracting those snapshots from the real VM remains open.

The C peer uses a separate ordered map for table and closure wire IDs.
In `queue.rs`, `identity` checks the actual lookup and checked increment
body with a generic ordered object key and a borrowed error string.
`retire` projects the map removal and release append in `forget_identity`.
`reuse` composes these operations before release delivery. It preserves
the other mappings and returns an ID above all old and queued IDs, or
leaves the key absent on counter exhaustion. It assumes valid key order,
a valid map and IDs between 3 and the counter, initially 4.
`distinct_wires` establishes uniqueness and disjointness of live and
queued IDs for the initial registry and globals. The invariant survives
fresh issue, retirement, withdrawal without notification on constructor
refusal and draining the queue. Given successful publication of any
live address, `deliver` projects its client
bucket as a sequence. It checks both signs of a wire ID, first-match
lookup and unlinking under arbitrary collisions. No queued release
removes the live signed ID and address pair. The checker pins the bucket
count, lookup, unlink and delivery sites. C pointer validity, allocation
approval, template visibility and transport are outside this proof.

For a fresh `coroutine.wrap` child and closure key, `publish_wrapper`
uses the same executable identity allocator to cover thread refusal,
wire exhaustion, closure refusal and successful publication. Declining
the closure consumes the new number, removes its mapping and leaves
the release queue unchanged. With the registered handles and published
states held fixed until a completed drain, `wrapper_handles` proves
that a registered but unpublished child is released exactly once.
Existing release candidates are unchanged and thread zero is retained.
The checker pins the corresponding registration and cleanup sites.
The model treats allocator replies as inputs and assumes transport
completion. The `lua_thread_handles` fixture forces each refusal and
checks that later collection returns the child count to its baseline.

Run `verus --crate-type lib verification/queue.rs` for the source-checked
`pop_mark` step in the collector. Its contract describes the exact stack,
marked set and pending map after an empty pop, duplicate or first visit.
A first visit removes just the matching bucket, appending its values in
order with duplicates intact. This relies on the standard collection
contracts, valid trees and a key order consistent with equality.
`pop_refines` in `mark.rs` uses that same [postcondition](fragments/queue_step.rs)
to show that a nonempty pop, followed by the two specified edge streams,
gives the graph's `progress` step. It assumes injective object identities
and matching marked membership and waiting buckets before the pop. It
establishes that correspondence immediately after waking the key.
`waiting_after_scan` extends it over an arbitrary sequence of deferred
insertions, retaining order and duplicates in every bucket. The Rust
`defer_value` kernel in `queue.rs` proves insertion into a new bucket
and append into an existing one. Its postconditions imply the shared
`deferred` relation consumed by every step of `wait_steps`.
For a complete trace of these operations, `drained_pass` relates the
final runtime set view to graph reachability for every object identity
once the graph reaches a fixed point. `atomic_trace` then proves that a
second traversal retaining the concrete visited set and waiting map
reaches exactly the closure augmented with the batch of pending
finalizers. `scheduled_batch` proves the stack membership condition for any
registration order, including duplicates, given the shared partition and
correct liveness flags. Clearing weak values can also drop a strong key
from an already visited table. `after_clearing` proves that changes to
visited rows are immaterial because duplicate pops do not scan them.
`atomic_pass` combines those results. It consumes the scheduler's shared
partition and the `finalizer_stack` projection, then uses the actual
post-clearing scan trace. Both traversals supply `marked_exact`, and
the second preserves the pending index and every prior mark. The source
checker pins selection, early exit, clearing and requeue order.
This assumes that clearing weak values preserves the graph of
strong and ephemeron edges on unvisited rows, the initial stack
encodes the roots and each first visit enumerates the graph's outgoing
and deferred edges. It does not establish those hypotheses for the full
VM or cover iterator internals,
arena bounds, bitmap allocation or the removal of side metadata.

`sweep_work` checks both ways of constructing the sweep candidates from
valid arena snapshots. The dense path clears a bitmap at each excluded
slot. The sparse model tests membership by a linear scan. Both produce
the same ordered sequence, without duplicates, for any representable
combined arena size. For a valid identity, membership means it is a table
or function outside the exclusions. Threads have no slot. The proof
uses the supplied exclusions. `sweep_from_mark` constructs them from
separate table and function free lists and a marked-set snapshot. It
selects the dense path for more than 512 free slots. Given the
`gc_graph::marked_exact` from either pass, its candidates
are precisely the non-free table and function IDs outside the live set.
These two are models of the previous runtime construction. The runtime now
calls `sweep_list_dense` and `sweep_list_sparse`, proved in the atomic mark
unit. This assumes in-range
snapshots and accurate membership of the marked iterator. It does not
establish the initial free-list invariants.

The model `sweep_slice` in `verification/bitmap.rs`, which predates the
runtime kernel of the same name, carries that worklist partition through any nonnegative
budget using the guest table lengths for the additional saturating charge.
Each pop transfers one unmarked identity to the correct free list. Given
valid, duplicate-free lists disjoint from the live set, both lists retain
those properties and their total size plus the remaining work length is
constant. `sweep_cut` describes the exact prefix left on the stack and
the residual credit after subtracting one plus each popped table's length
or one per function, clamped at zero. The last pop starts with positive
credit, even when its own cost exceeds the original budget. A positive
budget makes progress whenever work exists. If the initial mathematical
cost fits the supplied budget, the slice drains the worklist and returns
the exact unspent credit. On any drain, `reclaimed` states that an
in-range table or function is free if and only if it is unmarked.
Threads are handled separately. The checker pins the production sweep
dispatch. `release_payload` carries one pop through mutable table length
and closure slot vectors. It resets the released length or clears the
closure, preserves the other slots and transfers the same identity to a
free list. `clear_off_stack` shows that resetting the length leaves the
remaining sweep cost unchanged because no duplicate identity remains.
The source checker pins the length and reset projection in storage.
The `cleanup` module projects twelve arena maps onto standard-library
`HashMap` values. Given well-formed maps, detaching a table removes its
metatable, host stream, C file and reader handle entries and resets
stdin only on an ID match. Handle values are stable identity tokens.
The live-record projection includes the joined upvalue overrides. Detaching
a function removes its override before publishing its ID for reuse.
Before removing the table bindings, `forget_template` resets its C peer
visibility flag when the ID lies inside the original bitmap. Later slots
are always guest-visible. Live flags survive the sweep. A recycled table
cannot retain the exemption from the guest memory count.
`table_bytes` starts with 48 guest bytes per occupied table slot.
The projection removes test userdata and host userdata before publishing
a free slot. It appends the old host wire ID to the disposal queue exactly
when that binding was present. `UserBindings::layout` checks that the
host record takes priority over test memory for length and slot count.
The free-list and metadata invariants now rule out userdata in free slots
and bound every prefix of the deductions for private templates
and userdata placeholders. The result deducts each such slot once even
if both classifications hold. The loop calls the source-matched
`guest_storage` and `userdata_bytes` helpers and includes the supplied
per-row string charges. It assumes valid maps and a total of all positive
charges that fits in u128 before deductions. The `measured_tables` composition
obtains those deltas by calling the executable string census for each
guest-visible row in order, then passes them to `table_bytes`. Private
templates leave the census unchanged. Userdata still contributes strings
from its user values. Stored string occurrences, prior non-table costs
and the external owner set are inputs. The Verus model stops before the
conversion to a Lua number. `guest_bytes` combines this table walk with
the closure census and host prefix. Its integer result includes each
visible table header, storage or userdata layout, string charge, shared
upvalue, closure and host contribution. The proof assumes that the input
snapshots represent the same pass, thread presence matches the inventory
and the positive charges fit before header deductions.
The Kani harness `gc_count_round_trips_both_replies` checks the final
binary64 conversion and both C query results for every whole KiB count
from zero through `INT_MAX` and all ten-bit remainders. It assumes a
single byte count for both queries. Counts whose whole part is outside
the nonnegative C `int` range are outside this equivalence check.
Detaching a function removes its callback, slots, API flag, coroutine
wrapper and bytecode, leaving the table maps unchanged even when the
same integer names a table. The mutable release
calls this cleanup on the object just popped, before publishing its index
to the free list. The same transition proves the budget and metadata
postconditions. If existing free indices have no attached entries in
their own maps, both lists preserve that property. `clean_pick` carries
the invariant through allocation and shows that a reused slot has no
stale metadata in those maps. If the maps also have no entries beyond
the arena, `detached_domain` preserves that bound and `clean_pick`
establishes the same vacancy for freshly appended slots. `allocate_clean`
combines these results with `allocate_between_slices`. The selected slot
is absent from pending work and all relevant maps, and the updated
partition and domain support another sweep step. The checker
matches the dispatch, removal order and `forget_wrapper` implementation. The
proof excludes cursor contents, flush effects, test-state closure and delivery of peer disposal notifications.

The mutable `payload_slice` loop also accepts a pending worklist from
an earlier pass, as at entry to `collect_live`. For any budget it
preserves the surviving rows and metadata and leaves a prefix of the
pending work. The returned credit is the original budget minus the
difference between initial and remaining cost, saturated at zero.
Every positive budget with work makes progress, and enough credit
empties the list. The cost comparison includes the original lengths
of tables cleared in this slice.

For the final sweep in `collect_live`, `full_after_drain` builds either
the sparse or dense complement from the completed mark snapshot, then
repeats the mutable release under a single `usize::MAX` budget. The
remaining mathematical cost stays within the residual credit. At exit
the worklist is empty, the free lists represent exactly the dead slots,
surviving table lengths and closure payloads are unchanged, and the
map invariants required by `allocate_clean` still hold. For every live
owner, `records` also preserves the complete key and value in all eleven
metadata maps and the live stdin ID, including when a dead object in the other arena shares
the same numeric index. If all initial free rows are reset, every free
table has length zero and every free closure slot contains `None` after
the sweep. Empty live tables remain distinguished by the free lists.
The projected allocator `allocate_payload` reuses that table without a
write or installs the supplied closure option in its chosen slot. Growth
appends exactly one row. All other rows retain their contents, all
remaining free slots stay reset and pending work stays disjoint.
`collect_and_allocate` immediately allocates after this sweep, assuming
space for growth in the chosen arena. It proves that the free lists now
describe exactly the complement of the original live set plus the new
identity. The new slot has no old metadata, even when the sweep just
freed it. All original live rows and their records survive both calls.
This assumes an accurate mark iterator, valid initial maps and free lists, a total
arena cost that fits the budget, and no intervening finalizer mutations.
The source checker pins the ordering of the full mark and sweep calls.

`allocate_id` models the shared last-in, first-out rule of the table and
function allocators. In the same model, `reuse_during_sweep` proves that a successful pop
or growth cannot select an unswept or live identity. Adding the new
identity to the protected set leaves the pending worklist unchanged
and preserves the partition and both free lists. `bounded_marks` derives
the arena bounds for the protected identities and mark iterator from a
live subset of an in-range arena snapshot. `narrow_free` carries the
free-list invariants from that arena to the live subset. The executable
model `allocate_between_slices` uses these bounds to show that growth
selects an unprotected index. It returns the same invariants for another
allocation or sweep slice. Growth assumes room for one more slot.
The source checker compares both allocator branches. The proof covers
identity selection and excludes payload replacement and allocation failure.

`finite_atomic` combines scheduling and both traversals on a finite,
closed arena. It derives both stabilization indices and the
`marked_exact` premise used by `sweep_from_mark`. Rooting only those
registrations missed in the first pass gives the same closure as rooting
all registrations at once. In `gc_graph.rs`, `reachable` is defined
independently as the intersection of all closed supersets of those roots.
`finite_atomic` produces the `completed` relation consumed by
`collect_and_allocate`, whose preservation and free-list guarantees
therefore refer to graph reachability. The allocated identity is absent
from roots, strong edges out of reachable objects and ephemeron targets
with both owner and key reachable. For weak rows, `retain_endpoint`
uses the two mark slices to check that neither endpoint of a retained
entry can alias this identity. `weak_rows` applies the two decisions to
each physical slot with fixed snapshots. It preserves the position and
key of each slot, clears only values and excludes the new identity from
every live pair. Tombstones can retain a dead sparse key for iteration.
For threads, `thread_filter` models map retention by restricting each
domain independently. A reachable function wrapper keeps its thread
and every existing binding for that ID in the state, debug, slot and
host-prefix maps. For a single-cell C wrapper, `host_wrapper_redirect`
connects the callback slot to the same edge proof. When the active
thread is in the explicit roots and the wrapper is reachable, changing
its cell keeps both the running thread and the next target marked. It
preserves map entries for both and leaves distinct cells unchanged.
The proof assumes the projected root snapshot, the wrapper's strong
edges and a completed trace. The source checker guards registration,
selection and active rooting. `wrapper_roots` tests redirection during a
running callback followed by GC and a second invocation.

`thread_successor` checks overflow, and `fresh_thread`
shows that publishing a new ID preserves surviving bindings, assuming
the counter already bounds all existing IDs. The map restriction models
the contract of `HashMap::retain` and assumes a correct standard library.
The checker pins both retain passes and
thread filtering before candidate selection. The proof takes
drained traces as inputs and requires accurate registration and root
snapshots. It does not prove that an arbitrary VM state supplies them.

`sweep_after_drain` composes the bounded mark snapshot, candidate
selection and budgeted transfer. It requires the original free lists to
be valid and disjoint from the input arena. Charging one unit per arena
slot plus the sum of all table lengths bounds the cost of every candidate
sequence. A budget at least that large gives exact final free membership.
For smaller budgets, the returned worklist and free lists satisfy the
same partition required for another slice or an intervening allocation.

`traversal_charge` counts one table, its array capacity and two
units per hash node, with at least one node even for an empty table.
Kani uses the LP64 allocation bounds of the actual `Vec<Value>` and
`Vec<(Key, Value)>` to derive the conservative capacity limits in the
Verus contract. Both compare the charge with untruncated arithmetic.
The checker pins both vector element types and the capacity reads.

The `step_entry` proof composes both calls to the source-matched
`start_host_cycle`. An idle incremental cycle gets exactly one restart
charge and registry seed. A C caller supplies its stack first. A Lua
`collectgarbage` call in the same VM supplies its arguments at dispatch.
Existing plans, outstanding credit and pending sweep work prevent
reseeding. The C fixture checks that a Lua step with one unit of work
clears a weak value before reporting the next pause.

The source-matched `advance_work` consumes a consecutive prefix from
the supplied cursor. It advances exactly when budget and entries remain,
including over zero-cost entries. Every earlier prefix costs strictly
less than the initial budget. The returned budget is its saturated
remainder against the mathematical sum, even when that sum exceeds
`usize::MAX`. An exhausted or out-of-range cursor stays unchanged.

`host_to_pause` checks repeated incremental C-host requests after the
atomic phase, with fixed parameters, positive work quota and no new
allocation or debt. It uses the source-matched `step_credit` and the
budgeted sweep model. The batch projection uses positive quota rounded
up in groups of twenty. A pause requires strict excess over the remaining
batch cost and an empty worklist. A call consumes credit, shortens
the worklist, reduces remaining batches or reaches a pause with exact
free-list membership. This allows any initial batch count, including an
empty worklist with outstanding transition costs.
The proof allows positive, zero and negative signed requests. It excludes
the generational and zero-quota full-collection branches.

The `host_frontier` invariant partitions the visited IDs between
an ordered stack and a history of processed objects. `host_seed` starts with
only the registry ID pending. `host_discover`
uses `BTreeSet::insert` to push only a new ID. `host_pop` transfers the
last entry to the history without changing membership. Thus repeated
edges and cycles cannot requeue a paid or pending ID. At exhaustion the
set size is the history length. These
transitions assume representable pushes and ordered integer keys.

`seed_primitives` pushes primitive metatables after the registry, in
slot order 0, 1, 6, 2, 3, 4, 5. Missing bindings and repeated IDs
contribute no new pending item. The registry stays at the bottom of
the stack and at most eight initial items can be pending. This is the
initial state of both the executable replay and the history witness.

`main_snapshot` interleaves each saved function with the corresponding
readable locals, if present, before appending the current arguments.
`read_frame_slots` uses the bounded register prefix when a lazy view
exists, otherwise the binding sequence. A failed borrow contributes
nothing and a readable nil still occupies a slot. For a hidden
vararg frame, `read_hidden` emits the original function and cleared
fixed parameters, readable extras and function copy before the current
parameters. Debugger edits override only the corresponding original
cells. The projection takes these edits as input and assumes a complete
prefix of one plus the fixed count whenever the prefix is materialized.
The snapshot also accepts an operand sequence after the frame's visible
slots. The runtime keeps operands in registers, so it is always empty.
A packed vararg table already occupies an ordinary binding.

`caller_slots` counts direct same-thread C calls, removes at most that
many shared function positions from the latest API prefix and caps
the overlap at the number of active frames. Each remaining C slot
adds one to the thread work alongside the projected root sequence
and two base units. The checker pins `visit_host_slots` and both
hidden frame initializers. Borrow outcomes, the correspondence of
direct calls to frames and the projected targets are inputs.

`direct_roots` uses the base equation from `call_prefix` to filter
the data below each direct call, excluding the function, arguments
and trailing handler. It retains all arena and byte values in order.
`main_snapshot` inserts the resulting caller groups before their
callee frames and any trailing group before the current API arguments.
Only the unprojected part of the caller width is charged in addition.
`caller_groups` filters the saved list by thread and inserts each
value at its recorded frame depth, clamped to the last boundary.
A shallower entry following a deeper entry stays at the current
boundary, matching the forward-only iterator. `grouped_snapshot`
proves the order, total count and residual caller width for those
groups. The checker pins the recording and restoration of the saved
list as well as the traversal of the filtered groups.

After the initial graph drains, `host_stack_plan` records projected
objects in API stack order using the existing visited set. Repeated
references and objects already reached from the initial roots are
skipped. For a stored entry, `host_pair` offers the projected key
before the projected value. It skips weak keys and weak values and suppresses the value
behind a collectable weak key, including a function, userdata or thread.
This is the work estimator. The collector's separate mark pass handles
ephemeron liveness.

`settle_userdata` handles zero user slots separately. It inserts a fresh
ID into the visited set and paid history without adding a propagation
charge. Only its metatable can become pending. Discovering the same ID
again leaves both sets and the stack unchanged. `projected_userdata`
proves that removing slotless IDs from the visited set preserves the
queue effect of offering just the metatable on the first encounter. It
requires metatables to be ordinary tables. A later encounter has no
effect, even if a different metatable is now attached. For one through 65,535
slots, userdata enters the ordinary queue, costs one plus the slot count
and ignores weak-mode flags on its metatable. Its stored user values
are scanned as strong edges.

`host_visit` composes one LIFO pop, the table or userdata charge,
metatable discovery and all stored entries in iteration order. The
metatable precedes the entries even on a range table, where no entries
are scanned. The proof uses the checked weak-mode byte scan when a
metatable is present. It assumes a snapshot of the popped table at that
request and enough index space for all possible pushes. Later changes
to that table are outside the snapshot. `stack_strings` proves the
initial byte slot count cannot exceed the stack length. Each row adds
one unit per byte key or byte value with saturation, including aliases
and entries omitted from traversal by the weak flags. A compressed
range adds no string slots.

For the explicit C-host estimate, `gray_token` uses the checked
arena encoding. Table and userdata IDs remain below the table bound,
while captured functions occupy the disjoint interval above it.
Non-main thread tokens start above both intervals. The main thread
already has its own charge. Callbacks with absent or empty capture
rows are skipped. Lua closures have a positive eligibility marker
even with an empty capture list.
`gray_key` preserves the original weak-key test even on a skipped
function, and `gray_value` preserves byte occurrences. The bounds used
for these projections must cover the entire replay.

`capture_snapshot` maps a nonempty C callback row to the same strong
slot scan used for userdata. It charges one unit plus the capture count,
without a metatable. Each captured value supplies a projected target
and byte flag in cell order. The inputs use the current cell contents
and assume the queued callback registration still exists at its pop.
The replay accepts these projected rows and tokens as inputs.

`lua_snapshot` puts the root prototype below all captured targets and
charges one plus the number of upvalues. It uses the first edge slot
of a strong row, so the prototype cannot enable weak filtering.
`prototype_snapshot` charges one plus the lengths of the constant,
upvalue, child and debug local lists, including a unit charge for
an empty prototype. String slots precede child tokens in declaration
order. The stack then visits the last child first. The source check
covers `prototype_charge` and its use by `queue_prototype`.
`offer_prototype` proves taking a saved row from an optional slot is
equivalent to first discovery on the replay stack. Further offers from
other closures or the parent leave the stack unchanged, whether the
first charge is pending or already paid. Closures of one
prototype share its origin key, and a child closure inherits its indexed
origin. Weak owner handles reserve those addresses
until the cycle ends. The source check covers these links, discovery
and the snapshot walk. The proof assumes that shared prototype IDs
supply the same row, all prototype tokens are disjoint from arena and
thread tokens, lowering succeeds, and capture reads and name and
constant byte counts are supplied accurately.

The source-checked `host_thread_charge` combines the larger of the saved
API and pre-resume widths with active slots, arguments and two base
units. It saturates at the machine limit for every possible input.
The main replay, dormant thread projection and running stack split
use this same helper and establish exact charges for representable
totals.

`thread_rows` prepends the pre-resume slots to the running stack.
Their width overlaps the saved API prefix. If a child is running,
the parked main row keeps its own charge and the child row waits for
discovery. `take_running` preserves it across unrelated pops and
consumes it on the first matching thread. `running_snapshot` proves
the exact charge and strong edge sequence, including retained API
values. The snapshot depends on the supplied parked main row and
capture widths. It does not reconstruct unrelated suspended frames.

`thread_snapshot` projects a child thread to an ordered strong row.
The pre-resume prefix precedes suspended caller slots, the saved function
and public API slots. Each caller contributes its function followed by
its slots in stack order. A matching nested host protection boundary
selects the parked C arguments. Other callers use `visit_host_slots`. The innermost callback contributes its
function and the editable API row, so its arguments occur once.
The slot holds a dormant body, the saved function of a directly yielded
C callback, or the native `coroutine.yield` function. After a dormant body moves to the public stack, a
nil placeholder contributes nothing. `saved_body` distinguishes an
empty but present pre-resume prefix from an absent one and requires
either the direct callback's saved function or a standard yield frame
for a suspended slot. The latter adds one slot without a closure edge.
The checker pins the visibility test. `host_thread_charge` takes the
prefix length, caller and function width, and public API length separately.
The combined charge is two units plus the resulting length. Both callbacks and
threads use `strong_entries` to preserve edge and byte occurrence order.
The checker pins the body and API lookup in `host_step_row`. This
projection uses `suspended_callers` to flatten the saved functions below
the callback, append hidden varargs and readable caller locals, and pair
each slot with its supplied capture width. At a matching one-based depth
the proof consumes one saved C row instead of the lexical bindings.
For strictly increasing protection depths in the caller range,
`parent_cursor` proves after every frame that the consumed rows are
exactly those at or below that depth. All are consumed by the end.
`saved_parent_row` proves that each matching boundary appends its
function and exactly the saved values, even for an empty argument row.
`park_nested` proves the ordering invariant survives appending a callee
when the interrupted caller's depth lies strictly between older and
deeper boundaries. The checker pins that depth, the argument prefix
and the append order. The projection assumes complete debug and capture
snapshots, correct relative depth bounds and representable tokens.
The C regression checks step counts for distinct and shared tables
parked at two or three depths, then the reverse continuation order.

`host_transcript` replays a sequence of table snapshots. The next ID
must match the top of the pending stack. The initial graph must drain
at the stated thread boundary and the stack-rooted graph must drain
at the end. On success the verified stream contains one capacity
charge per distinct queued object and one thread charge at that boundary.
Its string count incorporates the initial stack and every visited row,
and the visited set size equals the number of rows. The snapshots are
inputs. This does not establish that a real heap supplied a particular
transcript.

`planned_host_to_pause` starts with a unit restart cost. The next
charges are initial propagation, one main thread charge and remaining
stack-rooted objects. A positive refill credit can delay a slice, but
every such request strictly reduces it. A slice advances a cursor,
charges entry to atomic, or completes the plan. `propagate_charges`
proves the terminal unit is charged exactly once, including when that
consumes the last unit of a request.

For the shared LP64 prototype census in both guest configurations, `prototype_bytes` proves a
128-byte header plus 8 bytes per child pointer and 16 per constant,
debug local and upvalue descriptor. A non-fixed prototype also owns
4 bytes per instruction, one per line delta and 8 per absolute line.
Even seven maximal 64-bit lengths fit the 128-bit result.

`GuestLayout` holds the prototype stream independently of the optional
C host. In standalone builds `seed_strings` starts with an empty string
history and runs `charge_prototypes`. With a host, it installs exported
strings and external owners first. Both paths charge the first occurrence
of each prototype owner and suppress duplicate bodies until the next head.
Constants and short names use the existing string census. `debug_visit`
projects a long name with a shared owner as `ProtoVisit::Constant` with
the fixed flag clear. `shared_debug_name` proves an external owner or
a previously seen payload incurs no additional charge. A long name
without a retained owner uses `ProtoVisit::Name` and is charged by length.
`project_names` proves the position in the owner list equals the smaller
of the preceding long-name count and the number of supplied owners.
Short names never advance it. `source_owners` constructs this list from
the per-parse identifier table. It skips short names, uses the supplied
source label at position zero when present, and looks up each remaining
long name by its content token. `source_alias` proves that a retained
identifier sharing a literal's payload adds no charge when that payload
has already been counted or the owner is external. The table is modeled
as a sequence indexed by content tokens. Correct lookup tokens, fresh
fallback owners and ownership of source labels are inputs. The source
check pins scanner interning, nested capture inheritance, source and
decoded name order, and owner substitution in the lowered constants.

`charge_record` appends one header, its string constants and the
projected names to a supplied visit prefix. It runs the same census over
this stream starting from the supplied pre-prototype string history.
`repeat_record` proves that a previously seen header suppresses the
entire appended body, even if an unmatched long name or a constant in
that body would have incurred a new charge. The owner set, byte total
and string history are preserved. The active flag is cleared.
The returned string history feeds the table census. The proof takes the owner tokens,
traversal order, fixed-string tests and input lengths as given and
requires the record count times the worst per-record cost to fit.
The source check pins the array order, fixed mask, lexical identity
selection and child walk. It does not prove compiler lowering succeeds.

The model subtracts the thread charge from the visit count, then adds
the immediate userdata count, distinct string count and actual mark
candidates with saturation. The replay receives the zero-slot IDs and
their projected metatable edges. `count_immediate` inserts those IDs
into the visited set after replay, proving its total size increases
only by the number of previously unseen IDs. This yields the exact
visited count for the supplied discoveries without charging aliases.
Prototype tokens contribute through the visited count. Closed upvalue
owners are separate sweep entries. `count_closed_cells` deduplicates
their supplied address tokens independently of all other identities.
Their count and dead parser tables are added with saturation and do
not add any gray charge. `parser_functions` counts a root and the
supplied number of lexical function entries on a successful text parse.
`cache_sweep` also takes single scanner-anchor events and reset events.
Its saturated result is the sum since the last reset. The source checks
pin the parser updates, the unmaterialized anchor, collection reset and
sweep consumption. The proof assumes that the supplied event sequence
matches these paths and that nested function entries fit below the
machine word limit.
The main thread offsets the first live item already paid during atomic.
`allocate_recent` links successful table allocation to the host log.
A failed reservation or budget check preserves both free lists and
the log. A new or reused ID is absent from the outstanding worklist,
so immediately after its insertion the dead suffix is empty for that
worklist. The next atomic mark may change its membership. The checker
pins the ordering of the allocation and host log update.

`recent_cut` finds the longest suffix of table allocations whose IDs
are in the dead worklist. `sweep_recent` removes exactly those candidates
during atomic and preserves the relative order of the remainder.
Repeated IDs are charged once. A live allocation stops the suffix and
a function with the same index never qualifies. `reassemble` proves
that any duplicate-free enumeration of the selected set gives the same
candidate membership. This allows the runtime ordered-set iteration
without requiring identical free-list order in the model.

The host path uses `release_objects` for both atomic and ordinary work.
For a positive quota, `host_object_budget` rounds up to whole groups of
twenty, saturating at the machine limit. The remaining vector is the
exact unconsumed prefix. Table field counts only affect the separate
guest sweep model. The proof takes the recent ID log, working arena
partition and table registration history as inputs.

`count_separate` counts visited IDs in the pre-atomic registration
and deferred lists. `all_sweeps` deducts that count before adding
ordinary mark candidates. It rounds each of the three post-atomic lists
up to groups of twenty with at least one group apiece, then adds four
transition batches. This sum fits even for three maximal lengths.
The runtime shares `list_sweeps` and `all_sweeps`. The checker pins the
argument order at the atomic step.
The counts supplied by the trace still depend on the snapshot assumptions.

Three source-checked helpers drive the post-atomic step. `sweep_batches`
returns the outstanding batch count, remaining callback budget and
saturating object allowance rounded up to twenty. `callback_starts`
caps indivisible starts by the deferred list length. `sweep_pause`
tests strict exhaustion against the amount actually charged.
`sweep_and_invoke` composes these helpers and forwards the same
object allowance to reclamation. Only remaining budget can start callbacks.
Each callback costs ten units and exact exhaustion requires another
request before pause. `host_to_pause` now decreases the outstanding
callback count as well as work, batches and credit. A refused suffix
does not consume callback work. Its length is unchanged and the first
positive balance after sweeping can signal pause when the arena work
is also empty. The single-step proof covers either reservation outcome.
The repeated-call proof uses fixed readiness, the supplied post-atomic
partition and list lengths, with no intervening allocation or
re-registration. The estimate covers
observed objects and does not establish an exact Lua heap count.

In `guest_layout.rs`, `sweep_identities` counts distinct string
identities over all observed byte slots, separately from the guest
storage census. Each byte slot remains an occurrence in the transcript.
At lengths up to 40, a content token present in the fixed catalog leaves
both sweep sets unchanged. The input catalog represents the entries in
`c-host/fixed.inc` plus the allocation failure message. The checker pins
the runtime catalog lookup. Mapping actual bytes to exact content tokens
is an input assumption. Other borrowed keys and shared strings of at
most 40 bytes use content equality. Longer shared strings use the owner address.
The two sets have disjoint tags, so equal numeric tokens cannot
collide across them. `sweep_record` proves each insertion preserves
membership and the combined cardinality. The checker pins the weak
owner handles and the saturating sum. The proof takes stable identity
tokens as input and checks the occurrence count against replayed slots.
It assumes the tokens describe those slots and does not verify the
lifetime semantics of Rust weak references.

`sweep_names` appends the prototype debug-name occurrences to a supplied
sweep history and runs the same identity counter. It uses the shared
owner token from `project_names`, even if the payload was already charged
as a constant. Unmatched names use the supplied temporary owner tokens.
The proof assumes these tokens describe the newly allocated copies.
The short-name fixed catalog and content deduplication still apply.

`checked_host_cycle` connects the two stages. On successful replay,
the charge stream and distinct string count feed the pause proof,
yielding exact free-list membership and no pending work. A rejected
transcript leaves the supplied candidate and free lists unchanged.
The replay accepts every trace with a matching occurrence count and a
`plan_history` witness. Each witness lists the visited set and pending
stack before and after a step. Its conditions cover the initial registry
and primitive bindings, both empty-stack boundaries, representable
capacities and ordered transitions for each row and the main thread. The proof checks
these conditions without assuming the replay succeeds. Neither the
witness nor the rejection path is part of the runtime API.

`checked_frame_cycle` derives the stack input to that replay from
`main_snapshot`. It interleaves the caller groups, active functions,
hidden varargs, readable slots and current arguments. `gray_stack`
then maps each endpoint into the disjoint token ranges, preserving
stack width and every byte position. The resulting image and residual
caller width drive the propagation and sweep proof. The history
witness describes the mathematical image, without an independently
supplied executable stack. Function capture widths, normalized
slotless userdata edges, the groups supplied by `grouped_snapshot`
and the mark partition are inputs to this composition.

## Loop optimizations and frame bounds

The loop model also proves deferred write-back equivalent to repeated
writes to the same slot for every finite sequence of indices and total
binary operation. It assumes a pre-resolved destination, no intervening
observers and the same index sequence in both evaluations. It does not
prove that the bytecode classifier rules out every observer. The register
VM checks for a step budget, active hooks, a due GC step, call depth and
allocation fault injection before attempting this optimization. It can
resolve certain local leaf calls and indexed stores. An indexed store
can grow a table and fail. [Integer loop tests](../tests/integer_body.rs)
and [store tests](../tests/loop_stores.rs) compare selected cases with
ordinary evaluation. The projection lemmas require one copy with no
intermediate observers, reading either the index, an invariant input or
the destination itself. The last case is idempotent. No lemma establishes
that every loop selected by the optimizer meets these assumptions.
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

## String transform batches

Run `verus --crate-type lib verification/string_batch.rs`. The runtime
counterpart is the string plan in [register_loop.rs](../src/register_loop.rs).

- `repeat_overflow` in [string_batch.rs](../src/kernels/string_batch.rs) distinguishes a
  period product above the signed size limit from a result that exactly
  fills that limit after removing the trailing separator. The first case
  fails before starting a buffer. Only the second needs a buffer marker
  for the missing terminator. The proof compares both saturated unsigned
  operations with the mathematical product, including nonpositive counts.
  The checker also pins the error call site. Allocation and the separate
  interpreter result-size cap are outside this check.
- `pack_field_fits` proves that a partial length plus alignment and fixed
  field size fits exactly when their mathematical sum is at most Lua's
  `MAX_SIZE` (`min(SIZE_MAX, LUA_MAXINTEGER)`). `pack_with` uses it before
  writing padding or reading an argument; `packsize` uses it before
  advancing to the next field. The Kani harness `fixed_fields_fit_lua_size`
  checks the same executable kernel against a wide integer sum. Parsing,
  diagnostics and Lunox's separate allocation cap are not proved by this rule.
- `collapse` shows that at most one transformation is needed per nonempty
  batch. It proves equivalence to repeated byte reversal
  or repeated ASCII upper or lower conversion. Reversing twice restores
  every byte. Applying either case conversion twice has the same effect
  as applying it once.

The collector model checks the production `threshold`, `due` and
`charges_until_due` methods with the pending queue represented by a vector
of indices. A pending sweep has a minimum threshold of one. Otherwise the
threshold is at least 1,024 and uses the selected policy ratio after both
saturating multiplications. The ordinary `step_quota` uses the native
`usize` cast on a positive request and a minimum of one unit. The checker
pins its use in `gc_step`, including the zero-parameter incremental bypass.
`percent_ceiling` computes the least integer covering the scaled amount
without overflowing at the maximum input. Kani separately compares it
with the standard library's `div_ceil(100)`.

The debt model checks that one saturating charge for the batch equals
charging after each visit. Given a positive cost, debt below a fixed
threshold and a cap no greater than the first threshold-crossing visit,
every proper prefix remains below the threshold. The collector
shares `charge_count`. The composed `checked_batch`
uses that count, the 1,024 limit and the remaining visits. The choice
of transformation and the control update in the runtime are not compared
with a kernel. The register loop tests exercise them. If the
collector was already due, exactly one visit is admitted. If a batch
stops short of 1,024 with visits remaining, the threshold has been met.
The proof does not cover binding resolution,
copy-on-write storage, standard library byte routines, the timing of
interrupts or revalidation after a finalizer.

## Compiler operands and frame sizes

[Loop words](fragments/loop_words.rs) proves that the production Bx
encoder accepts exactly the 17-bit indices and 7-bit opcodes, preserving
all three fields. For all header and body-end positions the compiler
rejects unrepresentable loop pairs, including the extra TFORCALL slot.
Every generated pair passes the validator's `loop_matches`. The register
model checks the entry and back edge separately with valid controls,
a nonzero integer step for numeric loops and an inactive close slot
on generic entry. The body, iterator call and hooks between those
transitions are unconstrained. A separate LOADI result covers every
signed immediate from −65535 through 65536.


[Branch lowering](fragments/branch.rs) checks the actual displacement
encoder over all pairs of usize positions. The validator accepts its
decoded target exactly when the displacement fits and the destination
is in the stream. Patching an in-range jump and stepping preserves the
registers and constant pool. For the six register comparison operators
the proof derives the branch decision from two integer operands with
either jump polarity. It executes the comparison, JMP and Boolean
materialization path up to the supplied continuation and checks the
stored result even when it overwrites a source. The same unit checks
operand reversal when a local appears on the right, the subtype bit for
integral float immediates, and the selected PC for integer immediates and
constant-pool integer equality with either polarity. These statements
assume resolved operands and exclude effects of evaluating them and
floating-point comparisons.


[Lowering](fragments/lowering.rs) compiles an arbitrary finite sequence
of resolved local assignments before calling the register model's
`execute`. The production [emitter](../src/lowering.rs) is checked
verbatim. The checker also compares the arithmetic helper order with the
opcode numbers.
For every pair of byte-sized register operands the proof recovers the
fields, including the original MMBIN arguments, event and clear k bit.
Invalid events leave the code vector unchanged.

For addition, subtraction, multiplication, modulo, floor division and
the five binary bitwise operations, `compile_and_run` proves equality
with sequential assignment semantics, exact PC advance, preservation of
constants and of every previous code word. Each assignment reads the
current register values before the store, allowing both aliasing and
dependencies across statements. The proof requires valid indices,
integer operands, nonzero divisors and representable code length. It
starts with resolved assignments. For one named assignment, `named` also
uses the production `local_slot` loop to resolve all three identifiers.
The proof finds the newest matching declaration or reports absence for any
active binding stack. Construction of that stack, parsing, operator
selection, float results, metamethod execution and refinement of the
surrounding production dispatch remain open.

`compile_indexed` proves that lowering an integer operation with a
short constant index agrees with register-register source semantics.
For a constant on the left the proof establishes commutativity of the
admitted operations under wrapping or bitwise arithmetic. The
production selection and word encoding are shared for every indexed
event, including cases with floating-point results for which only
encoding and fallback selection are covered.

The same unit proves the production immediate selection and emission
functions for all signed integers, event numbers and operand orders.
`compile_literal` executes the emitted ADDI, SHLI or SHRI and proves
the source result for addition, subtraction, left shift and right shift
when representable. For subtraction and right-hand constant left shifts,
the fast instruction uses a negated argument. Its MMBINI retains the
original value, event and argument order. This includes rejecting 128
when negation is required and accepting it otherwise for supported forms.

[Indexed loads](fragments/constants.rs) also checks the production
`frame_size`, `short_constant` and `constant_words` bodies. The verifier
proves exact acceptance bounds and minimal frame growth. It executes
one emitted LOADK or LOADKX plus EXTRAARG against an existing constant
pool and proves the destination receives the indexed value, all other
registers, the previous word stream and constants are preserved, and the
PC ends just after the encoding. A finite-map interning model proves
that each literal retains the slot assigned at first occurrence after
arbitrary further insertions. The inverse mapping holds for every occupied
slot. The compiler model probes the first eight keys linearly. On
the first miss at capacity it seeds the map with all existing zero-based
indices before insertion. Given a runtime pool and index representing
this map, loading an
interned integer produces the original value. Actual HashMap operations,
byte-string hashing and conversion of the whole runtime pool remain open.

The same generic interning invariant applies to the chunk string table.
The model migrates all 12 inline entries on the next miss and proves
the one-based index of every prior string survives. For any finite
stream of optional byte strings, decoding the generated tokens returns
the original stream. This distinguishes a missing string, the empty
string and arbitrary embedded zeroes. The verifier checks the production
`string_field` and `string_budget` arithmetic and proves repeated
references consume the full decoded length. The checked token model
requires the budget below u64::MAX and the starting slot count plus
stream length at most u64::MAX. Token boundaries, allocation, actual
hash operations, cursor composition and malformed noncanonical inputs
remain outside this round trip.

The five Kani harnesses in `src/codegen_proofs.rs` call production helpers
from `src/compiler.rs` and `src/codegen.rs`. They are included by
`cargo kani --lib --no-default-features`. Each obligation quantifies over
the full Rust input types on the selected target.

- Scalar literal keys preserve the variant and payload, including signed
  zero and arbitrary binary64 bit patterns.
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

The Kani encoding checks assume a supplied constant index. They do not prove interning,
pool membership, the classification of locals, register lifetimes across
instructions, or equivalence of the chosen arithmetic and metamethod
operations. The Rust boundary tests run separately from the verifier.

### Expression lowering

The recursive functions that choose registers and emit code for
expressions are shared kernels in
[expression.rs](../src/kernels/expression.rs).
[Their contracts](fragments/expression.rs) state one simulation theorem.
If the source expression has a value in a store and the frame holds the
active locals and captures, running the emitted words ends after them with
that value in the promised register. The store, the log of global and
table accesses and every register below the allocation frontier agree
with the source. The proof is by induction over the expression. It has a
lemma for each rule: literals and folded numbers, locals, upvalues,
globals, indexed reads, NOT with De Morgan and double negation, unary and
binary arithmetic with register, immediate and constant operands,
comparisons, `and`, `or` and flattened operator chains.

An undefined source evaluation proves nothing about the emitted code
beyond an unchanged prefix. In particular, the ordinary request model
does not yet distinguish a raised error from an unanswered request.

The differential fixture
[`captured-index-suspension.lua`](../tests/lua/captured-index-suspension.lua)
checks the concrete ordering when a key yields and replaces the capture.
An indexed read with a direct call key or a relocated indexed key
reads the replacement, while an already evaluated local receiver keeps the
original table. The selected receiver follows a table-valued `__index`
to a yielding callback. A second relocated-key case yields in the inner
`__index` and resumes with the key for the outer lookup, exercising the
write to the relocated result register before the captured receiver is read.
The fixture checks the outer callback's error identity
in the `xpcall` handler, nested `pcall` completion, and the transformed
error identity in the closer and the protected result. In the successful
direct-call case, the resumer replaces the captured table before supplying
the key. The redirected `__index` yields, then supplies the final value.
The read takes one result from the resumed key call and one from the
resumed `__index` callback. The fixture runs in source, debug and stripped
reference chunks.

For a successful direct `Call` key, with or without parentheses,
`calling_index_reads_rebound_capture` selects the field from the capture
in the key's resulting store. `captured_last` relates the ordinary emitted
placement to that store: the call keeps its result slot and GETUPVAL
reads the replacement capture. `retarget` covers the moved destination
for relocatable keys. The model takes the call and index replies as
inputs. Suspension, redirection and protected error delivery are tested
by the fixture.

[Source arithmetic selection](fragments/source_arithmetic.rs) states the
numeric choice independently of emitted instructions: subtracting a
literal integer from −127 through 127 adds its negation; for addition and
multiplication with only the left operand a numeric literal, that literal
is taken as the right operand. This selects the primitive on evaluated
numbers; a metamethod still receives the original operation and operand
order. `integer_selection` proves equality on integer operands. The
`signed_zero_selection` witness uses the two observed binary64 answers:
adding integer zero to negative zero yields positive zero, but subtracting
integer zero preserves negative zero. The fixture
[`primitive-selection.lua`](../tests/lua/primitive-selection.lua) checks
that distinction, the string coercion path, and the immediate and pooled
literal boundaries against the reference.

A local in an arithmetic, bitwise or comparison operand denotes its
binding, including through parentheses. The operation reads the current
binding after both operands have been evaluated. A compile-time short
circuit can expose that local: `(false or n) + f()` reads `n` after `f()`,
as does `((0 + 0) and n) + f()`. Floating zero is not folded, so
`((0.0 + 0.0) and n) + f()` keeps the earlier value. An upvalue in an
arithmetic operand is copied instead, and a literal `<const>` supplies
its constant value.

Indexing also reads a local receiver and key when the access takes
place. A bare upvalue receiver in `t[f()]` is read after the key, but
`(t)[f()]` copies that receiver before evaluating the key. An indexed
assignment can therefore see a change made by its right-hand side. When
a later assignment target names the same local, as in `t[n], n = f(), 2`,
the earlier target keeps the old key. Call arguments, concatenation
operands, list fields and return values are copied in order. The fixture
[`lowering-live-operands.lua`](../tests/lua/lowering-live-operands.lua)
checks these choices against Lua 5.5.1 in source and both chunk forms.

A recorded line span no longer disables these binary instruction forms.
Arithmetic and its fallback carry the operator line, as does a binary
concatenation; comparison and its jump carry the right operand's end
line. `scripts/opcode_cases.py` compares the emitted words, decoded source
lines and error lines against the reference across four line-break
placements. Ordinary expression and statement lowering use the selected
subtraction primitive and the original ordered fallback in the same
model. `immediate_signed_zero_word` checks the source result and the
emitted interval; `native_division_examples` checks folded, local,
pooled and register operands. Integer results are concrete. The numbers
adapter supplies binary64 results, including equality under exchange for
addition and multiplication with at most one NaN; the model keeps the
original order when both inputs are NaNs. A source numeral cannot spell
a NaN, but the word model still accepts and preserves arbitrary
binary64 literal bits. The string adapter identifies the selected
built-in arithmetic method and parses its bytes; unsuccessful coercion
or a replaced method uses the ordinary ordered reply, not an assumed
number.

Small comparisons, EQK and register comparisons decode to the same
primitive comparison as source evaluation. The model uses byte equality
and lexicographic byte order (the C locale); binary64 order uses the
existing numeric adapter. NaN is unordered and unequal, signed zeros
compare equal, and equality consults a handler only for distinct pairs
of tables or full userdata. An order metamethod sees the normalized
left/right order. `comparison_examples` witnesses all three word forms.

For `#t` with no `__len`, the source and LEN consume the same raw storage
observation without a call or a change to the visible heap. The observer
may choose among valid borders for tables with holes. The model checks
both adjacent raw entries, including the zero and `math.maxinteger`
boundaries. An installed `__len` instead uses its ordered unary reply; an
unanswered handler cannot use the raw observation. `raw_table_length`
witnesses a length-one table. This does not prove which sparse border the
storage algorithm chooses; its shared search kernel is checked separately
in `verification/border.rs`.

A fixed-argument call or method call obtains its callee and arguments in
order, then requests one result. A method looks up the method before
its arguments and passes the evaluated receiver as the first argument. Both
the source and the trace use the same uninterpreted `world` for callees
outside the fixed-call model. This is a model of dispatch, not a proof of
the runtime callee. A request must be answered without changing the number
of cells outside the frame, and no closure may capture a frame register.
Only the frame's locals are unchanged by evaluation; the heap, table log
and allocation id are passed to the next expression.

Only a table receiver can take a raw read or write. Reads, writes and
method lookup on any other receiver request `__index` or `__newindex`
with that receiver and the original key, even for nil and NaN keys.
The reply covers selection, redirects and invocation; an unavailable
reply remains outside the successful trace rather than becoming raw
nil. SELF and its expanded form save the original receiver, and method
arguments observe the heap after lookup. `non_table_nan_index`,
`non_table_nil_write` and `string_receiver_method` witness these cases in
ordinary evaluation. `non-table-lookups.lua` exercises the receiver kinds
against Lua 5.5.1, including the default string method lookup.
[`global_env_read`](fragments/global_env.rs) composes a free-name read
with the value of its lexical `_ENV`, whether that binding is local or
captured. Proxy tables and userdata use the original receiver and name
when the lookup replies. `lowering-global-env.lua` exercises both
bindings and receiver kinds. Unanswered or raised lookups still depend
on the error-lowering theorem.

An unparenthesized final call or method call can request all results.
`open_lands` records where the contiguous producer/consumer run begins
and its dynamic top; `answer_open` consumes that top at CALL B=0, including
when there are no results or a nil hole. `multiple`, `list` and
`call_operands` are the shared lowering functions. The abstract register
window reserves a suffix after the static stack for dynamic results. This
allows nonempty replies without modeling physical spill allocation or
hooks between the words. `fixed_arg`, `open_args_emitted` and
`hidden_lookup` connect single and open VARARG and GETVARG in prepared
vararg frames. Positional VARARG reads the extra argument vector;
packed VARARG reads the current raw `n` field and numbered entries,
including holes. GETVARG handles integer and integral-float keys, `n`,
and returns nil for other represented keys. The model needs the
canonical `n` token and does not check allocation, hooks or vararg
frame preparation. `adjusted_tail` uses the fixed-count form of
`multiple`: the last call or VARARG supplies the remaining slots, with
nil padding and surplus results dropped. Even a discarded call is
requested with zero results. Earlier values and the reply heap feed the
same right-to-left assignment stores; the last-local shortcut still
reads that local from its own register.

`return_executes` reads fixed results, open results, or the answer to
TAILCALL at the terminal word. `Returned` propagates through statement
lists, blocks, branches and all four loop forms. The model works in
logical register coordinates and stops before return cleanup; it neither
verifies frame reuse nor executes pending close handlers. The
`specialize_preserves` harness runs the shared return specializer and
preserves that trace, including the closed prefix, dynamic top and
logical exit results. Ineligible prototypes are unchanged.

`generic_loop` proves the generic-for header, body and footer through
`generic_parts`. TFORPREP moves the control past the closing slot;
TFORCALL requests the loop-variable count with state and control, and
TFORLOOP stops only on nil. Break skips the next iterator call, and
Returned skips both that call and the fallthrough CLOSE. The theorem
uses modeled initializers and terminating answered iterator runs. For an
admitted live closing value, the first nil iterator result reaches the
terminal CLOSE without executing the body. `generic_exited` passes the
iterator's reply heap to that CLOSE and preserves its normal continuation
or raised error. The same model handles exhaustion after iterations,
break, and rejected admission.

For both binary `..` and the `Concat` list, the shared lowerer computes
parts left to right, then one CONCAT reduces the register window from
the right. `execute_concat` composes the primitive string batch and the
world model: each `__concat` receives the unreversed operands and its
first result and heap feed the next pair. Integer coercion checks the
answer against signed base-ten digits and an unchanged heap. Pure string
suffixes and coerced results need their canonical entries in the model's
immutable pool. This states lowering and model execution, not runtime
allocation, the standard formatter, float conversion or hook execution.

`compare_vote` uses the request result's truth value and the word's K bit
for both materialized booleans and direct branches. LT/LE preserve the
canonical operand order (including swapped immediate GTI/GEI); EQ requests
apply to distinct tables, never to EQK. The answer's heap feeds the branch
or the enclosing expression. Integer primitive comparisons remain in the
register model.

`read_binding` connects GETTABLE/GETI/GETFIELD/GETTABUP and SELF to
`read_ref`. A non-nil raw table entry wins; otherwise the world model
uses `field_handler` to distinguish no handler (raw nil) from a handler
with no answer (outside the source domain). In a method call the lookup
and its heap precede the arguments; the original receiver is retained.
For a field store, `write_field` similarly chooses a raw write or an
answered `__newindex`, keeping the returned heap and discarding reply
values. `stores_down` composes these effects right to left. Across a
setter response an earlier captured receiver must stay stable; writes
from the explicit assignment itself use the existing conflict protection.
The model does not verify metatable lookup or non-table receivers.

The helper methods of `Generator` that append words, patch jumps, grow the
frame, intern literals, resolve names and move a pending result are the
kernel [emitter.rs](../src/kernels/emitter.rs), checked by
[its contracts](fragments/emitter.rs). The proof of `retarget` covers the
edit of the word, not the simulation of the moved result.

These stay trusted:

- the emitter invariant `sane` on entry, which no proof establishes for a
  new `Generator` or keeps across the rest of `codegen.rs`;
- the std contracts given to `f64::to_bits` and `<[T]>::to_vec`;
- a stand-in `HashMap`, so the derived equality and hash of `Literal` are
  taken to compare contents;
- the proof's `Op` and `abc_op`. A constant assertion ties the opcode
  numbers to the production table, and the checker pins `abc_op`;
- `folded_number`, and `small_float`, which holds the range, fraction and
  negative zero tests of float operands and rests on tests alone;
- `begin_locals` and `move_to_line`, which write debug records outside the
  observed state;
- the open-list tail emitter, constructors, closures and varargs. Their
  full semantics are not stated.

### Statement lowering

[statement.rs](../src/kernels/statement.rs) holds conditions, stores, value
lists, assignments and local declarations.
[Its contracts](fragments/statement.rs) extend the expression theorem from
a value to a new store.

- `condition` continues after its reserved jump when the expression is
  true and goes where that jump is finally patched to when it is false.
- `adjust` leaves the first values in consecutive registers, fills with
  nil and still evaluates values without a target.
- `assign` evaluates assignment places from the left, then evaluates the
  values, then stores from the right. A place can still name a binding
  when its store runs: a setter on the right can change an earlier key.
  When a later target assigns that same binding, `protect` copies its
  value at the later target, before the right-hand sides. The source
  `protect_place` and `protect_projects` describe which receiver or key
  becomes a saved value. A last value that is a local is read in place
  before the first store.
- `local_declaration` brings the names into scope after their values.

Distinct captures of one function must name distinct cells. A trailing
call or vararg in a list that needs adjustment is outside the source model;
a lone indexed assignment instead requests one result, so `t[f()] = g()`
is in scope. Effects of each target and each value reach the next one.
Each assignment resolves a retained place against the store left by the
stores to its right. A single-field assignment has no later target to
protect against, but it still resolves the place after evaluating the
right-hand side. Record fields in constructors likewise read a retained
local key after evaluating the value; list fields still copy their values
in order. Physical replacement of a tail caller's frame is separate from
the logical return-window proof.

A block means the fold of its statements: `statements`, `statement` and
`merge_nil` compose local declarations, assignments, `scope` (Do),
`conditional` (If), `while_loop` (While), `repeat_loop` (Repeat),
`numeric_loop` (numeric for) and `break` down to the theorems
above, and fusing adjacent LOADNIL words preserves the result. A block
either runs off its end or stops at a break. A break is a jump recorded in
`exits`; the theorems hold for any code in which the pending jumps go to
one common place behind the words. `do` and `if` pass a break on, the fold
stops at it, and `finish_loop` points the jumps of its loop at the end, which
ends the loop normally. Where no break is pending, `unbroken_runs` and
`unbroken_steps` give the plain statement: the run reaches the end of the
words. Fixed-argument call statements are covered by the world model
with zero results. The remaining statements perform `other_step`, about
which nothing is known. The pre-patch statement-list certificate uses
`body_meaning`, retaining the complete local prefix before lexical exit and
excluding directly labelled blocks. Ordinary `block_run` instead walks
source statement indices with an existential fuel;
`walk_agrees` makes the result independent of which sufficient fuel is
chosen. A goto carries the live frame past intermediate blocks until the
nearest declaring block resolves it. The source walk closes to that label's
lexical frontier before resuming; repeat-body labels retain the locals
needed by the test. `source_goto_edge` projects this source step through a
recorded, patched jump and its CLOSE reply. The surrounding emitter has
not yet established that certificate from the entire statement list, nor
has this edge theorem related the retained capture identities.

Assumed about `codegen.rs`: `other_statement` performs `other_step` and
leaves no break pending; `close_labels` patches only words of its own block;
label declaration leaves the trace alone. At a lexical CLOSE,
`scope_boundary` identifies the register cut and `scope_projection` observes
only surviving locals, the reply heap, and the cells retained by closures
under the `Detach` contract. `scope_continuation` does not constrain the
contents of the reused suffix. While and repeat theorems cover runs that end
within any number of tests.

`heap_owners` relates the open-cell map to its log. Its `cells_owned`
clause relates each open register to its declaring scope's close flag.
`closure_range` records the child indices used by CLOSURE words in an
emitted range. Child installation establishes the singleton range and
`closures_marked`, using the same child interval as the close scan.
`ranges_join` and `marked_ranges_join` compose adjacent ranges.
`marked_range_step` uses the reached word and its child's descriptors,
not the preceding trace. Ordinary function evaluation opens the same
registers as CLOSURE. `jump_keeps_owners` retains only the owners below
the jump destination. `scope_registers` projects the register prefix
independently of ownership; `scope_unmarked_cells` rules out live cells
in an unmarked suffix. The complete `left_block` proof still needs the
range certificate from every statement in a scope that omits CLOSE.

`chosen_first`, `conditional`, and `if_step` connect the first true source
branch (or `else`) to its ordinary `block_run`. The selected branch alone
adopts its CLOSE reply. It reaches the join on success and propagates a
close error without running the continuation.

[Checked global declarations](fragments/global_declaration.rs) refine the
shared emitter to `block_run` for a singleton `Stmt::Global`. In the
model, preparation and initializer evaluation follow the mixed machine;
then the emitted loads, checks, and stores run in reverse declaration
order. A wide captured receiver is saved before evaluating the values;
the check rebuilds its lookup against the live binding. Direct field
operands still use a live cell. Rejection stops at the reached `ERRNNIL`
and reports the encoded global name (or `?` for a zero operand), without
executing the store. This models the declaration's error exit, not the
caller's protected unwind or its source-location prefix. The source
premises are syntax, replies and resources; the frame relates the literal
bytes to the VM string pool.

[Function-body compilation](fragments/function_body.rs) uses the same
body emitter for the main chunk and children. `lower_main_prototype`
refines a main chunk to `block_run` at its hidden-argument entry frame:
`VARARGPREP` leaves the cells intact, normal fallthrough reaches the
implicit empty return and consumes the ordinary close reply, and an
explicit return or a reached close error survives both finalization
passes. The statement theorem uses the live-scope projection rather than
requiring the child's descriptors to avoid stack captures. The model
observes a return window or an error exit, not host stack unwinding;
syntax, replies, closing, resources and observers delimit the claim.

[Parameter entry](fragments/function_parameters.rs) pairs the compiler's
parameter names and indices with the value prefix produced by the same
iterator and sparse-prefix kernels used by `Frame::new`. Each formal
receives its supplied argument or nil. The argument sequence may come
from a fixed or open call window, and variadic functions use the same
fixed prefix. The model observes the contents of the new register cells.

The **replies** premise permits ordinary call and metamethod effects. A
reply neither observes nor changes a fresh table unreachable from its
operands, outside cells, globals, and the existing heap. The
[reply frame](fragments/reply_frame.rs) states this as a relation on
replies with and without the private table, not an axiom about `world`.
Its witness writes to a table passed to the callee while leaving an
unrelated private table untouched. Debugger-local interference is under
**observers**, not this condition.

[Variadic entry](fragments/vararg_entry.rs) checks the production argument
binder and named-table packing cursor. Its frame model relates the packed
and hidden entry states to `block_run` via the shared body theorem. The
fresh packed fields agree with hidden indexed reads, including after a
framed key reply. The production `indexed_only` scanner proves lexical
confinement: only a direct indexed read uses the receiver itself, writes
use only the evaluated key/base, and a nested function's capture list
cannot include that binding. Shadowing starts after local initializers
and also applies to a `repeat` condition. This is a lexical certificate,
not a proof that every parser capture list or `world` satisfies its own
contract.

[Child prototypes](fragments/child_prototype.rs) checks the production
body-lowering/descriptor/publication sequence. Ordinary `eval` allocates
function values without a destination. Its context relates each fresh
closure identity to the installed executable body; the `CLOSURE` proof
uses the exact descriptor order and projects the live lexical cell
addresses, not their current contents. The shared function-body theorem
handles execution with the related child entry frame. Calls from other
code remain under **replies**. A [local function](fragments/local_function.rs)
uses the same emitter after binding its name at the old top. The recursive
capture therefore names the exact cell `CLOSURE` writes, and a following
ordinary source return reads the newly allocated closure from that cell.

[Prototype publication](fragments/prototype_lines.rs) preserves instruction
words, constant contents, upvalue descriptors and frame sizes at every
child index. Debug finalization moves the exact constants and children;
rebinding debug names takes an immutable prototype. Source loading also
installs shared scanner owners for long literals, independently of debug
names. That step preserves constant bytes, not pointer identity when
compared to an unbound prototype. The trace model omits debug observers.

[Constant-pool consumers](fragments/pool_consumers.rs) relate the emitted
slot, the published key, and its runtime value. The roles are LOADK and
LOADKX, field and method keys, constant stores, EQK, arithmetic K operands,
MMBINK, and the optional diagnostic name in ERRNNIL. A store can read
two different slots. Publication
retains the pool image in the main and child certificates.
`published_pool_composes` composes a source-certified operand with the
ordinary function return theorem, and `all_pool_reads` covers successful
reads of all roles without a source-term hypothesis. `loadk_example` and
`tests/lua/lowering-pool.lua` provide witnesses. The certificate concerns
executed operand reads; it does not establish frame bounds or debug
observer equivalence. `published_diagnostic_name` also connects the
ERRNNIL operand to the declaration name when one fits in Bx. Zero
omits the name. This does not establish how a raised error unwinds.

[Frame coverage](fragments/lowered_frame.rs) bounds the fixed register
operands of every emitted word, including unexecuted branches, and the
in-stack descriptors of nested prototypes. Emission reserves each span;
retargeting, LOADNIL fusion, branch patching, return specialization and jump
threading preserve coverage. Main and child publication retain it, and
`whole_function_frame` composes it with the ordinary body return theorem.
Open call, return, vararg and list windows still use dynamic bounds.
`tests/lua/lowering-frame.lua` exercises nested captures, a packed vararg
list and an iterator in a dumped and reloaded prototype.

A loop passes the store after its test to the body or exit. For `while`,
`looped_out` closes a break at the patched destination, not at a lexical
CLOSE the jump bypassed. `body_without_tbc` shows that omitting the
post-loop CLOSE cannot leave a registration in the exited suffix.

A repeat reads its condition while the iteration locals are still in scope.
`repeat_tested` drains the reached CLOSE before a retry and stops on a
close error. For a true test or a break, `repeat_left` carries the live
register prefix to the final CLOSE, then projects it out of the ordinary
statement result. A break does not evaluate the condition.

`break_step` carries the live register prefix to the destination selected
by `finish_loop`. `exited` consumes it at the final CLOSE of a counted or
generic loop, including a close-handler error. This does not establish
admission of the iterator's fourth value; that belongs to generic for.

An abrupt return keeps its live register prefix while lexical scopes pass
it on. At the function boundary, `closing_executes` connects the emitted
RETURN k to `finish_block_return` on ordinary `block_run`. The shared drain
completes before `closing::returned` reads the selected window; a failed
close produces no result list.

A numeric for evaluates its three control expressions in order and
passes their final store to the first iteration or the zero-trip exit. It
is stated for integer control values and a nonzero step: the number of
passes is that of the `countdown` kernel. Its count and step sit in two
registers that no name refers to, and its meaning is defined only when the
body leaves them alone and leaves an integer in the loop variable, because
`other_step` is arbitrary. `generic_loop` evaluates all four inputs before
TFORPREP. `iterator_prep_step` admits the fourth input at A+2 before the
swap, or unwinds with the rejected admission's error without calling the
iterator. Exhaustion and break reach the same final CLOSE; the loop body
uses the shared lexical close before the next TFORCALL.

Statement lowering, including the body of a generic for, recurses on the
statement tree. The termination proof does not cover closure recursion
behind `other_statement`.

`parameter_slots` shows that parameter locals, an empty pool and visible
captures satisfy the emitter invariant. That the generator constructors in
`codegen.rs` use exactly these values is read from the source.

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

The last Kani check tests one candidate at a time. The separate
[migration unit](migration.rs) compares the complete `select_prefix`
loop and `sparse_remainder` with the runtime. It scans from narrow to
wide and compares with a descending mathematical search. Once the
width exceeds three times the total, all remaining candidates are
ineligible. Each prefix sum must be at most the total and each bucket
width must fit in a machine word. Histogram construction, allocation
success and peak resident memory remain outside this argument. A randomized Rust test compares updates
and iteration with a `BTreeMap` model. See the
[allocation pressure tests](../docs/embedding.md#test-allocation-pressure)
for checks that exercise actual reservations.

## Compact identity arrays

[identity.rs](identity.rs) compares the count representing a dense
`t[i] = i` array with an explicit sequence of integers. The runtime
shares `dense_run`, `slot_key` and `array_offset`. The run stops at the requested count or the first capacity
boundary. For any finite schedule of capacities below `i64::MAX`, the
model commits exactly a prefix of the scalar writes. If it falls short,
the schedule ended or the next reservation did not supply a free slot.

The model also checks expansion, integer membership, reads and the
key/value pair returned by `next`, including its end and invalid-key cases.
It assumes a hole-free identity array with no sparse entries or spare hash
capacity. The model uses a loop to expand the array. It does not verify
the runtime iterator, allocation policy, detection of the compact form,
fallback to ordinary storage, mutations after expansion or GC.

## Register loops

The integer-cell projection checks that in-place mutation has the
same cell effect as a read followed by replacement. The second update
reads the new accumulator when both slots refer to the same cell.
A noninteger accumulator prevents both updates. A noninteger upvalue
leaves the accumulator update in place and skips publication of the
loop controls. Successful publication writes the count before the index,
including if those positions alias. The checker pins the borrow scope,
the two error edges and control publication order. The projection
assumes ordinary nonoverlapping borrows and stable register identities.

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

The Kani harnesses in [bytevm_proofs.rs](../src/bytevm_proofs.rs) call
the production scalar helpers.

- `result_end` consumes an open top exactly once. A fixed count preserves
  the saved top and detects end-position overflow.
- `split_range` partitions a valid range into fixed registers and spill
  positions without changing the length or the position of any argument.
- `adopt_prefix` checks coverage of every live spill slot by the owned
  buffer. `return_len` checks register and spill positions after reusing
  an aligned return buffer. The second harness assumes a representable
  buffer length. Allocation and actual value moves remain outside these
  checks.
- `select_offset` computes a suffix for a signed integer selector when
  the borrowed tail contains the entire suffix. The tail length is
  assumed to be at most the full argument count.
- Numeric and generic loop destinations use the post-fetch PC. The
  harness checks the validator's shared `loop_matches` predicate against
  the encoded A and Bx fields and assumes an in-bounds loop tail.
- `fetch_arithmetic` consumes each of the three arithmetic suffix kinds
  before a possible hook yield. The `Suspension` harness checks that hook
  results are discarded, the paused helper and result register survive,
  and the next call's destination is consumed once. This models the
  sequence of calls explicitly. Hook scheduling, helper effects and
  reentrant frame execution remain outside the proof.
- The add and subtract forms use arbitrary signed 64-bit operands.
  A separate multiplication harness checks MUL and MULK with an
  arbitrary signed 64-bit accumulator and a factor from 0 through 255.

- The addition and subtraction harnesses compare the actual numeric fast
  path with Rust binary64 operators. Mixed subtraction checks integer
  promotion in both orders. They distinguish signed zeros and permit
  different NaN payloads. CBMC rejects a new NaN from non-NaN operands,
  so the add and subtract proofs exclude those infinity pairs.
- For MUL and MULK, the runtime supplies the Rust binary64 multiplication
  operator to an inline generic helper. Kani checks that the helper invokes
  it once with the precise operand bits in order, including mixed integer
  promotion, and returns every possible product bit pattern unchanged.
  This covers NaNs and signed zeros without assuming a rounding algorithm.
  Correctness of the hardware operator and its binding in the caller are
  trusted. The test `invalid_infinite_operations_produce_nan` exercises
  the actual operators for all 26 invalid opcode and operand pairs.

[open_results.rs](open_results.rs) verifies the same two Rust kernels
and `split_holes` over all machine-size inputs. A separate slot model
moves a prefix into registers, clears the vacated references, recovers
the current register values on return and preserves the requested
portion of the suffix. With no intervening changes, a full readback
reconstructs the original list. The compacted nil prefix proof assumes
that all removed values were nil and shows that reconstruction preserves
each visible slot, including when the requested end falls inside the
nil run. `clip` calls the source-checked `Spill::truncate` body on a
slot projection. For any machine-sized end, it preserves the vacant
register prefix and keeps exactly the logical prefix below the new top,
even if no stored payload remains. An end beyond the stored range leaves
the entire payload intact. The executable projection `expose` calls
`clip`, then reconstructs every debug slot up to the previous extent.
It proves that the live register prefix is unchanged and that every
discarded slot reads as nil, for any valid extent whose sum with the
register count fits in a machine word. A source guard tracks the bulk
resize and append in `materialize_spill`. The projection uses a loop
instead. Buffer ownership, slot borrowing and scalar eligibility are
outside these proofs.

[arguments.rs](fragments/arguments.rs) checks the leading nil count
saved while accepting an owned scalar spill. A clipped range retains the
same count up to its new length, subject to the short-list threshold.
The checked helper falls back to a fresh scan for a zero hint. The source
guard pins the reset on overwrite, adoption and use on transfer.
Scalar eligibility of the suffix suffices because all skipped entries
are nil. The proof assumes the actual scalar predicate accepts nil.

A separate [validator harness](../src/validate_proofs.rs) compares the
consumer and producer offsets returned by `top_flow` to the wire bits of
every instruction word. This includes calls with both lists open and
the six-bit argument count used by SETLIST. The validator itself uses
`advance_top` and `check_entry`. Kani checks the former against open-list
adjacency for every pending base and the latter against the wire tags for
suffixes, the variadic prologue, TFORLOOP and open consumers.

The [register harnesses](../src/bytevm_proofs.rs) connect these predicates
to the PC and top helpers used by dispatch.

- For a test or comparison, JMP, LOADKX, EXTRAARG and RETURN0, both
  comparison outcomes and all signed jump encodings are considered.
  An admitted target cannot enter the suffix. The skipped branch advances
  to LOADKX. Executing that load fetches the exact 25-bit operand and
  advances to RETURN0. Branches into the JMP itself are legal.
- For VARARG followed by an open CALL and any open consumer (including
  SETLIST), arbitrary register bases and result counts exercise the two
  successive `open_top` and `result_end` transitions. Each passes the
  exact fixed prefix and producer result count once, including zero,
  or rejects an unrepresentable top.
- A separate membership check in [vm.rs](../src/vm.rs) treats a transferred
  argument list as unchanged only if no hook saw it. Each dispatch retry
  must scan again. This assumes caller roots are retained across dispatch.

The short sequences check control projections. Register and constant
availability, effects of invoking a callee, and execution of an arbitrary
sequence of guest hooks are outside the harnesses. Runtime tests also
validate and execute concrete prototypes for both branch outcomes and a
variable list with a fixed prefix, including an empty returned list.

These properties concern scalar positions, arithmetic and branch
destinations. They leave copying, aliasing and the dispatch guards open.

## Open register results

The fixed frame proofs leave variable-length results open. The
[frame tests](../src/bytevm.rs) exercise range bounds, expansion of the
scalar tail into register slots and tracing after a collectable value
enters the tail. The [register tests](../tests/register_loop.rs) compare
budgeted and unbudgeted execution of stripped and unstripped chunks.
Cases include open calls, varargs, constructors and debug hook access.

The bounded frame test `unnamed_open_varargs_feed_the_exact_return_window`
validates and dispatches VARARGPREP, unnamed VARARG with C=0, and an open
RETURN starting one register below the producer. It checks the live top,
preserved fixed arguments, and the exact returned list for empty extras,
an in-register list, a sparse scalar spill, and a spill with a table that
requires register materialization. RETURN consumes that top. This fixture
checks the concrete producer and consumer for these four lists. The mixed
model still lacks open VARARG, and arbitrary lists and hook or collection
interleavings remain outside the fixture.

The bounded frame test `open_setlist_writes_the_live_vararg_window`
validates and dispatches VARARGPREP, unnamed open VARARG and extended
SETLIST with a zero count. It checks that SETLIST consumes the live top,
stores the fixed prefix and every extra at the encoded offset, deletes a
preexisting entry at a nil position and preserves the adjacent entries.
The four inputs cover empty extras, an in-register list, a sparse scalar
spill and a table value that requires register materialization. A fixed
RETURN checks the identity of the destination table. This fixture covers
these concrete dispatches. Arbitrary lists, allocation failures, and
hook or collection interleavings remain open.

The register evaluator can use `select_tail` for a native
`select` count or a suffix available in the borrowed tail.
[selection.rs](selection.rs) checks `pick_tail`, which `select_tail`
returns for an integer index: the values it copies are the ones the whole
list of `len` arguments would give, whatever precedes the suffix. This
assumes the `to_vec` specification the unit states. It also checks the
`select_offset` helper for every signed integer index. Given a tail equal to a suffix of the
complete list, success requires a nonzero index and a requested suffix
that fits in that tail. The returned offset exposes exactly those
values. Positive indices beyond the end select an empty suffix. Zero,
out-of-range negative indices and unavailable prefixes require fallback.
For hidden varargs, `extra_index` accepts exactly the normalized integer
keys in 1 through the current argument count. `read_extra` proves the
resulting slice access and selected element. `extra_count_key` recognizes
only the single byte 0x6e. The guards link the lookup path to these
helpers after expression evaluation and key normalization. Float
conversion and byte-storage identity are separate obligations.
For named varargs, `vararg_count` checks the Lua 5.5 integer range
before truncating the raw reads to the requested width. Every one-based
index is within the declared count.
For open lists, `vararg_space` proves the one-million-slot limit for any
given stack projection without a wrapping sum. The projection includes
the reserved slot, each active function, saved register call offsets,
hidden register argument prefixes and current registers. Unrepresented
native prefixes may reduce the true remaining space. The correspondence of these projected
depths to the complete reference stack remains open.
Source checks tie the register evaluator
to the raw table lookup. These checks do not prove `Rc` identity, GC scheduling,
the table implementation or allocation success.
On the full native frame, `selector_prefix` includes the selector itself
in the retained slot count. For every signed index and frame length it
rejects zero, missing selectors and overly negative indices. Otherwise
the preserved prefix and requested suffix partition the complete frame.
Both the return hook and the actual result split use this offset. The
proof assumes successful integer conversion and excludes count queries.
For eligible integer calls, `select_spill` combines the checked `split_holes`
and `select_offset` helpers. It first tries the stored values below the
open top, then retries with the nil prefix restored when needed. On
success either view exposes the same requested suffix of the complete
list. `expand_layout` treats resize as appending nils and rotation as
moving that suffix to the front. `write_snapshot` shows how a shorter
open write preserves all slots above the new top, while a longer write
can compact a leading nil run. Both preserve the condition that a
compressed spill has no register prefix. The checker pins the call guard,
overwrite, slicing and retry. These results assume a valid spill snapshot, a zero
buffer prefix when holes are present and sufficient space for expansion.
Tests also cover counts and a rebound callee. Hook visibility, GC
reachability and equivalence to an arbitrary native call remain open.

## Table layout and migration

[Key normalization](../src/key_proofs.rs) checks the actual Rust conversion
with Kani for an arbitrary binary64 bit pattern. A separate exponent and
significand calculation determines whether an integer key is required
and reconstructs its exact sign and magnitude, including signed zero
and the minimum integer. NaNs yield no key. Residual floats preserve
their bits. The same harness checks that an integral float cannot
resume iteration from an integer slot, consistent with Lua's
`findindex`. The Kani numeric routing harness composes `Key::new` and
the actual table offset calculation for arbitrary binary64 bits and
signed integers. Its oracle independently reconstructs exact positive
integers from the sign, exponent and significand, then applies the
target's `usize` bound. Another harness checks round trips for booleans, reference
IDs, light userdata and two representative native names, and rejection
of nil. Kani compares borrowed and shared byte names of independent
lengths up to four, with arbitrary bytes. A separate harness compares
the entire sequence of hasher writes, including lengths and payloads,
for a borrowed lookup and the owned key with the same bounded bytes.
Verus proves the borrowed
query uses an in-range slot and returns the ordinary table read for
arbitrary byte sequences, assuming the map's byte equality contract.
The model schema is checked against the runtime key enum.

The [deferred index proof](deferred.rs) compares a left-to-right
lookup with a map populated in insertion order for any list of unique
normalized keys. Unindexed bootstrap fields use byte strings or distinct
integer argument positions. The executable length and first-byte filter is checked
against [storage.rs](../src/storage.rs). It cannot reject equal names.
Appending a fresh field preserves all previous lookups. Removing a value
keeps its slot available to resume iteration and does not affect other
reads. The model assumes slice equality and map operations obey their
standard contracts. Tests check bootstrap key uniqueness, lookup and
iteration, first updates, collection, and storage accounting.

Rebuilding the sparse index after removing tombstones preserves every
read and indexes exactly the live keys. The insertion proof covers
replacement, revival and appending a new sparse field, including
compaction with an arbitrary hole hint. It checks the executable
compaction threshold and pins the sparse branch of `Table::insert` to
the model excerpt. An induction over finite histories covers
lookup after removal, assignment, rebuilding and denied growth. A refusal
may build the index but leaves the key sequence and values untouched in
this model. A runtime test checks guest and physical capacity, cursor
resumption and a successful retry after refusal on a full deferred table.
For a materialized dense prefix without duplicate live sparse keys,
the model proves read-after-write and deletion for every normalized
key and preservation of all reads when moving the next integer slot
into the prefix. Induction extends this result to finite histories of
writes, deletion, prefix growth, rehash and refused reservations.
The dense path models the actual capacity separately from the sparse
full flag, and checks that removing an old sparse slot before appending
equals promotion followed by overwrite. The rehash model drains the
array before the sparse vector. It proves that sparse tombstones cannot
erase a newly installed dense value, every live key is routed to the
new capacity, and all queries retain their values. The live count
after any trace equals a counter driven by the last write to each key.
Sparse deletion creates a hole only at a formerly live slot, revival
cannot underflow the hole count, and every rehash leaves zero holes.
The checker pins
padding, dense insertion and removal to reviewed excerpts. These
results concern materialized tables and abstract successful storage
operations. They do not prove allocator internals or callback reentry.
Tests cover growth and shrinkage.

For a trace whose final live count fits below `i64::MAX`, `trace_border`
proves a Lua border for the sparse fallback. `trace_hinted_border`
extends this to an arbitrary candidate from the array and hash searches.
The guard checks membership at a positive candidate and absence at its
successor, unless the candidate is already the largest integer. A valid
border can exceed the live count, so only the fallback has the tighter
bound. This proves border validity independently of the hint, leaving
the choice among valid borders to differential tests.

The `hash_window` model covers every unsigned 32-bit initial offset and
every finite sequence of subsequent probe bits followed by zeros. Starting
at a populated first hash key, doubling with saturation reaches either a
hole or the largest key. The same binary search then establishes a border
above the array, including when unrelated holes occur below it. This model
assumes stable membership and abstracts the hasher and bit extraction.

Removing the end of a populated
prefix inductively bounds its length by the live count. This guarantees
a positive hole at or below the initial probe. Binary search maintains
a populated lower bound (or zero) and a missing upper bound without
assuming monotonicity. The checker pins `Lua::len` and the borrowed
byte-key query, and requires stored keys to have static lifetime.
A border need not be unique for tables with holes.
For the same traces, `trace_prefix_bound` establishes the cardinality
precondition of the executable sparse search by removing each observed
integer key once. For non-unique borders, `trace_sparse_result`
relates the exact descending search and midpoint choices to `raw_len`.
The count and both searches are shared with the runtime.
This link assumes the membership observations agree with the mixed
representation. It does not verify the underlying hash table.

For every deterministic projection of normalized keys, filtering by
hash before comparing keys preserves the reference lookup, even if
all keys share one hash. The checker pins the byte view, equality,
hashing, and `Table::retain`. Its model records the predicate's decisions
by slot. Simultaneous deletion preserves every surviving value, the
sparse cursor positions, and the soundness of cached absence. The live
and sparse hole counts change exactly once per newly removed value.
Runtime tests cover 256 masks before and after indexing, each applied
twice with a pre-existing hole. This does not verify standard-library
hash table internals.

The iteration proof compares the executable `array_resume` kernel with
Lua's allocated-array rule, including uninitialized suffixes. Dense
positions precede sparse positions. The first live entry in either
suffix advances a bounded rank and yields the value at its own key.
Deleting the current key preserves the successor, weak sweeps preserve
the cursor position, and live keys remain valid cursors after migration.
These results assume unique sparse keys and no live sparse duplicate
inside the materialized array prefix. A direct append can extend the
allocation over an existing sparse key. Its sparse slot takes precedence
over the uninitialized suffix, even after deletion. The stronger routing
invariant for the entire allocation survives writes within a reservation
and arbitrary sweeps. The checker pins the
table scan and the two Lua and C entry paths. `iteration.lua` and
`mutation_cursors` exercise integer and fractional cursors, raw deletion,
growth, and weak collection. Lua does not specify hash iteration order
or stable positions across new insertions.

The [register name proof](writer.rs) checks how call-site lookup
selects the last write to a register. A jump bypassing that write and
landing before or at the call invalidates it. A branch in an argument
after the write leaves the selected name intact. This assumes decoded
register effects and targets and compares the runtime update with a
recursive search over those events.

The same proof checks that the diagnostic operand for MMBIN, MMBINI
and MMBINK follows the register order in the arithmetic fallback. A
flipped constant does not acquire a register name. This assumes the
VM has selected the failing operand. `tests/lua/table-sites.lua` covers
mixed numeric and nonnumeric operands, stripped upvalue names, NUL
termination and invalid UTF-8 for calls, table accesses and arithmetic.

The [loaded function name proof](loaded_name.rs) shows that the
two-level search selects the first matching alias uniquely or finds
none. It also checks stripping the `_G.` prefix at the first NUL for
arbitrary bytes. The model takes raw equality, live string keys and
sparse iteration order as inputs. The checker compares the search and
byte handling excerpts with production code. Lua and C fixtures cover
registry replacement, deleted aliases and non-UTF-8 names.

The [argument position proof](redirect.rs) checks that hidden receivers
retain their own argument numbers, that a method reports the next slot
as self and that ordinary arguments are numbered without underflow.
`tests/lua/table-sites.lua` compares lexical names in aliases, method
calls and native tail returns with the C runtime.
The [SELF decision](fragments/constants.rs) uses the same checked key
length and constant index in lowering and source diagnostics. Tests
compare nested source, dumped and stripped callers at indices 255 and
256, including a name reused in a larger pool. Equality of the entire
constant pool with the C compiler is outside this decision proof.

The [call redirect proof](redirect.rs) checks the four-bit redirect
counter and the ordering of all receivers before the original arguments.
A path can include cycles. A function after fifteen redirects is callable,
a non-function without a handler raises a type error, and a sixteenth
redirect exceeds the limit. The counter is
shared with the runtime. The checker pins handler lookup and receiver insertion in both dispatch
paths. The path proof assumes stable raw handlers before invocation.
When a direct resume fails before entering a frame, `failed_resume`
checks the target and the positions of all earlier receivers, original
arguments and the one or two error slots above the saved base. Exhaustion
inserts the sixteenth raw handler before reporting the error. A missing
handler inserts nothing. The module searcher model compares the reversed
lookup path with this layout above require's four temporary slots. The
source checker pins the failed dispatch, restoration of its slots and
the rejected searcher lookup. The model assumes the stored prefix
belongs to the active thread and the raw handlers remain stable.
For the same heap, the preflight proof shows that omitting receiver
insertion still selects exactly the C callback reached by dispatch,
including failed lookups and overlong chains. The checker pins the
preflight loop, hook setup and both native tail exits. Once a callback
is resolved, `peer_hook` permits arbitrary handler changes and argument
replacement during entry, assuming the selected C function remains
callable. Its identity and receiver count survive. The C fixture checks actual
stack levels, names, extra receivers and errors for five kinds of tail
call from source and dumped code.

The same model resolves `__index` and `__newindex` against a fixed
heap of raw handlers. It checks the first non-forwarding receiver,
callbacks on invalid storage keys, the borrowed identifier shortcut,
and reads after successful writes at the selected target. After 2,000
forwards the final receiver still gets a raw probe but cannot dispatch
another handler. Kani checks the actual assignment-key helpers for nil,
arbitrary integers and every float bit pattern, including NaN payloads
and negative zero. The model ends at callback dispatch. The fast placement
kernel checks actual array capacity, the short string threshold,
sparse and index limits and tombstones. A separate theorem proves
that a fast write needs no larger container. A fresh metatable knows
that `__newindex` is absent. A slow lookup can restore this knowledge
after invalidation. Probes cover raw API differences and cached absence.
Starting with a fresh table, `initial_cache` proves that a cached
absence cannot hide a stored handler after arbitrary probes, writes,
deletions, dense growth, rehashes and refused reservations. This relies
on invalidation on each new or revived byte key. It allows extra
invalidations but does not equate GC colors or collision-dependent
reuse of deleted keys across both implementations. The checker pins the corresponding
runtime paths. `chain-limit.lua` exercises source and dumped code.

The allocator and container implementations remain trust boundaries.
The tracked C allocator comparison
deletes and revives each native library field during iteration, checking
the next pair with allocation enabled and then refused. It compares
cursors within each VM because Lua leaves hash iteration order unspecified.

The [migration proof](migration.rs) preserves every lookup, the count
of live entries and the filtered sparse order after any prefix of a
resize. A hole cannot shadow an earlier live key. The executable
routing and LP64 table storage helpers are compared with the runtime.
The test in [storage.rs](../src/storage.rs) covers all 4,096 four-step
histories of insertion and deletion on four keys. It injects failure
after reserving the replacement array but before reserving the hash,
checks the original entries and order, then performs the migration and
compares every lookup and iteration with an independent ordered map.

Kani checks the NEWTABLE hint calculation and emitted words through
the same accessors used by the VM for arbitrary 32-bit counts, both
fixed and open last expressions, and every destination. SETLIST checks
six-bit batch limits, all 32-bit list offsets and EXTRAARG placement.
These properties assume the compiler has correctly counted the fields.

## Hexadecimal input and ties to even

[hexadecimal.rs](hexadecimal.rs) checks the binary exponent's signed
decimal magnitude after the optional sign. Every byte must be a digit,
even after saturation. The result is the mathematical magnitude clamped
at `i64::MAX` and then signed. The scanner is source-matched to
[lexer.rs](../src/lexer.rs).

On the integer path, `integer_fold` relates reduction modulo 2⁶⁴ after
each nibble to reduction of the full value. The floating-point path
updates the scale by four for each fractional or discarded nibble.
`scale_fold` tracks the subtract-then-add order, including saturation.
For a mantissa of length `n` with `4*n + 1144 < i64::MAX`, the final
scale either agrees with the mathematical one or lies in the same
underflow or overflow region for every possible top bit.

For the raw mantissa, `accepted_layout` places every successful scan in
a layout with one optional point and no other nondigits. `scan_prefix`
proves the converse, including the final requirement that at least one
digit was seen. It links the retained head, scale and sticky flag with
the separate recurrences below. A Rust test exhausts short cases drawn
from representatives of both letter cases, digits, the point and invalid
bytes.

The mantissa model starts from decoded nibbles. For any prefix its
exact integer equals the retained head times 16 raised to the number of
discarded digits, plus a smaller nonnegative tail. The sticky flag is
true exactly when this tail is nonzero. For any integral half-spacing,
`nearest` compares exact distances and proves the same rounding decision
as the retained remainder, sticky flag and ties-to-even rule. The tests
exercise both sides of a midpoint and subnormal rounding after thousands
of discarded digits.

Kani compares the machine digit transitions with widened arithmetic and
the final binary64 encoding with an independent spacing calculation.
The source checker tracks the paths connecting these kernels. The Verus
argument does not model arbitrary Rust string splitting or the decimal
floating-point fallback in `str::parse`.

## Seventeen-digit decimal round trips

[decimal_roundtrip.smt2](decimal_roundtrip.smt2) proves the numerical
contract of `%.16e` and `%#.17g` for finite nonzero magnitudes. The
alternate form keeps a decimal point so whole values still use the
floating-point parser. For biased exponent field `f`, measure values
in units of `B = 2^(max(f, 1) - 1075)`. The input magnitude `X` becomes
its integer significand `m = X/B`. The lower gap can shrink to half a
unit at normal powers of two. The upper gap uses a virtual successor
at 2¹⁰²⁴ to account for overflow.

The four checks bound both gaps below by `m / 2^53`, place a nearest
17-digit result strictly between the two binary rounding midpoints,
show that 16 digits can lose the successor of 1, and check a second
rounding on a coarser decimal grid after a carry. The decimal quantum
in these units is `q = 10^(floor(log10(X)) - 16) / B`, chosen before
rounding. The first decimal error is at most `q/2`.

The proof assumes nearest rounding by Rust's formatting and parsing
routines and the ordinary positional interpretation of decimal text.
The source checker tracks the calls and precision selection. Runtime
tests round-trip selected significands for every finite exponent field,
including signed zero, and reproduce the 16-digit collision.

## Hexadecimal floating-point output

[hex_format.smt2](hex_format.smt2) checks the unsigned significand and
power emitted by `%a` and `%A` for every finite binary64 magnitude.
Thirteen queries cover precisions zero through twelve. A fourteenth
covers keeping all fraction digits, including the default precision
and padding after the thirteenth digit. The independent specification
compares distances to adjacent values in the input exponent's precision
grid. At a midpoint with precision zero, parity comes from the implicit
leading bit. The model includes the largest subnormal rounding into the
normal range and the largest exponent carrying to infinity.

A fifteenth query applies the lexer’s binary64 conversion to every
canonical significand and exponent in the output domain established by
the first fourteen queries. The canonical form uses exactly thirteen
fraction digits, with no discarded nonzero tail. A six-step bit search
computes the leading-zero count and verifies that it locates the highest
bit. The parser returns the predicted bits without a second rounding.

The last query supplies two induction steps for spelling the result.
The first establishes the prefix obtained by appending each of the
thirteen fractional nibbles after the leading digit. The second shows
that adding a fractional zero preserves zero or the normalized bit
pattern and exponent. When the head is full, the scale adjustments
cancel and the sticky bit stays clear. With `i` fraction digits consumed,
the scale stays between `-1022 - 4*i` and `1023`, so the lowest scale
through the 99-digit precision limit is -1418. No saturation occurs.

Thus the shorter spelling, padded back to thirteen nibbles, and every
longer zero-padded spelling have the same parser result. For each finite
input magnitude and precision 0 through 99 or default, that result is
the nearest-even target of the first queries. This argument composes
the queries by induction on the number of digits. The SMT solver checks
the individual steps. It does not execute the Rust formatting library.

The checker compares formatter and lexer functions with the reviewed source
in the model. Numeric reconstruction assumes hexadecimal digits have
their ordinary positional values, the signed exponent is preserved, and
the scanner recognizes the emitted syntax. Text, sign, case, padding
and parsing are exercised together by `hex_float_round_trip` in
[format.rs](../src/format.rs).

## Decimal integer input to FORPREP

The lexical integer path and default-base decimal conversion share
`decimal_integer`. Source tokens have no leading sign. Runtime strings
have already been trimmed and split at one optional sign. Consequently
the negative endpoint is available to string conversion while a source
minus operates on the separately parsed positive literal.

`loops.rs` models every prefix as an optional mathematical integer.
A non-digit or overflow makes the rest invalid. The signed recurrence
keeps the value nonpositive for a negative input, including the final
digit of the minimum signed integer. `decimal_limit` feeds a successful
bound to the integer loop counter, assuming an integer initial value
and nonzero integer step. Kani compares a single transition against a
wider signed sum. The two production bodies are shared. The source checker
covers the routing sites.

`decimal_range` compares the checked recurrence with a separate
unbounded decimal magnitude and a single final signed range test.
Its empty prefix denotes zero. The executable parser still requires
at least one digit. `unique_span` specifies the maximal leading and
trailing whitespace runs, so even an all-space input has a unique
empty slice at the end. `text_limit` composes trimming and sign
selection with the integer counter. The UTF-8 conversion is a library
boundary. Lexical token boundaries, floating-point fallback and the
dispatch of FORPREP remain separate obligations.

## Binary64 loop limits

For all-float FORPREP the Kani harness `binary64_entry_preserves_control_slots`
takes three independent bit patterns. Its oracle compares sign-adjusted
integer keys, identifying the two zero encodings and treating unordered
bounds separately. It checks rejection of both zero steps, strict entry
tests and preservation of all three payloads on entry. The
[Lua fixture](../tests/lua/float-entry.lua) exercises 1,331 boundary
triples and exits on the first iteration. This does not cover numeric
string conversion or termination of an arbitrary loop.

Kani checks every binary64 bit pattern and both directions of integer
loops in [numeric_loop.rs](../src/numeric_loop.rs). The independent
endpoint calculation classifies NaNs and clipping by magnitude bits,
then adjusts truncation towards zero for signed fractional values.
The harness for frame transport preserves every unsigned count through
signed slot storage and one advance with arbitrary step, including a
zero installed after preparation by a debugger. The float harness compares
all three binary64 slots after one such edit and advance. The interpreter
reloads the three current slots before advancing. The source checker guards
the order and the bytecode writeback. The checks assume all three edited
slots have the same numeric type and do not model callback execution. These
checks use Kani's floating-point and cast semantics.

A NaN operand or infinities of opposite signs would produce an unordered
sum. The interpreter exits before the invalid addition. The harness derives
these conditions independently from exponent, sign and mantissa bits and
checks that the original index payload survives. For malformed triples
a separate harness covers integer, binary64 and table slots with arbitrary
payloads and checks that rejection leaves all three unchanged. This last
property describes Lunox's error handling. It makes no claim about running
the C VM with malformed loop slots.

The decimal loop composition in [loops.rs](loops.rs) starts from the raw
byte slice. It proves the bounds and whitespace and sign rules used by
`numeric_span`, including empty inputs and sign-only strings. A valid
decimal integer then uses the signed recurrence and the exact integer
trip count. The outer optional result separates the fallback path from
a valid empty loop. UTF-8 validation, nondecimal conversion and the
floating fallback are separate obligations.

[radix.rs](radix.rs) covers the separate explicit-base branch of
`tonumber`. For bases 2 through 36, each ASCII digit advances an
unsigned accumulator modulo 2^64. An invalid digit rejects the entire
slice, including any suffix. The final sign uses wrapping subtraction.
The unit test compares all 256 byte values at each base against Rust's
digit conversion for five accumulator values. The base argument is
assumed to have passed integer validation.

## Next checks against the runtime

These are open obligations. Each item identifies an observable failure
that the current arithmetic checks and abstract models can miss.

1. **Table migration.** Connect the abstract drain sequence to the
   concrete Rust allocation and hash index implementation. Track
   physical capacity rounding separately from logical insertion hints.
2. **GC and close ordering.** Connect the finite pending map and both
   verified passes to the runtime's heap enumeration, including suspended
   upvalues. Verify callback execution, table mutation during weak-value
   removal, hook reentry
   and error transformation across suspended close methods.
3. **Bytecode control flow.** Derive the trace edge discipline directly
   from dispatch, including loop entry, metamethod continuations and
   resumed calls. Account for register initialization and live objects
   across the entire path.
4. **Machine arithmetic.** Connect parsing of numeric strings and host
   conversion policies to the loop proofs. Account for arbitrary hook
   mutations of the live frame before advancing a numeric loop.

End-to-end equivalence between source semantics and generated bytecode
remains open, including side effects, error objects, yielded calls and
multiple return values. Host callbacks and system libraries are outside
these models.

### Asynchronous C hook publication

Run `ohm test --locked --manifest-path verification/loom/Cargo.toml`.
Loom explores one consumer and two sequential publications, then two
competing publishers with an existing update and a bound of two
preemptions. The model checks non-atomic payload access, coalescing,
duplicate delivery and slot reclamation after joining the writers.
It models one coroutine and a final drain. It does not run C, establish
signal safety on every platform or model concurrent access to the VM.

### VM thread startup

[startup.rs](loom/src/startup.rs) in the same crate models `start_vm`,
`publish_fd` and `vm_entry` in [alloc.inc](../c-host/alloc.inc) together
with the publication order of `lunox_host_entry`. Loom explores every
schedule of the creator and one worker. The creator always wakes, reads
the published descriptor, joins the worker only after a published failure
and does not wait when no thread was created. The worker does not use the
mutex or condition variable after their destruction. An early signal
stands in for a spurious wakeup, which loom does not generate. Two changed
protocols, a single check in place of the loop and a signal after the
unlock, each reach the bad result they are meant to show. This is a
model, not the C code. It takes unlocking to touch the mutex last at its
release and does not cover the descriptor's later use or the stack retries.

## Coroutine state machine

[transitions.rs](transitions.rs) treats a coroutine and its frame stack as
one state machine. [machine.rs](fragments/machine.rs) has the state (new,
running, raising, resetting, suspended, failed, dead or dropped with the
VM), a stack that covers every `Activation` variant, the numbered close
registrations and a log of the close calls with the error each received.
The events are resume, enter, register, close, return, yield, raise,
unwind one step, a synchronous close, a self-close, reset and drop.
Theorems over every event sequence:

- Registrations that ran and registrations still on the stack are
  disjoint, have no duplicates and stay in creation order. When the
  thread is dead, each has run exactly once (`finished`).
- Every yield is ended exactly once, by a resume, a reset or a drop. A
  dead coroutine has no further transition except a reset without effect
  or the drop of the VM.
- An error goes to the innermost protection. The frames below it do not
  change while the frames above it run or unwind, and the caught result
  arrives there (`undisturbed`, `caught`). The error at the boundary is
  the one raised last (`error_survives`).
- Within a frame a newer registration closes first. A close method gets
  the error current at its call, or none after a clean exit or a
  self-close.

The transition lemmas `resume`, `reset`, `recover`, `closer_returned` and
`reset_step` compose [production kernels](../src/kernels/transitions.rs)
and relate selected individual steps to the abstract machine. Register,
normal close and self-close are also checked over frame traces below;
the machine's owner-drop event is still abstract. This is not a refinement
of the VM's complete dispatch, hook and collection behavior.
The count-only instruction entry model in [hook_count.rs](hook_count.rs)
composes the production budget debit and hook countdown. With the initial
exit, host, and interrupt checks successful, a fresh entry at zero budget
fails before the count changes. A permitted entry advances the countdown and
uses the callback outcome when the count hook fires. Resuming an already
charged instruction preserves both counters. A register VM test injects a
hook yield and checks that an instruction can resume at zero budget and that
the following instruction is charged. The model assumes an eligible
instruction without a pending closer or concatenation. It abstracts the
callback result and does not account for work in the callback, line events,
the arithmetic helper, or the production call sequence as a whole.

Frames project to their registrations and native charge. The machine has
no hook or handler state. `repay_native` never takes the native depth
below its floor. The runtime restores the entry value by assignment. The
debt of nested frames is a separate model, see
[Error recovery](protected-errors.md).

The levels that frames hold move through
[accounting.rs](../src/kernels/accounting.rs) and the transition kernels: a
metamethod call charges its caller, the callee's return repays,
`enter_pairs` and `enter_protected` push and charge, `leave_frame` pops and
repays, `catching_boundary` picks the protected call that catches and
`repay_region` repays everything above it. `return_to` classifies a result
by its receiving frame's kind. `after_return` composes that decision with
normal leave, repayment and error recovery in the transition projection;
`deliver_lua_return` composes the Lua route with `accept_return` in the
register projection. API continuation and substitution effects are not
proved by the routing theorem.

`any_sequence` runs any sequence of frame entry and exit, metamethod call and
return, protected call, `pairs`, substitution, registration, normal close,
error, close method return, yield and resume, self-close and reset from an
empty thread, and resets it at the end. Steps that do not apply are skipped.
`good` holds after every step:

- Every frame that entered has left exactly once or is still on the stack.
- Every registration is pending or has run, never both and never twice. A
  step that runs closers takes them newest first, each newer than everything
  still pending, also across an error or a yield inside a close method.
- The depth is the floor plus exactly the levels frames took since the last
  resume. A frame with an older charge has no such level at or below it, so
  repaying it finds the floor.

`boundary_returns` keeps the two-sided depth bound for a normal return.
On a completed synchronous catch, `raise` preserves the exact prefix below
the handler (and installs `Forward` when required), repays the substitution
charges above it, and keeps the same depth bound. It does this through
`recover_frames`, not a projected stack truncation. `any_sequence` can
start with either a host protection or an open host call.

`raise` adds that once a catch has run its close methods the depth is the
depth at which the protected call began. If the thread was resumed in
between, and in every catch of a coroutine run, which recovers at the
resumer's level as Lua does, the depth is the floor.

`heap_sequence` uses the runtime's admission, counter, child push/pop and
thread-state kernels. For every resume in a finite projected schedule, its
result includes the exact admission reply for the caller, thread state, and
combined native and dispatch depth at that request. A request creates a
child ticket exactly when its target is a new or suspended non-main thread
other than the caller and that combined depth is below 200. Admission
returns the stack and initial action on success or the kernel's refusal
reason on failure. The projection supplies empty resume arguments.
The schedule drains at the end. A listed thread stays Active and is not listed twice,
each successful entry leaves once in LIFO order, and each leave restores
its caller, native depth, pending dispatches, close floor and yield depth. It carries
`any_sequence`'s frame/registration result for the supplied frame trace of
each started invocation. After a child leaves, the projection passes the
published result through the runtime's non-wrapper `resume_reply` kernel
and provides the resulting action to the next scheduler step for the
restored caller. Each admitted ticket records one reply by the end of the
drain. The schedule uses a supplied value for yield and terminal return.
The reply kernel preserves the entire value list after `true`, or the error
identity after `false`.
This proof begins with supplied child outcomes and ends at the scheduler's
return action. It leaves wrapper errors, return hooks, delivery to live
registers, GC roots and derivation of the trace from `run_thread` open.
The finite drain is not a termination proof for a running guest.

`parked_api_resume` and `rejoined_failure_reset` compose the production stack
kernels separately from that state machine. The first uses the direct-yield
branch of `park_activation`, which returns the original values for
suspension. The kernel also proves that a supplied target instead produces a
tail call with that target and the same arguments. Both branches put the API
continuation below the peer callee's existing frames. The direct-yield
composition then rejoins native frames recorded innermost first and proves
that publication and resume preserve the resulting stack in order and
deliver the supplied resume arguments. The second composition proves that
reset of a failed run takes the rejoined frames in order with the published
error, or without that error on shutdown. Root activation and execution of
the selected action in the VM dispatch loop remain outside these proofs.

`directly_yielding_pairs` composes the production depth rebase,
publication, resume, return route, frame leave and four-result adjustment
for a directly yielding `__pairs` method. The parked row keeps its binding
identity, and the resume arguments supply its reply. Return removes that
row at the new resume floor and preserves the remaining frames in order.
The four results retain the first four reply values, with nil for missing
positions. The proof projects the bindings to an opaque identity.
`pairs-return-hook-resume.lua` exercises editable cells across a Lua method's
yield, roots while it is suspended and transfer offsets when the method
enables a return hook. It also exercises the direct-yield proof case. The
fixture runs from source and stripped bytecode.

`nested_resume_guards` uses the runtime's `enter_resume_guards` to
establish the guard count of each resumed stack. Entry saves the caller's
optional count and installs the exact number of protected activations,
including zero when the stack has none. Given arbitrary changes to both
active counts during dispatch, the shared `exchange` operation (also used by
`leave_resume`) restores the most recent caller's count first and then the
original count. Guard updates during guest dispatch are outside this
composition.

`scoped` exchanges the synchronous handler (and, for heap library calls,
its close floor) or the running hook's busy/yieldable flags and puts the saved
values back before delivering any callback result. Its theorem holds even if
the callback overwrites the slot. `scoped_then_leave` composes the exchange
with `rebase_pairs`, which restores the native depth and clears parked
iterator charges. The runtime swap adapters use `exchange`; their mapping
onto the trait's slot and all other callback effects are tested, not proved
for the concrete VM. `end_hook` independently clears a failed callback's
pending hook yield.

### Register steps and close lists

`run_stack` asks [follow](../src/kernels/transitions.rs) what comes after a
register step: suspend, raise, enter the callee, or let the frame leave. A
metamethod or iterator call takes its level there only from a clear charge
flag, or rejects without changing the counters. `accept_then_follow` derives
the clear flag after a successful return in the frame projection. Fresh
synchronous entries use `enter_run`, which proves the floor bound for a
fitting charge, and resume starts at the level assigned by `enter_resume_level`.
Debug assertions check the bound on concrete reentry. `follow_step` and
`after_return` compose the routing kernels with shared frame, depth and
result operations. The proof supplies the next register or host outcome;
it does not run `run_stack`.

[closing.rs](closing.rs) covers the loop of `vm.unwind`, which runs
[close_each](../src/kernels/closing.rs) over its list. Each listed target is
handed to `call` at most once, newest first. The call runs its close method,
or in a reset past the level limit refuses it. The older ones either stay in
their order with the thread for a reset or coroutine recovery, or are
dropped by an exiting state, or none are left. The effects are the `Closing` trait in
src/vm.rs. Their contracts are assumed: none changes which registrations
the list names, and `retain` receives them in order.

Before a synchronous library callback can unwind through Rust, the
production `protected_dispatch_floor` kernel finds the nearest protected
activation and subtracts exactly the parked substitution charges above it.
The transition unit checks that calculation for an arbitrary activation
slice with a consistent dispatch count. The message handler sees all live
charges. In synchronous protection, the error closer temporarily uses
the saved protected floor. Its replacement error reaches the message
handler before the suspended dispatch charges are restored. The differential
fixture checks the original error, replacement errors from two closers,
and subsequent calls through `pairs`, `ipairsaux`, `string.gsub`,
`table.sort`, `table.concat` and `math.min` with one or two enclosing
`gsub` callbacks, on the main thread and after a resume. It runs from
source and bytecode.

For a standalone yieldable `xpcall`, [defer_error_closers](../src/kernels/ordinary.rs)
selects retention only after transformation and preserves the handled
marker for the recovery loop. The transition proof for `rejoin_unwound`
preserves the ordering of the retained suffix as it moves back to the
resume stack. Recovery consumes each detached target cell when it forms
the close call, and the stack model checks which target it consumes.
The differential fixture `library-resumed-close-depth.lua`
checks the live targets, resumed closer yields, and handler depth after
nested protected failure in a closer. These proofs cover the marker and
stack operations. The differential checks exercise their integration
with the callback dispatcher, the native-depth reset and the collector.

The production `enter_dispatch_depth` and `leave_dispatch_depth` kernels
also check the native-depth transfer used by synchronous protection,
message handling and heap coroutine resume. Entry folds pending
dispatches into native depth and starts with zero pending charges and
a zero close floor. Exit restores all three saved counters even if
the guest action changes them. These contracts require the incoming
aggregate depth to fit in the machine counter and leave handler and
closer execution to the runtime.

### Closing evidence: suspension, protection and native reentry

| Verified claim | Executable operations it binds |
| --- | --- |
| On each admitted frame move, a frame stays on the stack or leaves once. Pending close registrations are disjoint from those visited; a close selects the newest outstanding registration. | `any_sequence` composes `push_frame`, `pop_frame`, `leave_frame`, `follow`, `return_to` and the return-effect kernels, `close_register_in_order`, `push_close_register`, `pop_close_register` and `advance_close`. The proof carries the close index and slot vectors with each frame; it does not rebuild the indices on pop. |
| The innermost protection catches. A completed synchronous catch preserves the exact prefix, repays only the affected charges, and leaves the depth between the floor and the levels held by remaining frames. An interrupted close leaves the not-yet-run suffix in order. | `raise` (used by `any_sequence` and `heap_sequence`) composes `catching_boundary`, `repay_region`, `rebase_pairs`, `recover_frames`, `recover_closer`, `leave_boundary`, `repay_boundary`, `close_each` and `reset_frames`. `pending_handler` skips a handler if the returning closer already carries the transformed error. |
| Yield and failure park the same stack, with its handler frames. A later resume delivers the supplied arguments; reset takes the stopped frames with the saved error except during shutdown. A parked API continuation precedes its peer's frames, and native unwind records rejoin in reverse recording order. | `park_activation`, `rejoin_unwound`, `publish`, `begin_resume`, `begin_close`. |
| A directly yielding `__pairs` keeps its binding identity while suspended. Its continuation leaves at the new resume floor and adjusts the resume reply to four results. | `directly_yielding_pairs` composes `rebase_pairs`, `publish`, `begin_resume`, `enter_resume_level`, `return_to`, `leave_frame` and `pairs_results`. |
| A protected call to a directly yielding native target retains its caller while suspended. After resume the protected row leaves once at the resume floor and forwards `true` followed by all resume arguments to the Lua return route. | `directly_yielding_protected_call` composes `publish`, `begin_resume`, `enter_resume_level`, `return_to`, `leave_frame` and `return_success`. The theorem stops at the Lua acceptance route. `geti-metamethod-reply.lua` also exercises fixed result delivery with nil padding and truncation. |
| A diagnostic spare retains no activations. One protected reentry using the temporary overflow spare adds no entry charges, restores the caller's native depth and guards, and restores the ordinary spare. Reset can still take the separately parked failure's exact frames and error. | `spare_reentry_before_reset` composes `SpareStack::take`, `SpareStack::store`, `exchange`, `enter_protected_run`, `leave_protected_run`, `publish` and `begin_close`. `vm::coroutine::tests::overflow_reentry_restores_the_ordinary_spare_stack` checks capacity reuse across two native calls in the temporary scope and restoration of the ordinary capacity. |
| In a finite, explicitly drained child schedule, no active child is listed twice. Entries leave in reverse order and restore the caller and its depth, dispatch, close-floor and yield state. A later start takes the stack that its earlier yield published. | `heap_sequence` uses `drive_children`, `park_child`, `resume_thread_state`, `begin_thread_close`, `store_state`, `enter_dispatch_depth`, `leave_dispatch_depth`, `enter_resume_level`, `rebase_pairs`, `exchange` and `publish`. The frame ledger follows the same stack across starts; the ledger itself is proof state. |
| Nested resumes restore each saved guard count; nested handler or hook scopes restore the caller's slot despite callback writes. A finalizer cannot overwrite the enclosing handler's saved failure state. | `enter_resume_guards`, `exchange`, `scoped`, `end_hook`, `take_failure` and `restore_failure`. |
| Visible failure rows restore in reverse capture order, without changing the old prefix; overflow and rendered-only rows reject restoration. A synchronous wrapper removes only its own rows on return or recovery. Thread reset removes all visible rows before invoking closers. | `restore_exposed`, `trace_entry`, `traced_at`, `pop_traced_row`, `trim_traced_rows`, `pop_heap_rows`. |
| A failed CALL keeps the fixed cells below the actual argument end, materializes only the open extent, including nil holes, and exposes the operand label immediately before the error when both are supplied. | `result_end`, `materialize_failed` (using `materialize`), `failed_register_values`, `finish_diagnostic_row`. |

The following implementation contracts are assumptions of the kernel
composition. The tests exercise the adapters, not the quantification in the
proofs. Lua fixtures below are in `tests/lua/` and run against the pinned
reference; selected fixtures also run as compiled chunks.
`suspension-placement.lua` runs the same checks again from a dumped chunk.
C tests run under `scripts/c-host.sh`.

| Assumed adapter contract | Executable exercise |
| --- | --- |
| `Cells`: reads and writes use the same binding; growth and truncation preserve the identity of retained cells. | `c-host/alloc_test.inc`: `captured_error_slots`, `failed_register_frames`; `c-host/threads.c`: `failed_call_rows`. |
| `Closing`: invoke or refuse the selected target, preserve registration identity on detach, and retain older targets in order. | `close-error-detach.lua`, `library-resumed-close-depth.lua`. |
| `RecoveryClosing`: detach and expose the active error before calling a closer; return the stopped stack and its error. | `close-error-detach.lua`, `recovery-close-depth.lua`, `nested-close-yields.lua`. |
| `ResetClosing`: activate the stopped stack, detach failed cells and remove stale debug rows before the first closer; install base markers below it and restart after self-close. | `suspension-placement.lua` (a closer cannot inspect the discarded row), `self-close-order.lua`, `reset-close-depth.lua`; `c-host/boundaries.c` (nested C/Lua close); `c-host/alloc_test.inc`: `exposed_close_markers`. `c-host/threads.c`: `base_marker_order` observes that base markers close after the stopped frames. |
| `ChildLoop`: supply the next stop or request from the child, restore the parent, and carry the child's real yield or failure values. | `flat-resume.lua`; `c-host/threads.c`: `continuations`. These observe the child outcomes, not the individual dispatch-counter restore. |
| `ScopeSlot` / `ScopeCall`: exchange the actual handler or hook slot for the duration of the callback and restore it on both success and error. | `library-protected-close-depth.lua`, `deep-protected-hooks.lua` observe the handler and hook behavior; they do not independently check the handler-slot restore. |
| `FailedRows`: materialize and root the real function, site and bindings before publishing the row. | `debug-options.lua`: `retry_frames`. |
| `HeapRows`: pop function, site and locals together; the caller row is not a tracked heap row. | `deep-hook-unwind.lua`, `deep-return-hook.lua`. |
| Native admission uses the actual caller depth, pending direct dispatches and protected reserve. | `protected-native-admission.lua`, `synchronous-dispatch.lua`, `failed-thread-frames.lua`; `vm::nested_readers_overflow_inside_active_parser_frames`. `suspension-adapters.lua` observes the resumer depth and reader admission. |
| A return to Lua repays the caller's charge before it accepts the result. | `suspension-placement.lua` observes the repayment on the next named call. Successful register acceptance itself runs no guest callback, hook or collection, so Lua cannot distinguish the order within that successful return. |
| A named step publishes its own failing row and charges its owning frame before entering the target. | `suspension-placement.lua` inspects failed registers and measures native depth inside `__len`. |
| Overflow reports the location of the failing instruction, not a parked caller. | `suspension-placement.lua` uses two distinct sites in a chain of named calls. |
| Synchronous recovery repays only the discarded region; coroutine recovery rebases to the resumer before closers. | `suspension-placement.lua` measures the closer's depth after a synchronous catch; `recovery-close-depth.lua` and `library-resumed-close-depth.lua` measure coroutine recovery. |
| The heap `dofile` adapter publishes the new row before its call hook. | `deep-dofile-hook.lua`. |
| The heap `pairs` adapter publishes arguments and roots editable bindings before calling `__pairs`. | `deep-pairs-hook.lua` observes publication. `resumed-activation-roots.lua` checks reachability, without isolating the pre-call root from other roots. |
| Protected entry publishes `pcall`/`xpcall` before the call hook and retains the `xpcall` arguments. | `deep-protected-hooks.lua` checks the call hook; `suspension-placement.lua` reads the still-active `xpcall` arguments. |
| Full-stack protection pays its temporary depth and guard while applying the handler and repays both before the return hook. | `suspension-placement.lua` checks that the return hook can enter another protected call at capacity. The probe observes native headroom, not the guard count in isolation. |
| Lua entry publishes the callee or reuses the tail-call row before the hook; failed entry does not leave a tracked row. | `deep-call-hook.lua`, `deep-hook-unwind.lua` reach the hook, not allocation failure before dispatching the hook. |
| Native return delivers the result to the return hook before dropping the debugger row. | `suspension-placement.lua` checks the actual protected row in the heap return hook; `native-return-hook-gc.lua` checks return values across collection. |
| Lua return runs its return hook before removing the row and closing the frame; tail calls do not produce a return hook for the replaced row. | `deep-return-hook.lua`, `close-return-hook.lua`. |
| Protected recovery runs the message handler while failing frames are visible, then drops their debugger rows before entering closers. | `deep-hook-unwind.lua`, `protected-close-handler.lua`; `debug-options.lua`: `retry_frames`. |
| `run_protected_stack` charges the supplied host stack at entry, installs the guard count, and restores caller depth, guards and eligible rows on exit. | `c-host/boundaries.c` distinguishes the entry charge; `synchronous-dispatch.lua` observes restored depth; `suspension-placement.lua` observes restored rows. `c-host/alloc_test.inc`: `protected_record_counts` observes the guard installation. The increments and decrements of a completed run balance, and no test isolates the explicit guard restore. |
| `retry_handler` sees the still-live native charges and normal-close supplement; a resumed closer does not invoke it again. | `library-protected-close-depth.lua` and `library-resumed-close-depth.lua` check handler depth; `suspension-placement.lua` checks the protected overflow at a normal close; `protected-close-handler.lua` checks transformed errors. |
| C continuation parking activates the peer frames and handler cells before their next run; the continuation resumes with the same slot, not a copied value. | `c-host/threads.c`: `continuations`; `c-host/debug_test.inc`: `held_frames`. They observe the restarted frames and edits, not the activation at the moment of parking. |
| Fresh heap entry takes an empty frame stack; a newly pushed Lua frame has no prior close mark or native charge. | `suspension-placement.lua` checks that a new activation can charge on its first instruction; `failed-thread-frames.lua` and `deep-call-hook.lua` exercise frame lifetimes. |
| Lua frame construction installs the initial bindings and the owning closure before its first step. | `deep-call-hook.lua`; `suspension-adapters.lua` (upvalues joined while suspended); `c-host/hook_window.c` (call-hook collection). |
| Stepping refreshes the actual owned register window before a hook or collector can inspect it. | `resumed-protection.lua`, `resumed-activation-roots.lua`; `c-host/hook_window.c`. |
| Refresh and tracing visit the closure, registers, captures, varargs and close cells that the activation still owns. | `close-return-roots.lua`, `resumed-activation-roots.lua`, `suspension-placement.lua` (parked registers). |
| Frame close restores its root mark after running closers, not before. | `suspension-placement.lua` collects before and after an error closer and observes the lifetime of a local held by the failing frame. |
| Thread entry roots the new current thread before starting its stack. | `resumed-activation-roots.lua` exercises collection during resume but does not isolate this root insertion. |
| Resume transfer keeps the child and its values rooted until they reach the caller. | `flat-resume.lua`, `resumed-activation-roots.lua`; `c-host/threads.c`: `continuations`. They observe transferred values. `suspension-adapters.lua` isolates the child root by collecting in the return hook. |
| Resume reattaches captured frames and restores the caller's depth before publishing yielded, returned or failed state. | `failed-thread-frames.lua` distinguishes reattachment; `flat-resume.lua` and `c-host/threads.c` observe resume outcomes, not the placement of the depth rebase relative to publication. |
| A thread value converts to the identity of its collector object and registering a root marks that same object. | `c-host/streams.c`: `wrap_closures`. |
| Thread wrapper lookup returns the same closure for a live `lua_State`; its upvalue roots the dormant thread. | `c-host/streams.c`: `wrap_closures` checks wrapping and reachability, not a particular lookup call. |
| The collector's active queue includes live native/host stack values. | `c-host/debug_test.inc`: `held_frames`. |
| The collector's parked queue includes the stopped frames until publication or reset transfers their ownership. | `suspension-placement.lua` and `resumed-activation-roots.lua` collect while activations are parked. |
| Failed-thread lookup retains the relevant Lua activation, not a completed caller. | `failed-thread-frames.lua`; `c-host/alloc_test.inc`: `failed_register_frames`. |
| Exposed debugger writes reach the same failed register cells as reads. | `c-host/alloc_test.inc`: `captured_error_slots`, `failed_register_frames`. |
| Shortening an exposed failed row clears the now-inactive tail before marking. | `c-host/alloc_test.inc`: `truncated_error_slots`. |
| Atomic marking reads the current exposed slots, not the snapshot from before editing. | `c-host/alloc_test.inc`: `captured_error_slots`, `failed_register_frames` check edits across collection, without isolating which snapshot atomic marking reads. |
| The test collector's explicit atomic and sweep requests run the matching observation paths. | Pinned `gc.lua` via `native_cases.py`: `T.gcstate("enteratomic")` and `T.gcstate("sweepallgc")`. |
| The failed-CALL adapter materializes arguments after callability fails, before formatting the operand label, and supplies the label only for the faulting owner's matching diagnostic. | `c-host/threads.c`: `failed_call_rows`; `c-host/alloc_test.inc`: `failed_register_frames` (labeled and unlabeled errors). |
| The failed-row adapter publishes no additional error object when diagnostic allocation fails. | `c-host/alloc_test.inc`: `interrupted_type_error` checks native diagnostics but does not reach this Lua row adapter. A direct Lua CALL probe still [differs from the reference](../docs/porting.md). |
| The finalizer adapter saves the enclosing failure state before the batch and restores it even if a finalizer fails. | `debug-options.lua`: `isolated_finalizer`; `c-host/alloc_test.inc`: `check_interrupted_finalizers`. |
| Closer adapters supply the live handler and prior error, and restore them on success; clean shutdown suppresses the previous error. | `close-diagnostics.lua`, `close-return.lua`, `self-close-order.lua`; `c-host/boundaries.c` (shutdown close). |
| A promoted `require` marker is released by unwind before the failing loader returns to protection. | `c-host/loader_matrix.c` and `c-host/loader_matrix.lua` exercise loader failure and reset, but do not reach this promoted-marker unwind. |

The proofs also require valid frame, slot, marker and thread identities,
stable map hashing and equality, and machine counters and lengths that fit.
Actions, targets, callback outcomes, guest dispatch effects and schedules are
supplied, not derived from guest execution. The tests above do not establish
adapter contracts for every concrete VM run. No guest termination, fairness,
shutdown visitation order or whole-VM simulation follows from the traces.

### Progress

[temporal.rs](fragments/temporal.rs) defines behaviors, always, eventually,
leads-to and weak fairness. The TLA library for Verus used by Anvil,
[verus-tla](https://github.com/anvil-verifier/verus-tla), (MIT) declares
support for the pinned release, but it is a Cargo dependency of several thousand lines
that takes `vstd` from the Verus main branch. The units here are single
files without Cargo. The `state_machines` macro that Verus ships proves
safety only.

[progress.rs](fragments/progress.rs) proves two results about the machine.

- `reset_terminates`: every closing or resetting coroutine becomes dead.
  It assumes weak fairness of the VM, that every close method called in
  the reset ends, which the machine takes as one step, and that from some
  point on no close method closes its own thread with new registrations
  pending. The ranking is twice the number of registrations plus the
  number of frames.
- `close_list_empties`: an error with a protection to go to eventually has
  every registration above it closed, unless the thread goes to a reset or
  is dropped. It assumes that each close method returns, errors or yields,
  that it yields finitely often, and weak fairness of the VM and of the
  host that resumes a suspended coroutine. The same ranking applies.

`endless_yields_block` and `endless_self_closes` are behaviors that satisfy
the other assumptions and never finish. An error without a protection
leaves its registrations with the failed thread until something resets it.
Machine steps stand for the runtime loops through the refinement above.

## Sequence bounds and overlap

The [sequence proof](table_move.rs) checks the runtime's signed inclusive
move count and destination endpoint before any table access, including
the choice of error argument. The position check matches unsigned Lua
insert and remove bounds even for negative proxy lengths. At length
`math.maxinteger`, removal also accepts position `math.mininteger`
because subtraction wraps in unsigned arithmetic. The overlap lemma
checks that earlier writes cannot destroy later reads for either direction
of a self-copy. For arbitrary sparse sequences, an induction over completed
writes proves that the scalar loop and a snapshot which clears holes have
identical lookups at every integer key. The gap proof shows when an
absent-to-absent step preserves lookups and why the two endpoints suffice
to detect writes outside the fixed array capacity. It does not establish
allocation or callback equivalence. `tests/lua/table-move.lua` checks
equality-handler effects and ordered writes, including the effect on
rehashing. Its fixed-seed cases compare both values and cursor validity
with scalar writes. The [mixed table proof](deferred.rs) shows the
two filtered integer ranges emit every required step and no other
step, including compressed prefixes, array holes and sparse tombstones.
The sequence proof checks strict visitation order after adding the gap
endpoints and shows that any such schedule returns the same lookups as
a snapshot. This includes self-copies and distinct tables in either
direction. The model assumes coherent storage and Rust iterator, sorting
and deduplication semantics. The proofs do not cover physical hash layout or the timing
of interruption during a skipped run.
`tests/lua/table-roots.lua` probes the lifetime of temporary
objects under collection during the next read.

The [sequence roots proof](fragments/table_roots.rs) runs the source-checked
`sequence_read` and `copy_index` bodies with the same root operations as
the frame proof. A successful read adds only its primary collectable
identity. A completed copy restores the exact caller roots, even if both
callbacks produced arbitrary additional object identities. The model
abstracts the callbacks as appending temporary objects and assumes
allocation succeeds. It uses the ordinary `sequence_write` branch.

The same file proves `evaluated_call` for any number of operands.
If each collectable operand already occurs among the evaluation roots,
scanning them again leaves membership unchanged. Restoring the expression
mark removes arbitrary call temporaries in either implementation. The
checker pins the evaluated and debug call entries and their roots.
The lemma assumes the operand coverage established by expression
evaluation. Hook substitutions and retries still use the dispatch scan.
`tests/lua/evaluated-call.lua` exercises a fresh receiver, a method
returned by a metamethod, and a sparse open list under collection.
It also checks replacing an outer target, receiver or return prefix
from a nested call. Registers hold these operands, so the debugger edits
the same cells that the pending instruction reads.
`callback_reduction` proves that an edit below a pending CONCAT pair
survives the reduction. Edits to either consumed operand cannot overwrite
the returned result. This models one successful callback with separate
argument copies and assumes the projected temporary layout.
`bound_parameters` proves that restoring the caller prefix before tracing
the current parameters keeps exactly their combined object membership.
`retired_register` proves that a cleared argument is in the copied fixed
interval and has no other strong owner. It assumes accurate reference
counts and the caller's register partition before any hook edits. The
checker pins the matching root test and direct Lua call sites. The model
does not prove hook scheduling, frame construction, or the reference
count implementation. `tests/lua/live-arguments.lua` observes weak
references after fixed and variadic parameter writes, a call in a close
scope, and a coroutine suspension.

For failed writes before callback dispatch, the checker pins the Linux
sequence branch, the nonraw C API branch and the shared anchor walk.
`anchor_after` follows consecutive non-callable redirects. A final
table with no handler is retained only when reached in fewer than
2,000 redirects. A callback, a non-table endpoint or exhaustion leaves
no anchor. `retained_write` preserves the operands, adds the read result
only for a sequence copy, then appends the anchor. The raw lookup
transcript and dispatch failure are inputs. Error installation and
effects inside callbacks remain outside this projection.

The mutable sequence tests in
[`mutable-sequence-arguments.lua`](../tests/lua/mutable-sequence-arguments.lua)
compare edits during length, equality, read, and write callbacks against
Lua 5.5.1. They cover selection of live targets and edits to previously
pushed results, including collection after those edits. The sparse
unpack source guard checks selection from the live first slot after
length returns. The scalar root and sparse models cover their
source-checked paths, and Lua tests exercise the editable frame.

## In-place sorting

The [sort proof](table_sort.rs) checks the runtime pivot and partition
range calculations for all valid array sizes and seeds. The recursive
half contains at most half the elements and the iterative half shrinks.
The shorter-half bound rules out more than 30 nested sort frames for
every length accepted by the library, excluding callback reentry.
The [executable scan proof](fragments/table_scans.rs) checks each index
access, the interior split on success, and termination of the partition
and recursive control flow for arbitrary comparator answers. For a
dense array with ordinary writes and callbacks that leave its elements
unchanged, the source-checked swaps also preserve the multiplicity of
every payload, including on comparator errors. In the unrestricted mode
a callback can change every element. Only the fixed logical index
bounds and control flow are checked in that case. The model abstracts
roots and supplies arbitrary seeds in place of platform randomness.
Individual callbacks must return or raise errors.
A separate induction proves partition bounds, termination, sortedness
and preservation of every payload multiplicity for a pure model with
a fixed integer rank per item. It permits equal ranks and arbitrary
interior pivots. The pivot and half-range bodies are source-checked.
The model does not establish refinement of the entire VM loop or
correctness under mutating comparators. `tests/lua/table-sort.lua`
compares proxy access and comparison order, partial writes on errors,
and temporary object liveness across collection in source and dump mode.
Equal-rank tests compare order and payload multiplicity without assuming
stability. After severely skewed partitions, both implementations may
randomize pivots using their own host seed. An identical callback trace
is not guaranteed once randomization is enabled.

The scalar kernel is selected for homogeneous number or string ranges
with plain reads and writes and the default comparator. The callback
path uses the same pivot and interval calculations and keeps argument,
pivot, and scan operands in editable native slots. Callback arguments
are transferred to the activated callee while the row owns its staged
values. The Lua test
[`mutable-sort-arguments.lua`](../tests/lua/mutable-sort-arguments.lua)
checks target and comparator changes, edited swaps and pivots, and
collection after the last reference to an edited operand is lost. The
source-checked scan model covers the scalar kernel. The ordinary Lua
differential tests cover the mutable callback path.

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

For a nonbudgeted call without a C peer or guest callbacks, the exit
request cannot change during buffer initialization. The checker pins
the ordinary tick, buffer dispatch and per-slot interrupt loop.
`poll_prefix` models any sequence of poll outcomes and establishes
the exact nil prefix and number of polls before an interruption or
successful completion. It assumes successful reservation and does not
model signal delivery or the C peer.

## Byte-string concatenation

A pending CONCAT saves its start and exclusive end in two 16-bit
integers. The initial operands are bytes, so their sum is at most 510.
The checked `concat_window` helper preserves each bound exactly and
rejects invalid or unrepresentable windows. `resume_concat` checks the
initial window, a grouped suffix and the pairwise continuation. A Kani
harness also checks the encoding for arbitrary machine-size offsets.

[concat.rs](concat.rs) verifies the right-to-left register reduction for
CONCAT on two or more byte strings. For any valid starting window the
result in each destination slot equals the concatenation of the original
suffix beginning there. Other slots are unchanged. The runtime
shares the `concat_pair` body that chooses the operands, destination
and continuation on the pairwise path. `metamethod_site` computes the
caller PC and bounds the debug view by the frame size.
`concat_callback` proves that both pair operands are visible, then
the next callback sees one fewer slot while retaining the result cell.
Other metamethods expose the full register frame. These statements concern
callback entry and assume the validated window and event selection.
The grouped path instead
writes only the first slot. The `grouped` loop proves that copying a
selected run forward into a single buffer yields the same suffix at
that slot. On a stable snapshot of reads and external-string flags,
with numeric operands represented by their rendered bytes,
`select_group` proves maximal suffix selection, the rightmost-pair
empty-string exceptions and the first overflowing length addition.
A fallback identifies an ineligible operand among the final three or
a window too short to group. `grouped_step` proves the exact byte length,
unchanged neighboring slots and a strictly smaller continuation window.
The `checked_concat` model starts at an in-range PC. It checks the wire
tag, operand count and register span. Rejection leaves the projected
state unchanged. On an admitted instruction, the source-checked
`fetch_word` advances the PC once. Each `visit` joins either the selected
group or the rightmost pair, preserving the concatenation represented by
the shrinking window. `execute` terminates with the complete byte string
in register A and unchanged registers outside the original window.
The same loop tracks the exact saturating GC debt with the production
`Collector::charge`. The `balance` recurrence charges the accumulated
right operand plus the next string and 24 bytes on each pair, or the
entire window plus 24 for a group. On a selected mixed run, `mixed_buffer`
models the reverse stack of rendered numbers. Each forward copy pops
exactly when the stored index matches and consumes the entire stack.
`mixed_run` ties that copy to the selected range and checked byte count.
Rendering itself and publication to a host allocator remain assumptions.
The checker pins the opcode number, validator arm, fetch, ordinary
byte-string conversion, pair and group dispatch, ready write and the
C stack call site. `host_window` applies the mixed scan to a projected
stack, truncating operands and pushing one result. For the pair fallback
`stage_pair` leaves both operands in place when the supplied binary
operation fails. It assumes the operation itself preserves the stack
and models the error by its presence. On success, the loop proves
the prefix stays intact, zero operands push an empty string, one keeps
the original numeric tag and a longer window yields the concatenated
bytes. An excessive count leaves the operands untouched. External
owners, host allocation and the ABI representation remain outside this
check.
For C allocation refusal, `host_concat_prepare_model` tracks the
published suffix before the primitive concatenation runs. It preserves
each slot before the suffix, including the refused numeric operand, and
stages every earlier successful conversion to its right in place. A
non-stringlike left operand leaves both operands available to the
metamethod with their original tags. Internal empty-string shortcuts
limit conversion to the trailing pair. The model takes rendered-value
classification and per-operand publication outcomes as inputs. It
abstracts payload bytes, external ownership and callback effects.

C concat, length and arithmetic metamethods temporarily publish the same cells as debug
bindings and GC roots. `operator_cell_root_alias` checks index identity
and observes a write through the root at that index. The model takes
arbitrary final callback cell contents. `operator_writeback` copies all
cells before propagating failure or, on success, removing the operand
pair for concat and arithmetic. Length appends its result without
removing slots. Unary arithmetic duplicates its operand before sharing
the slots, leaving that duplicate visible if the operation fails.
The checker follows binding replacement and restoration, root
registration and truncation, and live local access. The projection
assumes the original C frame still owns its index if present, that
the API stack's slot ordering remains stable during the callback,
and that the runtime collector honors the registered slot roots.

C equality and ordered comparisons use the same shared operator cells.
Invalid indices return zero. A preparation error leaves these cells
untouched. A shared callback writes every cell back on either outcome,
and a callback error propagates before the truth conversion. A successful
value returns zero for nil or false and one for every other value.
Neither return path removes comparison operands or pushes the result
onto the C API stack. The checker pins opcode selection and the separate
integer reply. The projection takes comparison preparation and callback
outcomes as inputs.

C indexed reads and writes use the same shared scope for metamethods.
`index_arguments` checks the operand suffix before the callback. Integer
keys come from the request, so integer reads consume no slots and
integer writes consume only the value. Ordinary writes pass key then
value, whereas the `setfield` wrapper appends its key after the value.
After sharing, a successful read truncates the operands and appends a
result. A successful write only truncates the operands. Callback errors
leave all written-back slots in order. Preparation errors bypass the
scope and retain the original operands, with the existing slow-set
anchor appended when supplied. Raw access keeps its separate path.
The model assumes the shared scope's cell identity and abstracts lookup,
assignment and anchor selection.

Direct C GC collection and step reuse the same caller slot scope. A
visible native caller outside a hook is eligible when collection is not
already finalizing. Step planning remains before this scope. The shared
scope writes finalizer edits back on either outcome. The request restores
the saved GC top before propagating the control result. The model takes
control and finalizer outcomes as inputs and assumes the registered roots
are honored during collection.

Automatic C allocation checkpoints share the same scope after planning
the rooted stack with a non-explicit GC top. On an eligible caller,
finalizer edits are written back before the outer root prefix and GC top
are restored. The seven checked callers cover table commitment, allocation
followup, userdata and external strings, thread creation, load entry and
concatenation. Thread creation follows the checkpoint and load entry
reads the final stack top afterward. The projection takes the due gate
and finalizer edits as inputs.

Explicit C closes, resize closes and synchronous return share the
native caller's slot view. The close traversal takes its targets from
the tail of the pending list. Before error detachment, a shared target
uses the cell contents at its turn rather than its initial value.
The common scope copies edits back and restores the prior binding on
the surviving native frame and the root mark on either outcome.
Synchronous success then consumes the edited return suffix. Failure
retains the edited stack without extracting that suffix. The model
assumes a surviving frame still owns its original index and valid
one-based close targets. Deferred self-close and the values copied
by error detachment are outside the live-cell claim.

A synchronous non-continuation C call separates the target, arguments
and message handler from its prefix before publishing any shared cells.
A nonempty eligible prefix uses the common caller slot scope, whose
writeback precedes either the successful result append or the protected
error append. A fixed result count truncates excess values and pads with
nil, while a multireturn request appends all values. Only Lua builtin
protection retains synthetic xpcall slots, uses a Lua handler slot or
reads back a Lua success slot. The projection takes callback outcomes
and callback slot edits as inputs and assumes a valid request packet.

For non-continuation C protection, a supplied absolute error-handler
ordinal binds its live prefix cell when that cell has a visible slot
view. Equal initial function values in different slots remain distinct
cells. Hook and absent-view paths use the copied handler. This C cell
override does not enable the synthetic Lua builtin slots.

A yieldable C continuation parks its prefix with the same shared cells
used by its debug frame. The parked visitor reads those cells and
reactivation roots the cells themselves, so later edits remain visible.
Resume and unwind take the shared prefix once, write back the current
values, and restore the saved binding only if the frame still holds
the same binding identity. Pending close values are refreshed after
writeback. The model assumes stable slot ordinals and represents the
binding identity check separately from equality of cell payloads.

Once the parked sharing view has been installed, the continuation
fills its redundant stack storage with nil while preserving every slot
position. The GC visitor and reactivation continue to use the shared
cells, so overwriting a cell replaces the value observed through this
prefix. Resume rebuilds the stack from current cells even though its
backing array contained only nil. The checker follows the conditional
fill, live-cell visits, and writeback. Other roots, including close
records, can independently retain a value.

A yielding implicit C closer keeps its caller held while another
closer is pending. When the debug frame belongs to a registered C
callback, the parked cells own the stack payload and the copies of
return and close values are replaced with nil. The return width and
close ordinals are preserved. Reactivation first writes back the
current cells, then refreshes the saved result suffix and pending
close values. The closer's own reply does not replace that suffix.
The model assumes the saved return width fits the reconstructed
stack and the close ordinals still identify their original positions.

A bare native yield with a pending held closer appends its resume
arguments after the saved prefix before the return is parked again.
This stages the entire result width in the stack and makes its suffix
precisely the incoming arguments. Later writes to shared cells are
read at the same width by the existing suffix refresh. The checker
follows the direct return branch and preservation of that return list
by the next close continuation.

An active shared C slot view removes the older object snapshots for
the matching API stack and disables saved direct-call values only at
the matching thread and debug depth. The collector traces the live
cells during this scope. On return, surviving stack registrations
are repopulated from the edited values after nested registrations
are truncated. The model projects stack addresses as stable identity
tokens during registrations and checks the selective replacement.
Other roots and the actual lifetime of registered API stack addresses
remain assumptions of the projection.

A direct C callback retains its input roots through setup and the
entry hook. After installing its API stack the worker restores the
caller's mark and roots the callback itself. While waiting for a
request the worker does not run guest code. Each reentrant request
roots the current API row and its upvalues before invoking guest
operations. The projection preserves the enclosing root prefix and
selects the live row rather than the original argument snapshot.
It assumes the transport wait has no guest checkpoint and other
owners independently retain any aliased arguments.

For a direct function in the scoped entry, the retained mark follows
the initial function root. The callback handoff roots that function
again, so both entries remain until the scope is restored. For a
receiver resolving through `__call`, the mark precedes the receiver
root. Handoff then leaves one root for the resolved callback, and
each redirect prepends its receiver to the live API argument row.
Both synchronous call forms clear the original request snapshot even
when the prefix is empty and no shared slot view is installed.

For a cross-thread request, both thread identities are rooted and
the caller's current row becomes its parked thread row. The stale
caller snapshot is cleared before guest operations. The collector
traces the rooted thread's parked row alongside the other request
row. Common cleanup swaps the edited caller row back and refreshes
matching root registrations. This model covers dispatch that reaches
the common cleanup, including a guest error returned through the
request result. Fatal protocol or transport exits are outside that
scope.

A resumed C continuation clears its saved API snapshot before
moving the frame, while the stack identity used to register it is
still stable. The shared path moves the current cell payloads to the
editable stack and replaces the old cell values with nil. The
continuation appends the incoming row before sending the resume
message, and side requests then root that current row. Runtime-only
continuations still root the incoming values directly. This projection
covers the resume entry, with ordinary transport and guarded dispatch.
The alternate close or unwind entry does not perform this resume
snapshot handoff.

This slice assumes ordinary byte-string operands, disjoint register cells,
a representable total length and no intervening hook or collection effect.
The proof uses vectors for strings and assumes successful reads and
allocation. Register lifetimes remain outside the model. The actual reference-counted representation, conversion of
numbers, hooks, collection, yielding and `__concat` are outside this model.

The chunk literal writer can reserve capacity before appending a
large string. `reserved_literal_write` checks the same byte suffix and
terminator with or without that reservation and records the same
framed end. `literal_end_payload` checks that the marker's high bit
identifies a literal while its lower bits retain the byte offset under
the chunk size bound. The projection assumes successful reservation
changes only capacity and starts after the length field. It does not
model allocator growth or allocation failure.

## Chunk integer encoding

Three Kani harnesses in `src/chunk.rs` compare the production scalar
functions to the signed mapping and MSB-first groups in Lua 5.5.1
`ldump.c` and `lundump.c`. They check every 64-bit signed value and
unsigned wire value in both directions, every accumulator/byte pair
(including overflow), and canonical round trips in at most ten groups.
The decoder can consume redundant leading zero groups until the bounded
input ends. The step theorem applies to each group, including padding.
`scripts/bytecode.py` tests padded line fields against reference Lua.
This does not establish equivalence of complete prototype trees.

Verus checks the production `read_groups` loop against a recursive
mathematical parser over arbitrary finite byte slices and valid starting
positions. This includes termination, cursor bounds, first overflow,
truncation and the end of the first complete field. The step
and the loop are shared with the runtime.

### Physical migration model

`normalized_key_survives_migration` bridges the Rust key variants and
the physical migration model. An integer with a representable array
offset projects to its zero-based offset. Every other key, including
out-of-range integers and residual float bits, receives a disjoint
negative identity from a finite snapshot of the observed keys. The
projection preserves key equality and variant tags, carries the
concrete sparse index to the abstract one and proves that a normalized
query reads the same value after publishing the new layout. Array
slots receive their implicit one-based integer keys. The checker
compares the key variants, normalization and byte equality with the
runtime. Numeric normalization and offset round trips rely on the
separate Kani checks. The projection assumes correct byte contents and
object identities, a valid concrete sparse index and successful
reservation. It does not verify the internals of Rust's hash map.


`layout_refines` checks the array length, nil padding, pre-push sparse
index, live count and indexed reads after any finite drain. The resulting
read theorem follows the runtime's array-first lookup. Given distinct
live inputs, `reverse_index` checks the other direction for every sparse
position. Its live key maps back to the same position and still has its
original value. Tombstones may duplicate live keys. Kani connects
`bucket` to every candidate prefix for offsets below the hint limit.
`reservation_covers_drain` includes the pending key and bounds every
prefix of the migration by the selected capacities when the histogram
counts the input live slots correctly. `selected_reservation` discharges
its capacity premise for the actual prefix selection result, provided
each populated histogram prefix counts the corresponding live keys
(including the pending insertion) and rounding never shrinks the sparse
hint. This also covers no eligible prefix. `histogram_from_buckets`
derives the prefix precondition from individual bucket populations.
It accounts for large sparse offsets intentionally excluded beyond
the hint limit, assuming the limit is on a bucket boundary, each
bucket width is representable, and individual counts are correct.
`empty_counts` and `tally_entry` establish this last condition by induction
over individual arrivals, including nil entries and out-of-window keys.
The checked Rust `record_bucket` write changes one count only. The
increment is safe when the prior live count is below the machine limit.
The induction assumes the selected slot matches the key window. Kani
checks that mapping separately. The projected executable
`record_entries` carries the induction through an arbitrary finite
slice of bucket decisions. `projected_selection` tallies the pending key
and sparse entries first, skips the array when those counts are all zero,
and otherwise includes the array and calls the source-checked prefix
selector. It proves the selected capacities cover every physical drain
prefix even though the drain visits entries in a different order. The
projection assumes correct entry and bucket snapshots and that the
checked total includes every live entry and the pending key. Each
increment is bounded by that total, including when nil entries remain
after the last increment. The source checker pins the total and the
pending, sparse and array input loops.
Debug assertions check the final bounds and cardinalities. The checker also
compares the migration loop with its excerpt in the model. The drain
proof assumes successful reservation and abstract map and vector operations.

`stored_after_migration` connects the original materialized-table lookup
to the published layout. It allows sparse tombstones to reuse array keys.
It assumes no live sparse entry shadows any original array slot and the
old sparse index or scan selects the unique matching live slot when one
exists. `range_after_migration` establishes the same lookup and live count
for a compact range materialized as one-based integer values with
representable offsets. The source checker pins the lookup, range expansion
and publication of the fresh table. The proof treats sparse key equality
and container operations through their projected contracts.

`reserved_indexed_migration` connects both reservation paths to the
published lookup and reverse index. The projected source index maps
each live sparse entry back to its own position, which establishes
distinct live keys together with array enumeration and the absence of
live sparse entries inside the array. For every drain prefix, the array,
sparse vector and index fit independently in their reserved capacities.
Before any sparse insertion, both the vector and index have a free slot,
and the index contains exactly as many entries as the sparse vector.
For the final layout, every key retains its value and every sparse
position maps back to itself. The published layout satisfies the same
indexed-source invariant for later updates or migrations. The proof assumes successful reservation,
monotone rounding and a valid source index snapshot. The checker pins the
growth route from rounding through the call to physical migration.

For a materialized indexed table, the update lemmas preserve the same
index invariant after an array overwrite, a sparse overwrite or
tombstone, insertion of a fresh sparse key, compaction, and dense
promotion over any finite padding range. Promotion clears an old sparse
value before expanding the array. The index retains its tombstone so
the cursor survives. Compaction derives the new index from live entries
in order. The checker pins the sparse write and padding paths, and the
existing insert and remove excerpts cover the array routing. These
proofs begin with valid projected storage and abstract normalized key
equality and container operations.

`ensure_bootstrap_index` proves that enumerating an unindexed sparse list
establishes the same index invariant when bootstrap keys are distinct
and no live sparse key overlaps an array slot. The proof covers existing
tombstones. `indexed_retain` leaves the index and every slot position
unchanged, clearing only the values rejected by the supplied decisions.
The checker pins `ensure_index` and both `retain` loops. The proof treats
the caller's bootstrap uniqueness and the callback decisions as inputs.

When the histogram is skipped, `retained_reservation` uses the old
array capacity. An enumerated array contributes no sparse entries,
and each live sparse entry contributes at most one. Every drain prefix
therefore leaves room for the pending key in both the sparse vector
and its index. This uses the hole count invariant and a rounded hint
at least as large as the live sparse count plus one. The proof allows
independent excess capacity in the array, vector and map. The checker
pins the reservation and iterator order. Debug builds check the actual
capacities before moving entries, index headroom before each insertion,
and every resulting key-to-position mapping. Iterator semantics, key
identity, successful allocation and the standard library implementation
of the map are assumptions.

`chunk_read_fields_and_padding` checks every machine-word cursor, field
width and slice length against a wider sum, the minimal 4-byte alignment
and the two upvalue name count policies. The standalone `chunk::load`
codec requires exact framing. The VM follows Lua's stream behavior for
trailing bytes, the nonzero debug name marker and the spare byte after
a string. It still validates the decoded prototype before execution.

## Lexical closure roots

`captures.rs` checks the executable boundary search on all nondecreasing
scope bases. For a resolved binding index, the selected suffix contains
exactly the nested functions whose entry predates that binding's inclusion
in their own local declarations. Each needs a reference to the outer cell.
The model projects only the base of each scope. It assumes correct name
resolution and excludes the main chunk, which starts with its environment.
The shared-cell theorem charges the set difference between referenced
identities and an initial set exactly once, even under arbitrary aliasing.
The C header check fixes the LP64 offsets and cell size. Weak-value and
memory-delta cases in `compat.py` exercise the integrated collector.

## Guest closure and string sizes

[guest_layout.rs](guest_layout.rs) checks `closure_bytes` and `string_bytes`
directly for all guest slot counts and lengths through the 64-bit target
limit. A light C function costs nothing. Its first captured slot adds a
header and a value. Lua captures add one pointer each. Fresh strings cross
a header boundary at length 41. A separate census model checks repeated
short strings by byte identity and long strings by allocation identity.
`charge_strings` carries two mutable ordered sets through a slice of
occurrences and returns the exact change in that census, even with
prior exports. Shared strings whose owner belongs to the external set
add no bytes and leave both sets unchanged. The checker pins the runtime
selector. The walk assumes at most 2⁶³−1 occurrences and a fixed external
set for the duration of the slice. Before that walk, `charge_exports`
inserts each available key into the census, charging an unavailable
owner's length independently. `install_owners` populates the exclusion
set without changing either history of charged strings. Each registration
adds the 32- or 48-byte header from `external_bytes`, even when two owner
tokens coincide. The checker guards export processing before this step.
`seed_strings` starts with three empty sets and no charges. With a host,
it includes the state block, the initial string table, the checked thread
census, extra string storage and the out-of-memory diagnostic. It then
processes exports and external owners in order. The diagnostic's content
token and the host inventories are supplied by the caller.
`charge_stacks` calls the stack census on the host's live child count
and overrides. The supplied inventory must include the main thread and
agree with every presence flag. Dead overrides are ignored. Live ones
replace exactly one default stack with the reported stack and frame bytes.
The model assumes accurate identity tokens and separate domains for short
and long strings. It does not verify pointer provenance, set internals,
closure slot enumeration or the total returned to Lua by GC.

`library-string-count.lua` covers the standalone frame census while a
callback edits arguments to `pairs`, `ipairsaux`, `math.min` or
`math.max`. It compares long-string deltas after full collection on the
main thread and after resumption, in source and stripped bytecode. A
caller local that still holds the string keeps its bytes in the census.
The census theorem takes the walk's input occurrences as given.

For resolved Lua closures, `account` models the collector's additional
40 bytes per newly encountered upvalue. Every pointer slot contributes
to the closure cost, including repeated references. The history may
already include the current chunk's environment and previous closures.
The linear scan and `account_ordered` both compute the same charge.
The latter calls the checked `cell_cost` with the return value of ordered
set insertion. `charge_closures` preserves membership across rows of
locals or bytecode captures. It bounds each call at 2⁵⁸ rows so the sum
fits for all 64-bit slot counts. `function_census` seeds the shared set
from the active environment, visits both groups in order and adds the
costs of C closures. This assumes their combined cost fits in 128 bits.
The checker guards the three loops and the
initial environment. Set internals, lexical capture resolution and the
guest-size constants remain assumptions.

For a fixed lexical nesting chain, `exactly_required` proves that
propagation over a finite sequence of resolved references marks a
binding at a level if and only if some reference crosses that level.
Sibling scopes are separate chains. The executable boundary search
supplies the suffix to update. This does not verify identifier resolution,
the set container or the allocation of the closure environment.

## GC ratio quantization

`parameter_rounding_interval` checks the production encoder and its
application to 100 for every u32 input, including clipping above 396,800.
It checks the unrounded scaled input lies within the adjacent grid
interval selected by the exponent. The ordinary Rust test enumerates
all 396,801 in-range integers with an independent grid, checks
monotonicity and a 16/17 lower bound, and exercises the upper tail.
Integer percentages can lose precision twice, as in 33 → 32 → 31.
The separate `apply_parameter_order_and_saturation` harness compares all
byte codes and signed 64-bit inputs with a widened specification, including
the fallback that shifts before multiplication. For negative inputs with
overflow or a left shift, the specification describes Rust wrapping
behavior. It makes no claim about undefined C behavior.

## Full userdata accounting

The source-matched `userdata_bytes` in `bitmap.rs` and Kani's
`guest_userdata_layout` use a 16-byte aligned LP64 guest. The zero-slot
case omits the GC list link and user values. The C differential checks
the reported change against the block actually requested from the client
allocator at 0, 1, 2, 257 and 65,535 slots, including a write and sweep.
This excludes the separate file-handle representation and does not
establish equality of absolute VM memory counts.

## Instruction-count hooks

[hook_count.rs](hook_count.rs) checks the protected top of a register
transfer, including surplus arguments of fixed-arity calls. Its writeback
model proves that arbitrary edits above the transfer cannot overwrite
the caller's argument suffix in the fixed-parameter pass. The separate
negative-index pass writes only that suffix and preserves all fixed
parameters when the extra-argument lengths agree. The guard compares the top calculation
and checks the order of padding, hook-table insertion and bounded
writeback. This assumes the supplied register window and transfer size
and does not model stale bytes outside the register file or prove the
native-library argument prefixes.

The checked source-window helpers count missing cells up to the
compiled maximum and identify the requested offset past the ordinary
bindings. Nested calls move the relative level without changing the
target depth. Only a binding miss in that frame can trigger source
lowering. Unrepresented spare cells start nil. The model makes no
claim about stale storage from earlier C activations.

The local-edit proof composes the selected frame's signed index,
ordinary slots, negative varargs and the matching hook suffix. A miss
leaves all cells unchanged. Reads return both name and value. A write,
including nil, returns only the label and updates exactly the selected
identity, so all aliases see that edit. The Rust body for vararg and
hook cells is compared directly. The model assumes in-range cell
identities and the already selected frame and does not model borrowing
or allocation failure.

The source-matched protected status step distinguishes failure from a
successful call whose editable success flag became false. A two-result
assembly model checks the returned flag and payload plus the separate
saved cells for failed calls with and without an error handler. This
assumes that the debugger selected and preserved the correct cell.

The source-matched named-vararg handoff preserves a pending value
through any sequence of lookups at other depths. The owner receives
the edited identity once. A second lookup finds nothing. The guard
checks that both execution paths use this handoff. The model assumes
the entry hook has already selected the value at the recorded depth.

The same file checks the production counter transition.
Within each segment of fixed period, delivery occurs at multiples of the
period outside a callback. Callback instructions still decrement and reset
the counter. A zero period disables it. This assumes one tick per traced
instruction. The differential probe exercises periods 1 through 17 with
line hooks enabled on both a reference chunk and source. The proof does
not establish identical instruction selection across the two compilers.

## Two-part capacity replacement

`object_reply` checks the decoded tag, empty payload and echoed identity
for any signed reply. `resize_exchange` composes this with the commit
token. Refusal yields no completion message. Approval yields a matching
identity with sign determined by the local reservation result.
This composition models the decoded exchange, assuming the C sender
and Rust receiver agree on byte order and no transport error intervenes.

For a positive outstanding identity, `resize_token` in
[host_entries.rs](host_entries.rs) verifies the Rust reply including
the largest signed identity. `resize_pair` proves the C comparison
accepts exactly the matching identity and the sign selects commit
exactly on success. The checker pins both C predicates and the Rust
call. This assumes delivery of the reply and a positive identity.

`host_resize.c` includes the production `begin_resize` and `finish_resize`
from the C adapter. It checks the two parts of a rehash, rejection at
any allocation, VM rollback after approval, and an unchanged array.
With the default allocator, ordinary resizes drop backing reservations
and parser resizes reserve the requested backing. The commit check
requires exactly one reference to each remaining block and the original
size at every release. An existing address must survive rollback.
A provisional address must disappear on rollback.

The harness models the catalog by one identity and allocations by distinct
tokens. It assumes no nested requests during migration. It does not prove
allocator behavior, the request protocol or the VM's selection of sizes.
The CBMC check uses symbolic LP64 sizes and a loop bound of six with
unwinding assertions. Compiling the same file as C without `VERIFY_RESIZE`
runs 40,000 deterministic combinations.

## Hook masks and short-circuit branches

`hook_flags` recognizes the call, return and line bits only before the
first NUL, independently of repeated or unrelated bytes. The signed count
reported by the API is independent of whether count events are enabled.
The checked `set_host_hook` method resets the countdown and reconstructs
the visible mask letters in canonical order while preserving both the
signed base count and the normalized callback identity. The C publication
harness accepts every signed mask. A nonzero mask that narrows to zero
still retains the pointer. Child threads restart from the base count.
The guest regression covers numeric masks, embedded zeros and conversion
at signed 32-bit boundaries.

The register theorem `branch::short_circuit` executes the TEST or TESTSET
word with a patched jump followed by a fallback MOVE. It preserves all
other registers and selects the original left or right value, including
when either or both operands alias the destination.
`branch::logical_condition_return` composes that value with a condition's
TEST and either fixed single-result return. Only nil and false are falsy.
The result has the truth of source `and` or `or` and retains the exact
selected operand. The checker ties the model to the return register and
runtime truth. The proof
covers one connective with resolved local operands and short returns.
Bytecode tests also exercise literals, nested expressions, skipped calls
and the single-value behavior of a call used as a logical operand.

`branch::negated_comparison` executes the compiled register comparison,
Boolean materialization and in-place NOT for all six relations on ready
integer operands. With two NOTs, the comparison's Boolean is used
directly. The destination can alias the right operand. If it aliases
the left operand, both inputs must share that register. All other
registers are preserved. The expression kernel fixes the operand order,
Boolean materialization and NOT lowering.
Bytecode tests additionally cover comparison metamethods, exceptions
before the right operand, and skipped operands under negated connectives.

### C child publication on allocation failure

[host_child.c](host_child.c) includes the production acquisition, initial
stack and retry functions from [child_alloc.inc](../c-host/child_alloc.inc).
It checks all refusal patterns across at most four allocation attempts,
both between requests and during a pending acknowledgement. No failed
construction may publish a handle or retain the wrapper. A successful
one inherits the main state's extra bytes and preserves the sibling.
The harness projects state onto the fields used by these functions,
models one existing sibling and an infallible returning transport, and
assumes the parent and sibling remain rooted throughout the exchange.
It does not establish the Rust collector's reachability invariants.

[host_copies.c](host_copies.c) checks the production C string bucket
resize with three distinct nodes, two and four buckets and arbitrary
collision patterns. A long string shares the index but does not trigger
growth. Growth can fail twice and shrinkage can fail independently.
Rehashing must preserve all addresses, IDs and lengths, with every node
in exactly one correct bucket. This finite check assumes a returning
allocator and does not cover arbitrary chain lengths or Rust reachability.

## Debug-library integer arguments

The [ordering model](math_order.rs) verifies the integer comparison loop
for arbitrary nonempty vectors. It proves that the earliest equal minimum
or maximum wins. Induction over a sequence of changing windows extends
that result when each comparison reflects the current integer ranks and
each edit preserves their relative order against the newly chosen slot
within the scanned prefix. Unvisited slots can change arbitrarily. A
two-slot counterexample covers a callback that creates a new tie after
choosing the later slot. A separate transition checks both operand orders when
callbacks may rewrite any argument. The first return value alone chooses
the winner, whose current slot supplies the result. Primitive errors
preserve the live arguments and callback failures retain their own slots.
The model assumes a fixed caller arity, Lua truthiness and the supplied
comparison outcomes. It does not impose a total order on metamethods.
The source guard pins the complete reviewed `math_extreme` body.
The integer-loop theorem calls the production scan kernel for operand
order and updating the winning index. The `transitions::comparison_cycle`
theorem uses the runtime's native admission and repayment functions. It
checks that each completed comparison restores its pre-call depth and
that a second admission sees the same budget. The standalone
differential tests exercise callable comparison methods and extrema,
alternate both library entry orders with `string.gsub`, and run 249
consecutive callbacks through one scan. They also check a late return
hook and protected errors with 96 open close targets.

The Kani harnesses `mixed_small_binary64` and `mixed_large_binary64` in
[stdlib.rs](../src/stdlib.rs) compare the integer–float ordering helper
against an independent sign, exponent and significand calculation.
Both quantify over every signed 64-bit integer. The first covers biased
exponents below 1075, including both zeros, subnormals and fractions.
The second covers the remaining exponents, including the transition
past 2^53, both signed integer bounds, infinities and every NaN payload.
NaN is unordered, so the integer model's earliest-tie theorem does not
apply to arbitrary floating-point sequences. The ordinary
[reentrant comparison test](../tests/lua/math-reentrant.lua) exercises
both operand orders and a callback that switches the remaining comparisons
from metamethod dispatch to mixed numeric operands.

[Mixed ordering](mixed_order.smt2) checks seventeen integer arithmetic
obligations with Z3. It models binary64 conversion as rounding to the
nearest grid point, breaking ties toward an even significand. It first
checks the nearest-point rule and monotonicity for arbitrary signed
quotients and nonnegative remainders. It then covers every integer
spacing through 2^63, composing the same-spacing result across adjacent
power-of-two boundaries. For the fractional case it admits every
significand below 2^53 and every integer denominator of at least two.
This includes all subnormals. It proves the two neighboring integers
lie in the exact range and reduces both strict comparisons to those
endpoints. Checks 12–16 cover the oracle's zero and
subunit cases, ordering by quotient and remainder, sign reversal,
unsigned shift range and overflow cutoff. These use the binary64
significand and exponent interpretation, with right shifts and masks
modeled by Euclidean quotient and remainder. NaNs and infinities are
covered separately by the Kani harnesses. This is an arithmetic model of the binary64 encoding and
rounding rule. The Kani harnesses exercise the Rust conversions.
The source guard checks the primitive dispatch, operand directions,
exact integer conversion, comparator and bit-level oracle against the
reviewed excerpts. It also checks that the Kani exponent predicates
partition all encodings at 1075 and that the model enumerates every
integer spacing from 1 to 1024. These checks detect source drift.
The arithmetic model assumes IEEE round-to-nearest, ties-to-even.

Check 17 composes all three runtime branches for every signed 64-bit
integer and every finite binary64 expressed as a signed rational. It
allows any rounded integer satisfying the proved binade bound and any
positive denominator. A nonzero remainder requires an unsigned numerator
below 2^53, as established from the encoded fraction. Under these bounds
the runtime result equals the sign-aware oracle and the exact rational
comparison. Negating the result gives the exact reverse comparison.
The same check verifies exact integer conversion for equality and
inequality and the disjunction of strict comparison with equality
for both non-strict operators.

[Binary64 fields](mixed_bits.smt2) checks five bit-vector obligations
for the oracle used by the mixed ordering harnesses. It compares shifts
and masks with independent IEEE field slices, including both zeros,
infinities and NaNs, and checks the unsigned magnitude of every signed
integer against a widened absolute value. For each fractional shift,
it reconstructs the significand from quotient and bounded remainder
using 116-bit intermediates. The same widening checks that the integral
shift discards no high bits below the overflow threshold. These facts
supply the field and division interpretations in the integer model.
The source guard checks the shared shift limits and exponent cutoffs.

[IEEE conversions](mixed_float.smt2) checks six obligations using Z3's
binary64 and bit-vector theories. It checks rounded signed endpoints,
the exact upper and lower range guards and both strict comparison
directions for infinities and NaNs against any rounded integer in
the proved bounds. Neither special case can enter the exact integer branch. For finite values it checks that subtracting the
truncation gives zero exactly when the bit oracle reports an integer.
Within the signed range, truncation to a signed integer agrees with
the independent magnitude and sign calculation. The proof uses IEEE
round-to-zero for truncation and round-to-nearest for subtraction.
It assumes those operations implement the corresponding Rust semantics.

[Signed integer casts](mixed_cast.smt2) compares IEEE conversion of
arbitrary signed 64-bit integers with the rounding model. It checks
domain coverage and the exact minimum, then proves an integral result
and exact signed round trip for magnitudes through 2^53. In larger
binades it compares the converted value against a separately packed
binary64. The packed form shifts the unsigned magnitude, rounds its
quotient up above the midpoint or on an odd midpoint, propagates
carry into the exponent and restores the sign. The binade index
ranges over every shift from 1 through 10.

The public C adapter copies the binary64 representation to and from a
signed 64-bit word. [CBMC](host_bounds.c) checks both operations on an
arbitrary word in the same header used by the client. A [Kani
harness](../src/host_number.rs) checks the Rust representation in both
directions. The source guard checks their use by the C client and Rust
dispatcher. These checks assume unchanged delivery of the signed word.
The public C test also checks signed zeros and quiet and signaling NaN
payloads across an actual push and read without arithmetic.

For binary64 and signed 64-bit integers, the production comparison is
exact by cases. NaNs remain unordered. Every float at least 2^63 exceeds
every integer, including the largest integer, which rounds to 2^63 on
conversion. The upper guard handles that case before any cast. An
integral float in [−2^63, 2^63) converts exactly to a signed integer,
including either zero. For a float below −2^63 the converted integer is
at least −2^63 by monotonicity, so the fallback comparison remains
strict. These outer cases include the two infinities. Finally, a finite
fractional binary64 value has magnitude below 2^52 because the spacing
from 2^52 onward is at least one. Integer magnitudes through 2^53 are
exactly representable. Larger magnitudes still round to at least 2^53
without changing sign and therefore cannot cross or tie that fraction.

The [native call guard](handler_frames.rs) proves the admission test for
every pair of machine-sized counters. For the mathematical sum of native
depth, pending dispatches and one new call, it returns `C stack overflow`
at 200, `error in error handling` at 220 or higher, and admits the call
otherwise. Saturating addition preserves this classification. The
executable guard is shared. The source checker checks the limit constant;
charge ownership and placement in the interpreter are adapter contracts
exercised by the tests in the closing section.

The [library heap entry and exit kernels](handler_frames.rs) share
their executable bodies with `enter_library_heap` and `leave_library_heap`
in the VM. Placement around both successful and failed dispatch is an
adapter contract, exercised by `library-protected-close-depth.lua`.
Verus checks that an active runner admits
nested entry only at a matching protected depth, that rejection leaves
the marker unchanged, and that exit restores the saved marker and returns
the original outcome. The nested proof treats the guest result as arbitrary.
It assumes the interpreter depth and closure checks have already passed
and does not bound physical stack use or prove guest execution.

The [protected activation model](handler_frames.rs) checks the order
of frame identities restored for an error handler and recovery of the
protected caller prefix after nested attempts. The retry composition
places all children of a failed handler above that handler and preserves
the earlier failure block below it. Mixed traces containing
a rendered-only position and the emergency stack-overflow route stay
unchanged. The runtime and proof call `restore_exposed` for admission and
restoration order; materialization, rooting and row publication are adapter
contracts.
A failed call to a non-callable value materializes any extra arguments
and truncates the register row to the actual argument end.
The proof assumes valid argument bounds and register contents. It does
not execute the close callbacks.

The model also verifies that a finalizer batch starts with
an empty failure trace, insertion point and overflow site, then restores
all three for arbitrary callback writes. The executable `take_failure` and
`restore_failure` implement the two transfers. `isolated_finalizer` in
`debug-options.lua` exercises their placement around the batch. The
projection assumes a valid snapshot and rooted live slots.
It does not prove capture completeness, GC reachability, or the
availability of every failed activation during overflow.

The [protected frame model](fragments/protected.rs) distinguishes
fresh synchronous requests from parked handlers on a resumed thread.
A resume adds one level to the caller's current native depth. Returning
through old handlers cannot reduce that floor. On failure, a message
handler sees the failing depth before recovery returns to the floor.
A pending close then enters one native level. A named heap dispatch
consumes a level in both synchronous and resumed execution.
`native_trace_owners` composes these transitions over any admitted
trace. Charge-eligible records are ordered by the activation stack.
Parked records form a prefix and each remaining record owns one native
level. Returning through the top paid record repays that record alone.
Coroutine recovery parks all existing records before starting a recovery
close or discarding a failed suffix. Protected admission uses the sum of
native depth and pending direct dispatches. At level 200 the protected
target is skipped. Levels 201 through 219 admit protected targets and
level 220 exhausts the reserve. The heap interpreter may still install
an overflow record if it has room and either a message handler or a
yieldable boundary. That record owns one level until synchronous
recovery catches it. Coroutine recovery parks the record at the floor
before removing it. Forwarding consumes no charge, and the separate
full-stack path releases its temporary charge before returning.
The direct path allows a handler-only charge at level 200 and repays it
after the handler path returns. The admission, repayment, and target
selection kernels are shared. The tests in the closing section exercise
where runtime wrappers call them. The model projects handler selection and
depth, while the separate retry proof checks the installed handler path.
Synchronous recovery clears each
charged Lua dispatch above the catching protection and preserves the
earlier owners. The handler's normal-close supplement counts only closes
whose frames lack a dispatch charge. Yield and unhandled failure restore
the outer native depth before publishing stored frames.

`protected_reentry_after_yield` in [transitions.rs](transitions.rs) composes
the synchronous runner's shared entry and exit kernels with suspension,
resume guard installation, the resume level, and a second synchronous
entry. The parked stack and resume arguments survive the yield. The
resumed guard count includes every parked protection. The second
synchronous entry adds the guard count of its supplied frames and only
their charge-eligible native levels. Both exits restore the caller's
native depth and guard scope, even with arbitrary counter values at
the end of dispatch. The proof assumes that counter arithmetic fits
and takes the suspended, reentry and post-dispatch stacks as inputs.
It leaves callback execution, host continuation routing and debug-row
cleanup to the runtime. The C differential in `boundaries.c` checks
successful and failing protected reentry in the message handler after a
C metamethod yields, including the native depth before, inside and after
reentry and the error seen by the closer.

Direct interpreter dispatches use a separate counter. The admission
guard for both direct and named heap dispatches uses the sum of that
counter and the base depth. A protected call or coroutine materializes
the direct counter into its base depth and restores both caller fields
after completion. An error closer temporarily hides direct dispatches
that have already unwound. The counter transfer and recovery scan are
shared; using them around the correct calls is an adapter contract. The
projection assumes nested calls balance their own accounting.

When a deep synchronous call fails after returning from the protected
heap runner, the handler sees the caller's direct counter plus the
remaining named Lua dispatches and charged `pairs` activations.
Protected calls made by the handler can use the native overflow reserve.
The heap overflow reserve still handles its
original eligible case. Other failures enter the projected handler path
only when a heap marker contributed a level. The caller's original
direct counter is restored before the close fold starts. Marker validity
comes from the native-owner trace and nested handler execution is
abstracted by the model.

A C continuation can append frames from a synchronous call that has
already discharged its native levels. Its yield carries no callback
target, so the resume exits before any of those frames can return.
The next resume starts with the caller's new floor and all saved
records parked. The checker follows the worker request, C yield
handoff, stack append and resume restoration. The trace assumes
valid activation order and that nested invocations restore their
projected native accounting, or take the separately checked host
recovery path. This is a logical native-depth invariant.
`resumed-protection.lua` compares depth limits before and after yields,
handler and close calls, and resumers with different active depths.

Yieldable C protection can carry an absolute error-handler ordinal
alongside its continuation handle. A valid ordinal in a shared prefix
retains the cell identity across suspension. Activation roots the cell,
the suspended visitor reads it, and recovery reads its current value.
A request without a usable shared cell retains the copied handler.
This projection checks packet width and identity selection and takes
decoded values, stable cell identities and callback execution as inputs.

When ordinary Lua `xpcall` recovery starts, the runtime keeps the
original handler slot rooted and reads it again before each attempt.
The debug library can replace that function between attempts.
`protected-status.lua` checks this with nested calls, suspended
threads and forced collections. The retry proof takes callback replies
as inputs. Selection of the live slot is covered by the tests.

The [frame lookup proof](frame_lookup.rs) relates Lua's reversed levels
to one-based C frame tokens, including a nested invocation with a changed
stack depth. It checks the index returned by `lua_getinfo` under the C int
depth bound while the activation remains live. Traceback lookup accounts
for the optional bottom host frame, a reversed block of failed frames
and the remaining live frames. Each step of the renderer is in bounds
and advances, including the skip from the first ten to the final eleven
frames. The full loop projection proves the count and order of all rows
for any starting level, including one beyond the stack. The insertion
position, source metadata and collected stack
contents are inputs. The proof does not establish frame identity after
a return and subsequent stack reuse. Lua fixtures exercise both sides
of the 22-row threshold on suspended threads.

For the exposed top frame, `exposed_local` converts only positive
in-range local ordinals to zero-based positions. `access_exposed`
proves that failed lookups preserve the whole row, reads push exactly
the selected representation, and successful writes consume the top
replacement while leaving every other surviving slot unchanged.
For frame tokens, `exposed_request` combines the level lookup and the
slot operation. Only the current top token can take this branch, outside
hooks and with a current, visible or applicable failed Lua frame. The
index helper is shared. The checker pins the dispatch through the
direct reply. The proof assumes the supplied frame flags and capacity
to push. It stops before delegated lookups and function-name queries.

The host hook model in the same file proves synchronization after
an API request for independent frame slots. Changed API values take priority,
otherwise changes through debugger locals propagate back to the API.
The common prefix agrees, any suffix outside the shorter view stays
unchanged and a second synchronization preserves the result. The
checker guards the runtime capture and synchronization excerpt and
the request boundary. Representation identities are inputs. This
does not prove alias freedom or ownership of external strings.

The [debug option validator](info_options.rs) accepts exactly the
Lua 5.5 `debug.getinfo` flags through the first NUL and proves the
accepted extent is unique. The runtime shares its executable
loop. The checker guards validation order. The options type and a leading
`>` are checked before frame lookup. An unknown flag is rejected only
for a live frame or function. `tests/lua/debug-options.lua` compares
error argument positions, invalid bytes and index narrowing against C.

The debug declaration scan stops at the first local starting after
the requested PC. `active_prefix` proves that cutoff and preserves
every preceding record without assuming sorted debug metadata.
`inactive_name` then selects the requested live name at PC zero.
Running register frames use the same cutoff before materialization
and slot selection. The source checker pins the shared iterator
in the debugger, closer, symbol and suspended-frame paths.

[The debug index unit](debug_indices.rs) verifies the runtime narrowing
of any Lua integer to the signed low 32 bits before stack lookup.
The bit-vector proof distinguishes negative vararg positions from
positive local, upvalue and userdata indices. The checker guards these
conversion sites and the stack levels for getinfo, getlocal and
setlocal. This assumes Lua's 32-bit C int conversion on supported hosts.
The conversion proof does not establish which stack frame is active.

For a selected register frame the materialization model filters the
debug entries at the current PC, pairs them in order with register
addresses and extends them with temporary labels. It derives the
visible count as the larger of the active count and the temporary
limit, capped by the number of registers. Lookup after narrowing
selects the corresponding register for a positive visible index or
the corresponding extra slot for an in-range negative index. Zero
and out-of-range positions select none. Varargs are supplied after
visibility filtering. The checker guards the materialization and
access code. String decoding and mutation of shared cells are outside
this projection.

A hidden-vararg callee moves its function and fixed arguments past
the extras. Beyond the caller's ordinary slots, `hidden_offset` and
`relocated_slot` prove the split into original function, cleared
parameters and extras, including the upper cutoff. `relocated_alias`
shows that a positive position in the extra region and the matching
negative callee position resolve to the same slot. `caller_alias`
computes the caller boundary from active declarations and registers
after choosing the active or saved stack. With adjacent linked levels,
it proves that ordinary lookup misses, while the relocated suffix
selects exactly the negative callee address. `write_caller_extra`
shows that a positive write changes only that address. This assumes
the supplied register limit, fixed count and prefix identities. The Rust implementation
materializes the discarded prefix only on a write and traces its edited
values for active and suspended stacks. The vararg-replace fixture
checks edits in both directions across collection and resumption.

At level zero in the debug library's own thread, the argument view
includes the explicit thread when present. The checked `temporary`
helper and `current` model prove that reads reach all original argument
slots while writes see at most the optional thread, level, position
and replacement. The call's own temporary slots expire on return.
The host API bypasses this library-specific view. Suspended host
callbacks use their actual API stack.

The `resolve` projection selects the current or saved register stack,
checks the signed level against its depth, counts from the top, and
filters extra slots by the prototype's hidden-vararg bit. It composes
this with materialization and position selection. A missing frame and
a missing local remain distinct. Under the valid-address condition,
`replace` updates exactly the selected heap cell. Other addresses are
unchanged and every alias sees the replacement. An integration case
mutates a suspended coroutine's parameter and vararg, checks a closure
that captured the parameter, and resumes the coroutine. This assumes
the two frame sequences and their saved PCs are supplied correctly.

The validation model verifies error precedence after projecting the
integer conversions. getlocal checks the position first and accepts a
function instead of a level. setlocal checks both integers in argument
order and validates the stack level before rejecting a missing
replacement. Argument numbers account for an explicit thread. String
formatting remains covered by Lua differential cases.

The checked `upvalue_replacement` helper requires a third argument
and selects the actual top of the stack, even with additional
arguments. The `setup` model verifies the order of the missing-value,
integer and function checks, followed by signed index selection.
Given valid closure addresses, the selected cell receives the last
argument and every other address stays unchanged. Absent upvalues
and argument errors preserve the heap. Upvalue name lookup and
closure resolution remain outside this projection.

[Active upvalue joins](fragments/debug_join.rs) resolve the source
address before changing the destination, including a join within one
closure. Other owner rows stay intact. An existing frame observes the
joined cell, while a distinct lexical shadow retains its own address.
This assumes valid owner and cell indices and a consistent initial
override table. The checked `direct_captures` selector keeps direct
captures for unowned frames. Owned frames trace the canonical closure
instead. Given its current capture list, a detached address absent
from that list contributes a root only through an independent binding.
Source checks guard the lexical override and owner-root paths. The
model does not establish owner assignment or heap graph traversal.
Integration cases cover assignments whose right side joins the target,
nested captures, suspended calls, main environments and collection
of former values kept only in a weak table. The `join_then_setup`
composition checks that a subsequent write via the joined destination
updates exactly the source address, even when both indices are in one
closure. A distinct original destination cell remains unchanged.

### Repeated upvalue joins and owner reuse

[joined.rs](joined.rs) compares frame snapshots with a canonical map
from function identity to cell identities. A sparse override must
match its owner's current row. Each active or suspended frame must
resolve that same row. A join reads the original source cell before
replacing the destination, including for two indices of one closure.
The proof preserves this relation over arbitrary finite traces of
joins, frame entry and removal, and recycling after the last frame
has gone. Reuse clears the previous override even if the new function
has different arity. This assumes a complete live-frame inventory and
correct root discovery. It models identity, not the payload of a cell
or the concrete collector.

The checked `live_upvalues` body projects the Rust hash map onto this
same resolution function. The projection maps each shared cell to its
allocation identity. An empty map, an ownerless frame and a missing
owner entry all retain the original sequence. A present row selects
the current sequence even when it is empty. Source checks also pin
the register operand used at the four indexed access sites. The
projection assumes valid shared cell identities and hash-map invariants.

The publication proof relates the concrete hash map insertion and
removal to the model's override updates. Given checked indices, the
source identity at the destination and preservation of the remaining
cells, the proof connects the new row to the canonical heap and all
existing frames. The checker guards the backend write and its
publication order. Resolving names, compiling lexical frames and
copy-on-write allocation still supply the row premises.

### Line iterator capacity

[line_fields.rs](line_fields.rs) checks every signed 32-bit generator
count after C integer conversion. Nonpositive counts select a default
line. The control argument, formats, results, private function position
and minimum stack reserve must fit the absolute Lua stack limit. This
absolute bound precedes two Linux host reservations. The composition
in [host_stack.rs](host_stack.rs) includes the recorded caller prefix.
It checks both requests under arbitrary allocator outcomes, assuming the
client reports the requested capacity on growth and retains the old
capacity on rejection. The check does not prove the recorded prefix
accounts for every intervening Lua activation. The C fixture denies each
growth separately on a fresh coroutine and checks the input position.
A missing format becomes nil and fails only when read. The host test
checks the consumed byte and subsequent EOF independently.

### Main thread accounting

[host_switch.rs](host_switch.rs) proves the checked `test_count`
method returns the cardinality of the state keys together with thread
zero. Removing the one main slot from that total gives the number of
distinct child keys, including when a direct resume or reset has already
inserted the main record. The proof assumes a valid state map with fewer
than `usize::MAX` entries. The checked `has_thread`
method tests membership in the same union. For any iteration order of
stack overrides, `inventory` derives the child count and per-row
presence flags required by the [host stack census](host_stack.rs).
Uniqueness of override keys and byte limits remain census preconditions.
The string loop shortcut still rejects every nonempty state map.

In the LP64 C fixture `main_thread_counts`, a first empty call adds
64 bytes of saved call information. A reset reduces the stack by
304 bytes on either a fresh or a previously resumed thread. Repeated
resets preserve the total. The child case also checks its own 936-byte
initial charge.

### Coroutine debug state handoff

[host_switch.rs](host_switch.rs) checks the bodies of `enter`, `switch`
and `leave`. It projects the remaining debug fields to an opaque payload
and the default debug state to token zero with a clear parked flag.
The checker guards the default derivation and normalizes the tuple
destructuring and the default expression. Three `mem::replace` calls
are checked via a generic swap returning the displaced value.
Switching to a distinct child
publishes the caller and its current yield barrier, loads the child's
parked row or default and removes that row. After a child call or a
reentrant edit of the caller, the original thread and its old flag are
restored while the edit survives. Direct entry on the same thread keeps
the active payload. The round trips assume a valid hash map with no
parked row for the active caller and no edits outside the selected row.
The checked `is_yieldable` predicate tests whether the main base has
been initialized, whether the current frame permits yielding, and which
barrier a non-current caller parked. `query_parent` composes that lookup
with entry and return for any caller and child depths. The child cannot
change the answer by changing its own depth. `query_direct` establishes
that a direct resume consults the active depth instead of a prior parked
flag. The incoming depth and callback yield policy remain inputs.
The `parked_caller_yield` fixture reenters a parked caller with a plain
C call, installs a count hook and checks both thread barriers, the hook
identity and its period after normal and failed returns.

### Host coroutine status

[host_status.rs](host_status.rs) checks the body of `host_lua_status`
against the decision order in Lua 5.5.1's `auxstatus`. The current
thread takes precedence over yield and failure. For a healthy peer,
a live activation takes precedence over a pending entry or nonempty
public stack. The projection uses only the presence of these values,
assuming the state, debug frame and public stack maps are current.
The proof does not establish that every host operation maintains them.

### Reentrant API calls between threads

[host_threads.rs](host_threads.rs) models the value-stack exchanges in
`host_run`. A direct call moves the caller's visible values into its
thread row. A child can reenter the parent and replace these values.
The model follows both transfers, including the saved backing row, and
allows arbitrary result and error contents. It uses distinct thread IDs
and projects missing rows to empty vectors. The checker pins both
exchange sites. The model assumes normal transport and completed swaps.
The parked-frame projection follows the status and upvalue identities
through a nested return with either a borrowed or a fresh target. It
assumes the active caller has no parked row. Shared cells are modeled
by address, including aliased positions. A separate marker projection
checks restoration of both absent and present saved rows. These models
do not establish validity of the markers, Rust borrow lifetimes, hook
delivery or rooting. C differential tests exercise these stack edits,
collection, the error return, and updates to a parent's captured cell.

## Indexed assignment conflicts

For fixed result lists, `fixed_value` uses the source-linked
`adjusted_arity` kernel. Up to 254 destinations,
the one-based count fits the CALL or VARARG operand, including a
discarded suffix. `commit_suffix` checks arbitrary aliases and a possible
interrupted reverse store loop. For any selected destination the first
matching index in the completed suffix wins, or its original value
survives. The model assumes evaluated scalar prefixes, tail results
and resolved targets. It treats nil as zero and excludes callback
writes to other locations. The [statement kernel](#statement-lowering)
emits the store loops and nil fill. The regression fixture covers mutable earlier results,
weak collection, parenthesized calls and failing setters.

`edited_store` projects one setter edit onto any adjusted RHS slot.
The copied argument of the current setter is unaffected. Only an earlier
index can still observe the change. Guards check the register view for SET
instructions. This model assumes a resolved slot number. Arbitrary
debugger layouts and the ordering of complex expression temporaries are
outside the proof.

`integer_key` checks the exact signed range and index used by SETI and
GETI. A guard checks the key selection of constructors.
The proof takes the already-folded integer as input. A regression retains
a separate temporary for a numerically equal floating-point key.

`direct_suffix` checks that a chain of logical key operands can reuse
its final register exactly when every preceding known predicate selects
its right operand. Unknown predicates conservatively stop the optimization.
The proof assumes the truth classification of each pure prefix. The
expression kernel uses the classifier. Regression cases inspect
the emitted stores and check that changing a live key can release its
old value before a collection.

[The assignment model](assignment.rs) verifies the compiler helper
`rewrite_conflict` for the four overlapping register and upvalue cases.
Different upvalues that alias one cell do not conflict. The helper redirects
the table register, key register or both and leaves constant operands
untouched. An upvalue conflict redirects the table to a saved register
while preserving its string key. A loop model derives that
all affected earlier targets share one temporary and request a copy
exactly when some operand conflicts. The [statement
kernel](#statement-lowering) proves the compiler iteration and emission.

The `issue` model uses the checked `frame_size` helper and ABC encoder.
It handles no-copy, register or operand overflow, and a single emitted
MOVE or GETUPVAL. It derives operand positions, frame growth and the
next temporary index. Given valid source indices and storage for the
reserved temporary, `save` decodes that word and proves the temporary
contains the pre-assignment value and other registers are unchanged.
This models successful frame allocation and the capture view available
at instruction time. Later guest code and hooks remain separate.

The metadata handoff in `host_threads.rs` distinguishes absent records
from empty ones. It models the close list and the parked pair of status
and upvalue identities independently. On entry the active caller has
no parked record. The child borrows its own record exactly when present.
Assuming nested requests preserve the set of parked keys, the caller's
record exists at return and the original key set is restored, including
the case where a previously active ancestor is borrowed. Frame contents
may change. Close lists follow a different rule. The child's list is
published unconditionally and the saved caller entry is restored with
its original presence. These are map transition properties. They do
not establish the validity of individual markers or the effects of
closing a resource.

### Failed Lua register frames on the C API stack

`failed_local` connects an in-range debugger request on the newest failed
Lua activation to loading, synchronization and tail clearing. A subsequent
read after collection observes the selected identity appended for a read,
or the replacement consumed and applied to a surviving slot for a write.
The proof assumes a stable frame, distinct register cells, no intervening
callback and capacity to append on a read.

`failed_slots.rs` proves by induction over the exposed prefix that loading
and committing an unedited row preserves every register and the next API
view. For an arbitrary subsequent stack length, changed or newly exposed
slots are imported, unchanged positions observe writes through open
upvalues, and the overlapping API storage is cleared to nil. Registers
and error values outside the overlap are preserved. The model uses
distinct register cells and opaque representation identities, including
float bits and byte owners. It assumes the same failed frame when a
previous image is available. It models the two snapshots at the API
boundary and does not establish an ordering of intermediate writes that
leave identical snapshots or prove allocator liveness.

The executable projections `load_slots`, `commit_slots` and `clear_tail`
implement these three row transitions on mutable vectors of identity
tokens. The commit starts from the current registers and accepts any
previous image, including an empty one. This permits intervening writes
through live aliases. The source checker anchors the load and commit
loops, comparator and request boundaries. The C fixture `captured_error_slots` checks writes
through the exposed stack, a closure on a second thread, a protected
call on the failed thread itself, and direct `lua_setupvalue` before GC.

When GC visits a failed Lua thread at the atomic phase, it clears the
register suffix beyond the last committed API top. This preserves the
visible row and is idempotent. For any non-nil token, `committed_roots`
shows that the cleared registers, API slots and saved error together
contain the token exactly when it appears in the visible row or is a
retained memory error. Clearing also preserves the error selected at
close. `bitmap.rs` reasons about the resulting
thread snapshot. A closure already scanned separately may keep a
previous value marked for the current collection.

The error ownership proofs cover successful exposure by `lua_resume`
and ordinary stack edits before close. The first exposed top returns
the raised object. Memory failures retain their original object.
Ordinary failures use the current visible top, falling back to the
failed function when available on an empty stack. Clearing the dead
suffix after commit leaves no copy of a popped non-nil error in these
three locations when the edited row and surviving aliases no longer
contain it. This excludes independent references from other roots.
`truncated_error_slots`, `replaced_failure` and `close_exposed_register`
check weak references, GC timing and the Lua-facing close result.

The C `lua_xmove` request names both threads. On a valid cross-thread
move it appends the visible source suffix in one request. The source
and destination refer to API rows, excluding private stack prefixes.
The model in `host_stack.rs` uses the checked subtraction from
`transfer_prefix`, checks no-op and refusal branches, and proves ordered
delivery, conservation, reversibility and preservation of unrelated
rows. The executable `move_values` projection models the suffix drain
with a vector split and append. A new destination can still hold the
entry function separately. An unsuccessful reservation may materialize
that function at the bottom of its row but leaves both visible rows
unchanged. Identity tokens stand for values and the reservation result
is supplied by the caller. The model also proves that restoring a parked caller gives the same
visible stacks when the caller is the source, destination or neither.
It assumes distinct valid identities for a real move, an initial backing
row for each thread (empty if absent), successful reservation and normal
vector operations. The wire and Rust request bodies are source-checked.
Transport interruption, C stack capacity and reentrant debug callbacks
are outside this proof. The C fixtures exercise both parked callers and
failed register frames with open upvalues.

For two distinct failed register frames, `transfer_and_collect` in
`failed_slots.rs` composes draining, appending, synchronization and
atomic clearing. It reconstructs both visible rows and verifies the
contents of every new destination register and every cleared source
cell. `transfer_roots` shows that, when both failed threads remain
reachable, the two rows together preserve exactly the same non-nil
identities, including any retained memory errors. This assumes disjoint
register banks with no intervening guest code.
The `move_and_collect` projection calls the executable load, commit
and clear loops around a vector split and append. Its four resulting
vectors refine the two abstract states after collection.
For a nonempty move, `close_after_move` checks the source fallback
when all its visible slots move, and the destination's new top. A
memory failure in either frame keeps its original object. `move_back`
shows that transferring the suffix back restores both visible rows
and both choices of close error even with a collection after each
transfer. The statement permits unused registers to remain cleared.
The executable projection `round_trip` performs both transfers, probes
the error choice on each side before and after the inverse, and checks
all four results against those theorems. The probes read the exposed
register overlay or spill without executing a closer. The C fixture
`move_back_errors` compares table and function identities when closing
after either one or both moves, collecting at each step.

### Errors during ordinary scope unwinding

The `unwind_trace` model in [finalization.rs](finalization.rs) calls
the checked argument constructor at each step. It takes live values
in registration order and a sequence of callback reports in dispatch
order. A successful callback preserves the pending object. A failure
replaces it, including when the new error is nil. The `last_failure`
lemma characterizes the carried error for every prefix and the initial
error when every callback succeeded. The source checker tracks the
reverse traversal and restoration of the pending value.

For thread reset, `base_trace` first selects the peer prefix when present,
even if empty, or the editable row otherwise. An absent row is modeled
as empty. The executable projection of `take_base_closers` preserves the
order and multiplicity of valid one-based indices and skips zero and
out-of-range indices. Its result feeds `unwind_trace` with the error left
after the activation frames close. The checker pins selection, root
publication before row removal and dispatch after the activation loop.

This is a projection of completed unwinds. It takes any handler effects
as part of the supplied error reports and assumes stable error identity
between calls. It excludes process exit, deferred frames and suspension.
It does not establish the behavior of the handler or the GC roots.

### Native callback handles

[host_callbacks.c](host_callbacks.c) uses the same catalog lookup,
publication and address resolution as the client. Its two-entry inline
array exercises a stack relocation, parent and child views, and two
growths. Each growth can fail once before retry. The allocator model
preserves old entries on successful moves and the original allocation
on refusal. This harness checks handle stability and publication
under those assumptions. The separate allocator tests use the full
40-entry inline array and the actual Lua allocator interface.

### Gregorian calendar arithmetic

The Verus job runs Z3 on [calendar.smt2](calendar.smt2). Twenty
counterexample queries model the integer calculations in
[os.rs](../src/os.rs). They establish the January epoch, leap rule,
400-year shift, the year estimate and its one-step correction for signed
64-bit timestamps. The month loop preserves a positive remaining day
and terminates within the twelve entries. Its independent month offsets
use a closed form with a February correction. The constructor checks
include signed month carry, out-of-range days and clock fields, and
intermediate arithmetic bounds for accepted input fields.

The ISO query compares the Thursday rule with the Monday of the week
containing January 4, assuming a valid ordinal in a Gregorian year.
The additional queries check field admission after the year and month
offsets, unique year and month selection, the signed year limits, and
recomposition of the timestamp from the calendar and clock fields.
They also check the first Sunday and Monday rules for week numbers,
the 53-week ISO year criterion, the 12-hour clock, signed narrowing
for GNU display and the two-digit year residue. The model does not cover platform formatting, callback behavior or the
Rust compiler. The formulas are a manual projection. The source checker
compares the reviewed year, month, timestamp and week arithmetic with
the corresponding Rust excerpts stored as SMT comments. Unit tests
independently exercise the Rust implementation across a 400-year
cycle spanning year zero and at shifted month boundaries.

### Finalizer reservation arithmetic

The Verus job also runs Z3 on [finalizer_reservation.smt2](finalizer_reservation.smt2).
Four counterexample queries check the spare-frame count and allocation
outcomes, preservation of live slots and callback storage across shrink,
the 40-slot acceptance boundary and refusal path, and recovery after one
more sweep with successful allocations. Inputs range over LP64 frame
counts with 64 bytes per record fitting in a signed pointer difference,
and stacks of 21 through 1,000,000 slots. Retry assumes the same active
prefix, top and frame limit. These arithmetic results assume an acyclic
list with the modeled sweep count and a realloc that preserves the live
prefix on success and the old block on failure. They do not establish
those pointer properties or execution of the finalizers themselves.

The first query includes the induction step for any finite sequence of
reservation attempts at fixed depth, top and limit. The new counts satisfy
the same input bounds for every choice of allocator outcomes. A nonempty
spare list stays nonempty. While it has more than two entries it strictly
decreases, and after a partial success at most one new frame is needed on
the next successful attempt. This does not imply eventual allocation.

### Automatic allocation checkpoints

[userdata_gc.rs](userdata_gc.rs) connects the C allocation retry,
userdata publication and automatic collector gate. The allocation
model advances the handle only after the client obtains storage.
The worker appends the published value before charging the bounded
user-value layout. Stopped collection, finalization and a missing
channel skip the automatic charge. When the collector is due,
`automatic_checkpoint` presents the full live stack, including the
new userdata, to the step and restores the old root prefix and GC top.
The proof assumes those roots are honored by the collector.

The automatic reservation uses the negative top to distinguish it
from explicit C collection. A valid deferred reply retains any
capacity already acquired and preserves the pending finalizer batch.
An invalid reply leaves the reservation ledger unchanged and defers
the same batch. The source checker pins insertion of deferred
finalizers into the root queue. Allocation success and transport
completion are required for finalizer progress.

The release projection distinguishes a rejected publication, which
unlinks the client block directly, from a completed worker sweep.
The worker removes the live mapping before queuing its wire handle.
At request completion the client unlinks the block and passes the
original base and size to its allocator exactly once. This assumes
one live record per handle, correct sweep eligibility after
finalization and resurrection, and successful delivery of the
release message. It does not verify allocator internals or recovery
from an interrupted connection. The guest parser descriptor shrink
also invokes the delivery code after an emergency sweep and before its
second allocator acknowledgement. The loader matrix checks that path
against the pinned reference with separately reclaimed userdata and table
objects. The table case checks release of a registered identity before the
retry. This check is differential and does not extend the userdata theorem.
The initial guest text lexer buffer uses the same delivery path between
its two allocation attempts. The C ABI comparison checks refusal of
both requests before the second reader call and compares the finalizer
trace with Lua 5.5.1. The reply harness covers the lexer's identity and
eight-byte capacity payload. The C loader matrix compares identifier
growth, including a refusal before the next refill and emergency
reclamation before the retry. It tests both C and guest loads with a
contiguous input or a reader. This comparison exercises reallocations
from 32 to 48, 72 and 108 bytes and release at the parser boundary.

The C ABI allocation fixture also exercises a fixed-arity Lua entry
with a C call hook. The hook replaces the only reference to one userdata
through a stack index or a debug local, then collects before returning.
The old userdata finalizes in the hook, and the updated slot stays live
through result publication. The fixture checks this for source and
binary prototypes. It covers editable argument roots at this boundary,
while physical stale stack cells remain a separate compatibility gap.
The `hook_window` ABI fixture places a distinct popped userdata at the
same inactive offset on each of two threads. The selected thread's
fixed-arity call hook makes that slot a root until the hook returns.
Collection during the hook finalizes the other thread's userdata.
Editing the exposed slot to nil allows both to finalize during the
hook. The fixture compares the full traces at direct protected call
and initial resume for source and binary closures. The allocation
refusal rows also cover a protected call from a C callback. They check
the identity of the retained userdata when the base shifts and when a
growth of the API top overwrites the first retired slot. The hook then
forces collection before making an allocation that succeeds immediately,
succeeds on emergency retry, or returns a memory error. These are
differential checks for explicitly retired API windows.

The table checkpoint shares the userdata gate. The default client
receives a negative table identity only when a step is due, installs
the corresponding positive identity before requesting `allocationgc`,
then rechecks the gate with a zero byte charge. With a custom
allocator, nonempty capacity parts must be accepted and committed
before a step. The checker compares both request routes and their
ordering with the implementation.

The ABI string path uses the same `allocationgc` followup after
`lua_pushlstring` or a non-null `lua_pushstring` finishes exporting its
C pointer. The charge is zero for an existing published copy or the
permanent memory-error string. A new ordinary string is charged its
modeled object bytes, with a 40-byte short-string cutoff and saturation
at the machine limit. A field-key push requests no automatic check.
A null C string pushes nil and checks existing debt without a string
export. The copy model covers the first allocation refusal, forgetting
that copy ID before emergency retry, and final refusal with no automatic
followup. The followup rechecks the collector without counting string
bytes twice. The checker pins short-vs-long publication lookup, the
layout calculation, worker hint and client export ordering. It assumes
the published copy remains rooted through the followup and abstracts
pointer validity and allocator outcomes.

For a C closure with upvalues, the worker charges 32 bytes plus 16 per
upvalue and encodes the due hint in the sign of its positive identity.
The client reserves backing storage before sending the closure request,
so exhaustion after allocation retry leaves all upvalues available to
the caller. A protected worker error restores the prior client handler,
releases the still-private reservation once and propagates the error.
A successful request transfers storage to the positive identity before
it can request the checkpoint. Light C functions skip the reservation,
charge and followup. The model assumes a valid positive worker identity
and a completed client release. Worker mutations before a worker error
and malformed wire replies fall outside this projection.

C API concatenation scopes string charges to the request's current VM
depth. Successful operand or result publication can debit fresh string
bytes. The request restores the prior scope before propagating an error
or checking for a step. Positive successful counts check existing debt
even if no new bytes were charged. The model takes string classification,
freshness and publication success from the implementation and does not
account for arbitrary callbacks during concatenation.

The formatted-string path defers the string checkpoint until the C copy
is available and scratch storage and the temporary handler are released.
The variadic wrapper ends its own argument traversal before checkpoint
or OOM. If formatting fails, the protected helper restores the old stack
top. The va-list wrapper returns null and can recheck existing debt
before returning when failure precedes copy startup. After copy startup,
the va-list wrapper suppresses that followup. The variadic wrapper raises
memory error without a followup. The model assumes protected cleanup
completes.

External-string publication charges the 32-byte borrowed or 48-byte
owned wrapper after the value is on the worker stack. The byte span
remains owned by the caller or its disposer. The rejection model calls
an owned disposer once with the original length plus the terminator,
and skips both disposal of borrowed input and the automatic checkpoint.
A host GC restart clears the pause and primes the next allocation
checkpoint, without replacing standalone restart accounting.

For `lua_tolstring` on a number, the worker sends the original
eight-byte representation with the number kind and GC hint. The client
checks the reply tag, saves the original across a copy retry, and
restores the original kind and bits if both C allocation attempts
fail. A successful copy can use the hint only after publication and
requests the same zero-charge followup. A failed upvalue conversion
restores the shared cell. A successful conversion with a collection
reads the current slot again, so a finalizer can replace the string
before the call returns. The checker pins the reply
framing, restoration request and worker slot write, the external
wrapper lifecycle, and restart. The proof assumes valid conversion
targets and completed transport. It does not establish numeric
formatting, pointer lifetime under an arbitrary callback or allocator
progress.

The `newthread` and protected load routes use a zero-charge
checkpoint before allocating a child or opening the parser. The
new-thread projection orders the checkpoint, worker publication,
C wrapper and initial-stack allocation. If the initial stack is
refused, it releases the unlinked wrapper while the worker thread
remains rooted on the caller stack. The load records its base after
the checkpoint and before opening its local protection boundary.
The parser anchor makes no further automatic checkpoint, and a
refused anchor cannot reach the first reader. On return, the cleanup
keeps one Lua function or diagnostic at the recorded base. The
proof takes the post-finalizer stack, allocator replies and completed
request exchange as inputs and does not prove the parser or allocator.

### Pattern capture selection

[pattern_capture.rs](pattern_capture.rs) checks the production capture lookup,
count, one-based position and budget helpers. Index zero names the entire
match. Index one also names the match when no explicit capture exists.
Other unavailable indices return no value. A replacement table reads just
one key, even when a later capture is unfinished.

Given a hit with valid bounds and a subject shorter than i64::MAX, the
publication model proves the number of completed capture reads and exact
remaining string budget. If it stops early, the next capture is unfinished
or would exceed that budget. A position past the last byte is valid for
an empty match and costs no string bytes. The source guard anchors the
result loop and the two offsets published first by `find`. The model
assumes successful value allocation. Matching, backtracking, template
parsing, GC and host allocation failures remain separate obligations.

For standalone `string.gsub`, the result-slot helper selects argument
zero exactly when the substitution discards its buffer. The source
guard checks that this branch loads the current argument slot after
the last callback. Matching still uses the retained subject bytes and
the original replacement kind. The model takes the discard state as
input and does not prove callback execution or the GC roots. The
standalone dispatch resumes a pending match with its saved span, cursor
and work budget. The source checks identify its participation in the
debug row ledger and native-depth recovery. End-to-end differential
tests exercise nested replacements and rooting of editable slots. A
refinement proof for the full substitution activation remains open.

Standalone `ipairsaux` uses the same native level accounting as
`pairs` for a parked lookup. The transition unit models the charge,
repayment and stack position of the parked frame. It treats the saved
root mark and editable operand row as opaque. The [iterator return
unit](iterator_return.rs) composes the shared first-result read with
the prefix selection and result shaping used by both iterator paths.
An enabled return hook keeps all editable arguments below the index
and reply. An empty return or a nil first value produces exactly one
nil and keeps the live index as a separate temporary when return slots
are enabled. Any other first value, including false, returns exactly
the live index and that value. The proof takes the live index, callback
results, live slot count and hook flag as inputs. The differential tests
check the protected callable path with an edited index, empty results
and discarded extra results. They also
check exhaustion, callback names, edited result indices and
collection of discarded operands. The late-hook test enables the hook
inside the lookup and checks the transfer offsets and collection of an
overwritten long argument in direct and substitution-nested calls.
A separate mixed callback case checks recovery and close order through
96 callbacks. These tests
cover source and stripped bytecode. They leave full refinement of
native callback effects open.

The source-name cache uses the low 32 address bits as its key.
`host_entries::label_row` checks the remainder and bounds of the row
for every such key. `cache_label` checks a long label against both
slots in the selected row. It returns the first live matching owner and
leaves the row unchanged on a hit. A miss moves the first slot into the
second, installs the fresh owner and preserves all other rows.
`label_eviction` proves a second-slot hit leaves the older owner next
for eviction, and a dead first slot does not hide a live second slot.
`probe_label` runs the verified NUL scan and selects the original
or truncated short string without accessing the cache. For a long
label it compares the exact visible prefix with each candidate using
`label_equal`, then applies the same pair transition as `cache_label`.
Each slot's comparison token describes equality for this lookup only.
The proof takes the low address bits, sampled weak liveness, slot bytes
and owner identities as inputs. The source checker pins the weak
upgrades, NUL-prefix call and replacement order.
`short_span` proves valid slice bounds for the three chunk identifier
forms. It chooses at most 59 literal bytes, a full path or its last
56 bytes with a leading ellipsis, or the first line up to 45 bytes.
The wrapper and any ellipsis fit the 59-byte payload of a 60-byte
buffer. The source check pins the rendering and subsequent NUL scan.
Binary chunk tests include a zero before the retained path suffix.

For `debug.getinfo` the full source uses a fresh long string on each
Lua publication. The temporary table used by C `lua_getinfo` borrows
the source of an interpreted closure instead. The `short_src` field
uses a stack buffer and the same two-slot cache as load labels for
lengths over 40. Addresses and collisions are implementation-dependent,
so reuse across call depths is not guaranteed. The regression compares
the identities of retained full source strings at lengths 40 through 257.
Lua getters and setters for locals and upvalues use the same cache
after resolving the function or stack frame and the retained identifier
owner. Only the returned name is converted to a C string. C debug
requests bypass publication. When a materialized local contains a Unicode replacement character,
`register_name` checks the active bytecode name or call-hook parameter
against its text projection before publishing the original bytes.
`debug_indices::register_name` composes the active declaration
scan with materialization, preserving the same slot and optional name
even when earlier declarations lack names. `entry_parameter` checks
the call hook's one-based transfer interval and optional vararg slot.
The source guard keeps both paths and the UTF-8 projection check together.
For a long callee name, the caller's lexical table or bytecode
metadata supplies the owner. Fields, methods and globals in bytecode
use constant entries. The source check pins this lookup and publication
after `short_src`. The proof assumes the name kind was inferred correctly.
`publish_name` models the bytecode path for a long name. It selects
the first matching owner among constants for field-like calls or in
the name list after the optional long source for lexical calls.
An unresolved name leaves the cache untouched. `repeat_name` proves
that the next lookup in the same row keeps the result identity if
the relevant handles stay live and no intervening access changes it.
For materialized frames the owner lookup
uses the name bytes, so distinct entries with identical bytes in
handcrafted chunks may select the same owner. The ownership projection
does not prove frame materialization or arbitrary byte decoding.
`prototype-count.lua` retains the original argument and both functions
to distinguish the initial copy from a cache hit.

The guest string census and host lifetime pass share
`Lua::visit_frame_values`. The pass reads current root slots and extras,
saved threads, bytecode and source upvalues, native captures and the
pending error. It uses the same short-content and long-owner sets as
prototype and table accounting. The source check pins that walk and
the charge sites. The per-occurrence proofs assume the supplied
sequence. They do not prove that every live temporary is materialized
or that a register dies at the same point as in the C interpreter.
`frame-string-count.lua` covers growth and last-reference release for
one lexical string with two aliases at 40, 41, 64 and 257 bytes.

`charge_frames` in `guest_layout.rs` accepts the string history after
table accounting and an arbitrary external owner set. It filters fixed
strings and non-string slots, preserves external owners and derives the
difference in census costs for the whole projected frame stream.
`frame_alias_charge` gives the exact first charge and a zero second
charge even with a prior table alias or an external owner. The input
still assumes the frame walk supplies the right values and fixed flags.
`alias-string-count.lua` checks aliased varargs and the transition from
shared table and local storage to a local reference and then no owner.

The diagnostic stack interpreter records the outcome of message-handler
retries across a protected call and restores the previous outcome on
return. The Kani harness `api_failure_status_depends_on_own_handler`
checks the status mapping for all combinations of installed handler,
retry outcome and memory-message flag. Nested invocations and repeated
allocation failures during table stores are executable tests. The mapping
alone does not establish which handler ran or whether the guest string
has the same identity as the reference allocator's message.


### Virtual file storage

The Kani harness `workspace_replacement_preserves_other_charges`
checks the runtime charge calculation for arbitrary machine-word sizes
and limits. Growth must fit both limits. A smaller replacement may
reduce usage even after the host lowers a limit below the existing
total. Releasing the new contents leaves exactly the other files'
charge. This assumes the old length is charged once. Handle identity,
the timing of the last drop after unlink or rename, and allocation
failures are outside this arithmetic check. Rust tests exercise the
shared counters and C-host tests compare what open handles read.

### Numeric loop conversion order

`for_conversion_precedence` calls the runtime's `numeric_for_with` with
three arbitrary bytes selecting the five original input classes (table,
integer zero and one, negative floating zero and floating one). The
parser argument is unreachable and a call fails the proof. This lets
Kani check the integer zero-step exception, limit, step and initial
operand priority, and the original failing table's identity without
unwinding the string parser. A Rust test checks the same 125 combinations
through the production wrapper and exercises parsed bounds, fractional
steps and the effect of a string initial value on error priority.
Parsing arbitrary numeric strings is a separate obligation.

### Pattern backreferences

`backreference` selects an earlier capture by its one-based number.
Zero, absent and unfinished references are invalid. A position capture
requests backtracking, including when it is the only capture. A span
selects the exact endpoints to compare. `comparison_range` bounds the
selected slice and its work charge assuming valid capture records.
The source check pins the three dispatch branches. Subject comparison,
the search stack and the creation of the records remain separate.

### Pattern choice stack

`retry_level` computes the depth to restore. `push_choice` and
`resume_choice` show that pending choices use fewer entries than the
active match depth, including after any number of intervening pops.
An optional atom retries once at the parent level and removes its frame.
Other quantifiers may retain the frame at the deeper level. The stack
can reach 200 entries only on entry to the rejected depth 201.
The checker compares both pushes, the depth limit and the retry loop.
This model assumes each optional match consumes one byte, fresh
captures enter one level and every saved flag describes its quantifier.
It does not prove search completeness or the work budget.

### Binary scaling

`scale_schedule` checks that the loop following C integer conversion
and clamping terminates and consumes the exact requested exponent.
Every factor is in the normal binary64 range. A nonfinal downward
step leaves at least 54 bits of downward scaling. Even a product
rounded up to the least normal value will end below the half-unit
threshold for the smallest subnormal. Kani checks that the Rust factor
has the expected biased exponent, zero sign and zero fraction. These
checks assume binary64 multiplication with round-to-nearest, ties-to-even.
The integer rounding oracle and Lua comparisons cover numerical results
separately. Signaling NaN behavior depends on the host platform.

On a normal Lua return below an unprotected C call, `restore_bridge_window`
models the register window before result placement. A fixed-argument
callee contributes its live registers. A hidden-vararg callee
contributes nil for each old fixed argument, the current extra values,
a copy of the callee function, and the live registers in that order.
The copy stops when the caller cells or child values run out, preserving
the original function slot and all cells outside the overlap. The
checker pins the runtime eligibility checks, extra lookup, iterator
order and copy loop. The model assumes distinct register cells and takes
the owner and current register values from the matching CALL and the
returned frame. For a successful return hook, `bridge_hook_edit` checks
that a replacement is visible at the relocated offset, leaves distinct
cells intact and excludes the dispatcher suffix. It assumes the exposed
cell limit. Hook dispatch, failure and tail-call reuse remain open.

The heap-frame root model in `frame.rs` derives a fresh mark from the
current lengths of the slot, vararg, object and host-stack root lanes.
Refreshing an existing frame takes the minimum of each current length
and its previous mark. Every install, refresh and restore preserves
the surrounding caller prefix. A freshly installed frame can release
its entire root suffix while the parked frame exposes the same live
values through a thread trace. The model reads register and closer
cells and the shared vararg list from the same current store, including
aliases. Source checks follow frame creation, activation, refresh,
parking and the collector's active and failed-thread traversal. The
composition assumes the caller prefix survives intervening VM actions
and the parked thread is reachable. It does not prove the collector's
full transitive reachability or model allocation failure.

The mark traversal model composes an ordinary strong path from a seed
to the resumed thread with the outgoing edges supplied by that
thread's trace. It proves that a drained mark pass visits the thread
and every selected value in its parked row. Direct resume roots the
thread before activation. Nested resume appends a child root and can
drop the child suffix while retaining the older resumer root. A live
wrapper reaches its thread through the wrapper's ordinary function
edge. After state publication and removal of the transient resume
root, the parked row is retained through a remaining strong path.
The theorem uses the live trace row after any atomic trimming of the
exposed error stack. It does not retain a parked thread whose last
strong reference has been removed.

With C-host enabled, atomic marking clears shared register cells above the API top only
when first visiting a failed thread whose last activation is an exposed
Lua frame. A stop-before-atomic traversal still traces the untrimmed
row. The model in `frame.rs` follows slot IDs through the clear and the
subsequent trace. Any upvalue alias of a cleared cell reads nil, while
every other cell keeps its value. An object found only in cleared cells
adds no new register edge, and an object already on the mark queue
remains queued. An earlier scan or another strong reference can
therefore retain the object in that cycle. Source checks cover
selection of the exposed activation, API top updates, the shared-cell
write and the transition from pre-atomic traversal to atomic marking.

The synchronous heap hook ledger keeps a stack-depth marker for each
additional debug row. A normal return consumes the matching marker
and row even if a hook disabled itself. A failed return hook leaves
the pair for protected recovery or terminal cleanup. The message
handler still sees the failing rows, then recovery removes only
markers above the protected boundary before entering close methods.
Terminal cleanup preserves the caller's debug row prefix. The source
checks cover Lua, protected-call, dofile and pairs entry, return
dispatch, recovery order and parallel function/site/local push and
pop. The model assumes nested tracked entries increase in heap
depth, callbacks balance any temporary rows they own, and the
separate coroutine or host-base cleanup does not remove tracked
synchronous rows already handled by the ledger. It tracks row
identity rather than values a hook may edit.

The protected-stack marker proof follows named-call charges on concrete
Lua activations. A fresh or ready frame has a clear marker. Admitting
a named call sets its marker and adds one native charge. Accepting
results clears the marker before the frame runs again. A live marker
repays one charge, while replay of an already parked marker leaves
the native floor intact. A ready frame can leave without changing the
count. Synchronous recovery clears and repays only the failed suffix.
Coroutine recovery resets the live depth and leaves the old marker
bits parked. The model assumes unrelated
native calls balance their own charges, and any outstanding
protection or close charge is accounted for separately. Parked
activations precede newly charged activations.

## Collector transitions

`collector_safe` in `verification/reachability.rs` composes the mark, sweep
slices, allocation, stores, registration, the finalizer batch (offer, call,
defer, drop) and mode switches. Over any run from a safe state, a sweep slice
releases nothing that the program or a running batch can reach, and no
registration is called twice. This is a model: `System` and each step
predicate are stated in Verus, not executed.

The list effects of five steps come from the kernels the runtime calls. Each
has a proved wrapper that calls the kernel and concludes the step, so a
weaker kernel contract fails the unit:

| Step | Wrapper | Kernel |
| --- | --- | --- |
| Mark | `mark_step` | `collect` |
| Sweep | `sweep_step` | `sweep_slice` |
| Allocate, on a free slot or a new one | `allocate_step` | `allocate_slot` |
| Offer | `offer_step` | `offer` |
| one `Call` per finalizer begun, then `Defer` or `Drop` | `run_step` | `run_batch` |

`collect` gives `mark_step` the reached and separated registrations, the
marks and the two empty lists. `mark_and_build_sweep` feeds those marks
to the same `build_sweep_list` kernel the VM calls. It derives the mark
step's ordered sweep list, including when the first mark is extended by
finalizer roots. A skipped mark is a `Mutate` step that changes nothing.
`T.gcstate("enteratomic")` propagates marks for observation only, and
`string_loop_checkpoint` bypasses tracing on its stable branch.

A mark is only a step while the sweep list is empty and every finalizer of a
running batch has started. `collect` tests both in release builds and
otherwise changes nothing; `trace_live` then returns before it touches the
sweep list, weak rows or finalizers. `offer` publishes the size of an
accepted batch and `run_batch` the number left before each call, so
`mark_step` assumes no longer that no mark meets either. The unit assumes
that `src/gc.rs` reads and writes that count and the sweep list as the trait
contracts say.

What the kernels do not see stays a premise: the heap after a release, that a
slot being allocated holds no edge and keys no weak row, the other lists, and
that the lists of `System` are those of the VM. The ageing clause of the mark
step still restates `age_marks`.

The remaining assumptions are claims about the whole VM: running code can
root and link only what it can reach, what a running batch hands it or what it
has allocated; it cannot take a pending batch off the deferred lane; and
every root, edge and registration names an allocated object. A mark reads the
frames a failed thread holds in `unwound`
(`a_mark_reads_the_frames_a_failed_thread_still_holds`); no guest path is
known to mark while there are any, and no proof says there is none.
The reordering in `host_gc_step` is a step that keeps the same entries.

## Refused allocations

`verus --crate-type lib verification/refusal.rs` proves `staged` and `offer`
in `src/kernels/refusal.rs`, which the runtime calls. `staged` orders one
change as approval, reservation and write: a refusal leaves the table's
entries as they were and a success leaves what the write intended. Raw
stores (`checked_set`), list growth and every path of the hash growth go
through it. `offer` hands a finalizer batch back to run only when both
reservations succeed and no batch is running; otherwise the batch is on the
deferred list, which is a root lane, and no registration changed.

Assumed of our code: `approve` and `reserve` change no entry. The approval of
a raw store under a memory limit can run an emergency collection, which
clears dead entries of weak tables as Lua's does, the table being stored to
included. For a weak table the theorem therefore speaks of the entries after
that collection. Assumed of the standard library: `commit` does not allocate
within the reserved capacity. Free lists and the sweep list are out of reach
of a storage change. Marking allocates with the Rust allocator, which
aborts, so it has no refusal to handle.

## Atomic mark from the root lanes

`verus --crate-type lib verification/reachability.rs` proves
`seed`, `admit_entry`, `propagate` and `collect` in
`src/kernels/reachability.rs`, which the runtime calls for every mark.
`Lane` enumerates the root sources. `src/gc.rs` matches on it without a
wildcard, `seed` visits every variant and `root_fields` stops the build
when the VM gains a field that nobody classified.

For one graph of strong and ephemeron edges, `collect` marks exactly the
objects reachable from the lanes and from the objects separated for
finalization, and every object reachable from the lanes alone is among
them. The separated list is the unmarked part of the registration list in
order, the rest stays registered and no surviving edge leads from a marked
object to an unmarked one. `propagate` terminates: the unmarked part of
the arena or the work stack shrinks at every step.

`weak_exact` shows that `survives`, which the runtime applies to weak
tables after marking, drops an entry exactly when a weak key or a weak
value is unreachable. `separated_once` shows that an object handed to
finalization loses its registration and survives that cycle.
`stays_dead` is a statement about a model of the mutator: if code running
between sweep slices links only what it could reach or has allocated, no
unreachable object becomes reachable again. `more_roots` shows that the
old set of a minor cycle only adds survivors. `deferred_survive` shows
that a batch whose finalizers were refused memory stays marked through the
deferred lane.

The mark also calls `separate`, `partition` and `clear_weak_values`, and
`Trace::scan` calls `admit_rows` for the rows of a table. `partition`
splits the registration list against the first mark, keeping the order of
both halves. `clear_weak_values` leaves only marked values in every
weak-valued table that was listed when the second pass starts, and
`collect` asserts that there, before anything is resurrected.
`admit_rows` admits every row its iterator yields. `admit_cells` admits
every object its iterator yields and each root lane that is a container
goes through it; single roots and the two visitor closures use
`queue_object`. `scan_table` admits the metatable of a table and its rows.
`admit_function` admits the wrapped thread of a function and its cells.
`age_marks` keeps a mark as the old set only in a generational cycle that is
not full. `Threads::trace` goes through `scan_thread`, which reads every
`ThreadPart`; the reader of each part matches the enum without a wildcard.

The assumptions are the contracts of `Collectable`, `Rows`, `Cells` and
`ThreadParts`: `next_cell` yields what its iterator yields, `part`
reports every value of one source of a thread, `lane`
reports all roots of its lane, `scan` all edges of one object, `tenure`
replaces the old set only by marks, `take_registrations` hands out the
whole list unless every entry is marked, `restore_registrations` stores
it, `drop_dead_values` removes exactly the unmarked values of one table
and `next_row` yields each stored entry once. The theorem also requires
`lawful()`, the order laws of `Object`, and that every root, edge and
registration is allocated. The Kani harness `object_order_is_lawful` checks
the order laws on the derived impls for every variant and index; the link to
Verus's `obeys_cmp_spec` is by reading. Nothing discharges the contracts for
`src/gc.rs`. Tests exercise them:
`every_root_lane_keeps_its_object_until_dropped`,
`every_script_root_source_keeps_its_object_until_dropped` and the two thread
slot tests for lanes and edges, `release_frees_only_its_victim_and_pushes_the_slot`,
`registrations_and_weak_rows_change_only_as_their_contracts_say` and
`bounded_table_migrations_preserve_each_prefix`, which also checks that
`stored_entries` yields each stored entry once. The derived equality is
outside the proof. `Trace::scan` is not verified as a
whole: the metatable edge, the wrapper lookup, the choice of a function's cell
lists and the walk inside each part of a thread stay assumed. The frame, continuation and
substitution traces list every field, so a new one stops the build.

With the C host, scanning a thread can clear the registers of a failed
frame, so `scan` does not keep the graph exactly. Marks made before the
clearing remain, which only retains more.

`build_sweep_list` uses `sweep_list_dense` when more than 512 slots are free
and `sweep_list_sparse` otherwise. Its contract for either case is to append
exactly the unmarked, non-free slots in slot order. `victims_exact` shows
that each appears once and `listed_apart` that no listed slot is also free.
The proof assumes that `SetMarks` enumerates the set supplied to it and
that the concrete free lists and allocated slots are within their arenas.

The runtime releases that list in slices through `sweep_slice`, which
releases exactly a suffix of it, last entry first, and makes progress on a
positive budget. Allocations take free slots through `take_slot`.
`sweep_apart` shows that a slice keeps the waiting and free slots apart.
`taken_not_released` combines the two kernel contracts: a slot taken from
a free list is neither released by a slice nor left waiting.
`grown_not_listed` shows that the next index of an arena is not on the list
that a mark built. Growth itself is a std push outside the kernels.
`collect` refuses to start while the work list holds entries. Assumed: the
free lists and the marks lie inside the arenas, `next_mark` yields each mark,
`next_victim` pops the work list and `release` moves its object to the free
list of its kind without touching the work list. The C host also moves a
dead suffix to the end of the list before the first slice. `collector_safe`
has steps for that reordering and for a mode switch. That `src/gc.rs` performs
exactly those steps is by reading.

Every write of the old set goes through `age`, from `tenure` and from a mode
switch: it leaves the marks or nothing. `old_not_swept` shows that a list
built from a superset of those marks holds no old object, so no slice
releases one. `minor_keeps_old` shows that a minor mark keeps the whole old
set. Assumed: `Lane::Tenured` reports the old set only in a minor cycle, a
mode switch drains the sweep and forces the next mark to be full, and
nothing else writes the set. The age counters that choose between minor and
major cycles are not proved.

A refused allocation must leave the rows the mark reads unchanged. Every
growth of a table in use goes through `staged`, see
[Refused allocations](#refused-allocations). The direct calls of
`Table::reserve` are on tables just created. The Kani harness
`refused_list_growth_keeps_every_row` checks this for the production
`ensure_array_size` on a one-element array. Refused insert growth is covered
by the storage tests only: Kani 0.69.0 fails to compile the `HashMap`
construction that path reaches. A failed `try_reserve` and the emergency
collection in `checked_set` are outside the harness too.

`finalize` calls its batch through `run_batch`. The registrations run
from the back of the batch, which is reverse registration order, once
each. A handler's error does not reach the kernel, so it can neither repeat
nor drop an entry. An interrupted batch puts the entries it did not start
at the back of the deferred batches, where they run next, and only an exit
request returns them unrun. `offer` stores a batch refused before it starts
whole on the deferred list, after `combine_finalizers`. Assumed of `Finalizing`: a collection inside a handler only adds
batches in front of the deferred ones.

The theorem does not cover the age counters that choose between minor and
major cycles.
