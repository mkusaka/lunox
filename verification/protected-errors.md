# Error recovery across yielding close methods

[The protected error proof](fragments/protected.rs) runs as part of
[finalization.rs](finalization.rs). The source checker compares the
executable bodies of the core helpers with [coroutine.rs](../src/coroutine.rs).

- The reverse boundary search finds the innermost protected activation,
  retaining its debug base. If it fails, no protection is present.
- The recovery handler is selected for fresh errors at an xpcall frame.
  A successful close resumes a previously handled error and bypasses
  the handler. The retry model separately checks the host allocation
  error bypass against a supplied identity marker.
- Suspension pushes the exact error object and message and supplies
  the resource and error to the method in that order.
- Resumption consumes exactly one matching activation, overwrites any
  transient pending error and restores the original message. An empty
  stack or a different activation is unchanged. A nested pair restores
  both errors in reverse order.

## Trace and limits

`unwind` starts at a protected boundary above an arbitrary prefix.
It uses the production closer stack pop and the four protected helpers.
For any finite list of resources and callback reports it proves that
every resource is passed to its method once in reverse order. Every
method receives the latest error. Success preserves the previous
transformation. Failure replaces the error and selects the active
handler again if present. At the end, the original stack prefix is
intact and the resulting error is that of the most recent failure,
or the initial error when every closer succeeded.

The model projects values to identity tokens. Callback reports specify
success or a new error and its handler output. It assumes that suspended
callbacks eventually return or fail and
nested execution leaves the saved activation reachable. It does not
verify the handler's computation, scheduler, debugger or GC, lookup of
callable metamethods, thread self-close, or C-host exits.

The Rust regression
`repeated_close_yields_transform_only_the_replacement_error` runs
three closers with two yields each. The middle closer fails. The test
checks object identity through collections, exact xpcall invocation
counts and the final replacement. The same script passes Lua 5.5.1.

In [bitmap.rs](bitmap.rs), `saved_activation` locates a suspended
error or protected handler in the activation stream, even with duplicate
values and arbitrary frames above it. For a marked suspended or failed
thread, the corresponding heap object occurs in the emitted row and in
the completed mark set. This assumes a matching strong-edge snapshot
and the collector's completed-mark invariant. The proof does not assume
a separate argument copy retains the object.

The recursive `nested_calls` model covers any representable finite
nest of protected closers above a caller prefix. Each level pushes its
own handler and suspended message. After deeper calls have changed the
pending error, the nearest protected boundary still belongs to that
level. A successful return restores the saved error and message and
skips the handler. A replacement consumes the closing activation and
selects the same level's handler for its fresh error. The model proves
these results in unwind order and restores the entire caller prefix.
It treats each replacement as an input and stops before applying the
handler. It assumes callback frames above each marker have returned.

[The nested yield fixture](../tests/lua/nested-close-yields.lua)
suspends six nested close methods twice each. It collects after every
yield and checks object identity and handler counts on success and
after a replacement in the outer, middle or inner call. A weak observer
checks that dropping the close method's argument does not collect the
pending errors before resumption, and that the errors are collectible
once the coroutine and its calls have been released. The Rust
coroutine test also runs the fixture after stripping debug information.

The `abandon` proof models `coroutine.close` during a yielding
error closer. The attempted registration has already been consumed.
Discarding the suspended marker starts cleanup of the remaining frame
with no error. The old error reaches only the suspended method. Each
remaining method receives the latest new failure, if any. This assumes
no younger activation contributes a cleanup error, a stable snapshot of
the remaining close targets and no self-reset during cleanup. The source
checker guards the suspended-state transition, activation traversal and
handoff of frame registrations. The fixture exercises both successful
reset and a replacement from a remaining method. The direct C fixture
`reset_suspended_handler` drops the exposed result, forces collection
and checks the replacement identity after the reset.

## Ordinary CLOSE and RETURN

[The pending return proof](fragments/pending.rs) checks
`advance_close` and `pending_count` against the bytecode VM. Every
successful close consumes one eligible resource in reverse order,
retaining the result count across each callback. The next
advance after completion cannot replay the return. CLOSE retains the
outer registrations below its level. RETURN drains the entire list.
[`Closed(answer)`](fragments/close_edge.rs) is the shared observation of
both drains: it records the registers and registration identities in
execution order and the final error, if any. An ordinary close that fails
continues with the protected drain; the combined event includes the
rest of this frame. A successful RETURN reads the selected window from
the post-callback register bank, not the original values. This models
the exit edge, not which bytecode edges the source block reaches or how
it registers live closers.

The checked interval starts in the fixed registers or at their end and
may extend into a scalar spill. Before the first close callback, the
frame materializes that spill. Active and suspended frames both trace
the live register cells. A replaced temporary can therefore become
unreachable during a callback, including through a weak table.

The regression
`pending_return_traces_only_live_temporaries_after_a_spill`
forces collection before and after overwriting a spilled frame's live
temporary. The Lua fixture `returning_debug_edits_release_replaced_weak_values`
checks reachability across both ordinary and coroutine invocations.
After the final transition the runtime reads the same number of values
from the live return registers. Captured locals have separate cells by
then, so a closure write and an edit through `debug.setlocal` reach
different slots. The regression `return_closes_upvalues_before_live_slot_edits`
covers these edits across a yielding callback. The proof covers interval bounds and successful close transitions. The source-checked `commit_return` loop rejects a truncated or overflowing
interval before any write. The `complete_return` theorem connects the
successful drain to a final snapshot of the live slots and establishes
the output arity and every returned value. A slot represents its final
contents in this step. Cell detachment and the identity of the concrete
snapshot remain outside the proof. It assumes callback completion preserves the frame's private pending count.
It excludes the collector's subsequent graph traversal.

## Failure while closing a normal scope

`interrupted` composes ordinary closing with protected unwinding. A
chosen eligible registration fails after all newer methods succeed.
The failed registration is already consumed. The proof follows the
remaining methods in reverse order, including registrations below the
original CLOSE level, and establishes exact coverage of the initial
stack across both traces. Recovery produces the most recent error
instead of the pending result list.

The regression
`failed_close_discards_the_return_and_unwinds_outer_resources_once`
checks explicit CLOSE and RETURN with a yielding failed method,
collection and an outer resource. The test runs both source and
serialized bytecode. The same script passes Lua 5.5.1.

## Removing a close method after registration

Lua looks up the method again at close time. If it was removed, the
protected dispatcher attempts to call nil, retaining the saved error
and both arguments. The proof checks that the dispatched target is nil
when the method is absent. Runtime call resolution then looks for
`__call` on nil. A failed call raises a fresh error, allowing xpcall
to handle the replacement.

`removed_close_method_dispatches_nil_or_raises_a_new_error` exercises
all eight combinations of ordinary or coroutine execution, normal
return or failure, and callable or non-callable nil. It checks the
handler count and the error observed by the outer resource through
text and serialized bytecode. The same script passes
Lua 5.5.1.

## Comparing ordinary and resumable xpcall

[The ordinary error proof](fragments/ordinary.rs) checks the production
owner guard, successful-close update and final handler selection.
The active handler belongs to one thread, native depth and finalization
state. A different context, an exit request or self-close leaves the
marker untouched. Entering a closer in the owning context consumes the
marker. Success records that the same transformed object should survive
the next close. A replacement needs a new transformation.

`agree` runs both models on an arbitrary finite sequence of callback
reports. Ordinary xpcall applies the handler before the next closer or
at final recovery. Resumable xpcall selects it on the failing transition.
For an active owner and the same supplied handler outputs, the error
observed by each closer and the final protected error agree. This
includes zero resources and failure in the last method. The proof
assumes balanced nested execution with no change of owner. It does
not establish that executing the guest handler in different debug or
thread contexts produces equal outputs.

### Live registrations

Lua locals and generic-for resources can be replaced by `debug.setlocal`.
A registration keeps its cell alive. Dispatch reads the current contents,
including a replacement made by a previous close method.
[The live close proof](fragments/live_close.rs) checks the production
`rebind_closers` loop after CLOSE detaches captured registers. The
untouched prefix retains its original cells, and every registration
at or above the boundary points at its corresponding current register.
`observe` composes this with reverse draining and projects each cell
through the heap snapshot at its own callback. These snapshots may
differ arbitrarily, subject to address validity. Static close traces
project the cell to its value at dispatch.

[Register detachment](fragments/detach.rs) models fresh cells as
appends to an addressable heap. On successful allocation the model
copies every value in the detached suffix and leaves the prior heap and
register prefix intact. Composition with the checked rebind loop
preserves the identity shared by each closer and its register. A write
to a new cell affects no other register and preserves every prior
address, including those still held by closures. The checker guards
the slot constructor and the CLOSE arm. Reference counting, physical
allocation, debugger target selection and collection remain abstract.

### Reentrant message handlers

[The retry proof](fragments/retry.rs) checks the production depth step
for every machine-sized starting depth. Lua's native entry at depth 200
raises overflow before executing the handler. Depth 201 receives that
error and depth 220 ends recovery. Starting from depth 3 therefore
allows 196 regular calls and 19 reserve calls. The reserve also covers
a handler that fails on overflow itself. The protected-call admission
check uses the same levels, including any pending native dispatch
charges. Its arithmetic proof covers every machine-sized input.

Before the first attempt, `guarded_retry` consumes the pending object,
including an explicit nil. Only an absent object needs a diagnostic.
If its reservation fails, a supplied allocator error object takes
priority over the fallback reason. A marker matching the selected
error's identity bypasses all attempts. Equal text alone cannot trigger
that comparison. The direct recovery path `take_error` generates the
missing-object diagnostic for an explicit nil and allows that allocation
to fail as well. The model assumes the supplied refusal outcome and
marker represent the host immediately after diagnostic generation.

For a sequence of callback reports, `retry` proves the depth and argument
at each attempt, stopping at the first success or exactly at exhaustion.
It produces the same `Failure` type consumed by the protected-close proofs.
The model takes entire return lists, raw pending values and diagnostic
text as inputs. The production `at` and `protected_error` bodies select
only the first successful result. A missing result or nil becomes
`<no error object>`, projected to token zero. Failed attempts pass their
raw object, including nil, unmodified until the overflow step. The model
does not derive callback behavior or diagnostic source locations.

### Failed handler roots

A handler that raises another error keeps its live local cells and
varargs until the surrounding recovery finishes. Materializing the
bindings on failure allows a replacement parameter to take the place
of the original argument. [The roots proof](fragments/handler_roots.rs)
checks the production slot insertion and composes it with the frame
mark and restore operations. At each retry the root sequence contains
the prior prefix followed by the registered identities from each failed
handler, even with aliases. Nested register frames preserve that prefix
and final cleanup restores the original three root vectors. This assumes
representable lengths and supplied live bindings. It does not establish
minimal liveness of all suspended registers.

A handler that closes its own coroutine ends the attempts early. The
retry model does not have this exit. The
[state machine](README.md#coroutine-state-machine) covers it as a
self-close while an error is raised. The fixture
[self-close-order.lua](../tests/lua/self-close-order.lua) compares it with
the reference.

[The error argument proof](fragments/continuation.rs) covers the
direct CALL and TAILCALL path after a native `error` has handed off
its pending object. A matching results continuation with an argument
selects exactly the slot after the callee. An explicitly empty argument list, an
invalid offset, a mismatched callee or a different kind of continuation
leave all slots unchanged. The register model clears just this duplicate
and preserves the pending value, PC and continuation. The runtime
additionally checks the opcode and native target. The weak-value test
now includes the original error as well as later retries in a coroutine.
This models distinct register slots, without assumptions about when a
particular collection runs.

### A failing normal close

A close method called on a clean return runs one native level deeper
than its protected caller. If it fails, its first handler attempt
inherits that level. Further methods called during protected recovery
no longer own that extra native entry. The source-checked
`normal_close_depth` scan counts pending normal closes up to the nearest
protected or replacement boundary. Its model projects a Lua activation
to whether a normal close is pending. The ordinary `first_close_failure`
proof checks that an immediately transformed failure survives a further
successful method or an empty tail without a second transformation.
These facts do not prove a correspondence between all C and Rust
activation stacks.

The source-checked `charged_depth` scan counts active protected boundaries
on entry. A Lua protected frame counts at every index. A C boundary parked
behind an API continuation can still catch errors but no longer consumes a
native call. The `discharge` induction shows that unwinding through the
nearest protected activation removes exactly its charge from any prefix.
The source checker also tracks both decrement sites and restoration of
the outer depth on return, yield or failure. This assumes that the stack
contains correctly classified activations and that the combined initial
depth and local count are representable.

For yieldable C calls, a synchronous error also unwinds the active
C callers. The `continuation_boundary` kernel in
[host_threads.rs](host_threads.rs) separates suspension, ordinary return,
recovery and a fresh error. `unroll_recovery` proves that an error skips
unprotected callers until the nearest protected call, then invokes
every remaining continuation if each returns normally. The source checker
tracks the status dispatch and nesting of recovery state. A continuation
that itself yields or throws starts a separate transition.

### From raw failures to the final protected result

`recover` in [retry.rs](fragments/retry.rs) composes handler retries
with `agree` for arbitrary owner thread, native depth and finalizer state.
Its inputs contain the raw error and callback replies for the initial
failure and every replacement. A separate recursive specification picks
the first success within the depth budget, or the exhaustion value.
The initial and replacement budgets may differ. The loop is proved to
produce exactly this choice, including when the budget is zero.
The two recovery paths then agree on the per-method errors, when another
handler is selected, and the final value. This removes the need to supply
precomputed handler outputs to the composed theorem. It still needs
sufficient callback replies for the allowed attempts and stable ownership.

### Recovery with mutable resource cells

`recover_live` combines the retry and close traces with the live-cell
projection. Given sorted registered addresses, present live targets,
per-step heap snapshots, method lookup results and callback reports,
the j-th close sees the corresponding cell from the j-th snapshot.
The theorem checks its method, transferred error, whether another
handler is needed, exact resource consumption and the final value on
both paths. The projected stack in `project` arranges these observations
in registration order for the reverse-pop model. The VM reads the cells
lazily. The snapshots and method lookup results remain external inputs.

### Overflow source location

The error immediately preceding the overflow can be raised in a Lua
helper, the handler itself or a native function. `propagate` in
[retry.rs](fragments/retry.rs) uses the production `overflow_site`
transition to prove that a successful frame absorbs deeper failures
and a contiguous chain of failing frames retains the innermost prefix.
A native throw has an empty prefix. The proof assumes the location
attached to each frame. It does not decode line tables or format paths.
The runtime regression covers direct arithmetic, calling nil, a nested
Lua helper, a protected inner error and three native failures.

### Resolving a method at the time of the close

[The lookup proof](fragments/lookup.rs) projects raw metatables to a
map from runtime identities to table indices, a separate nil entry and
the `__close` and `__call` fields of each table. Shared indices and
different maps at every step are allowed. It checks the production
`close_metamethod` body. If `__close` is missing, the ordinary path
proceeds with nil only when nil has a call handler. The protected path
dispatches nil and can report the corresponding type error there.

`recover_tables` derives every invocation from its cell and metatable
snapshots. It computes the transferred error independently by searching
backwards for the most recent failed method and selecting the first
successful handler response within its budget. The theorem relates
that value to the ordinary events, protected calls and final result.
It assumes faithful projections of raw table storage and live cells,
callback reports and native depth inputs. It does not prove that the
VM constructs those snapshots or that guest execution terminates.

### Close argument count

The production `close_arguments` helper is shared by bytecode dispatch and suspended error recovery. It distinguishes an
absent second argument from an explicit nil. The Verus pending traces
pass exactly one value on ordinary close. The protected trace passes
the resource and current error. The runtime regression checks the vararg
count inside methods that observe debugger changes to their live resource.

The [shutdown trace](fragments/shutdown.rs) covers main-thread
`os.exit(status, true)` without a nested exit. An initially clean
shutdown passes only the receiver until a closer fails. Later calls
receive the latest failure as a second argument. An explicit nil
failure uses Lua's missing-error diagnostic. The trace assumes the
reports contain the explicit error or fallback message, and the checker
guards the runtime's clean-exit and fallback decisions. The CLI
regression distinguishes ordinary close, `error(nil)`, clean shutdown
and a subsequent failure during the same shutdown.

### Callable replacement chains

[The redirect proof](redirect.rs) projects the close arguments to
identity tokens. At a callable terminal it establishes the exact
receiver order followed by the resource and optional error. Removing
the method puts nil immediately before the resource when forwarding
succeeds. A missing terminal still produces a type error after fifteen
successful redirects. An additional forwarding target exhausts the
budget, including the case where nil forwards to a table whose call
method is itself. The proof assumes the raw target map remains fixed
while traversing the chain.

### Declaration validity and callback order

[The registration proof](fragments/registration.rs) checks `truth`,
`needs_close` and the register stack's `add` method against the runtime.
The checker maps two exact diagnostic strings to error variants.
The last registered index must be smaller than the candidate before
the VM even examines its value. Nil and false skip registration even
with a primitive metatable. Every truthy value needs a raw `__close`
field. Presence, including a false field, suffices at declaration time.
Later lookup uses the method in effect at dispatch.

For an arbitrary sequence of declarations starting with an empty
stack, `declare` returns the earliest rejected declaration, or the full
length on success. The committed prefix contains exactly the admitted
truthy slots. `ordered` proves their reverse order and excludes both the
failed registration and the unvisited suffix. `rejected` connects that
prefix to the mutable snapshots, method lookup and complete protected
handler trace. It assumes the initial diagnostic object, owner context,
valid callback addresses and sufficient handler replies are supplied.
The regression includes nil, false and true with custom metatables and
a false method replaced before a later declaration fails.

[Backward jumps](fragments/reentry.rs) compare the binding log's
statement boundary with the generated register boundary at a
nonterminal label. The proof projects the local bindings of one block
onto a sequence of statement positions, with one entry per name.
Ordinary locals have inactive entries. It assumes ordered positions,
contiguous register assignment within 255 slots and a present method
for each truthy candidate. It derives successful admission and the
register threshold from these conditions. Every name in a statement
shares its pre-registration close depth, even when only one is a
resource. Splitting at the first binding at or beyond the target and
draining by register retain the same prefix and select exactly the
reversed suffix of close slots. The equal-level jump selects none.

The model starts at an empty local close stack. It may log bindings
before the first label, which lie below every possible target and never
enter the selected suffix. The body checker guards the compiler's level
count and CLOSE emission. The binding log states the source semantics.
The proof uses the lower-bound contract of partition_point and models
the flattened block. It excludes parsing, statement side effects and
execution of callback bodies.
