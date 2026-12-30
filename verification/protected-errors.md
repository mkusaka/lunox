# Error recovery across yielding close methods

[The protected error proof](fragments/protected.rs) runs as part of
[finalization.rs](finalization.rs). The source checker compares the
executable bodies of the core helpers with [coroutine.rs](../src/coroutine.rs).

- The reverse boundary search finds the innermost protected activation,
  retaining its debug base. If it fails, no protection is present.
- The recovery handler is selected for fresh errors at an xpcall frame.
  A successful close resumes a previously handled error and bypasses
  the handler. The VM also suppresses handling for host allocation
  errors, whose classification is outside this proof.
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

## Ordinary CLOSE and RETURN

[The pending return proof](fragments/pending.rs) checks
`advance_close` and `pending_results` against the bytecode VM. Every
successful close consumes one eligible resource in reverse order,
retaining the original result list across each callback. The next
advance after completion cannot replay the return. CLOSE retains the
outer registrations below its level. RETURN drains the entire list.

While a method runs, the projected root slice equals the original
result list. The concrete frame passes this slice to both active root
refresh and suspended tracing. This matters when the VM materializes a
scalar spill. Removing the list from the frame before refresh can leave
the original objects rooted only by mutable registers.

The regression
`pending_return_remains_rooted_when_a_closer_changes_temporaries`
replaces a temporary after the spill is materialized, forces collection
and checks both the table contents and the resumed result list. The
proof covers the root inputs and successful close transitions. It
assumes callback completion preserves the frame's private pending list.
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
source execution and serialized bytecode. The same script passes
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
project the cell to its value at dispatch. The proof abstracts over
reference counting, register detachment, debugger writes and collection.

### Reentrant message handlers

[The retry proof](fragments/retry.rs) checks the production depth step
for every machine-sized starting depth. Lua's native entry at depth 200
raises overflow before executing the handler. Depth 201 receives that
error and depth 220 ends recovery. Starting from depth 3 therefore
allows 196 regular calls and 19 reserve calls. The reserve also covers
a handler that fails on overflow itself.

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
