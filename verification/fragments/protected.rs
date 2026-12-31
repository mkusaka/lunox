//! Protected coroutine unwinding. Error values and handler identities are
//! opaque. Unrelated frames neither catch errors nor own a close message.
use super::{CloseStack,Value};
use vstd::prelude::*;

verus! {
// Token 0 projects the literal used for a missing protected object.
// User replies may contain the same string.
fn bytes(text:&str) -> (out:Value)
    requires text@=="<no error object>"@,
    ensures out==Value::Token(0),
{
    Value::Token(0)
}

    fn at(values: &[Value], i: usize) -> (out: Value)
        ensures out==if i<values.len() {values@[i as int]} else {Value::Nil},
    {
        // START RUST
        values.get(i).cloned().unwrap_or(Value::Nil)
        // END RUST
    }

struct Frame {
    closing:Option<usize>,
    native_dispatch:bool,
}
impl Frame {
    fn normal_close(&self) -> (out:bool)
        ensures out==self.closing.is_some(),
    {
        self.closing.is_some()
    }
}

enum Activation {
    Lua(Frame),
    Other,
    Protected(Option<Value>,Option<usize>),
    Closing(Value,String),
}
type Stack=Vec<Activation>;
enum ByteExit { TailCall(Value,Vec<Value>) }

spec fn boundary(stack:Seq<Activation>,n:nat) -> Option<(usize,Option<usize>)>
    decreases n,
{
    if n==0 || n>stack.len() { None }
    else if let Activation::Protected(_,base)=stack[n-1] {
        Some(((n-1) as usize,base))
    } else { boundary(stack,(n-1) as nat) }
}

    fn charged_boundary(index: usize, base: Option<usize>) -> (out: bool)
        ensures out==(index==0 || base.is_none()),
    {
        // START RUST
        index == 0 || base.is_none()
        // END RUST
    }

spec fn charges(stack:Seq<Activation>,n:nat) -> nat
    decreases n,
{
    if n==0 || n>stack.len() {0}
    else {
        let prev=charges(stack,(n-1) as nat);
        if let Activation::Protected(_,base)=stack[n-1] {
            if n==1 || base.is_none() {prev+1} else {prev}
        } else {prev}
    }
}

    fn charged_depth(stack: &[Activation]) -> (out: usize)
        ensures out==charges(stack@,stack@.len()), out<=stack.len(),
    {
        // START RUST
        let mut i = stack.len();
        let mut count = 0;
        while i != 0
            invariant
                count+i<=stack.len(),
                count+charges(stack@,i as nat)==charges(stack@,stack@.len()),
            decreases i,
        {
            i -= 1;
            let Activation::Protected(_, base) = &stack[i] else {
                continue;
            };
            if charged_boundary(i, *base) {
                count += 1;
            }
        }
        count
        // END RUST
    }

// The nearest protected activation is the only one removed when an
// error unwinds a suffix. Its saved C base still catches after a yield,
// but only a fresh request at index zero has a native charge.
proof fn discharge(stack:Seq<Activation>,n:nat)
    requires n<=stack.len(), stack.len()<=usize::MAX,
    ensures match boundary(stack,n) {
        None => charges(stack,n)==0,
        Some((i,base)) => i<n && charges(stack,n)==charges(stack,i as nat)
            + (if i==0 || base.is_none() {1nat} else {0nat}),
    },
    decreases n,
{
    if n>0 {
        if let Activation::Protected(_,base)=stack[n-1] {
            assert(((n-1) as usize) as int==n-1);
        } else {
            discharge(stack,(n-1) as nat);
        }
    }
}

    fn protected_boundary(stack: &[Activation]) -> (out: Option<(usize, Option<usize>)>)
        ensures out==boundary(stack@,stack@.len()),
    {
        // START RUST
        let mut i = stack.len();
        while i != 0
            invariant
                i<=stack.len(),
                boundary(stack@,i as nat)==boundary(stack@,stack@.len()),
            decreases i,
        {
            i -= 1;
            if let Activation::Protected(_, base) = &stack[i] {
                return Some((i, *base));
            }
        }
        None
        // END RUST
    }

// Suspended handlers still catch but cost no native call on resume.
// Only a native call opened above the current floor can discharge a
// count. The normal-return and error paths use this same transition.
fn leave_native_boundary(
    native_depth: &mut usize, floor: usize, index: usize, base: Option<usize>,
)
    requires floor <= *old(native_depth),
    ensures
        floor <= *final(native_depth) <= *old(native_depth),
        *final(native_depth) == if *old(native_depth) > floor && (index == 0 || base.is_none()) {
            *old(native_depth) - 1
        } else {
            *old(native_depth) as int
        },
{
    if *native_depth > floor && charged_boundary(index, base) {
        *native_depth -= 1;
    }
}

#[derive(PartialEq, Eq, Structural)]
enum DirectProtection {
    Target,
    Reject,
    HandlerOnly,
}

// This path has already absorbed the current direct dispatch charges.
// The scope owns one level until its target or error handler returns.
fn complete_direct_protection(
    native_depth: &mut usize, handler: bool,
) -> (out: (DirectProtection, Option<usize>))
    requires *old(native_depth) < usize::MAX,
    ensures
        out == if *old(native_depth) + 1 == 200 && handler {
            (DirectProtection::HandlerOnly, Some(200usize))
        } else if retry::native_protection_fails(*old(native_depth) + 1) {
            (DirectProtection::Reject, None)
        } else {
            (DirectProtection::Target, Some((*old(native_depth) + 1) as usize))
        },
        *final(native_depth) == *old(native_depth),
{
    let overflow = retry::protected_native_error(*native_depth, 0);
    if overflow.is_some() && retry::reject_protected_overflow(*native_depth, handler) {
        return (DirectProtection::Reject, None);
    }
    *native_depth += 1;
    let live = *native_depth;
    let route = if overflow.is_some() {
        DirectProtection::HandlerOnly
    } else {
        DirectProtection::Target
    };
    *native_depth -= 1;
    (route, Some(live))
}

    pub(super) fn forward_protected_overflow(full: bool, handler: bool, yieldable: bool) -> (out: bool)
        ensures out == (full || (!handler && !yieldable)),
    {
        // START RUST
        full || (!handler && !yieldable)
        // END RUST
    }

#[derive(PartialEq, Eq, Structural)]
enum HeapProtection {
    Target,
    Forward,
    Recover,
    FullStack,
}

spec fn heap_protection(attempt: int, full: bool, handler: bool, yieldable: bool) -> HeapProtection {
    if retry::native_protection_fails(attempt) {
        if !full && (handler || yieldable) { HeapProtection::Recover }
        else { HeapProtection::Forward }
    } else if full { HeapProtection::FullStack }
    else { HeapProtection::Target }
}

// Both marked paths own a level. Recover consumes the admission error
// before any target dispatch. A full heap stack can hold no new marker.
fn begin_heap_protection(
    native_depth: &mut usize, direct: usize, full: bool, handler: bool, yieldable: bool,
) -> (out: (HeapProtection, Option<usize>))
    requires *old(native_depth) < usize::MAX,
    ensures
        out.0 == heap_protection(*old(native_depth) + direct + 1, full, handler, yieldable),
        out.1 == if out.0 == HeapProtection::Forward {
            None
        } else {
            Some((*old(native_depth) + 1) as usize)
        },
        *final(native_depth) == if out.0 == HeapProtection::Target || out.0 == HeapProtection::Recover {
            *old(native_depth) + 1
        } else {
            *old(native_depth) as int
        },
{
    let overflow = retry::protected_native_error(*native_depth, direct);
    if overflow.is_some() && forward_protected_overflow(full, handler, yieldable) {
        return (HeapProtection::Forward, None);
    }
    *native_depth += 1;
    let live = *native_depth;
    let route = if full {
        *native_depth -= 1;
        HeapProtection::FullStack
    } else if overflow.is_some() {
        HeapProtection::Recover
    } else {
        HeapProtection::Target
    };
    (route, Some(live))
}

// Replaying a parked stack begins at the resume frame's single native
// charge. Unwinding any number of parked handlers at that floor cannot
// reduce it, even for frames that were charged before suspending.
fn unwind_parked_boundaries(
    native_depth: &mut usize, floor: usize, parked: &[(usize, Option<usize>)],
)
    requires *old(native_depth) == floor,
    ensures *final(native_depth) == floor,
{
    let mut i = parked.len();
    while i != 0
        invariant i <= parked.len(), *native_depth == floor,
        decreases i,
    {
        i -= 1;
        let (index, base) = parked[i];
        leave_native_boundary(native_depth, floor, index, base);
    }
}

fn protected_entry_depth(
    native_depth: &mut usize, parked: &[Activation], synchronous: bool,
) -> (floor: usize)
    requires
        synchronous ==> *old(native_depth) + parked@.len() <= usize::MAX,
        !synchronous ==> *old(native_depth) < usize::MAX,
    ensures
        synchronous ==> floor == *old(native_depth)
            && *final(native_depth) == floor + charges(parked@, parked@.len()),
        !synchronous ==> floor == *old(native_depth) + 1
            && *final(native_depth) == floor,
{
    if synchronous {
        let outer = *native_depth;
        *native_depth += charged_depth(parked);
        outer
    } else {
        *native_depth += 1;
        *native_depth
    }
}

// Synchronous handlers project active normal closes into native depth.
// Coroutine dispatch already charged those calls before the failure.
fn protected_recovery_depth(
    native_depth: &mut usize, floor: usize, normal_closes: usize,
    message_handler: bool, coroutine_resume: bool, pending_closer: bool,
) -> (handler_depth: Option<usize>)
    requires
        floor <= *old(native_depth),
        message_handler && !coroutine_resume ==> *old(native_depth) + normal_closes <= usize::MAX,
        coroutine_resume && pending_closer ==> floor < usize::MAX,
    ensures
        message_handler && !coroutine_resume
            ==> handler_depth == Some((*old(native_depth) + normal_closes) as usize),
        message_handler && coroutine_resume ==> handler_depth == Some(*old(native_depth)),
        !message_handler ==> handler_depth.is_none(),
        !coroutine_resume ==> *final(native_depth) == *old(native_depth),
        coroutine_resume && !pending_closer ==> *final(native_depth) == floor,
        coroutine_resume && pending_closer ==> *final(native_depth) == floor + 1,
{
    let handler_depth = if message_handler {
        let failing_depth = *native_depth;
        if !coroutine_resume {
            *native_depth += normal_closes;
        }
        let observed = *native_depth;
        *native_depth = failing_depth;
        Some(observed)
    } else {
        None
    };
    if coroutine_resume {
        *native_depth = floor;
        if pending_closer {
            *native_depth += 1;
        }
    }
    handler_depth
}

// A named call contributes one logical native level only during coroutine
// execution. A caller supplies the frame's single outstanding marker.
fn begin_native_dispatch(
    native_depth: &mut usize, marker: &mut bool, direct: usize, named: bool,
) -> (admitted: bool)
    requires !*old(marker), *old(native_depth) + direct < usize::MAX,
    ensures
        admitted == (!named || *old(native_depth) + direct + 1 < 200),
        *final(marker) == (named && admitted),
        *final(native_depth) == if *final(marker) {
            *old(native_depth) + 1
        } else {
            *old(native_depth) as int
        },
{
    if named {
        if *native_depth + direct + 1 >= 200 {
            return false;
        }
        *native_depth += 1;
        *marker = true;
    }
    true
}

fn end_native_dispatch(native_depth: &mut usize, marker: &mut bool, floor: usize)
    requires floor <= *old(native_depth),
    ensures
        !*final(marker),
        floor <= *final(native_depth),
        *final(native_depth) == if *old(marker) && *old(native_depth) > floor {
            *old(native_depth) - 1
        } else {
            *old(native_depth) as int
        },
{
    let pending = *marker;
    *marker = false;
    if pending && *native_depth > floor {
        *native_depth -= 1;
    }
}

// A normal return to this same frame balances the dispatch charge
// when the intervening callee has balanced its own native operations.
fn balanced_native_dispatch(
    native_depth: &mut usize, floor: usize, direct: usize, named: bool,
) -> (admitted: bool)
    requires floor <= *old(native_depth), *old(native_depth) + direct < usize::MAX,
    ensures
        admitted == (!named || *old(native_depth) + direct + 1 < 200),
        *final(native_depth) == *old(native_depth),
{
    let mut pending = false;
    let admitted = begin_native_dispatch(native_depth, &mut pending, direct, named);
    if admitted {
        end_native_dispatch(native_depth, &mut pending, floor);
    }
    admitted
}

// A saved continuation can carry markers from many calls on the previous
// native stack. Replaying their returns at the restored floor clears each
// marker without charging or repaying any of those calls a second time.
fn replay_parked_dispatch_returns(native_depth: &mut usize, floor: usize, markers: &mut [bool])
    requires *old(native_depth) == floor,
    ensures
        *final(native_depth) == floor,
        final(markers)@.len() == old(markers)@.len(),
        forall|j: int| 0 <= j < final(markers)@.len() ==> !(#[trigger] final(markers)@[j]),
{
    let mut i = 0;
    while i < markers.len()
        invariant
            i <= markers.len(),
            markers@.len() == old(markers)@.len(),
            *native_depth == floor,
            forall|j: int| 0 <= j < i ==> !(#[trigger] markers@[j]),
        decreases markers.len() - i,
    {
        let mut pending = markers[i];
        end_native_dispatch(native_depth, &mut pending, floor);
        markers[i] = pending;
        i += 1;
    }
}

enum ResumeExit {
    Yield,
    Return,
    Failure,
}

enum DispatchStorage {
    Suspended,
    Discarded,
    Failed,
}

// A stopped resume restores its caller's native depth before publishing
// the coroutine state. Stored markers carry no native charges into it.
fn leave_dispatch_resume(
    native_depth: &mut usize, outer: usize, stop: ResumeExit,
) -> (state: DispatchStorage)
    ensures
        *final(native_depth) == outer,
        matches!(state, DispatchStorage::Suspended) == matches!(stop, ResumeExit::Yield),
        matches!(state, DispatchStorage::Discarded) == matches!(stop, ResumeExit::Return),
        matches!(state, DispatchStorage::Failed) == matches!(stop, ResumeExit::Failure),
{
    *native_depth = outer;
    match stop {
        ResumeExit::Yield => DispatchStorage::Suspended,
        ResumeExit::Return => DispatchStorage::Discarded,
        ResumeExit::Failure => DispatchStorage::Failed,
    }
}

// A direct interpreter call charges the separate scoped counter. The
// observed depth is the one passed to invoke_scoped. It returns with the
// exact caller counter after that nested invocation balances its own work.
fn direct_dispatch_bracket(native: usize, direct: &mut usize) -> (effective: Option<usize>)
    requires native + *old(direct) < usize::MAX,
    ensures
        *final(direct) == *old(direct),
        effective.is_some() == (native + *old(direct) + 1 < 200),
        effective.is_some() ==> effective.unwrap() == native + *old(direct) + 1,
{
    if native + *direct + 1 >= 200 {
        None
    } else {
        *direct += 1;
        let effective = native + *direct;
        *direct -= 1;
        Some(effective)
    }
}

// Materialize the direct counter at a protection boundary or resume
// entry. The callback state is arbitrary here. The wrapper restores both
// inputs before returning from normal or exceptional results.
fn scoped_dispatch_bracket(
    native: &mut usize, direct: &mut usize, callback_native: usize, callback_direct: usize,
) -> (entered: (usize, usize))
    requires *old(native) + *old(direct) <= usize::MAX,
    ensures
        entered == ((*old(native) + *old(direct)) as usize, 0),
        *final(native) == *old(native),
        *final(direct) == *old(direct),
{
    let saved = *direct;
    *direct = 0;
    let outer = *native;
    *native += saved;
    let entered = (*native, *direct);
    *native = callback_native;
    *direct = callback_direct;
    *native = outer;
    *direct = saved;
    entered
}

fn error_close_dispatch_counter(direct: &mut usize, error: bool) -> (entered: usize)
    ensures *final(direct) == *old(direct),
        entered == if error { 0int } else { *old(direct) as int },
{
    let saved = if error {
        let old = *direct;
        *direct = 0;
        Some(old)
    } else {
        None
    };
    let entered = *direct;
    if let Some(saved) = saved {
        *direct = saved;
    }
    entered
}

spec fn failed_dispatch_count(markers: Seq<bool>, from: int, to: int) -> nat
    decreases to - from,
{
    if from >= to {
        0
    } else {
        failed_dispatch_count(markers, from, to - 1)
            + if markers[to - 1] { 1nat } else { 0nat }
    }
}

enum DeepDispatchHandler {
    None,
    OverflowReserve(usize),
    Projected(usize),
}

// Named calls and charged pairs records still marked in the failed
// heap stack were removed by run_protected_stack. Restore just those
// charges for the handler, then unwind with the original counter.
fn deep_dispatch_handler(
    direct: &mut usize, markers: &[bool], frame_overflow: bool,
    pending_error: bool, close_handler: bool,
) -> (handler: DeepDispatchHandler)
    requires *old(direct) + markers@.len() <= usize::MAX,
    ensures
        *final(direct) == *old(direct),
        ({
            let count = failed_dispatch_count(markers@, 0, markers@.len() as int);
            let overflow_path = frame_overflow && !pending_error && close_handler;
            let seen = (*old(direct) + count) as usize;
            handler == if overflow_path {
                DeepDispatchHandler::OverflowReserve(seen)
            } else if count != 0 {
                DeepDispatchHandler::Projected(seen)
            } else {
                DeepDispatchHandler::None
            }
        }),
{
    let mut count = 0;
    let mut i = 0;
    while i < markers.len()
        invariant
            i <= markers@.len(),
            count <= i,
            count == failed_dispatch_count(markers@, 0, i as int),
            *direct == *old(direct),
        decreases markers@.len() - i,
    {
        if markers[i] {
            count += 1;
        }
        i += 1;
    }
    let saved = *direct;
    *direct += count;
    let handler = if frame_overflow && !pending_error && close_handler {
        DeepDispatchHandler::OverflowReserve(*direct)
    } else if *direct != saved {
        DeepDispatchHandler::Projected(*direct)
    } else {
        DeepDispatchHandler::None
    };
    *direct = saved;
    handler
}

// On synchronous recovery, the innermost protection owns its charge
// until it catches. Only dispatched Lua calls above it are repaid here.
fn repay_failed_dispatches(
    native: &mut usize, floor: usize, markers: &mut Vec<bool>, start: usize,
)
    requires
        start <= old(markers)@.len(),
        floor + failed_dispatch_count(old(markers)@, start as int, old(markers)@.len() as int)
            <= *old(native),
    ensures
        final(markers)@.len() == old(markers)@.len(),
        forall|i: int| 0 <= i < start ==> (#[trigger] final(markers)@[i]) == old(markers)@[i],
        forall|i: int| start <= i < final(markers)@.len() ==> !(#[trigger] final(markers)@[i]),
        *final(native) + failed_dispatch_count(old(markers)@, start as int, old(markers)@.len() as int)
            == *old(native),
{
    let mut i = start;
    while i < markers.len()
        invariant
            start <= i <= markers@.len(),
            markers@.len() == old(markers)@.len(),
            *native + failed_dispatch_count(old(markers)@, start as int, i as int) == *old(native),
            floor + failed_dispatch_count(old(markers)@, start as int, old(markers)@.len() as int)
                <= *old(native),
            forall|j: int| 0 <= j < start || i <= j < markers@.len()
                ==> (#[trigger] markers@[j]) == old(markers)@[j],
            forall|j: int| start <= j < i ==> !(#[trigger] markers@[j]),
        decreases markers.len() - i,
    {
        let mut pending = markers[i];
        assert(pending == old(markers)@[i as int]);
        proof {
            extend_failed_dispatch_count(old(markers)@, start as int, i as int + 1,
                markers@.len() as int);
        }
        assert(pending ==> *native > floor);
        end_native_dispatch(native, &mut pending, floor);
        markers.set(i, pending);
        i += 1;
    }
}

proof fn extend_failed_dispatch_count(markers: Seq<bool>, start: int, mid: int, end: int)
    requires start <= mid <= end,
    ensures failed_dispatch_count(markers, start, mid) <= failed_dispatch_count(markers, start, end),
    decreases end - mid,
{
    if mid < end {
        extend_failed_dispatch_count(markers, start, mid, end - 1);
    }
}

// The worker receives an eight-byte handle, optionally followed by an
// eight-byte absolute handler ordinal. Payload contents are decoded
// separately from this shape check.
fn continuation_packet_shape(bytes: usize) -> (out: Option<bool>)
    ensures out == if bytes == 8 { Some(false) } else if bytes == 16 { Some(true) } else { None },
{
    if bytes < 8 {
        None
    } else if bytes - 8 == 0 {
        Some(false)
    } else if bytes - 8 == 8 {
        Some(true)
    } else {
        None
    }
}

enum YieldHandler {
    Fixed(usize),
    Cell(usize),
}

fn select_yield_handler(
    fallback: Option<usize>, ordinal: i64, prefix: usize, view: bool,
) -> (handler: Option<YieldHandler>)
    ensures
        handler == if view && 1 <= ordinal <= prefix && ordinal <= 1_000_000 {
            Some(YieldHandler::Cell((ordinal - 1) as usize))
        } else {
            match fallback { Some(value) => Some(YieldHandler::Fixed(value)), None => None }
        },
{
    if view && ordinal > 0 && ordinal <= 1_000_000 && ordinal as u128 <= prefix as u128 {
        Some(YieldHandler::Cell((ordinal - 1) as usize))
    } else {
        match fallback { Some(value) => Some(YieldHandler::Fixed(value)), None => None }
    }
}

spec fn handler_value(handler: YieldHandler, cells: Seq<usize>) -> usize {
    match handler {
        YieldHandler::Fixed(value) => value,
        YieldHandler::Cell(index) => cells[index as int],
    }
}

// The root visitor and recovery resolve the same identity after any
// suspended edit. An already-transformed close error skips the handler.
proof fn suspended_handler_update(
    cells: Seq<usize>, index: usize, other: usize, replacement: usize, resumed_error: bool,
)
    requires index < cells.len(), other < cells.len(), index != other,
    ensures ({
        let updated = cells.update(index as int, replacement);
        let handler = YieldHandler::Cell(index);
        let invoke = if resumed_error { None } else { Some(handler_value(handler, updated)) };
        &&& handler_value(handler, updated) == replacement
        &&& invoke == if resumed_error { None } else { Some(replacement) }
        &&& handler_value(YieldHandler::Cell(other), updated) == cells[other as int]
    }),
{}

// Charge-eligible records in activation order. Uncharged Lua, API, pair,
// and forwarding records are omitted. Older unpaid records form a prefix.
enum NativeOwner {
    Dispatch(nat),
    Protected(nat),
    OverflowProtection(nat, bool), // The second field records whether a handler is installed.
    RecoveryClose,
}

struct NativeTrace {
    owners: Seq<NativeOwner>,
    parked: nat,
    floor: nat,
    depth: nat,
    running: bool,
}

struct HeapAdmission {
    direct: nat,
    full: bool,
    handler: bool,
    yieldable: bool,
}

enum NativeEvent {
    Resume(nat),
    Enter(NativeOwner, nat), // active direct dispatches affect admission only
    EnterProtection(nat, HeapAdmission),
    EnterOverflowProtection(nat, HeapAdmission),
    SyncUnwind(nat),
    PlainReturn(NativeOwner),
    CatchProtection(NativeOwner),
    Recover,
    CloseReturn,
    DiscardParked(nat),
    Yield(Seq<NativeOwner>),
    Fail,
    Complete,
}

spec fn native_trace_valid(s: NativeTrace) -> bool {
    &&& s.floor > 0
    &&& s.parked <= s.owners.len()
    &&& if s.running {
        s.depth == s.floor + s.owners.len() - s.parked
    } else {
        s.parked == s.owners.len() && s.depth + 1 == s.floor
    }
}

spec fn is_heap_dispatch(owner: NativeOwner) -> bool {
    matches!(owner, NativeOwner::Dispatch(_))
}

spec fn native_event_allowed(s: NativeTrace, event: NativeEvent) -> bool {
    match event {
        NativeEvent::Resume(_) => !s.running,
        NativeEvent::Enter(owner, direct) => s.running && match owner {
            NativeOwner::Dispatch(_) => s.depth + direct + 1 < 200,
            NativeOwner::RecoveryClose => s.depth == s.floor,
            _ => false,
        },
        NativeEvent::EnterProtection(_, entry) => s.running
            && heap_protection(s.depth as int + entry.direct + 1, entry.full, entry.handler, entry.yieldable)
                == HeapProtection::Target,
        NativeEvent::EnterOverflowProtection(_, entry) => s.running
            && heap_protection(s.depth as int + entry.direct + 1, entry.full, entry.handler, entry.yieldable)
                == HeapProtection::Recover,
        NativeEvent::PlainReturn(owner) => s.running && s.owners.len() > 0
            && s.owners.last() == owner
            && matches!(owner, NativeOwner::Dispatch(_) | NativeOwner::Protected(_)),
        NativeEvent::CatchProtection(owner) => s.running && s.owners.len() > 0
            && s.owners.last() == owner
            && matches!(owner, NativeOwner::Protected(_) | NativeOwner::OverflowProtection(..)),
        NativeEvent::Recover => s.running,
        NativeEvent::SyncUnwind(count) => s.running
            && count <= s.owners.len() - s.parked
            && (forall|i: int| s.owners.len() - count <= i < s.owners.len()
                ==> #[trigger] is_heap_dispatch(s.owners[i])),
        NativeEvent::CloseReturn => s.running && s.owners.len() > 0
            && matches!(s.owners.last(), NativeOwner::RecoveryClose),
        NativeEvent::DiscardParked(count) => s.running && s.depth == s.floor
            && count <= s.owners.len(),
        NativeEvent::Yield(_) | NativeEvent::Fail => s.running,
        NativeEvent::Complete => s.running && s.owners.len() == 0,
    }
}

spec fn next_native_trace(s: NativeTrace, event: NativeEvent) -> NativeTrace {
    match event {
        NativeEvent::Resume(outer) => NativeTrace {
            floor: outer + 1, depth: outer + 1, running: true, ..s
        },
        NativeEvent::Enter(owner, _) => NativeTrace {
            owners: s.owners.push(owner), depth: s.depth + 1, ..s
        },
        NativeEvent::EnterProtection(id, _) => NativeTrace {
            owners: s.owners.push(NativeOwner::Protected(id)), depth: s.depth + 1, ..s
        },
        NativeEvent::EnterOverflowProtection(id, entry) => NativeTrace {
            owners: s.owners.push(NativeOwner::OverflowProtection(id, entry.handler)),
            depth: s.depth + 1, ..s
        },
        NativeEvent::PlainReturn(_) | NativeEvent::CatchProtection(_) => NativeTrace {
            owners: s.owners.drop_last(),
            parked: if s.depth > s.floor { s.parked } else { (s.parked - 1) as nat },
            depth: if s.depth > s.floor { (s.depth - 1) as nat } else { s.depth },
            ..s
        },
        NativeEvent::SyncUnwind(count) => NativeTrace {
            owners: s.owners.take(s.owners.len() - count),
            depth: (s.depth - count) as nat, ..s
        },
        NativeEvent::Recover => NativeTrace {
            parked: s.owners.len(), depth: s.floor, ..s
        },
        NativeEvent::CloseReturn => NativeTrace {
            owners: s.owners.drop_last(), parked: (s.owners.len() - 1) as nat,
            depth: s.floor, ..s
        },
        NativeEvent::DiscardParked(count) => NativeTrace {
            owners: s.owners.take(s.owners.len() - count),
            parked: (s.owners.len() - count) as nat, ..s
        },
        NativeEvent::Yield(child) => NativeTrace {
            owners: s.owners + child, parked: s.owners.len() + child.len(),
            depth: (s.floor - 1) as nat, running: false, ..s
        },
        NativeEvent::Fail | NativeEvent::Complete => NativeTrace {
            parked: s.owners.len(), depth: (s.floor - 1) as nat, running: false, ..s
        },
    }
}

spec fn paid_native_owners(s: NativeTrace) -> Seq<NativeOwner> {
    s.owners.subrange(s.parked as int, s.owners.len() as int)
}

proof fn native_trace_transition(s: NativeTrace, event: NativeEvent)
    requires native_trace_valid(s), native_event_allowed(s, event),
    ensures
        native_trace_valid(next_native_trace(s, event)),
        match event {
            NativeEvent::PlainReturn(owner) | NativeEvent::CatchProtection(owner) => {
                let next = next_native_trace(s, event);
                &&& s.owners.last() == owner
                &&& next.owners == s.owners.drop_last()
                &&& (s.parked < s.owners.len()) <==> (next.depth + 1 == s.depth)
                &&& s.parked < s.owners.len() ==> {
                    &&& paid_native_owners(s).last() == owner
                    &&& paid_native_owners(next) =~= paid_native_owners(s).drop_last()
                }
                &&& s.parked == s.owners.len() ==> {
                    &&& next.depth == s.depth
                    &&& paid_native_owners(next).len() == 0
                }
            }
            NativeEvent::Enter(owner, _) =>
                paid_native_owners(next_native_trace(s, event)) =~= paid_native_owners(s).push(owner),
            NativeEvent::EnterProtection(id, _) => paid_native_owners(next_native_trace(s, event))
                =~= paid_native_owners(s).push(NativeOwner::Protected(id)),
            NativeEvent::EnterOverflowProtection(id, entry) => paid_native_owners(next_native_trace(s, event))
                =~= paid_native_owners(s).push(NativeOwner::OverflowProtection(id, entry.handler)),
            NativeEvent::SyncUnwind(count) => {
                let next = next_native_trace(s, event);
                &&& next.depth + count == s.depth
                &&& paid_native_owners(next) =~=
                    paid_native_owners(s).take(paid_native_owners(s).len() - count)
            },
            NativeEvent::Yield(child) => {
                let next = next_native_trace(s, event);
                &&& next.owners == s.owners + child
                &&& next.parked == next.owners.len()
                &&& next.depth + 1 == s.floor
            }
            NativeEvent::CloseReturn | NativeEvent::Recover => {
                &&& next_native_trace(s, event).depth == s.floor
                &&& paid_native_owners(next_native_trace(s, event)).len() == 0
            }
            NativeEvent::Fail | NativeEvent::Complete
                => next_native_trace(s, event).depth + 1 == s.floor,
            _ => true,
        },
{
}

// A marked admission error never takes the target's return path. If
// recovery stays synchronous it repays just the new charge. If a
// resumer catches it, restoring the floor parks all the live charges
// and removing this marker cannot repay a level a second time.
proof fn settle_overflow_protection(s: NativeTrace, id: nat, entry: HeapAdmission)
    requires
        native_trace_valid(s), s.running,
        !entry.full && (entry.handler || entry.yieldable),
        retry::native_protection_fails(s.depth as int + entry.direct + 1),
    ensures ({
        let enter = NativeEvent::EnterOverflowProtection(id, entry);
        let opened = next_native_trace(s, enter);
        let owner = NativeOwner::OverflowProtection(id, entry.handler);
        let catch = NativeEvent::CatchProtection(owner);
        let recovered = next_native_trace(opened, NativeEvent::Recover);
        let closed = next_native_trace(recovered, catch);
        &&& native_event_allowed(s, enter)
        &&& !native_event_allowed(s, NativeEvent::EnterProtection(id, entry))
        &&& opened.depth == s.depth + 1
        &&& !native_event_allowed(opened, NativeEvent::PlainReturn(owner))
        &&& native_event_allowed(opened, catch)
        &&& next_native_trace(opened, catch) == s
        &&& native_event_allowed(recovered, catch)
        &&& closed.owners == s.owners && closed.parked == s.owners.len()
        &&& closed.depth == s.floor && native_trace_valid(closed)
    }),
{
    let enter = NativeEvent::EnterOverflowProtection(id, entry);
    let opened = next_native_trace(s, enter);
    let catch = NativeEvent::CatchProtection(NativeOwner::OverflowProtection(id, entry.handler));
    native_trace_transition(s, enter);
    native_trace_transition(opened, catch);
    native_trace_transition(opened, NativeEvent::Recover);
    native_trace_transition(next_native_trace(opened, NativeEvent::Recover), catch);
    assert(opened.owners.drop_last() =~= s.owners);
}

// Within the reserve, a protected target can enter and return one
// charge even while an ordinary named dispatch would be refused.
proof fn protected_reserve(s: NativeTrace, id: nat, entry: HeapAdmission)
    requires
        native_trace_valid(s), s.running, !entry.full,
        200 < s.depth + entry.direct + 1 < 220,
    ensures ({
        let enter = NativeEvent::EnterProtection(id, entry);
        let opened = next_native_trace(s, enter);
        let leave = NativeEvent::PlainReturn(NativeOwner::Protected(id));
        &&& native_event_allowed(s, enter)
        &&& !native_event_allowed(s, NativeEvent::Enter(NativeOwner::Dispatch(id), entry.direct))
        &&& !native_event_allowed(s, NativeEvent::EnterOverflowProtection(id, entry))
        &&& opened.depth == s.depth + 1
        &&& native_event_allowed(opened, leave)
        &&& next_native_trace(opened, leave) == s
    }),
{
    let enter = NativeEvent::EnterProtection(id, entry);
    let opened = next_native_trace(s, enter);
    native_trace_transition(s, enter);
    native_trace_transition(opened, NativeEvent::PlainReturn(NativeOwner::Protected(id)));
    assert(opened.owners.drop_last() =~= s.owners);
}

// The floor suffices to identify the top record's payment only while
// every parked record is below every paid record. Appending a parked
// child without first exiting would let a parked return steal a charge.
proof fn splice_must_park(s: NativeTrace, child: Seq<NativeOwner>)
    requires
        native_trace_valid(s), s.running, s.parked < s.owners.len(), child.len() > 0,
    ensures
        s.depth > s.floor,
        (s.owners + child).last() == child.last(),
        next_native_trace(s, NativeEvent::Yield(child)).owners.last() == child.last(),
        next_native_trace(s, NativeEvent::Yield(child)).depth + 1 == s.floor,
{
    assert((s.owners + child)[s.owners.len() + child.len() - 1] == child.last());
}

enum ApiPark {
    DirectYield,
    PeerCallee(Seq<NativeOwner>),
    EnterTarget,
}

// A peer's synchronous callee supplies frames but no action target to
// park_api. A Rust API request can supply a new target without frames.
spec fn api_park_event(request: ApiPark) -> Option<NativeEvent> {
    match request {
        ApiPark::DirectYield => Some(NativeEvent::Yield(Seq::empty())),
        ApiPark::PeerCallee(child) => Some(NativeEvent::Yield(child)),
        ApiPark::EnterTarget => None,
    }
}

proof fn peer_api_park(s: NativeTrace, child: Seq<NativeOwner>, next_outer: nat)
    requires native_trace_valid(s), s.running,
    ensures ({
        let event = api_park_event(ApiPark::PeerCallee(child)).unwrap();
        let suspended = next_native_trace(s, event);
        let resumed = next_native_trace(suspended, NativeEvent::Resume(next_outer));
        &&& native_event_allowed(s, event)
        &&& native_event_allowed(suspended, NativeEvent::Resume(next_outer))
        &&& native_trace_valid(resumed)
        &&& resumed.owners == s.owners + child
        &&& resumed.parked == resumed.owners.len()
        &&& resumed.depth == resumed.floor
    }),
{
    let event = api_park_event(ApiPark::PeerCallee(child)).unwrap();
    native_trace_transition(s, event);
    native_trace_transition(next_native_trace(s, event), NativeEvent::Resume(next_outer));
}

spec fn admissible_native_events(s: NativeTrace, events: Seq<NativeEvent>) -> bool
    decreases events.len(),
{
    events.len() == 0 || (native_event_allowed(s, events.first())
        && admissible_native_events(next_native_trace(s, events.first()), events.drop_first()))
}

spec fn replay_native_events(s: NativeTrace, events: Seq<NativeEvent>) -> NativeTrace
    decreases events.len(),
{
    if events.len() == 0 {
        s
    } else {
        replay_native_events(next_native_trace(s, events.first()), events.drop_first())
    }
}

// Induction over any admitted sequence yields exact debt for the live
// suffix. Older yielded or recovered records may still produce results.
proof fn native_trace_owners(s: NativeTrace, events: Seq<NativeEvent>)
    requires native_trace_valid(s), admissible_native_events(s, events),
    ensures native_trace_valid(replay_native_events(s, events)),
    decreases events.len(),
{
    if events.len() != 0 {
        native_trace_transition(s, events.first());
        native_trace_owners(next_native_trace(s, events.first()), events.drop_first());
    }
}

// The budget after resume depends on the floor, not on how many
// suspended pcall/xpcall records are still available to catch errors.
proof fn resumed_native_budget(outer: nat, parked: Seq<Activation>, extra: nat)
    requires outer + 1 < 200,
    ensures
        (outer + 1 + extra < 200) <==> extra <= 198 - outer,
        outer == 1 ==> ((outer + 1 + extra < 200) <==> extra <= 197),
{}

// Count the suffix of active normal closes. A protected failure
// cancels the earlier native charge before any recovery callbacks.
spec fn depth(stack:Seq<Activation>,n:nat) -> nat
    decreases n,
{
    if n==0 || n>stack.len() {0}
    else {
        let prev=depth(stack,(n-1) as nat);
        match stack[n-1] {
            Activation::Closing(..) | Activation::Protected(..) => 0,
            Activation::Lua(frame) => if frame.closing.is_some() && !frame.native_dispatch {prev+1} else {prev},
            _ => prev,
        }
    }
}

    fn normal_close_depth(stack: &[Activation]) -> (out: usize)
        ensures out==depth(stack@,stack@.len()), out<=stack.len(),
    {
        // START RUST
        let mut i = stack.len();
        let mut count = 0;
        while i != 0
            invariant
                count+i<=stack.len(),
                count+depth(stack@,i as nat)==depth(stack@,stack@.len()),
            decreases i,
        {
            i -= 1;
            match &stack[i] {
                Activation::Closing(..) | Activation::Protected(..) => return count,
                Activation::Lua(frame) if frame.normal_close() && !frame.native_dispatch => count += 1,
                _ => {}
            }
        }
        count
        // END RUST
    }

    fn recovery_handler(frame: &Activation, resumed: bool) -> (out: Option<Value>)
        ensures out == match *frame {
            Activation::Protected(handler,_) if !resumed => handler,
            _ => None,
        },
    {
        // START RUST
        if resumed {
            return None;
        }
        match frame {
            Activation::Protected(handler, _) => handler.clone(),
            _ => None,
        }
        // END RUST
    }

spec fn target(method:Option<Value>) -> Value {
    match method {Some(f)=>f,None=>Value::Nil}
}

    fn suspend_closer(
        stack: &mut Stack,
        method: Option<Value>,
        value: Value,
        error: Value,
        message: String,
    ) -> (out: ByteExit)
        requires old(stack).len()<usize::MAX,
        ensures
            final(stack)@==old(stack)@.push(Activation::Closing(error,message)),
            out->TailCall_0==target(method), out->TailCall_1@==seq![value,error],
    {
        // START RUST
        stack.push(Activation::Closing(error.clone(), message));
        ByteExit::TailCall(
            method.unwrap_or(Value::Nil),
            super::close_arguments(value, Some(error)),
        )
        // END RUST
    }

    fn resume_closer(
        stack: &mut Stack,
        pending: &mut Option<Value>,
        resumed: &mut bool,
    ) -> (out: Option<String>)
        ensures ({
            let s=old(stack)@;
            if s.len()>0 && s.last() is Closing {
                &&& out==Some(s.last()->Closing_1)
                &&& final(stack)@==s.drop_last()
                &&& *final(pending)==Some(s.last()->Closing_0)
                &&& *final(resumed)
            } else {
                &&& out.is_none() && final(stack)@==s
                &&& *final(pending)==*old(pending) && *final(resumed)==*old(resumed)
            }
        }),
    {
        // START RUST
        if !matches!(stack.last(), Some(Activation::Closing(..))) {
            return None;
        }
        let Activation::Closing(error, message) = stack.pop()? else {
            return None;
        };
        *resumed = true;
        *pending = Some(error);
        Some(message)
        // END RUST
    }
}

verus! {
proof fn nearest(stack:Seq<Activation>,n:nat)
    requires n<=stack.len()<=usize::MAX,
    ensures match boundary(stack,n) {
        None => forall |j:int| 0<=j<n ==> !(stack[j] is Protected),
        Some((i,base)) => i<n && stack[i as int] is Protected
            && stack[i as int]->Protected_1==base
            && (forall |j:int| i<j<n ==> !(stack[j] is Protected)),
    },
    decreases n,
{
    if n>0 && !(stack[n-1] is Protected) { nearest(stack,(n-1) as nat); }
}

proof fn append(s:Seq<Activation>,f:Activation,n:nat)
    requires n<=s.len(),
    ensures boundary(s.push(f),n)==boundary(s,n),
    decreases n,
{
    if n>0 && !(s[n-1] is Protected) { append(s,f,(n-1) as nat); }
}

// Return from a nested closer. Its saved error can be distinct from the
// suspended outer one. Consume both in LIFO order without reapplying the
// protected handler or overwriting the message of the older activation.
fn nested(stack:&mut Stack,first:Value,second:Value,a:String,b:String,pending:&mut Option<Value>)
    -> (out:Option<(String,String)>)
    requires old(stack).len()+2<=usize::MAX,
    ensures out==Some((b,a)), *final(pending)==Some(first), final(stack)@==old(stack)@,
{
    suspend_closer(stack,Some(Value::Token(0)),Value::Token(1),first,a);
    suspend_closer(stack,Some(Value::Token(0)),Value::Token(1),second,b);
    let mut resumed=false;
    let inner=resume_closer(stack,pending,&mut resumed)?;
    assert(resumed && *pending==Some(second));
    resumed=false;
    let outer=resume_closer(stack,pending,&mut resumed)?;
    assert(resumed);
    Some((inner,outer))
}

#[derive(Clone,Copy)]
struct Failure {
    raw:Value,
    handled:Value,
}

#[derive(Clone,Copy)]
struct Report {
    method:Option<Value>,
    replacement:Option<Failure>,
}

struct Call {
    method:Value,
    value:Value,
    error:Value,
    handler:Option<Value>,
}

spec fn chosen(error:Failure,handler:Option<Value>) -> Value {
    if handler.is_some() {error.handled} else {error.raw}
}

spec fn latest(initial:Failure,reports:Seq<Report>,n:nat) -> Failure
    decreases n,
{
    if n==0 { initial }
    else if reports[n-1].replacement.is_some() { reports[n-1].replacement.unwrap() }
    else { latest(initial,reports,(n-1) as nat) }
}

spec fn ordered(calls:Seq<Call>,items:Seq<Value>,reports:Seq<Report>,initial:Failure,handler:Option<Value>) -> bool {
    forall |j:int| 0<=j<calls.len() ==> (
        #[trigger] calls[j].method==target(reports[j].method)
        && calls[j].value==items[items.len()-1-j]
        && calls[j].error==chosen(latest(initial,reports,j as nat),handler)
        && calls[j].handler==(if reports[j].replacement.is_some() {handler} else {None}))
}

// The stack prefix can contain other protected or suspended calls.
// A successful close resumes the saved error even if nested calls
// changed the current pending slot. A fresh error starts recovery again.
fn unwind(prefix:&mut Stack,closers:&mut CloseStack,handler:Option<Value>,base:Option<usize>,
          initial:Failure,reports:&Vec<Report>) -> (out:Option<(Vec<Call>,Value)>)
    requires
        old(prefix).len()+2<=usize::MAX,
        old(closers).values.len()==reports.len()==old(closers).registers.len(),
    ensures
        final(prefix)@==old(prefix)@,
        final(closers).values.len()==0 && final(closers).registers.len()==0,
        out.is_some(), out.unwrap().0.len()==reports.len(),
        ordered(out.unwrap().0@,old(closers).values@,reports@,initial,handler),
        out.unwrap().1==chosen(latest(initial,reports@,reports@.len()),handler),
{
    let marker=Activation::Protected(handler,base);
    let index=prefix.len();
    prefix.push(marker);
    let mut current=chosen_exec(initial,recovery_handler(&prefix[index],false));
    let mut calls=Vec::new();
    let ghost items=closers.values@;
    while calls.len()<reports.len()
        invariant
            prefix@==old(prefix)@.push(Activation::Protected(handler,base)),
            index==old(prefix).len(), index+2<=usize::MAX,
            calls.len()<=reports.len()==items.len(),
            items==old(closers).values@,
            closers.values.len()==closers.registers.len()==reports.len()-calls.len(),
            closers.values@==items.take(closers.values.len() as int),
            ordered(calls@,items,reports@,initial,handler),
            current==chosen(latest(initial,reports@,calls@.len()),handler),
        decreases reports.len()-calls.len(),
    {
        let i=calls.len();
        let report=reports[i];
        let resource=closers.pop_from(0)?;
        assert(resource==items[items.len()-1-i]);
        assert(closers.values@ =~= items.take(closers.values.len() as int));
        let ghost saved=prefix@;
        let request=suspend_closer(prefix,report.method,resource,current,String::new());
        let ByteExit::TailCall(method,args)=request;
        let mut resumed=false;
        let mut pending=None;
        match report.replacement {
            None => {
                resume_closer(prefix,&mut pending,&mut resumed)?;
            }
            Some(_) => {
                // The failed callback was above the original boundary.
                proof { append(saved,prefix@.last(),saved.len()); }
                assert(boundary(prefix@,prefix@.len())==Some((index,base)));
                prefix.pop();
            }
        }
        let (at,_)=protected_boundary(prefix)?;
        assert(at==index);
        let apply=recovery_handler(&prefix[at],resumed);
        current=match report.replacement {
            None => pending?,
            Some(error) => chosen_exec(error,apply),
        };
        let ghost prior=calls@;
        calls.push(Call{method,value:args[0],error:args[1],handler:apply});
        assert forall |j:int| 0<=j<calls.len() implies (
            #[trigger] calls@[j].method==target(reports@[j].method)
            && calls@[j].value==items[items.len()-1-j]
            && calls@[j].error==chosen(latest(initial,reports@,j as nat),handler)
            && calls@[j].handler==(if reports@[j].replacement.is_some() {handler} else {None})) by {
            if j<i { assert(prior[j].method==target(reports@[j].method)); }
        }
    }
    prefix.pop();
    Some((calls,current))
}

fn chosen_exec(error:Failure,handler:Option<Value>) -> (out:Value)
    ensures out==chosen(error,handler),
{
    if handler.is_some() { error.handled } else { error.raw }
}
}

#[path = "pending.rs"]
mod pending;

#[path = "ordinary.rs"]
mod ordinary;

#[path = "retry.rs"]
mod retry;

// Each item describes a protected call made from a suspended close
// callback. The youngest request is first, so a completed trace can be
// compared pointwise to its inputs. Transient errors from nested calls
// may overwrite pending before the next resume.
verus! {
struct Pause {
    resource:Value,
    method:Option<Value>,
    error:Value,
    message:String,
    handler:Option<Value>,
    replacement:Option<Value>,
}

type Reply = (Value,Option<String>,Option<Value>);

spec fn receipt(p:Pause) -> Reply {
    match p.replacement {
        Some(raw)=>(raw,None,p.handler),
        None=>(p.error,Some(p.message),None),
    }
}

fn nested_calls(stack:&mut Stack,pauses:&mut Vec<Pause>,pending:&mut Option<Value>)
    -> (out:Option<Vec<Reply>>)
    requires old(stack).len()+2*old(pauses).len()<=usize::MAX,
    ensures
        final(stack)@==old(stack)@,
        final(pauses).len()==0,
        out.is_some(),out.unwrap().len()==old(pauses).len(),
        forall |i:int| 0<=i<old(pauses).len() ==> #[trigger] out.unwrap()@[i]==receipt(old(pauses)@[i]),
        old(pauses).len()==0 ==> *final(pending)==*old(pending),
        old(pauses).len()>0 ==> *final(pending)==Some(receipt(old(pauses)@.last()).0),
    decreases old(pauses).len(),
{
    if pauses.is_empty() {return Some(Vec::new());}
    let ghost source=pauses@;
    let item=pauses.pop()?;
    let index=stack.len();
    stack.push(Activation::Protected(item.handler,Some(index)));
    let ghost mark=stack@;
    let request=suspend_closer(stack,item.method,item.resource,item.error,item.message);
    let ByteExit::TailCall(method,args)=request;
    assert(method==target(item.method) && args@==seq![item.resource,item.error]);
    let ghost parked=stack@;
    let mut trace=nested_calls(stack,pauses,pending)?;
    assert(stack@==parked);
    proof {append(mark,parked.last(),mark.len());}
    let (at,base)=protected_boundary(stack)?;
    assert(at==index && base==Some(index));
    let mut resumed=false;
    let message=match item.replacement {
        Some(raw)=>{
            stack.pop();
            *pending=Some(raw);
            None
        }
        None=>Some(resume_closer(stack,pending,&mut resumed)?),
    };
    assert(stack@==mark);
    let handler=recovery_handler(&stack[at],resumed);
    stack.pop();
    let error=(*pending)?;
    let ghost before=trace@;
    trace.push((error,message,handler));
    assert forall |i:int| 0<=i<source.len() implies #[trigger] trace@[i]==receipt(source[i]) by {
        if i<before.len() {
            assert(before[i]==receipt(source.drop_last()[i]));
        }
    }
    Some(trace)
}
}

// coroutine.close drops the suspended marker without resuming its
// original error. Assume no younger frame contributes a cleanup error.
// The projected frame has one attempted closer and an arbitrary remainder.
verus! {
fn abandon(stack:&mut Stack,mut closers:CloseStack,old_error:Value,method:Option<Value>,
           reports:&[Option<Value>])
    -> (out:Option<(super::Values,Vec<super::Values>,Option<Value>)>)
    requires
        old(stack).len()<usize::MAX,
        closers.registers.len()==closers.values.len()==reports.len()+1,
    ensures
        out.is_some(),final(stack)@==old(stack)@,
        out.unwrap().0@==seq![closers.values@.last(),old_error],
        out.unwrap().1.len()==reports.len(),
        out.unwrap().2==super::carried(None,reports@,reports.len() as int),
        forall |i:int| 0<=i<reports.len() ==> (#[trigger] out.unwrap().1@[i])@==
            match super::carried(None,reports@,i) {
                Some(e)=>seq![closers.values@[reports.len()-1-i],e],
                None=>seq![closers.values@[reports.len()-1-i]],
            },
{
    let ghost all=closers.values@;
    let resource=closers.pop_from(0)?;
    let action=suspend_closer(stack,method,resource,old_error,String::new());
    let ByteExit::TailCall(_,args)=action;
    let marker=stack.pop()?;
    assert(marker is Closing);
    let (calls,error)=super::unwind_trace(closers.values.as_slice(),reports,None);
    assert forall |i:int| 0<=i<reports.len() implies (#[trigger] calls@[i])@==
        match super::carried(None,reports@,i) {
            Some(e)=>seq![all[reports.len()-1-i],e],
            None=>seq![all[reports.len()-1-i]],
        } by {
        assert(closers.values@[reports.len()-1-i]==all[reports.len()-1-i]);
    }
    Some((args,calls,error))
}
}

verus! {
    spec fn lua_only(stack: Seq<Activation>, n: int) -> bool {
        forall |i:int| 0 <= i < n ==> (#[trigger] stack[i]) is Lua
    }

    spec fn heap_named_count(stack: Seq<Activation>, n: int) -> nat
        decreases n,
    {
        if n <= 0 {
            0
        } else {
            heap_named_count(stack, n - 1) + match stack[n - 1] {
                Activation::Lua(frame) if frame.native_dispatch => 1nat,
                _ => 0nat,
            }
        }
    }

    // Both parked and charged protection records block widening. A
    // charged-depth test alone would miss a parked protected boundary.
    proof fn lua_only_excludes_boundary(stack: Seq<Activation>, n: nat)
        requires n <= stack.len(), lua_only(stack, n as int),
        ensures boundary(stack, n).is_none(), charges(stack, n) == 0,
        decreases n,
    {
        if n > 0 {
            assert(stack[n - 1] is Lua);
            lua_only_excludes_boundary(stack, (n - 1) as nat);
        }
    }

    fn heap_retry_inputs(stack: &[Activation]) -> (out: (bool, usize))
        ensures
            out.0 == lua_only(stack@, stack@.len() as int),
            out.1 == heap_named_count(stack@, stack@.len() as int),
    {
        let mut only_lua = true;
        let mut marked = 0;
        let mut i = 0;
        while i < stack.len()
            invariant
                i <= stack.len(), marked <= i,
                only_lua == lua_only(stack@, i as int),
                marked == heap_named_count(stack@, i as int),
            decreases stack.len() - i,
        {
            if let Activation::Lua(frame) = &stack[i] {
                if frame.native_dispatch {
                    marked += 1;
                }
            } else {
                only_lua = false;
            }
            i += 1;
        }
        (only_lua, marked)
    }

    spec fn widen_base_throw(
        stack: Seq<Activation>, native: usize, retry: Option<usize>,
        base_throw: bool, bridge: bool,
    ) -> bool {
        &&& base_throw && bridge
        &&& retry.is_some() && retry.unwrap() < native
        &&& lua_only(stack, stack.len() as int)
        &&& heap_named_count(stack, stack.len() as int) == native - retry.unwrap()
    }

    // All of the positive depth difference must be represented by
    // marked Lua callers of this synchronous heap call.
    fn begin_heap_retry(
        stack: &[Activation], native: usize, retry: &mut Option<usize>,
        base_throw: bool, bridge: bool,
    ) -> (saved: Option<usize>)
        ensures
            saved == if widen_base_throw(stack@, native, *old(retry), base_throw, bridge) {
                *old(retry)
            } else { None },
            *final(retry) == if saved.is_some() { Some(native) } else { *old(retry) },
            saved.is_some() ==> boundary(stack@, stack@.len()).is_none()
                && charges(stack@, stack@.len()) == 0,
            boundary(stack@, stack@.len()).is_some() ==> saved.is_none(),
    {
        if base_throw && bridge {
            if let Some(depth) = *retry {
                if depth < native {
                    let (only_lua, marked) = heap_retry_inputs(stack);
                    if only_lua && marked == native - depth {
                        proof { lua_only_excludes_boundary(stack@, stack@.len()); }
                        *retry = Some(native);
                        return Some(depth);
                    }
                }
            }
        }
        None
    }

    // Both success and failure leave via the same restoration. The
    // native invocation may modify the field itself before it returns.
    fn scoped_heap_retry(
        stack: &[Activation], native: usize, retry: &mut Option<usize>,
        base_throw: bool, bridge: bool, invocation_retry: Option<usize>, success: bool,
    ) -> (out: (Option<usize>, bool))
        ensures
            out.1 == success,
            ({
                let applied = widen_base_throw(stack@, native, *old(retry), base_throw, bridge);
                &&& out.0 == if applied { Some(native) } else { *old(retry) }
                &&& *final(retry) == if applied { *old(retry) } else { invocation_retry }
                &&& applied ==> boundary(stack@, stack@.len()).is_none()
            }),
    {
        let saved = begin_heap_retry(stack, native, retry, base_throw, bridge);
        let at_invocation = *retry;
        *retry = invocation_retry;
        if let Some(depth) = saved {
            *retry = Some(depth);
        }
        (at_invocation, success)
    }

    // If the caller's live markers account for exactly the named
    // charges, an additional native charge cannot be disguised as one.
    proof fn heap_retry_rejects_other_charge(
        stack: Seq<Activation>, native: usize, retry: usize, additional: nat,
    )
        requires
            additional > 0,
            native == retry + heap_named_count(stack, stack.len() as int) + additional,
        ensures !widen_base_throw(stack, native, Some(retry), true, true),
    {}
}

verus! {
    spec fn marked_lua(entry: Activation) -> bool {
        matches!(entry, Activation::Lua(frame) if frame.native_dispatch)
    }

    // Updating the marker of one Lua activation changes exactly one
    // term. Replacing its status cannot add a protection boundary.
    proof fn replace_lua_marker_count(
        stack: Seq<Activation>, i: int, frame: Frame, end: int,
    )
        requires
            0 <= i < stack.len(), 0 <= end <= stack.len(),
            stack[i] is Lua,
        ensures
            heap_named_count(stack.update(i, Activation::Lua(frame)), end)
                + (if i < end && marked_lua(stack[i]) { 1int } else { 0int })
                == heap_named_count(stack, end)
                + (if i < end && frame.native_dispatch { 1int } else { 0int }),
        decreases end,
    {
        if end > 0 {
            replace_lua_marker_count(stack, i, frame, end - 1);
        }
    }

    spec fn live_heap_count(stack: Seq<Activation>, parked_prefix: int) -> int {
        heap_named_count(stack, stack.len() as int) - heap_named_count(stack, parked_prefix)
    }

    // A freshly entered Lua frame and a frame whose results have been
    // accepted both dispatch from a clear marker.
    fn mark_heap_step(
        stack: &mut Vec<Activation>, native: &mut usize,
        parked_prefix: usize, unmarked_depth: usize, direct: usize, named: bool,
    ) -> (admitted: bool)
        requires
            0 < old(stack)@.len(), parked_prefix < old(stack)@.len(),
            old(stack)@.last() is Lua, !marked_lua(old(stack)@.last()),
            *old(native) == unmarked_depth + live_heap_count(old(stack)@, parked_prefix as int),
            *old(native) + direct < usize::MAX,
        ensures
            admitted == (!named || *old(native) + direct + 1 < 200),
            final(stack)@.len() == old(stack)@.len(),
            final(stack)@.drop_last() == old(stack)@.drop_last(),
            final(stack)@.last() is Lua,
            marked_lua(final(stack)@.last()) == (named && admitted),
            *final(native) == unmarked_depth + live_heap_count(final(stack)@, parked_prefix as int),
    {
        let i = stack.len() - 1;
        let Activation::Lua(frame) = &stack[i] else { return false; };
        let closing = frame.closing;
        let mut marker = frame.native_dispatch;
        let admitted = begin_native_dispatch(native, &mut marker, direct, named);
        let row = Frame { closing, native_dispatch: marker };
        proof {
            replace_lua_marker_count(stack@, i as int, row, stack@.len() as int);
            replace_lua_marker_count(stack@, i as int, row, parked_prefix as int);
        }
        stack.set(i, Activation::Lua(row));
        assert(stack@.drop_last() =~= old(stack)@.drop_last());
        admitted
    }

    // Accepting a result clears the top frame's marker before the
    // next step, including when accepting those results fails.
    fn accept_heap_dispatch(
        stack: &mut Vec<Activation>, native: &mut usize, parked_prefix: usize, floor: usize, unmarked_depth: usize,
    ) -> (next_parked: usize)
        requires
            0 < old(stack)@.len(), parked_prefix <= old(stack)@.len(),
            old(stack)@.last() is Lua,
            floor <= unmarked_depth,
            parked_prefix == old(stack)@.len() ==> unmarked_depth == floor,
            *old(native) == unmarked_depth + live_heap_count(old(stack)@, parked_prefix as int),
        ensures
            next_parked == if parked_prefix == old(stack)@.len() {
                (parked_prefix - 1) as int
            } else { parked_prefix as int },
            final(stack)@.len() == old(stack)@.len(),
            final(stack)@.drop_last() == old(stack)@.drop_last(),
            final(stack)@.last() is Lua && !marked_lua(final(stack)@.last()),
            *final(native) == unmarked_depth + live_heap_count(final(stack)@, next_parked as int),
            *final(native) == if parked_prefix < old(stack)@.len() && marked_lua(old(stack)@.last()) {
                *old(native) - 1
            } else { *old(native) as int },
    {
        let i = stack.len() - 1;
        let Activation::Lua(frame) = &stack[i] else { return parked_prefix; };
        let closing = frame.closing;
        let mut marker = frame.native_dispatch;
        let next_parked = parked_prefix.min(i);
        proof {
            if parked_prefix <= i {
                heap_count_monotone(stack@, parked_prefix as int, i as int);
            }
        }
        end_native_dispatch(native, &mut marker, floor);
        let row = Frame { closing, native_dispatch: marker };
        proof {
            replace_lua_marker_count(stack@, i as int, row, stack@.len() as int);
            replace_lua_marker_count(stack@, i as int, row, next_parked as int);
        }
        stack.set(i, Activation::Lua(row));
        assert(stack@.drop_last() =~= old(stack)@.drop_last());
        next_parked
    }

    proof fn heap_count_monotone(stack: Seq<Activation>, low: int, high: int)
        requires 0 <= low <= high <= stack.len(),
        ensures heap_named_count(stack, low) <= heap_named_count(stack, high),
        decreases high - low,
    {
        if low < high {
            heap_count_monotone(stack, low, high - 1);
        }
    }

    // Synchronous recovery clears only the failed suffix. The native
    // floor and any protection charge below it remain available.
    fn repay_heap_suffix(
        stack: &mut Vec<Activation>, native: &mut usize, base: usize, floor: usize, first: usize,
    )
        requires
            first <= old(stack)@.len(), floor <= base,
            *old(native) == base + live_heap_count(old(stack)@, first as int),
        ensures
            *final(native) == base,
            final(stack)@.take(first as int) == old(stack)@.take(first as int),
            final(stack)@.len() == old(stack)@.len(),
            forall |i:int| first <= i < final(stack)@.len() ==> !marked_lua(#[trigger] final(stack)@[i]),
    {
        let ghost before = stack@;
        let mut i = first;
        while i < stack.len()
            invariant
                first <= i <= stack.len(), stack@.len() == before.len(), floor <= base,
                stack@.take(first as int) == before.take(first as int),
                heap_named_count(stack@, i as int) == heap_named_count(before, first as int),
                heap_named_count(stack@, first as int) == heap_named_count(before, first as int),
                *native == base + live_heap_count(stack@, first as int),
                forall |j:int| first <= j < i ==> !marked_lua(#[trigger] stack@[j]),
            decreases stack.len() - i,
        {
            if let Activation::Lua(frame) = &stack[i] {
                let closing = frame.closing;
                let mut marker = frame.native_dispatch;
                proof {
                    heap_count_monotone(stack@, i as int + 1, stack@.len() as int);
                    assert(!marker || *native > floor);
                }
                end_native_dispatch(native, &mut marker, floor);
                let row = Frame { closing, native_dispatch: marker };
                proof {
                    replace_lua_marker_count(stack@, i as int, row, stack@.len() as int);
                    replace_lua_marker_count(stack@, i as int, row, i as int + 1);
                    replace_lua_marker_count(stack@, i as int, row, first as int);
                }
                stack.set(i, Activation::Lua(row));
                assert(stack@.take(first as int) =~= before.take(first as int));
            }
            i += 1;
        }
    }

    // Coroutine recovery resets the number of live charges without
    // clearing the physical marker bits. No old bit counts as paid.
    fn park_heap_recovery(
        stack: &[Activation], native: &mut usize, floor: usize,
    ) -> (parked: usize)
        ensures
            parked == stack@.len(),
            *final(native) == floor,
            *final(native) == floor + live_heap_count(stack@, parked as int),
    {
        *native = floor;
        stack.len()
    }
    // The concrete frame constructor is unmarked. Step::End removes
    // that ready frame after the last acceptance has repaid any mark.
    proof fn unmarked_frame_bounds(stack: Seq<Activation>, frame: Frame)
        requires !frame.native_dispatch,
        ensures
            heap_named_count(stack.push(Activation::Lua(frame)), stack.len() as int + 1)
                == heap_named_count(stack, stack.len() as int),
            stack.push(Activation::Lua(frame)).drop_last() == stack,
    {
        let after = stack.push(Activation::Lua(frame));
        assert(after.drop_last() =~= stack);
        pushed_frame_preserves_prefix_count(stack, frame, stack.len() as int);
    }

    proof fn pushed_frame_preserves_prefix_count(stack: Seq<Activation>, frame: Frame, end: int)
        requires 0 <= end <= stack.len(),
        ensures
            heap_named_count(stack.push(Activation::Lua(frame)), end) == heap_named_count(stack, end),
        decreases end,
    {
        if end > 0 {
            assert(stack.push(Activation::Lua(frame))[end - 1] == stack[end - 1]);
            pushed_frame_preserves_prefix_count(stack, frame, end - 1);
        }
    }

    // At a Lua-only synchronous retry point, the local ledger has no
    // parked prefix or protection charge. The difference accepted by
    // the base-throw guard is exactly the outstanding named dispatches.
    proof fn concrete_bridge_retry_accounting(stack: Seq<Activation>, native: usize, retry: usize)
        requires
            lua_only(stack, stack.len() as int),
            native == retry + live_heap_count(stack, 0),
        ensures
            widen_base_throw(stack, native, Some(retry), true, true)
                == (heap_named_count(stack, stack.len() as int) > 0),
    {}

}
