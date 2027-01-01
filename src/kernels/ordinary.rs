//! Kernels proved by verification/fragments/ordinary.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Slot;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Value;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum CloseDecision {
    Bypass,
    Reuse,
    Transform(Value),
}

// The innermost ordinary xpcall owns its handler until every protected
// scope has closed. Resumable frames use their own activation stack.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct CloseHandler {
    pub(crate) function: Value,
    pub(crate) slot: Option<Slot>,
    pub(crate) thread: usize,
    pub(crate) depth: usize,
    pub(crate) finalizing: bool,
    pub(crate) transformed: bool,
    // The handler runs on the callback stack, but coroutine recovery owns the closers.
    pub(crate) defer_closers: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures ({
        let prior=*old(active);
        if prior.is_some() && owns(prior.unwrap(),thread,depth,finalizing) && !exiting && !closing {
            let h=prior.unwrap();
            *final(active)==Some(updated(h,false))
                && out==if h.transformed { CloseDecision::Reuse } else { CloseDecision::Transform(h.function) }
        } else {
            *final(active)==prior && out==CloseDecision::Bypass
        }
    }),
))]
pub(crate) fn begin_close_error(
    active: &mut Option<CloseHandler>,
    thread: usize,
    depth: usize,
    finalizing: bool,
    exiting: bool,
    closing: bool,
) -> CloseDecision {
    let Some(handler) = active else {
        return CloseDecision::Bypass;
    };
    if handler.thread != thread
        || handler.depth != depth
        || handler.finalizing != finalizing
        || exiting
        || closing
    {
        return CloseDecision::Bypass;
    }
    if handler.transformed {
        handler.transformed = false;
        CloseDecision::Reuse
    } else {
        CloseDecision::Transform(handler.function.clone())
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures *final(active)==if transformed && old(active).is_some() {
        Some(updated(old(active).unwrap(),true))
    } else { *old(active) },
))]
pub(crate) fn record_close_success(active: &mut Option<CloseHandler>, transformed: bool) {
    if let (true, Some(handler)) = (transformed, active) {
        handler.transformed = true;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==if active.is_some() && !active.unwrap().transformed {
        Some(active.unwrap().function)
    } else { None },
))]
pub(crate) fn finish_close_error(active: Option<CloseHandler>) -> Option<Value> {
    match active {
        Some(handler) if !handler.transformed => Some(handler.function),
        _ => None,
    }
}

// Return the callback's pending close targets to the coroutine only
// after its message handler has transformed the error.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out == (transformed && old(active).is_some() && old(active).unwrap().defer_closers),
        *final(active) == if out { Some(updated(old(active).unwrap(), true)) } else { *old(active) },
))]
pub(crate) fn defer_error_closers(active: &mut Option<CloseHandler>, transformed: bool) -> bool {
    let (true, Some(handler)) = (transformed, active) else {
        return false;
    };
    if !handler.defer_closers {
        return false;
    }
    handler.transformed = true;
    true
}
