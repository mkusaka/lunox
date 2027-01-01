//! Kernels proved by verification/handler_frames.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::NATIVE_LIMIT;

// luaE_checkcstack rejects entry at the ordinary limit and at the
// end of the error-handler reserve, but admits calls between them.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(error =>
    ensures error == native_call_error_at(depth as int + pending as int + 1),
))]
pub(crate) fn native_call_full(depth: usize, pending: usize) -> Option<&'static str> {
    match depth.saturating_add(pending).saturating_add(1) {
        NATIVE_LIMIT => Some("C stack overflow"),
        level if level >= NATIVE_LIMIT / 10 * 11 => Some("error in error handling"),
        _ => None,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) open spec fn native_call_error_at(level: int) -> Option<&'static str> {
        if level == 200 { Some("C stack overflow") }
        else if level >= 220 { Some("error in error handling") }
        else { None }
    }
}

// Admit one direct library runner. Nested synchronous callbacks need
// their own protected boundary while the first runner is still live.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(saved =>
    ensures
        saved.is_some() == library_heap_admitted(library, protected, *old(active)),
        saved.is_some() ==> saved == Some(*old(active))
            && *final(active) == (*old(active) || library != 0),
        saved.is_none() ==> *final(active) == *old(active),
))]
pub(crate) fn enter_library_heap(
    active: &mut bool,
    library: usize,
    protected: usize,
) -> Option<bool> {
    let outer = *active;
    if library == protected || !outer {
        *active = outer || library != 0;
        Some(outer)
    } else {
        None
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(returned =>
    ensures *final(active) == saved, returned == outcome,
))]
pub(crate) fn leave_library_heap<T>(active: &mut bool, saved: bool, outcome: T) -> T {
    *active = saved;
    outcome
}
