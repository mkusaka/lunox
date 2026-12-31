//! Kernels proved by verification/handler_frames.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::NATIVE_LIMIT;

// Keep the admission check total even if an outer error handler has
// already exhausted the ordinary native budget.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(full =>
    ensures full == (depth as int + pending as int + 1 >= 200),
))]
pub(crate) fn native_call_full(depth: usize, pending: usize) -> bool {
    depth >= NATIVE_LIMIT - 1 || pending >= NATIVE_LIMIT - 1 - depth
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
