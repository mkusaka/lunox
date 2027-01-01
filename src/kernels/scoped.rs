//! Keep a temporarily installed VM slot local to one callback.
use crate::scope_slot::{ScopeCall, ScopeSlot};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// The action may write the slot, and its outcome may itself be an error
// or a suspended result. Neither can bypass the exchange back.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures active.is_some() ==> final(state).installed() == old(state).installed(),
        out.1.is_some() == active.is_some(),
))]
pub(crate) fn scoped<S: ScopeSlot<T>, T, R, C: ScopeCall<S, R>>(
    state: &mut S,
    active: Option<T>,
    call: C,
) -> (R, Option<T>) {
    let saved = match active {
        Some(value) => Some(state.swap_slot(value)),
        None => None,
    };
    let result = call.run(state);
    let installed = match saved {
        Some(value) => Some(state.swap_slot(value)),
        None => None,
    };
    (result, installed)
}
