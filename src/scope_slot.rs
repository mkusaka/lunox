//! VM adapters used by the shared callback scope.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) trait ScopeSlot<T> {
        spec fn installed(&self) -> T;

        fn swap_slot(&mut self, value: T) -> (old_value: T)
            ensures old_value == old(self).installed(), final(self).installed() == value;
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) trait ScopeSlot<T> {
    fn swap_slot(&mut self, value: T) -> T;
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) trait ScopeCall<S, R> {
    fn run(self, state: &mut S) -> R;
}

#[cfg(not(verus_keep_ghost))]
impl<S, R, F: FnOnce(&mut S) -> R> ScopeCall<S, R> for F {
    #[inline(always)]
    fn run(self, state: &mut S) -> R {
        self(state)
    }
}
