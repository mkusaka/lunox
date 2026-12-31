//! Kernels proved by verification/finalization.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// Partition against the first mark, before any temporary roots are added.
#[cfg_attr(verus_keep_ghost, verus_spec(keep =>
    requires old(pending).len()<usize::MAX,
    ensures
        keep==live,
        final(pending)@==if live { old(pending)@ } else { old(pending)@.push(id) },
))]
pub(crate) fn pend_finalizer(id: usize, live: bool, pending: &mut Vec<usize>) -> bool {
    if !live {
        pending.push(id);
    }
    live
}

// A collection can itself begin in a hook. Save the old flag before
// any finalizer runs and restore it when the batch is complete.
#[cfg_attr(verus_keep_ghost, verus_spec(prior =>
    ensures *final(active), *final(hooks), prior==*old(hooks),
))]
pub(crate) fn begin_finalization(active: &mut bool, hooks: &mut bool) -> bool {
    *active = true;
    let prior = *hooks;
    *hooks = true;
    prior
}
