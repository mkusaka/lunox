//! Kernels proved by verification/refusal.rs: every request that can be
//! refused comes before the first write.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::collectable::{Reserving, Staged};

/// One refusable change: ask, reserve, then write.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out is Err ==> final(change).contents() == old(change).contents(),
        out is Ok ==> final(change).contents() == old(change).intended(),
))]
pub(crate) fn staged<S: Staged>(change: &mut S) -> Result<(), S::Error> {
    match change.approve() {
        Ok(()) => {}
        Err(error) => return Err(error),
    }
    match change.reserve() {
        Ok(()) => {}
        Err(error) => return Err(error),
    }
    change.commit();
    Ok(())
}

/// Hands a finalizer batch back to run only once the calls have their room.
/// A refused batch waits on the deferred list, still registered.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(vm).deferred().len() == 0,
    ensures
        final(vm).registered() == old(vm).registered(),
        match out {
            Some(batch) => batch@ == pending@ && final(vm).deferred() == old(vm).deferred()
                && old(vm).unrun() == 0 && final(vm).unrun() == batch@.len(),
            None => final(vm).deferred() == pending@ && final(vm).unrun() == old(vm).unrun(),
        },
))]
pub(crate) fn offer<R: Reserving>(vm: &mut R, pending: Vec<usize>) -> Option<Vec<usize>> {
    if vm.batch_left() != 0 || vm.running() || !vm.reserve_frames() || !vm.reserve_host() {
        vm.defer(pending);
        None
    } else {
        // No mark may run from here until the batch has started.
        vm.publish(pending.len());
        Some(pending)
    }
}
