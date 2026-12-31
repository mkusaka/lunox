//! Kernels proved by verification/fragments/pending.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Slot;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Value;
#[cfg(not(verus_keep_ghost))]
use crate::vm::bytevm::CloseStack;
#[cfg(not(verus_keep_ghost))]
use crate::vm::bytevm::PendingClose;
#[cfg(not(verus_keep_ghost))]
use crate::vm::bytevm::live_result;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum CloseAction {
    Continue,
    Call(Slot),
    Return(usize),
}

// The live registers hold the results throughout closing. Store only
// their count, so debugger writes can release overwritten objects.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(closers).registers.len()==old(closers).values.len(),
    ensures ({
        let regs=old(closers).registers@;
        let vals=old(closers).values@;
        let p=*old(pending);
        if p.is_some() && regs.len()>0 && regs.last()>=p.unwrap().0 {
            &&& out==CloseAction::Call(vals.last())
            &&& final(closers).registers@==regs.drop_last()
            &&& final(closers).values@==vals.drop_last()
            &&& *final(pending)==p
        } else {
            &&& out==if p.is_some() {done(p.unwrap().1)} else {CloseAction::Continue}
            &&& final(closers).registers@==regs
            &&& final(closers).values@==vals
            &&& final(pending).is_none()
        }
    }),
))]
pub(crate) fn advance_close(closers: &mut CloseStack, pending: &mut PendingClose) -> CloseAction {
    let Some((level, _)) = pending.as_ref() else {
        return CloseAction::Continue;
    };
    if let Some(value) = closers.pop_from(*level) {
        return CloseAction::Call(value);
    }
    match pending.take() {
        Some((_, Some(values))) => CloseAction::Return(values),
        _ => CloseAction::Continue,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() == (begin<=regs && begin<=end && end<=regs+spill),
        out.is_some() ==> begin+out.unwrap()==end,
))]
pub(crate) fn pending_count(begin: usize, end: usize, regs: usize, spill: usize) -> Option<usize> {
    if begin > regs || end < begin || (end > regs && end - regs > spill) {
        return None;
    }
    Some(end - begin)
}

// Validate the entire saved interval before replacing any pending value.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() == (start+old(values).len()<=regs.len()),
        final(values).len()==old(values).len(),
        out.is_none() ==> final(values)@==old(values)@,
        out.is_some() ==> forall |j:int| 0<=j<old(values).len() ==>
            #[trigger] final(values)@[j]==regs@[start+j],
))]
pub(crate) fn commit_return(start: usize, regs: &[Slot], values: &mut [Value]) -> Option<()> {
    let end = start.checked_add(values.len())?;
    if end > regs.len() {
        return None;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i<=values.len()==old(values).len(),
            start+values.len()==end<=regs.len(),
            forall |j:int| 0<=j<i ==> #[trigger] values@[j]==regs@[start+j],
        decreases values.len()-i,
    ))]
    while i < values.len() {
        values[i] = live_result(&regs[start + i]);
        i += 1;
    }
    Some(())
}
