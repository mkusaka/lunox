//! Kernels proved by verification/frame.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Slot;
#[cfg(not(verus_keep_ghost))]
use crate::vm::gc::Parked;
#[cfg(not(verus_keep_ghost))]
use std::rc::Rc;

// Error unwinding can detach only the active suffix of this thread
// and protection depth. A previous unwind may have detached it already.
#[cfg_attr(verus_keep_ghost, verus_spec(first =>
    ensures
        first<=frames.len(),
        forall |j:int| first<=j<frames.len() ==> #[trigger] eligible(frames@[j],thread,depth),
        first>0 ==> !eligible(frames@[first-1],thread,depth),
))]
pub(crate) fn parked_suffix(frames: &[Parked], thread: usize, depth: usize) -> usize {
    let mut n = frames.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n<=frames.len(),
            forall |j:int| n<=j<frames.len() ==> #[trigger] eligible(frames@[j],thread,depth),
        decreases n,
    ))]
    while n != 0 {
        let frame = &frames[n - 1];
        if frame.thread != thread || frame.depth != depth || frame.detached {
            return n;
        }
        n -= 1;
    }
    n
}

// A nested call can replace the value inside a register without
// changing its slot. CLOSE, on the other hand, can detach a captured
// register while preserving its current value. Compare identity only.
#[cfg_attr(verus_keep_ghost, verus_spec(kept =>
    ensures
        kept<=old.len(), kept<=want.len(),
        old@.take(kept as int)==want@.take(kept as int),
        kept<old.len() && kept<want.len() ==> old@[kept as int]!=want@[kept as int],
))]
pub(crate) fn slot_prefix(old: &[Slot], want: &[Slot]) -> usize {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n<=old.len(), n<=want.len(),
            forall |j:int| 0<=j<n ==> old@[j]==want@[j],
        decreases old.len()-n,
    ))]
    while n < old.len() && n < want.len() && Rc::ptr_eq(&old[n], &want[n]) {
        n += 1;
    }
    n
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        base<=old(slots).len(),
        base+regs.len()+captures.len()<=usize::MAX,
    ensures
        final(slots)@ =~= old(slots)@.take(base as int)+regs@+captures@,
))]
pub(crate) fn root_slots(slots: &mut Vec<Slot>, base: usize, regs: &[Slot], captures: &[Slot]) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost original=slots@;
    }
    let old = &slots[base..];
    let fixed = slot_prefix(old, regs);
    let shared = if fixed == regs.len() {
        slot_prefix(&old[fixed..], captures)
    } else {
        0
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(original.take(base+fixed+shared) =~= original.take(base as int)+regs@.take(fixed as int)+captures@.take(shared as int));
    }
    slots.truncate(base + fixed + shared);
    slots.extend_from_slice(&regs[fixed..]);
    slots.extend_from_slice(&captures[shared..]);
}
