//! Kernels proved by verification/fragments/live_close.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Slot;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        registers.len()==old(cells).len(),
        sorted(registers@),
        forall |j:int| 0<=j<registers.len() ==> #[trigger] registers@[j]<current.len(),
    ensures
        out.is_some(), final(cells).len()==old(cells).len(),
        forall |j:int| 0<=j<registers.len() ==> #[trigger] final(cells)@[j] ==
            if registers@[j]>=base {current@[registers@[j] as int]} else {old(cells)@[j]},
))]
pub(crate) fn rebind_closers(
    registers: &[usize],
    cells: &mut [Slot],
    current: &[Slot],
    base: usize,
) -> Option<()> {
    let mut i = registers.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i<=registers.len()==cells.len()==old(cells).len(),
            sorted(registers@),
            forall |j:int| 0<=j<registers.len() ==> #[trigger] registers@[j]<current.len(),
            forall |j:int| 0<=j<i ==> #[trigger] cells@[j]==old(cells)@[j],
            forall |j:int| i<=j<registers.len() ==> #[trigger] cells@[j]==current@[registers@[j] as int]
                && registers@[j]>=base,
        decreases i,
    ))]
    while i != 0 {
        i -= 1;
        let reg = registers[i];
        if reg < base {
            return Some(());
        }
        *cells.get_mut(i)? = current.get(reg)?.clone();
    }
    Some(())
}
