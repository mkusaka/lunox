//! Aligned register and cell lists of a Lua frame's close targets.
#[cfg(verus_keep_ghost)]
use super::*;

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == (registers@.len() == 0 || registers@.last() < reg),
))]
pub(crate) fn close_register_in_order(registers: &[usize], reg: usize) -> bool {
    !matches!(registers.last(), Some(&last) if last >= reg)
}

// The caller has checked order and closability before committing either list.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires old(registers).len() == old(slots).len(),
        old(registers)@.len() == 0 || old(registers)@.last() < reg,
    ensures final(registers)@ == old(registers)@.push(reg),
        final(slots)@ == old(slots)@.push(slot),
))]
pub(crate) fn push_close_register<C>(
    registers: &mut Vec<usize>,
    slots: &mut Vec<C>,
    reg: usize,
    slot: C,
) {
    slots.push(slot);
    registers.push(reg);
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(registers).len() == old(slots).len(),
    ensures if old(registers)@.len() > 0 && old(registers)@.last() >= reg {
        out == Some(old(slots)@.last()) && final(registers)@ == old(registers)@.drop_last()
            && final(slots)@ == old(slots)@.drop_last()
    } else {
        out.is_none() && final(registers)@ == old(registers)@ && final(slots)@ == old(slots)@
    },
))]
pub(crate) fn pop_close_register<C>(
    registers: &mut Vec<usize>,
    slots: &mut Vec<C>,
    reg: usize,
) -> Option<C> {
    if *registers.last()? < reg {
        return None;
    }
    registers.pop();
    slots.pop()
}
