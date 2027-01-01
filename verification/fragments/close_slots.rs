//! Structural close-list projection used by both finalization and transitions.
//! The concrete register/slot pop is still pinned to bytevm.rs.
use super::Slot;
use vstd::prelude::*;

verus! {
pub(crate) struct CloseSlots {
    pub(crate) registers: Vec<usize>,
    pub(crate) values: Vec<Slot>,
}

impl CloseSlots {
    pub(crate) fn pop_from(&mut self, reg: usize) -> (out: Option<Slot>)
        requires old(self).registers.len() == old(self).values.len(),
        ensures ({
            let regs = old(self).registers@;
            let vals = old(self).values@;
            if regs.len() > 0 && regs.last() >= reg {
                &&& out == Some(vals.last())
                &&& final(self).registers@ == regs.drop_last()
                &&& final(self).values@ == vals.drop_last()
            } else {
                &&& out.is_none()
                &&& final(self).registers@ == regs
                &&& final(self).values@ == vals
            }
        }),
    {
        // START RUST
        if *self.registers.last()? < reg {
            return None;
        }
        self.registers.pop();
        self.values.pop()
        // END RUST
    }
}
}
