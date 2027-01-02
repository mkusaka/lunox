//! Pending math.min/max scan state, proved by verification/math_order.rs.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Keep the winning index because __lt can edit either operand's slot.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct ExtremeScan {
    pub(crate) maximum: bool,
    pub(crate) best: usize,
    pub(crate) next: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ExtremeScan {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out.maximum == maximum, out.best == 0, out.next == 1,
    ))]
    pub(crate) fn new(maximum: bool) -> Self {
        Self {
            maximum,
            best: 0,
            next: 1,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out == if self.maximum { (self.best, self.next) } else { (self.next, self.best) },
    ))]
    pub(crate) fn operands(&self) -> (usize, usize) {
        if self.maximum {
            (self.best, self.next)
        } else {
            (self.next, self.best)
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).next < usize::MAX,
        ensures final(self).maximum == old(self).maximum,
            final(self).next == old(self).next + 1,
            final(self).best == if better { old(self).next } else { old(self).best },
    ))]
    pub(crate) fn accept(&mut self, better: bool) {
        if better {
            self.best = self.next;
        }
        self.next += 1;
    }
}
