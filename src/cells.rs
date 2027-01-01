//! The boundary between a frame's register file and the transfer kernels.

use crate::vm::{Slot, Value, Values};
use std::cell::RefCell;
use std::rc::Rc;

/// The registers as the kernels see them: one value per index. Every index
/// has its own cell, so a write changes one value here. A closure holding
/// the same cell sees it too. verification/stack.rs gives each method a
/// contract and assumes it of this implementation.
pub(crate) trait Cells {
    fn width(&self) -> usize;
    fn get(&self, n: usize) -> Value;
    fn set(&mut self, n: usize, value: Value);
    /// Append a new cell.
    fn push(&mut self, value: Value);
    /// Drop cells from the end, or append nil cells.
    fn resize(&mut self, len: usize);
    #[cfg(feature = "c-host")]
    fn truncate(&mut self, end: usize);
}

/// Picks from a suffix of an argument list of len values, or None when the
/// pick needs the whole list.
pub(crate) trait Selector {
    fn select_tail(&self, index: &Value, len: usize, tail: &[Value]) -> Option<Values>;
}

/// Registers that can take a new cell. verification/aliasing.rs gives both
/// methods a contract and assumes it of this implementation.
pub(crate) trait Detach {
    fn width(&self) -> usize;
    /// Give one register a new cell with the same value.
    fn detach(&mut self, n: usize);
}

impl Detach for Rc<Vec<Slot>> {
    #[inline]
    fn width(&self) -> usize {
        self.len()
    }

    // CLOSE calls this once per register, so keep the loop free of calls.
    #[inline(always)]
    fn detach(&mut self, n: usize) {
        let cell = &mut Rc::make_mut(self)[n];
        let value = cell.borrow().clone();
        *cell = Rc::new(RefCell::new(value));
    }
}

impl Cells for Rc<Vec<Slot>> {
    #[inline]
    fn width(&self) -> usize {
        self.len()
    }

    #[inline]
    fn get(&self, n: usize) -> Value {
        self[n].borrow().clone()
    }

    #[inline]
    fn set(&mut self, n: usize, value: Value) {
        self[n].replace(value);
    }

    #[inline]
    fn push(&mut self, value: Value) {
        Rc::make_mut(self).push(Rc::new(RefCell::new(value)));
    }

    fn resize(&mut self, len: usize) {
        Rc::make_mut(self).resize_with(len, || Rc::new(RefCell::new(Value::Nil)));
    }

    #[cfg(feature = "c-host")]
    #[inline]
    fn truncate(&mut self, end: usize) {
        Rc::make_mut(self).truncate(end);
    }
}
