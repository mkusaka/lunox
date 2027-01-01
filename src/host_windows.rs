//! Inactive register windows used by the Linux C stack debugger.
use super::{Lua, Rc, RefCell, Slot, Value, Values};
use std::{ops::Range, rc::Weak};

pub(super) struct Window {
    start: usize,
    values: Rc<RefCell<Values>>,
}

impl Window {
    fn record_return(&mut self, base: usize, registers: &[Slot]) {
        let mut values = self.values.borrow_mut();
        if base < self.start {
            values.splice(..0, std::iter::repeat_n(Value::Nil, self.start - base));
            self.start = base;
        }
        let offset = base - self.start;
        let end = offset + registers.len();
        if end > values.len() {
            values.resize(end, Value::Nil);
        }
        for (value, register) in values[offset..end].iter_mut().zip(registers) {
            *value = register.borrow().clone();
        }
    }

    pub(super) fn overwrite(&self, start: usize, count: usize) {
        let mut values = self.values.borrow_mut();
        let end = (start + count).saturating_sub(self.start).min(values.len());
        let start = start.saturating_sub(self.start).min(end);
        values[start..end].fill(Value::Nil);
    }

    pub(super) fn reveal(&self, registers: &[Slot]) {
        let values = std::mem::take(&mut *self.values.borrow_mut());
        for (cell, value) in registers.iter().skip(self.start).zip(values) {
            if !matches!(value, Value::Nil) && matches!(*cell.borrow(), Value::Nil) {
                cell.replace(value);
            }
        }
    }
}

#[derive(Default)]
pub(super) struct Windows(Vec<Weak<RefCell<Values>>>);

impl Windows {
    fn save(&mut self, start: usize, values: Values) -> Window {
        let values = Rc::new(RefCell::new(values));
        if self.0.len() == self.0.capacity() {
            self.0.retain(|window| window.strong_count() != 0);
            // Keep room for new windows even if pruning only found a few dead rows.
            self.0.reserve(self.0.len());
        }
        self.0.push(Rc::downgrade(&values));
        Window { start, values }
    }

    // Only the published registers are roots. Lua clears inactive stack
    // slots during the atomic traversal, before arena IDs can be reused.
    pub(super) fn clear(&mut self) {
        for window in self.0.drain(..).filter_map(|values| values.upgrade()) {
            window.borrow_mut().clear();
        }
    }
}

impl Lua {
    pub(super) fn save_return_window(&mut self, owner: usize, registers: &[Slot]) {
        let count = self.debug_state.locals.len();
        let Some(row) = count.checked_sub(2) else {
            return;
        };
        let caller = &mut self.debug_state.locals[row];
        let Some(base) = caller.registered_call_base(owner) else {
            return;
        };
        if let Some(window) = &mut caller.retired_window
            && !window.values.borrow().is_empty()
        {
            // A shorter return only covers part of the caller's old stack.
            window.record_return(base, registers);
            return;
        }
        let values = registers.iter().map(|slot| slot.borrow().clone()).collect();
        let windows = &mut self.peer.as_mut().unwrap().windows;
        caller.retired_window = Some(windows.save(base, values));
    }

    pub(super) fn prepare_call_window(
        &mut self,
        owner: usize,
        base: usize,
        nargs: usize,
        registers: &[Slot],
    ) {
        let row = self.debug_state.locals.len() - 1;
        let caller = &mut self.debug_state.locals[row];
        caller.entry_window = None;
        let Some(retired) = &caller.retired_window else {
            return;
        };
        let Some(f) = self.byte_functions.get(&owner) else {
            return;
        };
        if f.proto.flags & 3 != 0 {
            return;
        }
        let saved = retired.values.borrow();
        if saved.is_empty() {
            return;
        }
        let start = nargs.max(usize::from(f.proto.num_params));
        let end = usize::from(f.proto.max_stack);
        let window = base + start..base + end;
        let values = read_window(window, registers, retired.start, &saved);
        if values.iter().all(|value| matches!(value, Value::Nil)) {
            return;
        }
        let windows = &mut self.peer.as_mut().unwrap().windows;
        caller.entry_window = Some((owner, windows.save(start, values)));
    }

    pub(super) fn enter_call_window(&mut self, target: Option<usize>) -> Option<Window> {
        let count = self.debug_state.locals.len();
        let caller = self.debug_state.locals.get_mut(count.checked_sub(2)?)?;
        let (owner, window) = caller.entry_window.take()?;
        (target == Some(owner)).then_some(window)
    }
}

fn read_window(
    window: Range<usize>,
    registers: &[Slot],
    saved_start: usize,
    saved: &[Value],
) -> Values {
    window
        .map(|index| {
            if let Some(cell) = registers.get(index) {
                cell.borrow().clone()
            } else {
                index
                    .checked_sub(saved_start)
                    .and_then(|i| saved.get(i))
                    .cloned()
                    .unwrap_or(Value::Nil)
            }
        })
        .collect()
}
