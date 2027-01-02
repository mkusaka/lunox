//! Inactive register windows used by the Linux C stack debugger.
use super::{Lua, Rc, RefCell, Slot, Value, Values};
use std::{collections::HashMap, ops::Range, rc::Weak};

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
pub(super) struct Windows {
    registers: Vec<Weak<RefCell<Values>>>,
    // C API stacks can be re-entered from a callback. Keep each native
    // frame's retired suffix separate so an inner resize cannot overwrite
    // the outer call's inactive registers.
    api: HashMap<(usize, usize), (usize, Values)>,
    entries: HashMap<(usize, usize), (usize, usize)>,
}

impl Windows {
    // Record the retired values from operations with a known footprint,
    // preserving any previous values beyond their last written slot.
    pub(super) fn save_api(&mut self, thread: usize, frame: usize, top: usize, popped: &[Value]) {
        let (start, values) = self.api.entry((thread, frame)).or_default();
        let end = top + popped.len();
        let gap = start.saturating_sub(end);
        if values.is_empty() || gap > usize::from(u8::MAX) || end >= *start + values.len() {
            *values = popped.to_vec();
        } else if gap != 0 {
            // Keep a nearby untouched suffix without making an unbounded
            // allocation for gaps outside a Lua register window.
            values.splice(
                ..0,
                popped
                    .iter()
                    .cloned()
                    .chain(std::iter::repeat_n(Value::Nil, gap)),
            );
        } else {
            let tail = end - *start;
            values.splice(..tail, popped.iter().cloned());
        }
        *start = top;
    }

    pub(super) fn has_api(&self, thread: usize, frame: usize) -> bool {
        self.api.contains_key(&(thread, frame))
    }

    pub(super) fn finish_api_call(
        &mut self,
        thread: usize,
        frame: usize,
        start: usize,
        count: usize,
    ) {
        self.entries.remove(&(thread, frame));
        self.overwrite_api(thread, frame, start, count);
    }

    pub(super) fn discard_api(&mut self, thread: usize, frame: usize) {
        self.api.remove(&(thread, frame));
        self.entries.remove(&(thread, frame));
    }

    pub(super) fn overwrite_api(
        &mut self,
        thread: usize,
        frame: usize,
        start: usize,
        count: usize,
    ) {
        let Some((saved_start, values)) = self.api.get_mut(&(thread, frame)) else {
            return;
        };
        let from = start.saturating_sub(*saved_start).min(values.len());
        let to = start
            .saturating_add(count)
            .saturating_sub(*saved_start)
            .min(values.len());
        if from < to {
            values[from..to].fill(Value::Nil);
        }
    }

    pub(super) fn enter_api(&mut self, thread: usize, frame: usize, owner: usize, base: usize) {
        if self.api.contains_key(&(thread, frame)) {
            self.entries.insert((thread, frame), (owner, base));
        }
    }

    pub(super) fn discard_pending_api_suffix(&mut self, thread: usize) {
        if self.entries.contains_key(&(thread, 0)) {
            self.discard_api(thread, 0);
        }
    }

    pub(super) fn inherit_api_suffix(
        &mut self,
        thread: usize,
        frame: usize,
        absolute: usize,
        local: usize,
        count: usize,
    ) {
        if !self.entries.contains_key(&(thread, 0)) || self.api.contains_key(&(thread, frame)) {
            return;
        }
        let Some((start, values)) = self.api.get(&(thread, 0)) else {
            return;
        };
        let Some(offset) = absolute.checked_sub(*start) else {
            return;
        };
        let Some(values) = values.get(offset..offset.saturating_add(count)) else {
            return;
        };
        self.api.insert((thread, frame), (local, values.to_vec()));
        self.overwrite_api(thread, 0, absolute, count);
    }

    pub(super) fn take_api(
        &mut self,
        thread: usize,
        frame: usize,
        owner: usize,
        limit: usize,
    ) -> (usize, Values) {
        let Some((expected, base)) = self.entries.remove(&(thread, frame)) else {
            return (0, vec![]);
        };
        let Some((start, mut values)) = self.api.remove(&(thread, frame)) else {
            return (0, vec![]);
        };
        if expected != owner {
            return (0, vec![]);
        }
        // A push can move the next function into the beginning of the
        // retired range. Keep its untouched tail in the new coordinates.
        let skipped = base.saturating_sub(start).min(values.len());
        values.drain(..skipped);
        let offset = start.saturating_sub(base);
        values.truncate(limit.saturating_sub(offset));
        (offset, values)
    }

    fn save(&mut self, start: usize, values: Values) -> Window {
        let values = Rc::new(RefCell::new(values));
        if self.registers.len() == self.registers.capacity() {
            self.registers.retain(|window| window.strong_count() != 0);
            // Keep room for new windows even if pruning only found a few dead rows.
            self.registers.reserve(self.registers.len());
        }
        self.registers.push(Rc::downgrade(&values));
        Window { start, values }
    }

    // Only the published registers are roots. Lua clears inactive stack
    // slots during the atomic traversal, before arena IDs can be reused.
    pub(super) fn clear(&mut self) {
        self.api.clear();
        self.entries.clear();
        for window in self
            .registers
            .drain(..)
            .filter_map(|values| values.upgrade())
        {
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
