//! Sequence operations on Lua tables.
use super::{Key, Lua, Result, Value, Values, at, render, truth};

#[cfg(kani)]
#[path = "unpack_proofs.rs"]
mod unpack_proofs;

// Both endpoints were checked against the result limit before the scan.
fn unpack_offset(start: i64, index: i64) -> usize {
    start.abs_diff(index) as usize
}

// Poll before each write, including the first and last slots. On an
// interrupt, the caller drops the private prefix without reading any keys.
fn unpack_holes(
    values: &mut Values,
    count: usize,
    mut interrupted: impl FnMut() -> bool,
) -> Result<()> {
    for _ in 0..count {
        if interrupted() {
            return Err("interrupted!".into());
        }
        values.push(Value::Nil);
    }
    Ok(())
}

// Validate both inclusive endpoints before running an equality handler
// or performing any reads. The error carries the Lua argument number.
fn move_count(first: i64, last: i64, target: i64) -> std::result::Result<i64, u8> {
    if last < first {
        return Ok(0);
    }
    if first <= 0 && last >= i64::MAX + first {
        return Err(3);
    }
    let count = last - first + 1;
    if target > i64::MAX - count + 1 {
        return Err(4);
    }
    Ok(count)
}

// Lua's library validates a position with unsigned arithmetic. A length
// metamethod can return negative values or the maximum signed integer.
fn sequence_position(pos: i64, end: i64, insert: bool) -> bool {
    let offset = (pos as u64).wrapping_sub(1);
    if insert {
        offset < end as u64
    } else {
        pos == end || offset <= end as u64
    }
}

fn gap_edges(start: i64, end: i64) -> [Option<i64>; 2] {
    if start == end {
        [None, None]
    } else if start + 1 == end {
        [Some(start), None]
    } else {
        [Some(start), Some(end - 1)]
    }
}

// The sort entry point bounds every index below INT_MAX. Re-randomize
// only after a badly skewed partition, without consuming math.random.
fn sort_pivot(lo: u32, hi: u32, seed: u32) -> u32 {
    if hi - lo < 100 || seed == 0 {
        lo + (hi - lo) / 2
    } else {
        let quarter = (hi - lo) / 4;
        lo + quarter + (seed ^ lo ^ hi) % (quarter * 2)
    }
}

fn sort_halves(lo: u32, pivot: u32, hi: u32) -> ((u32, u32), (u32, u32)) {
    let left = (lo, pivot - 1);
    let right = (pivot + 1, hi);
    if pivot - lo < hi - pivot {
        (left, right)
    } else {
        (right, left)
    }
}

pub(super) fn as_string(value: &Value) -> Result<std::borrow::Cow<'_, [u8]>> {
    match value {
        Value::Bytes(bytes) => Ok(std::borrow::Cow::Borrowed(bytes)),
        Value::Int(_) | Value::Float(_) => Ok(std::borrow::Cow::Owned(render(value))),
        _ => Err("expected a string or number".into()),
    }
}

#[derive(Default)]
struct ConcatSlots {
    args: Option<super::locals::Bindings>,
    buffer: bool,
}

// The vector is the unobserved fast path. Once a callback can inspect
// the C frame, its cells own the arguments and any pushed results.
struct SequenceRow {
    values: Values,
    frame: Option<usize>,
    roots: super::gc::Mark,
}

impl SequenceRow {
    fn new(vm: &Lua, values: Values) -> Self {
        Self {
            values,
            frame: None,
            roots: vm.roots.mark(),
        }
    }

    fn expose(&mut self, vm: &mut Lua) {
        if self.frame.is_some() {
            return;
        }
        if let Some(index) = vm.debug_state.locals.len().checked_sub(1) {
            // The vector's result roots are superseded by editable cells.
            vm.roots.restore(self.roots);
            vm.debug_state.locals[index].bindings = std::rc::Rc::default();
            vm.debug_state.retain_native(self.values.drain(..));
            vm.debug_state.locals[index].root_for_hook(&mut vm.roots);
            self.frame = Some(index);
        }
    }

    fn len(&self, vm: &Lua) -> usize {
        match self.frame {
            Some(frame) => vm.debug_state.locals[frame].bindings.len(),
            None => self.values.len(),
        }
    }

    fn top(&self, vm: &Lua, offset: usize) -> Value {
        self.get(vm, self.len(vm) - offset)
    }

    fn get(&self, vm: &Lua, index: usize) -> Value {
        match self.frame {
            Some(frame) => vm.debug_state.locals[frame]
                .bindings
                .get(index)
                .map_or(Value::Nil, |(_, slot)| slot.borrow().clone()),
            None => at(&self.values, index),
        }
    }

    fn snapshot(&self, vm: &Lua) -> Values {
        match self.frame {
            Some(frame) => vm.debug_state.locals[frame]
                .bindings
                .iter()
                .map(|(_, slot)| slot.borrow().clone())
                .collect(),
            None => self.values.clone(),
        }
    }

    fn push(&mut self, vm: &mut Lua, value: Value) {
        if let Some(index) = self.frame {
            let slot = super::Slot::new(value.into());
            vm.roots.slot(&slot);
            std::rc::Rc::make_mut(&mut vm.debug_state.locals[index].bindings)
                .push((std::rc::Rc::from("(C temporary)"), slot));
        } else {
            vm.roots.value(&value);
            self.values.push(value);
        }
    }

    fn pop(&mut self, vm: &mut Lua) -> Value {
        match self.frame {
            Some(frame) => std::rc::Rc::make_mut(&mut vm.debug_state.locals[frame].bindings)
                .pop()
                .map_or(Value::Nil, |(_, slot)| slot.replace(Value::Nil)),
            None => self.values.pop().unwrap_or(Value::Nil),
        }
    }

    fn results(mut self, vm: &mut Lua, count: usize) -> Values {
        if self.frame.is_none() {
            return self.values.split_off(self.values.len() - count);
        }
        let mut results: Values = (0..count).map(|_| self.pop(vm)).collect();
        results.reverse();
        results
    }
}

impl Lua {
    // Resolve only after __len has run. A callable or non-table fallback
    // needs per-key lookup, as does a cycle (raw hits can still succeed).
    fn sparse_unpack_chain<'a>(
        &self,
        mut id: usize,
        count: usize,
        chain: &'a mut [usize],
    ) -> Option<&'a [usize]> {
        // Bound total scanning work, including holes and deleted keys.
        let mut remaining = count.checked_mul(size_of::<(Key, Value)>())?;
        for depth in 0..chain.len() {
            if chain[..depth].contains(&id) {
                return None;
            }
            remaining = remaining.checked_sub(self.tables[id].storage_bytes())?;
            chain[depth] = id;
            match self.metamethod(&Value::Table(id), "__index") {
                None => return Some(&chain[..=depth]),
                Some(Value::Table(next)) => id = next,
                Some(_) => return None,
            }
        }
        None
    }

    fn unpack_buffer(&mut self, count: usize) -> Result<Values> {
        debug_assert!(count > 0 && self.budget.is_none());
        let mut values = Vec::new();
        values
            .try_reserve_exact(count)
            .map_err(|_| "not enough memory")?;
        #[cfg(feature = "c-host")]
        if self.peer.is_some() {
            // A peer can observe each tick and can itself request exit.
            for _ in 0..count {
                self.tick()?;
                values.push(Value::Nil);
            }
            return Ok(values);
        }
        // With no peer, budget or guest callback only an interrupt can
        // change the outcome of a tick while this buffer is being filled.
        self.check_exit()?;
        if self.command_diagnostics {
            unpack_holes(&mut values, count, crate::interrupt_pending)?;
        } else {
            values.resize_with(count, || Value::Nil);
        }
        Ok(values)
    }

    fn less(&mut self, cmp: &Value, a: &Value, b: &Value) -> Result<bool> {
        self.tick()?;
        let mark = self.roots.mark();
        let answer = if *cmp == Value::Nil {
            truth(&self.binary_op("<", a.clone(), b.clone())?)
        } else {
            let result =
                self.native_library_transfer(cmp.clone(), vec![a.clone(), b.clone()], true)?;
            truth(&at(&result, 0))
        };
        self.roots.restore(mark);
        Ok(answer)
    }

    // lua_geti produces exactly one live value. Drop any excess
    // metamethod results before a subsequent callback can run GC.
    fn sequence_read(&mut self, target: &Value, i: i64) -> Result<Value> {
        let mark = self.roots.mark();
        let value = self.lookup(target.clone(), Value::Int(i))?;
        self.roots.restore(mark);
        self.roots.value(&value);
        Ok(value)
    }

    fn sequence_length_result(&mut self, value: Value, _args: &[Value]) -> Result<i64> {
        if let Ok(len) = crate::stdlib::integer(&value) {
            return Ok(len);
        }
        let message = "object length is not an integer";
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            // luaL_len retains the non-integer result on failure.
            let mut slots = _args.to_vec();
            slots.push(value);
            self.host_located_error(slots, message.as_bytes().to_vec())?;
        }
        Err(self.caller_location(message.into()))
    }

    fn sort_get(&mut self, target: &Value, i: u32) -> Result<Value> {
        self.sequence_read(target, i64::from(i))
    }

    fn sort_swap(&mut self, target: &Value, i: u32, j: u32, a: Value, b: Value) -> Result<()> {
        let mark = self.roots.mark();
        self.assign_value(target.clone(), Key::Int(i64::from(i)), b)?;
        self.roots.restore(mark);
        self.assign_value(target.clone(), Key::Int(i64::from(j)), a)
    }

    fn partition(&mut self, target: &Value, cmp: &Value, lo: u32, hi: u32, p: u32) -> Result<u32> {
        const INVALID: &str = "invalid order function for sorting";
        let pivot = self.sort_get(target, p)?;
        let base = self.roots.mark();
        let last = self.sort_get(target, hi - 1)?;
        self.sort_swap(target, p, hi - 1, pivot.clone(), last)?;
        let (mut i, mut j) = (lo, hi - 1);
        loop {
            let left = loop {
                self.roots.restore(base);
                i += 1;
                let a = self.sort_get(target, i)?;
                if !self.less(cmp, &a, &pivot)? {
                    break a;
                }
                if i == hi - 1 {
                    return Err(self.caller_location(INVALID.into()));
                }
            };
            let keep = self.roots.mark();
            let right = loop {
                self.roots.restore(keep);
                j -= 1;
                let b = self.sort_get(target, j)?;
                if !self.less(cmp, &pivot, &b)? {
                    break b;
                }
                if j < i {
                    return Err(self.caller_location(INVALID.into()));
                }
            };
            if j < i {
                self.roots.restore(keep);
                self.sort_swap(target, hi - 1, i, pivot, left)?;
                return Ok(i);
            }
            self.sort_swap(target, i, j, left, right)?;
        }
    }

    // Match Lua's median-of-three and comparison order. Recurse only on
    // the shorter half, so even a malicious comparator cannot force a
    // linear call stack. Each completed step releases its temporary roots.
    fn sort_range(
        &mut self,
        target: &Value,
        cmp: &Value,
        mut lo: u32,
        mut hi: u32,
        mut seed: u32,
    ) -> Result<()> {
        use std::hash::{BuildHasher, RandomState};
        let base = self.roots.mark();
        while lo < hi {
            let left = self.sort_get(target, lo)?;
            let right = self.sort_get(target, hi)?;
            if self.less(cmp, &right, &left)? {
                self.sort_swap(target, lo, hi, left, right)?;
            }
            self.roots.restore(base);
            if hi - lo == 1 {
                break;
            }
            let p = sort_pivot(lo, hi, seed);
            let middle = self.sort_get(target, p)?;
            let keep = self.roots.mark();
            let left = self.sort_get(target, lo)?;
            if self.less(cmp, &middle, &left)? {
                self.sort_swap(target, p, lo, middle, left)?;
            } else {
                self.roots.restore(keep);
                let right = self.sort_get(target, hi)?;
                if self.less(cmp, &right, &middle)? {
                    self.sort_swap(target, p, hi, middle, right)?;
                }
            }
            self.roots.restore(base);
            if hi - lo == 2 {
                break;
            }
            let split = self.partition(target, cmp, lo, hi, p)?;
            self.roots.restore(base);
            let (small, large) = sort_halves(lo, split, hi);
            self.sort_range(target, cmp, small.0, small.1, seed)?;
            (lo, hi) = large;
            if (hi - lo) / 128 > small.1 + 1 - small.0 {
                seed = RandomState::new().hash_one(0_u64) as u32;
            }
        }
        Ok(())
    }

    // The existing sort kernel is safe when no read, write, or
    // comparison can enter guest code. Different primitive kinds can
    // use type metatables, so only admit homogeneous numbers or strings.
    fn sort_without_callbacks(&self, target: &Value, cmp: &Value, len: i64) -> bool {
        let Value::Table(id) = target else {
            return false;
        };
        if *cmp != Value::Nil
            || self.budget.is_some()
            || self.metamethod(target, "__index").is_some()
            || self.metamethod(target, "__newindex").is_some()
        {
            return false;
        }
        let get = |i| self.get(*id, Value::Int(i));
        match get(1) {
            Value::Int(_) | Value::Float(_) => {
                (2..=len).all(|i| matches!(get(i), Value::Int(_) | Value::Float(_)))
            }
            Value::Bytes(_) => (2..=len).all(|i| matches!(get(i), Value::Bytes(_))),
            _ => false,
        }
    }

    fn sort_row_get(&mut self, row: &mut SequenceRow, key: u32) -> Result<()> {
        let value = self.sequence_row_read(row, i64::from(key))?;
        row.push(self, value);
        Ok(())
    }

    fn sort_row_less(&mut self, row: &mut SequenceRow, a: usize, b: usize) -> Result<bool> {
        self.tick()?;
        let left = row.top(self, a);
        let right = row.top(self, b);
        let cmp = row.get(self, 1);
        if cmp == Value::Nil {
            let operation = self.prepare_binary("<", left, right)?;
            return self.sequence_callback(row, operation).map(|v| truth(&v));
        }
        let mark = self.roots.mark();
        let result = self.native_library_transfer(cmp, vec![left, right], true);
        self.roots.restore(mark);
        Ok(truth(&at(&result?, 0)))
    }

    fn sort_row_set2(&mut self, row: &mut SequenceRow, first: u32, second: u32) -> Result<()> {
        for key in [first, second] {
            let value = row.top(self, 1);
            self.sequence_row_write(row, 0, i64::from(key), value, false)?;
            row.pop(self);
        }
        Ok(())
    }

    // The pivot, left candidate and right candidate occupy the same
    // slots as in Lua. The edit to one value survives until its pop.
    fn sort_row_partition(
        &mut self,
        row: &mut SequenceRow,
        lo: u32,
        hi: u32,
        p: u32,
    ) -> Result<u32> {
        const INVALID: &str = "invalid order function for sorting";
        self.sort_row_get(row, p)?;
        let base = self.roots.mark();
        let pivot = row.top(self, 1);
        row.push(self, pivot);
        self.sort_row_get(row, hi - 1)?;
        self.sort_row_set2(row, p, hi - 1)?;
        self.roots.restore(base);
        let (mut i, mut j) = (lo, hi - 1);
        loop {
            loop {
                i += 1;
                self.sort_row_get(row, i)?;
                if !self.sort_row_less(row, 1, 2)? {
                    break;
                }
                if i == hi - 1 {
                    return Err(self.caller_location(INVALID.into()));
                }
                row.pop(self);
                self.roots.restore(base);
            }
            let keep = self.roots.mark();
            loop {
                j -= 1;
                self.sort_row_get(row, j)?;
                if !self.sort_row_less(row, 3, 1)? {
                    break;
                }
                if j < i {
                    return Err(self.caller_location(INVALID.into()));
                }
                row.pop(self);
                self.roots.restore(keep);
            }
            if j < i {
                row.pop(self);
                self.roots.restore(keep);
                self.sort_row_set2(row, hi - 1, i)?;
                return Ok(i);
            }
            self.sort_row_set2(row, i, j)?;
            self.roots.restore(base);
        }
    }

    fn sort_live_range(
        &mut self,
        row: &mut SequenceRow,
        mut lo: u32,
        mut hi: u32,
        mut seed: u32,
    ) -> Result<()> {
        use std::hash::{BuildHasher, RandomState};
        let base = self.roots.mark();
        while lo < hi {
            self.sort_row_get(row, lo)?;
            self.sort_row_get(row, hi)?;
            if self.sort_row_less(row, 1, 2)? {
                self.sort_row_set2(row, lo, hi)?;
            } else {
                row.pop(self);
                row.pop(self);
            }
            self.roots.restore(base);
            if hi - lo == 1 {
                break;
            }
            let p = sort_pivot(lo, hi, seed);
            self.sort_row_get(row, p)?;
            let keep = self.roots.mark();
            self.sort_row_get(row, lo)?;
            if self.sort_row_less(row, 2, 1)? {
                self.sort_row_set2(row, p, lo)?;
            } else {
                row.pop(self);
                self.roots.restore(keep);
                self.sort_row_get(row, hi)?;
                if self.sort_row_less(row, 1, 2)? {
                    self.sort_row_set2(row, p, hi)?;
                } else {
                    row.pop(self);
                    row.pop(self);
                }
            }
            self.roots.restore(base);
            if hi - lo == 2 {
                break;
            }
            let split = self.sort_row_partition(row, lo, hi, p)?;
            self.roots.restore(base);
            let (small, large) = sort_halves(lo, split, hi);
            self.sort_live_range(row, small.0, small.1, seed)?;
            (lo, hi) = large;
            if (hi - lo) / 128 > small.1 + 1 - small.0 {
                seed = RandomState::new().hash_one(0_u64) as u32;
            }
        }
        Ok(())
    }

    fn sort_sequence(&mut self, args: Values) -> Result<Values> {
        let mut row = SequenceRow::new(self, args);
        let len = self.sequence_row_length(&mut row)?;
        if len < 2 {
            if row.frame.is_none() && self.debug_state.hook_enabled {
                self.debug_state.sort_prefix(&row.values, len);
            }
            return Ok(Vec::new());
        }
        if len >= i64::from(i32::MAX) {
            return self.base_failure("table.sort", row.snapshot(self), 1, None, "array too big");
        }
        let cmp = row.get(self, 1);
        if !matches!(cmp, Value::Nil | Value::Function(_) | Value::Native(_)) {
            return self.base_argument("table.sort", row.snapshot(self), 2, Some("function"));
        }
        let target = row.get(self, 0);
        if row.frame.is_none() && self.sort_without_callbacks(&target, &cmp, len) {
            if self.debug_state.hook_enabled {
                self.debug_state.sort_prefix(&row.values, len);
            }
            self.sort_range(&target, &cmp, 1, len as u32, 0)?;
        } else {
            drop((target, cmp));
            while row.len(self) > 2 {
                row.pop(self);
            }
            if row.len(self) < 2 {
                row.push(self, Value::Nil);
            }
            row.expose(self);
            self.sort_live_range(&mut row, 1, len as u32, 0)?;
        }
        Ok(Vec::new())
    }

    // On a failed slow assignment, luaV_finishset has already pushed
    // the final table as a GC root. Retry only the bounded raw lookup,
    // never the write or a guest callback. Non-table targets and cycles
    // fail before the anchor is pushed.
    #[cfg(feature = "c-host")]
    #[cold]
    pub(super) fn slow_set_anchor(&self, dst: &Value) -> Option<Value> {
        let mut target = dst.clone();
        for _ in 0..2000 {
            match self.metamethod(&target, "__newindex") {
                Some(Value::Native(_) | Value::Function(_)) => return None,
                Some(next) => target = next,
                None => return matches!(target, Value::Table(_)).then_some(target),
            }
        }
        None
    }

    fn sequence_write(
        &mut self,
        dst: &Value,
        to: i64,
        value: Value,
        _args: &[Value],
        _copied: bool,
    ) -> Result<()> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            // lua_seti keeps the source slot live. A slow table insertion
            // also anchors the final destination, after any redirects.
            // Separate dispatch so a throwing __newindex callback keeps
            // its own frame instead of acquiring these temporary slots.
            let operation = self.assign_op(dst.clone(), Value::Int(to), value.clone());
            if operation.is_err()
                && let Some(anchor) = self.slow_set_anchor(dst)
            {
                self.host_error_frame(|| {
                    let mut slots = _args.to_vec();
                    if _copied {
                        slots.push(value);
                    }
                    slots.push(anchor);
                    slots
                })?;
            }
            return operation?.finish(self).map(drop);
        }
        self.assign_value(dst.clone(), Key::Int(to), value)
    }

    fn sequence_callback(
        &mut self,
        row: &mut SequenceRow,
        operation: super::meta::Operation,
    ) -> Result<Value> {
        let (function, args, event) = match operation {
            super::meta::Operation::Ready(value) => return Ok(value),
            super::meta::Operation::Call(function, args, event) => (function, args, event),
        };
        row.expose(self);
        let mark = self.roots.mark();
        let result = self.library_metamethod(function, args, event, true);
        self.roots.restore(mark);
        result
    }

    fn sequence_row_length(&mut self, row: &mut SequenceRow) -> Result<i64> {
        let operation = self.prepare_unary("#", row.get(self, 0))?;
        let value = self.sequence_callback(row, operation)?;
        if let Ok(length) = crate::stdlib::integer(&value) {
            return Ok(length);
        }
        self.sequence_length_result(value, &row.snapshot(self))
    }

    fn sequence_row_read(&mut self, row: &mut SequenceRow, index: i64) -> Result<Value> {
        let operation = self.lookup_op(row.get(self, 0), Value::Int(index))?;
        self.sequence_callback(row, operation)
    }

    fn sequence_row_write(
        &mut self,
        row: &mut SequenceRow,
        dest: usize,
        index: i64,
        value: Value,
        copied: bool,
    ) -> Result<()> {
        let target = row.get(self, dest);
        let mark = self.roots.mark();
        self.roots.value(&value);
        let operation = self.assign_op(target.clone(), Value::Int(index), value.clone());
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some()
            && operation.is_err()
            && let Some(anchor) = self.slow_set_anchor(&target)
        {
            let mut args = row.snapshot(self);
            if copied {
                args.push(value);
            }
            args.push(anchor);
            self.host_error_frame(|| args)?;
            return operation.map(drop);
        }
        self.roots.restore(mark);
        let operation = operation?;
        if matches!(operation, super::meta::Operation::Ready(_)) {
            return Ok(());
        }
        row.expose(self);
        let mark = self.roots.mark();
        if copied {
            row.push(self, value);
        }
        self.sequence_callback(row, operation)?;
        if copied {
            row.pop(self);
        }
        self.roots.restore(mark);
        Ok(())
    }

    fn copy_sequence_row(
        &mut self,
        row: &mut SequenceRow,
        from: i64,
        dest: usize,
        to: i64,
    ) -> Result<()> {
        self.tick()?;
        let value = self.sequence_row_read(row, from)?;
        self.sequence_row_write(row, dest, to, value, true)
    }

    // Lua consumes the read result and discards any __newindex
    // results before the next iteration. In particular, a proxy can
    // collect the previous object during the next __index callback.
    fn copy_index(
        &mut self,
        src: &Value,
        from: i64,
        dst: &Value,
        to: i64,
        args: &[Value],
    ) -> Result<()> {
        self.tick()?;
        let mark = self.roots.mark();
        let value = self.sequence_read(src, from)?;
        self.sequence_write(dst, to, value, args, true)?;
        self.roots.restore(mark);
        Ok(())
    }

    // Report the first failed conversion without changing any slot.
    // Error formatting still sees the original arguments, including
    // numeric strings accepted at earlier positions.
    fn sequence_indices<const N: usize>(
        args: &[Value],
        start: usize,
        defaults: [Option<i64>; N],
    ) -> std::result::Result<[i64; N], (usize, String)> {
        let mut indices = [0; N];
        for (i, default) in defaults.into_iter().enumerate() {
            let index = start + i;
            let value = args.get(index).unwrap_or(&Value::Nil);
            indices[i] = match (value, default) {
                (Value::Nil, Some(n)) => n,
                _ => crate::stdlib::integer(value).map_err(|reason| (index + 1, reason))?,
            };
        }
        Ok(indices)
    }

    fn move_sequence(&mut self, source: Value, args: Values) -> Result<Values> {
        let name = "table.move";
        let [first, last, target] = match Self::sequence_indices(&args, 1, [None; 3]) {
            Ok(indices) => indices,
            Err((index, reason)) => return self.base_integer_error(name, args, index, &reason),
        };
        let (dest, dest_arg) = match at(&args, 4) {
            Value::Nil => (source.clone(), 1),
            value => (value, 5),
        };
        for (v, n, event) in [(&source, 1, "__index"), (&dest, dest_arg, "__newindex")] {
            if !matches!(v, Value::Table(_)) && self.metamethod(v, event).is_none() {
                return self.base_argument(name, args, n, Some("table"));
            }
        }
        let count = match move_count(first, last, target) {
            Ok(count) => count,
            Err(arg) => {
                let reason = if arg == 3 {
                    "too many elements to move"
                } else {
                    "destination wrap around"
                };
                return self.base_failure(name, args, usize::from(arg), None, reason);
            }
        };
        let mut row = SequenceRow::new(self, args);
        if count != 0 {
            let span = count - 1;
            let end = target + span;
            // Freeze the copy direction after the equality callback,
            // then fetch each source and destination from its live slot.
            let reverse = if target > first && target <= last {
                if dest_arg == 1 {
                    true
                } else {
                    let operation = self.prepare_binary("==", source, dest)?;
                    truth(&self.sequence_callback(&mut row, operation)?)
                }
            } else {
                false
            };
            let source = row.get(self, 0);
            let dest = row.get(self, dest_arg - 1);
            let callbacks = row.frame.is_some()
                || self.metamethod(&source, "__index").is_some()
                || self.metamethod(&dest, "__newindex").is_some();
            if callbacks {
                drop((source, dest));
                for n in 0..count {
                    let i = if reverse { span - n } else { n };
                    self.copy_sequence_row(&mut row, first + i, dest_arg - 1, target + i)?;
                }
                return Ok(vec![row.get(self, dest_arg - 1)]);
            }
            let ordered = self.test_limits_active();
            // A host allocator may refuse growth partway through the
            // move. Keep the same writes visible as the scalar loop.
            #[cfg(feature = "c-host")]
            let ordered = ordered || self.peer.is_some();
            let copy = |vm: &mut Self, n: i64| -> Result<()> {
                let i = if reverse { span - n } else { n };
                vm.copy_index(&source, first + i, &dest, target + i, &row.values)
            };
            let sparse = match (&source, &dest) {
                (Value::Table(a), Value::Table(b)) if !ordered && self.budget.is_none() => {
                    let live = self.tables[*a].len().saturating_add(self.tables[*b].len());
                    (count as u64 / 2 > live as u64).then_some((*a, *b))
                }
                _ => None,
            };
            if let Some((a, b)) = sparse {
                // Rehash decisions depend on the order of live writes
                // and deletes. Keep the scalar order, skipping only
                // runs that read nil and overwrite absent entries.
                let mut steps = Vec::new();
                for (id, lo, hi) in [(a, first, last), (b, target, end)] {
                    for (key, _) in self.tables[id].integer_range(lo, hi) {
                        if let Key::Int(i) = key {
                            let offset = i - lo;
                            steps.push(if reverse { span - offset } else { offset });
                        }
                    }
                }
                steps.sort_unstable();
                steps.dedup();
                let mut start = 0;
                for step in steps.into_iter().chain([count]) {
                    // A missing-key store can update __newindex caches.
                    // A gap has fixed capacity, so checking both ends
                    // covers every excursion outside the array part.
                    for edge in gap_edges(start, step).into_iter().flatten() {
                        copy(self, edge)?;
                    }
                    if step < count {
                        copy(self, step)?;
                        start = step + 1;
                    }
                }
            } else {
                for n in 0..count {
                    copy(self, n)?;
                }
            }
        }
        Ok(vec![row.get(self, dest_arg - 1)])
    }

    fn concat_callback(
        &mut self,
        args: &mut [Value],
        slots: &mut ConcatSlots,
        operation: super::meta::Operation,
        buffer: bool,
    ) -> Result<Value> {
        let (function, arguments, event) = match operation {
            super::meta::Operation::Ready(value) => return Ok(value),
            super::meta::Operation::Call(function, args, event) => (function, args, event),
        };
        if slots.args.is_none()
            && let Some(frame) = self.debug_state.locals.last()
        {
            let retained = frame.bindings.len();
            self.debug_state
                .retain_native(args.iter().skip(retained).cloned());
            let frame = self.debug_state.locals.last().unwrap();
            for (value, (_, cell)) in args.iter().zip(frame.bindings.iter()) {
                cell.borrow_mut().clone_from(value);
            }
            frame.root_for_hook(&mut self.roots);
            slots.args = Some(frame.bindings.clone());
        }
        if buffer && !slots.buffer && slots.args.is_some() {
            let marker = self.host_buffer_marker()?;
            self.debug_state.retain_native(std::iter::once(marker));
            slots.buffer = true;
        }
        let mark = self.roots.mark();
        let result = self.library_metamethod(function, arguments, event, false);
        if let Some(cells) = &slots.args {
            for (value, (_, cell)) in args.iter_mut().zip(cells.iter()) {
                *value = cell.borrow().clone();
            }
        }
        self.roots.restore(mark);
        result
    }

    fn concat_sequence(&mut self, target: Value, mut args: Values) -> Result<Values> {
        const NAME: &str = "table.concat";
        let mut slots = ConcatSlots::default();
        let operation = self.prepare_unary("#", target)?;
        let value = self.concat_callback(&mut args, &mut slots, operation, false)?;
        let len = self.sequence_length_result(value, &args)?;
        // The length call has completed. Convert the separator before
        // looking at either index, even for an empty interval.
        if self.argument_string(&mut args, 1)?.is_none()
            && !matches!(args.get(1), None | Some(Value::Nil))
        {
            return self.base_argument(NAME, args, 2, Some("string"));
        }
        let [start, end] = match Self::sequence_indices(&args, 2, [Some(1), Some(len)]) {
            Ok(indices) => indices,
            Err((index, reason)) => return self.base_integer_error(NAME, args, index, &reason),
        };
        if let Some((value, (_, cell))) = args
            .get(1)
            .zip(slots.args.as_ref().and_then(|cells| cells.get(1)))
        {
            cell.borrow_mut().clone_from(value);
        }
        // The buffer retains the original separator even if __index
        // edits that argument. The target, unlike the separator, is read again.
        let separator = match args.get(1) {
            Some(Value::Bytes(text)) => Some(text.clone()),
            _ => None,
        };
        let separator = separator.as_deref().map_or(&[][..], Vec::as_slice);
        let mut result = Vec::new();
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let mut promoting = None;
        for i in start..=end {
            self.tick()?;
            let operation = self.lookup_op(at(&args, 0), Value::Int(i))?;
            let value = self.concat_callback(&mut args, &mut slots, operation, true)?;
            let mark = self.roots.mark();
            self.roots.value(&value);
            let Ok(field) = as_string(&value) else {
                let message = format!(
                    "invalid value ({}) at index {i} in table for 'concat'",
                    crate::stdlib::type_name(&value)
                );
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if self.peer.is_some() {
                    args.push(self.host_buffer_marker()?);
                    args.push(value);
                    return self.host_located_error(args, message.into_bytes());
                }
                return Err(self.caller_location(message));
            };
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if matches!(value, Value::Int(_) | Value::Float(_))
                && self.peer.as_ref().is_some_and(|p| p.custom_allocator)
            {
                // luaL_addvalue converts the fetched element in place
                // before popping it and fetching the next one.
                self.host_buffer_string(&Value::bytes(field.to_vec()), &args, Some(value.clone()))?;
            }
            let extra = if i == start { 0 } else { separator.len() };
            let need = field
                .len()
                .checked_add(extra)
                .ok_or("string length overflow")?;
            if result.capacity() - result.len() < need {
                self.test_alloc(need)?;
                result.try_reserve(need).map_err(|_| "not enough memory")?;
            }
            if i != start {
                result.extend_from_slice(separator);
            }
            result.extend_from_slice(&field);
            self.roots.restore(mark);
            // luaL_addlstring appends the separator with no operand on
            // the stack. Only luaL_addvalue leaves a converted field
            // above the buffer when its first reservation fails.
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if self.peer.is_some() && result.len() > 1024 && result.len() - field.len() <= 1024 {
                let text = match &value {
                    Value::Bytes(_) => value.clone(),
                    _ => Value::bytes(field.into_owned()),
                };
                self.roots.value(&text);
                promoting = Some(text);
            }
        }
        if slots.buffer
            && let Some(frame) = self.debug_state.locals.last_mut()
        {
            std::rc::Rc::make_mut(&mut frame.bindings).truncate(args.len());
        }
        let value = Value::bytes(result);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        self.host_result_buffer(&value, &args, promoting)?;
        Ok(vec![value])
    }

    fn reserve_sequence(
        &mut self,
        id: usize,
        array: usize,
        hash: usize,
        _args: &[Value],
    ) -> Result<()> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            return self.host_create_table(id, array, hash, _args);
        }
        self.tables[id].reserve(array, hash)
    }

    pub(super) fn table_lib(&mut self, name: &str, args: Values) -> Result<Values> {
        if name == "table.create" {
            // Convert both dimensions before checking either bound.
            // A bad hash argument takes precedence over a negative array.
            let array = match crate::stdlib::integer(&at(&args, 0)) {
                Ok(n) => n,
                Err(reason) => return self.base_integer_error(name, args, 1, &reason),
            };
            let hash = match args.get(1) {
                None | Some(Value::Nil) => 0,
                Some(value) => match crate::stdlib::integer(value) {
                    Ok(n) => n,
                    Err(reason) => return self.base_integer_error(name, args, 2, &reason),
                },
            };
            for (arg, hint) in [(1, array), (2, hash)] {
                if !(0..=i64::from(i32::MAX)).contains(&hint) {
                    return self.base_failure(name, args, arg, None, "out of range");
                }
            }
            let id = self.guest_table()?;
            self.reserve_sequence(id, array as usize, hash as usize, &args)?;
            return Ok(vec![Value::Table(id)]);
        }
        if name == "table.pack" {
            let id = self.guest_table()?;
            if self.test_limits_active() {
                self.test_alloc(args.len() * size_of::<Value>())?;
                self.test_alloc(size_of::<(Key, Value)>())?;
            }
            self.reserve_sequence(id, args.len(), 1, &args)?;
            let count = Value::Int(args.len() as i64);
            for (index, value) in args.into_iter().enumerate() {
                self.set(id, Key::Int(index as i64 + 1), value);
            }
            // The input slots are consumed by the time lua_setfield
            // interns "n". A refusal exposes the populated array and
            // original integer count, with no count field yet.
            let key = Key::bytes(b"n".to_vec());
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            self.host_error_part(&key.value(), || vec![Value::Table(id), count.clone()])?;
            self.set(id, key, count);
            return Ok(vec![Value::Table(id)]);
        }
        if name == "table.unpack" {
            let Some(source) = args.first().cloned() else {
                return self.base_argument(name, args, 1, Some("table"));
            };
            // Lua 5.5 tunpack validates the sequence and evaluates its
            // length before either index, even for an explicit empty range.
            if !matches!(source, Value::Table(_))
                && (self.metamethod(&source, "__index").is_none()
                    || (!matches!(source, Value::Bytes(_))
                        && self.metamethod(&source, "__len").is_none()))
            {
                return self.base_argument(name, args, 1, Some("table"));
            }
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            let argc = args.len();
            let mut row = SequenceRow::new(self, args);
            let len = self.sequence_row_length(&mut row)?;
            let indices = if row.frame.is_some() {
                Self::sequence_indices(&row.snapshot(self), 1, [Some(1), Some(len)])
            } else {
                Self::sequence_indices(&row.values, 1, [Some(1), Some(len)])
            };
            let [start, end] = match indices {
                Ok(indices) => indices,
                Err((index, reason)) => {
                    return self.base_integer_error(name, row.snapshot(self), index, &reason);
                }
            };
            // Both endpoints are included. A result list cannot occupy the
            // entire Lua stack, even if the caller discards every result.
            if start <= end && start.abs_diff(end) >= 1_000_000 - 1 {
                let message = "too many results to unpack";
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if self.peer.is_some() {
                    return self
                        .host_located_error(row.snapshot(self), message.as_bytes().to_vec());
                }
                return Err(self.caller_location(message.into()));
            }
            if start > end {
                return Ok(Vec::new());
            }
            let count = start.abs_diff(end) as usize + 1;
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if self.peer.is_some() && !self.host_result_space(argc, count)? {
                return self.host_located_error(
                    row.snapshot(self),
                    b"too many results to unpack".to_vec(),
                );
            }
            let mut chain = [0; 8];
            if let Value::Table(id) = row.get(self, 0)
                && self.budget.is_none()
                && let Some(tables) = self.sparse_unpack_chain(id, count, &mut chain)
            {
                let mut values = self.unpack_buffer(count)?;
                // Visit the source first. Only nil falls through to the
                // next table; false and zero are ordinary overrides.
                for &table in tables {
                    for (key, value) in self.tables[table].integer_range(start, end) {
                        if let Key::Int(index) = key {
                            let slot = &mut values[unpack_offset(start, index)];
                            if matches!(slot, Value::Nil) {
                                self.roots.value(&value);
                                *slot = value;
                            }
                        }
                    }
                }
                return Ok(values);
            }
            let source = row.get(self, 0);
            if self.metamethod(&source, "__index").is_none() {
                return (start..=end)
                    .map(|index| {
                        self.tick()?;
                        self.sequence_read(&source, index)
                    })
                    .collect();
            }
            drop(source);
            for index in start..=end {
                self.tick()?;
                let value = self.sequence_row_read(&mut row, index)?;
                row.push(self, value);
            }
            return Ok(row.results(self, count));
        }
        let target = at(&args, 0);
        if name == "table.move" {
            return self.move_sequence(target, args);
        }
        if args.is_empty()
            || (!matches!(target, Value::Table(_))
                && (self.metamethod(&target, "__index").is_none()
                    || (!matches!(target, Value::Bytes(_))
                        && self.metamethod(&target, "__len").is_none())
                    || (name != "table.concat"
                        && self.metamethod(&target, "__newindex").is_none())))
        {
            return self.base_argument(name, args, 1, Some("table"));
        }
        if name == "table.concat" {
            return self.concat_sequence(target, args);
        }
        match name {
            "table.sort" => self.sort_sequence(args),
            "table.insert" => {
                let mut row = SequenceRow::new(self, args);
                let argc = row.values.len();
                let end = self.sequence_row_length(&mut row)?.wrapping_add(1);
                let pos = match argc {
                    2 => end,
                    3 => match crate::stdlib::integer(&row.get(self, 1)) {
                        Ok(pos) => pos,
                        Err(reason) => {
                            return self.base_integer_error(name, row.snapshot(self), 2, &reason);
                        }
                    },
                    _ => {
                        let message = "wrong number of arguments to 'insert'";
                        #[cfg(all(feature = "c-host", target_os = "linux"))]
                        if self.peer.is_some() {
                            return self.host_located_error(
                                row.snapshot(self),
                                message.as_bytes().to_vec(),
                            );
                        }
                        return Err(self.caller_location(message.into()));
                    }
                };
                if argc == 3 && !sequence_position(pos, end, true) {
                    return self.base_failure(
                        name,
                        row.snapshot(self),
                        2,
                        None,
                        "position out of bounds",
                    );
                }
                let mut i = end;
                while i > pos {
                    self.copy_sequence_row(&mut row, i - 1, 0, i)?;
                    i -= 1;
                }
                let value = row.get(self, argc - 1);
                self.sequence_row_write(&mut row, 0, pos, value, false)?;
                if row.frame.is_some() {
                    row.pop(self);
                }
                Ok(Vec::new())
            }
            "table.remove" => {
                let mut row = SequenceRow::new(self, args);
                let len = self.sequence_row_length(&mut row)?;
                let pos = match row.get(self, 1) {
                    Value::Nil => len,
                    index => match crate::stdlib::integer(&index) {
                        Ok(pos) => pos,
                        Err(reason) => {
                            return self.base_integer_error(name, row.snapshot(self), 2, &reason);
                        }
                    },
                };
                if !sequence_position(pos, len, false) {
                    return self.base_failure(
                        name,
                        row.snapshot(self),
                        2,
                        None,
                        "position out of bounds",
                    );
                }
                let value = self.sequence_row_read(&mut row, pos)?;
                row.push(self, value);
                for i in pos..len {
                    self.copy_sequence_row(&mut row, i + 1, 0, i)?;
                }
                self.sequence_row_write(&mut row, 0, len.max(pos), Value::Nil, true)?;
                Ok(vec![row.pop(self)])
            }
            _ => Err(format!("unknown table function {name}")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sequence_operations_use_metamethods() {
        let source = br#"
            local t = setmetatable({}, {
                __index = function(t,k) return k end,
                __len = function() return 3 end
            })
            return table.concat(t, ",")
        "#;
        assert_eq!(
            Lua::new().run(source),
            Ok(vec![Value::bytes(b"1,2,3".to_vec())])
        );
    }

    #[test]
    fn sorts_with_custom_comparator() {
        let source = br#"
            local t = table.create(4)
            t[1], t[2], t[3], t[4] = 4, 1, 3, 2
            table.sort(t, function(a, b) return a > b end)
            return table.concat(t)
        "#;
        assert_eq!(
            Lua::new().run(source),
            Ok(vec![Value::bytes(b"4321".to_vec())])
        );
    }

    #[test]
    fn shifts_and_overlapping_ranges() {
        let source = br#"
            local t = {1, 3}
            table.insert(t, 2, 2)
            table.move(t, 1, 3, 2)
            return table.remove(t, 1), table.concat(t, ',')
        "#;
        assert_eq!(
            Lua::new().run(source),
            Ok(vec![Value::Int(1), Value::bytes(b"1,2,3".to_vec())])
        );
    }

    #[test]
    fn explicit_pack_size_preserves_nil_values() {
        let source = b"local t = table.pack(1,nil,2,nil) return table.unpack(t,1,t.n)";
        assert_eq!(
            Lua::new().run(source),
            Ok(vec![Value::Int(1), Value::Nil, Value::Int(2), Value::Nil])
        );
    }

    #[test]
    fn unpack_checks_length_before_indices_and_preserves_errors() -> Result<()> {
        Lua::new().run(
            br#"
            local function check()
                local calls=0
                local t=setmetatable({1}, {__len=function(self)
                    calls=calls+1
                    self[1]=9
                    return "1"
                end})
                assert(table.unpack(t,"1","1")==9 and calls==1)
                assert(select('#',table.unpack(t,2,1))==0 and calls==2)
                assert(table.unpack(t)==9 and calls==3)
                assert(not pcall(table.unpack,42,1,0))
                assert(not pcall(table.unpack))
                assert(select('#',table.unpack("abc",2,1))==0)
                local ok,msg=pcall(table.unpack,t,1,false)
                assert(not ok and msg:find("bad argument #3") and calls==4)
                ok,msg=pcall(table.unpack,t,"2.5")
                assert(not ok and msg:find("no integer representation") and calls==5)
                local mt=getmetatable(t)
                mt.__len=function() return 2.5 end
                ok,msg=pcall(table.unpack,t,1,0)
                assert(not ok and msg:find("object length is not an integer"))
                local token={}
                mt.__len=function() error(token) end
                ok,msg=pcall(table.unpack,t,false,0)
                assert(not ok and msg==token)
            end
            check()
            assert(load(string.dump(check)))()
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn sparse_unpack_polls_before_every_result() {
        for stop in [1, 2, 257, 513, 514] {
            let mut polls = 0;
            let mut values = Vec::with_capacity(513);
            let result = unpack_holes(&mut values, 513, || {
                polls += 1;
                polls == stop
            });
            assert_eq!(polls, stop.min(513));
            assert_eq!(values, vec![Value::Nil; stop - 1]);
            assert_eq!(
                result,
                if stop <= 513 {
                    Err("interrupted!".into())
                } else {
                    Ok(())
                }
            );
        }
    }

    #[test]
    fn unpack_sparse_intervals_preserve_holes_and_endpoint_values() -> Result<()> {
        Lua::new().run(
            br##"
            local function check()
                for _,first in ipairs{math.mininteger, -127, math.maxinteger-511} do
                    local last=first+511
                    local object={}
                    local t={[first]=false,[first+127]=object,[last]="end",other=true}
                    t[first+2]=42
                    t[first+2]=nil
                    local p=table.pack(table.unpack(t,first,last))
                    assert(p.n==512 and p[1]==false and p[128]==object and p[512]=="end")
                    for i=2,511 do
                        if i~=128 then assert(p[i]==nil) end
                    end
                end
                assert(select("#",table.unpack({},1,4096))==4096)
            end
            check()
            assert(load(string.dump(check)))()
        "##,
        )?;
        Ok(())
    }

    #[test]
    fn unpack_retains_index_side_effects_and_execution_budget() -> Result<()> {
        let mut lua = Lua::new();
        lua.run(
            br#"
            local calls=0
            local t=setmetatable({}, {__index=function(t,i)
                calls=calls+1
                if i==1 then t[512]=42 end
                return i
            end})
            local p=table.pack(table.unpack(t,1,512))
            assert(calls==511 and p.n==512 and p[511]==511 and p[512]==42)
        "#,
        )?;
        lua.set_budget(Some(200));
        let err = lua.run(b"table.unpack({},1,4096)").unwrap_err();
        assert!(err.contains("budget"), "{err}");
        Ok(())
    }

    #[test]
    fn unpack_rejects_a_full_stack_before_indexing() -> Result<()> {
        Lua::new().run(
            br#"
            local t = setmetatable({}, {__index=function() error("unexpected access") end})
            for _,start in ipairs{1, -1000000} do
                local ok, msg = pcall(table.unpack, t, start, start + 999999)
                assert(not ok and msg:find("too many results to unpack"))
            end
            assert(not pcall(table.unpack, t, math.mininteger, math.maxinteger))
            assert(select('#', table.unpack(t, math.maxinteger, math.mininteger)) == 0)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn sequence_limits_and_metamethods() -> Result<()> {
        Lua::new().run(br#"
            local t=setmetatable({}, {__len=function() return math.maxinteger end})
            table.insert(t, 123)
            assert(t[math.mininteger]==123)
            local ok, message=pcall(table.sort, {3,1,2,4}, function() return true end)
            assert(not ok and message:find("invalid order function"))
            debug.setmetatable(0, {__len=function() return 3 end, __index=function(a,i) return i*a end})
            local a,b,c=table.unpack(2)
            assert(a==2 and b==4 and c==6)
        "#)?;
        Ok(())
    }
    #[test]
    fn userdata_can_proxy_sequence_operations() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local t={2,1}
            local mt={__index=t,__newindex=t}
            local u=debug.setmetatable(T.newuserdata(),mt)
            assert(not pcall(table.insert,u,3))
            mt.__len=function() return #t end
            table.insert(u,3)
            assert(table.remove(u,1)==2 and #u==2)
            table.insert(u,1,4)
            table.sort(u)
            assert(table.concat(u,'-')=='1-3-4')
            local target={}
            local proxy=debug.setmetatable(T.newuserdata(),{__newindex=target})
            mt.__newindex=nil
            mt.__len=nil
            assert(table.move(u,1,3,1,proxy)==proxy)
            assert(table.concat(target,',')=='1,3,4')
        "#,
        )?;
        Ok(())
    }
}
