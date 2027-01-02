//! Atomic graph tracing and incremental sweep from live VM roots.
use super::{Key, Lua, Slot, TableSlot, Value};
use crate::collectable::{Cells, Collectable, Finalizing, Marks, Reserving, Rows, Sweeping};
#[cfg(any(feature = "c-host", test))]
use crate::kernels::bitmap::all_sweeps;
#[cfg(any(feature = "c-host", kani))]
use crate::kernels::bitmap::step_credit;
use crate::kernels::bitmap::userdata_bytes;
#[cfg(feature = "c-host")]
use crate::kernels::bitmap::{
    advance_work, host_thread_charge, prototype_charge, start_host_cycle,
};
use crate::kernels::bootstrap::linked_bootstrap;
pub(super) use crate::kernels::edges::Object;
use crate::kernels::finalization::{begin_finalization, combine_finalizers};
use crate::kernels::frame::{parked_suffix, root_slots};
pub(super) use crate::kernels::guest_layout::string_bytes;
use crate::kernels::guest_layout::{cell_cost, closure_bytes, prototype_bytes};
#[cfg(test)]
use crate::kernels::host_budget::list_sweeps;
#[cfg(any(feature = "c-host", test))]
use crate::kernels::host_budget::{callback_starts, sweep_batches, sweep_pause};
#[cfg(test)]
use crate::kernels::queue::pop_mark;
use crate::kernels::reachability::{
    Lane, admit_cells, admit_function, age, age_marks, build_sweep_list, collect, propagate,
    queue_object, run_batch, scan_table, seed, survives, sweep_slice,
};
use crate::kernels::refusal::offer;
use crate::kernels::string_batch::{charge_count, percent_ceiling, step_quota};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

struct Batch<'a> {
    lua: &'a mut Lua,
    mark: Mark,
    exit: Option<super::ExitRequest>,
}

impl Finalizing for Batch<'_> {
    fn run_finalizer(&mut self, id: usize) -> bool {
        let lua = &mut *self.lua;
        lua.finalizers.set_registered(id, false);
        let object = if id == lua.stdout_id
            || lua.readers.is_userdata(id)
            || lua.test_userdata_len(id).is_some()
        {
            Value::Userdata(id)
        } else {
            Value::Table(id)
        };
        let Some(handler) = lua.metamethod(&object, "__gc") else {
            return false;
        };
        // A failed finalizer does not abort the next one or replace
        // an exception already in flight.
        if let Err(error) = lua.call_named(handler, vec![object], Some(("__gc", "metamethod"))) {
            if let Some(request) = lua.take_exit_request() {
                // Finish the current snapshot, never recursively close
                // the VM or run new finalizers registered during close.
                self.exit = Some(request);
            } else {
                lua.warn_finalizer(&error);
            }
        }
        lua.pending_error = None;
        lua.roots.restore(self.mark);
        let stop = self.exit.is_some_and(|request| !request.close);
        if stop {
            lua.finalizers.interrupted = false;
        }
        stop
    }

    fn interrupted(&self) -> bool {
        self.lua.finalizers.interrupted
    }

    fn defer_batch(&mut self, rest: &mut Vec<usize>) {
        self.lua.finalizers.deferred.append(rest);
    }

    fn publish(&mut self, left: usize) {
        self.lua.finalizers.unrun = left;
    }
}

impl Reserving for Lua {
    #[inline]
    fn running(&self) -> bool {
        self.finalizers.busy
    }

    #[inline]
    fn batch_left(&self) -> usize {
        self.finalizers.unrun
    }

    #[inline]
    fn publish(&mut self, left: usize) {
        self.finalizers.unrun = left;
    }

    fn reserve_frames(&mut self) -> bool {
        self.test_heap.is_none() || self.reserve_finalizer().is_ok()
    }

    fn reserve_host(&mut self) -> bool {
        #[cfg(feature = "c-host")]
        return self.reserve_host_finalizers().unwrap_or(false);
        #[cfg(not(feature = "c-host"))]
        true
    }

    fn defer(&mut self, pending: Vec<usize>) {
        self.finalizers.deferred = pending;
    }
}

struct SetMarks(std::collections::btree_set::IntoIter<Object>);

impl Marks for SetMarks {
    #[inline]
    fn from_set(marked: BTreeSet<Object>) -> Self {
        Self(marked.into_iter())
    }

    #[inline]
    fn next_mark(&mut self) -> Option<Object> {
        self.0.next()
    }
}

struct TableRows<I>(I);

impl<'a, I: Iterator<Item = (Option<&'a Key>, &'a Value)>> Rows for TableRows<I> {
    #[inline]
    fn next_row(&mut self) -> Option<(Option<Object>, Option<Object>)> {
        self.0.find_map(|(key, value)| {
            let key = key.and_then(Object::from_key);
            let value = Object::from_value(value);
            (key.is_some() || value.is_some()).then_some((key, value))
        })
    }
}

// Every root container and cell list reaches the queue through this adapter.
struct Items<I>(I);

impl<I: Iterator<Item = Option<Object>>> Cells for Items<I> {
    #[inline]
    fn next_cell(&mut self) -> Option<Option<Object>> {
        self.0.next()
    }
}

// The object one captured cell holds.
fn held(slot: &Slot) -> Option<Object> {
    Object::from_value(&slot.borrow())
}

// The collector's view of the heap. verification/reachability.rs states
// what each method must report and proves the marking that calls them.
struct Trace<'a> {
    lua: &'a mut Lua,
    full: bool,
    minor: bool,
    // Only the C host clears the error tail of a failed frame while marking.
    #[cfg_attr(not(feature = "c-host"), allow(dead_code))]
    stop_before_atomic: bool,
    // Scanned tables with a weak mode, and whether their values are weak.
    weak_tables: Vec<(usize, bool)>,
    mode_key: Key,
}

impl Collectable for Trace<'_> {
    #[inline]
    fn lane(&self, lane: Lane, queue: &mut Vec<Object>) {
        let lua = &*self.lua;
        match lane {
            Lane::Exported => {
                admit_cells(&mut Items(lua.exported.iter().copied().map(Some)), queue)
            }
            Lane::Values => admit_cells(
                &mut Items(lua.roots.objects.iter().copied().map(Some)),
                queue,
            ),
            Lane::HostStacks =>
            {
                #[cfg(feature = "c-host")]
                for stack in &lua.roots.host_stacks {
                    admit_cells(&mut Items(stack.objects.iter().copied().map(Some)), queue);
                }
            }
            Lane::Varargs => {
                for extra in &lua.roots.extras {
                    let extra = extra.borrow();
                    admit_cells(&mut Items(extra.iter().map(Object::from_value)), queue);
                }
            }
            Lane::Cells => admit_cells(&mut Items(lua.roots.slots.iter().map(held)), queue),
            Lane::PendingError => admit_cells(
                &mut Items(lua.pending_error.iter().map(Object::from_value)),
                queue,
            ),
            Lane::Debug => lua
                .debug_state
                .trace(|value| queue_object(Object::from_value(value), queue)),
            Lane::Globals => queue_object(Some(Object::Table(0)), queue),
            Lane::Primitives => admit_cells(
                &mut Items(
                    lua.primitive_metatables
                        .iter()
                        .map(|mt| mt.map(Object::Table)),
                ),
                queue,
            ),
            Lane::MainThread => queue_object(Some(Object::Thread(0)), queue),
            Lane::Streams => {
                queue_object(Some(Object::Table(lua.stdout_id)), queue);
                let readers = lua.readers.roots().map(|id| Some(Object::Table(id)));
                admit_cells(&mut Items(readers), queue);
            }
            Lane::Registry => queue_object(Some(Object::Table(lua.registry)), queue),
            Lane::Modules => {
                let modules = lua.modules.into_iter().map(|id| Some(Object::Table(id)));
                admit_cells(&mut Items(modules), queue);
            }
            Lane::Deferred => {
                let deferred = lua.finalizers.deferred.iter();
                admit_cells(
                    &mut Items(deferred.map(|&id| Some(Object::Table(id)))),
                    queue,
                );
            }
            Lane::Tenured => {
                if self.minor {
                    // The one large lane: grow the queue once.
                    queue.reserve(lua.collector.old.len());
                    admit_cells(
                        &mut Items(lua.collector.old.iter().copied().map(Some)),
                        queue,
                    );
                }
            }
        }
    }

    #[inline]
    fn scan(
        &mut self,
        object: Object,
        marked: &BTreeSet<Object>,
        queue: &mut Vec<Object>,
        pending: &mut BTreeMap<Object, Vec<Object>>,
    ) {
        let lua = &mut *self.lua;
        match object {
            Object::Table(id) => {
                let mut weak = (false, false);
                let metatable = lua.metatables.get(&id).copied();
                if let Some(mt) = metatable
                    && let Some(Value::Bytes(mode)) = lua.tables[mt].get(&self.mode_key)
                {
                    weak = edges::weak_mode(&mode);
                }
                // Unopened slots are empty or contain only scalar
                // library bindings. Metatables are separate edges
                // and must be traced even before the first write.
                let table = TableSlot::get(&lua.tables[id]);
                if table.is_some() && (weak.0 || weak.1) {
                    self.weak_tables.push((id, weak.1));
                }
                // A weak-key table's reference to its value becomes strong
                // only when the key is marked through some other path.
                // Waiting on the key lets chains converge without
                // repeatedly scanning the heap.
                let rows = table.map(|table| TableRows(table.trace_rows()));
                scan_table(metatable, weak, rows, marked, queue, pending);
            }
            Object::Thread(id) => {
                #[cfg(feature = "c-host")]
                if !self.stop_before_atomic
                    && let Some(frame) = lua.threads.failed_lua(id)
                {
                    frame.clear_error_tail();
                }
                lua.threads
                    .trace(id, |v| queue_object(Object::from_value(v), queue));
            }
            Object::Function(id) => {
                let captures = lua.callback_slots.get(&id).into_iter().flatten();
                let upvalues = lua.byte_functions.get(&id).into_iter();
                let cells = captures.chain(upvalues.flat_map(|f| &f.upvalues));
                admit_function(lua.threads.wrapper(id), &mut Items(cells.map(held)), queue);
            }
        }
    }

    // Runs once, after the first mark and before anything is resurrected.
    fn tenure(&mut self, marked: &BTreeSet<Object>) {
        let lua = &mut *self.lua;
        // Tenure only ordinary live objects, never temporary resurrection roots.
        lua.collector
            .finish_mark(self.full, self.minor, marked.len());
        let generational = lua.collector.mode == Mode::Generational;
        age_marks(&mut lua.collector.old, marked, self.full, generational);
    }

    // Queue all unreachable finalizable objects together. A strong link
    // from one pending object to another cannot postpone it.
    fn take_registrations(&mut self, marked: &BTreeSet<Object>) -> Option<Vec<usize>> {
        let order = &mut self.lua.finalizers.order;
        let unchanged = matches!(
            order,
            Cow::Borrowed(ids) if ids.iter().all(|&id| marked.contains(&Object::Table(id)))
        );
        (!unchanged).then(|| std::mem::take(order.to_mut()))
    }

    fn restore_registrations(&mut self, ids: Vec<usize>) {
        self.lua.finalizers.order = Cow::Owned(ids);
    }

    fn weak_count(&self) -> usize {
        self.weak_tables.len()
    }

    fn weak_table(&self, index: usize) -> (usize, bool) {
        self.weak_tables[index]
    }

    // Lua clears weak values before resurrection. Weak keys survive
    // until the next cycle so the finalizer can consult side data.
    fn drop_dead_values(&mut self, table: usize, marked: &BTreeSet<Object>) {
        self.lua.tables[table]
            .retain(|_, v| edges::endpoint_live(Object::from_value(v), |o| marked.contains(&o)));
    }

    fn sweep_left(&self) -> usize {
        self.lua.collector.work.len()
    }

    fn batch_left(&self) -> usize {
        self.lua.finalizers.unrun
    }
}

// A new VM field fails to compile here. Give it a Lane, or add it to the
// fields that hold no root. Values they refer to are also held by a lane:
// close_handler by the call's arguments or an xpcall slot, the peer's
// api_request and callee move to a frame before any checkpoint, its
// call_roots copy host_stacks, joined upvalue cells are the closures'
// own cells, and test_heap's trick value is deliberately weak.
#[allow(dead_code)]
fn root_fields(lua: &Lua) {
    let Lua {
        // Lanes, or heap storage that scan reads.
        exported: _,
        roots: _,
        pending_error: _,
        debug_state: _,
        primitive_metatables: _,
        stdout_id: _,
        readers: _,
        registry: _,
        modules: _,
        finalizers: _,
        collector: _,
        tables: _,
        metatables: _,
        threads: _,
        callback_slots: _,
        byte_functions: _,
        // No roots.
        original_libraries: _,
        initial_globals: _,
        functions: _,
        callbacks: _,
        api_ids: _,
        api_closures: _,
        test_dispatch: _,
        random: _,
        free_tables: _,
        free_functions: _,
        output: _,
        print_sink: _,
        warnings: _,
        exit_request: _,
        console: _,
        depth: _,
        native_depth: _,
        sync_dispatches: _,
        close_dispatch_floor: _,
        library_dispatches: _,
        protected_library_depth: _,
        library_heap_active: _,
        budget: _,
        clock_origin: _,
        source_labels: _,
        upvalue_ids: _,
        file_loader: _,
        output_limit: _,
        pattern_work: _,
        stderr: _,
        table_budget: _,
        function_budget: _,
        gc_paused: _,
        test_heap: _,
        #[cfg(feature = "c-host")]
            handler_exhausted: _,
        #[cfg(feature = "c-host")]
            peer: _,
        close_handler: _,
        command_diagnostics: _,
        final_script: _,
    } = lua;
    // Parked frames are ranges of slots, which the Cells lane reads.
    let Roots {
        parked: _,
        slots: _,
        extras: _,
        objects: _,
        #[cfg(feature = "c-host")]
            host_stacks: _,
    } = &lua.roots;
}

impl Lua {
    // Both the C string lifetime pass and the guest census need
    // the current contents of cells, including parked activations.
    pub(super) fn visit_frame_values(&self, mut visit: impl FnMut(&Value)) {
        self.roots.visit_values(&mut visit);
        self.threads.visit_values(&mut visit);
        for f in self.byte_functions.values() {
            for slot in &f.upvalues {
                visit(&slot.borrow());
            }
        }
        for slot in self.callback_slots.values().flatten() {
            visit(&slot.borrow());
        }
        if let Some(error) = &self.pending_error {
            visit(error);
        }
    }

    fn guest_prototype_bytes(&self, strings: &mut StringCensus) -> u128 {
        let mut seen = BTreeSet::<ProtoKey>::new();
        let mut bytes = 0;
        for function in self.byte_functions.values() {
            let mut pending = vec![(&function.proto, &function.origin)];
            while let Some((proto, origin)) = pending.pop() {
                if !seen.insert(Rc::as_ptr(&origin.key)) {
                    continue;
                }
                bytes += prototype_bytes(
                    [
                        proto.protos.len(),
                        proto.constants.len(),
                        proto.debug.locals.len(),
                        proto.upvalues.len(),
                        proto.code.len(),
                        proto.debug.line_deltas.len(),
                        proto.debug.absolute_lines.len(),
                    ],
                    proto.flags & crate::chunk::PF_FIXED != 0,
                );
                for item in &proto.constants {
                    if let crate::chunk::Constant::Bytes(text) = item
                        && !fixed_host_string(text)
                    {
                        bytes += strings.charge(super::ByteKey::Shared(text.clone()));
                    }
                }
                let mut owners = origin.names.iter();
                for name in crate::codegen::Origin::names(proto) {
                    if name.len() > crate::chunk::MAX_SHORT_STRING {
                        if let Some(owner) = owners.next() {
                            bytes += strings.charge(super::ByteKey::Shared(owner.clone()));
                        } else {
                            bytes += string_bytes(name.len(), true);
                        }
                    } else if !fixed_host_string(name) {
                        bytes += strings.charge(super::ByteKey::Shared(Rc::new(name.clone())));
                    }
                }
                pending.extend(proto.protos.iter().zip(origin.children().iter()));
            }
        }
        bytes
    }
}

#[cfg(kani)]
#[kani::proof]
fn guest_closure_layout() {
    let n = usize::from(kani::any::<u8>());
    assert_eq!(closure_bytes(false, n), (4 + n as u128) * 8);
    if n == 0 {
        assert_eq!(closure_bytes(true, n), 0);
    } else {
        assert_eq!(closure_bytes(true, n), (2 + n as u128) * 16);
    }
}

fn guest_kib(bytes: u128) -> f64 {
    bytes as f64 / 1024.0
}

#[cfg(any(feature = "c-host", test, kani))]
pub(super) fn count_result(kib: f64, remainder: bool) -> i64 {
    if remainder {
        (kib.fract() * 1024.0) as i64
    } else {
        kib as i64
    }
}

// The reference API returns a signed int for the whole KiB, and the
// remaining low ten bits separately. Check every representable pair.
#[cfg(kani)]
#[kani::proof]
fn gc_count_round_trips_both_replies() {
    let whole = kani::any::<u32>() >> 1;
    let low = kani::any::<u16>() & 1023;
    let bytes = (u128::from(whole) << 10) + u128::from(low);
    let kib = guest_kib(bytes);
    assert_eq!(kib, f64::from(whole) + f64::from(low) / 1024.0);
    assert_eq!(count_result(kib, false), i64::from(whole));
    assert_eq!(count_result(kib, true), i64::from(low));
}

// Short strings are interned by content. Equal long strings can be
// distinct objects, but multiple references to one object share storage.
// Long strings need a live owner during the census. Unreferenced
// exports are counted by length only, until the next host sweep.
#[derive(Default)]
struct StringCensus {
    short: BTreeSet<super::ByteKey>,
    long: BTreeSet<*const u8>,
    external: BTreeSet<*const Vec<u8>>,
}

#[cfg(kani)]
#[kani::proof]
fn guest_userdata_layout() {
    let payload = kani::any::<usize>();
    let slots = usize::from(kani::any::<u16>());
    let offset = userdata_bytes(payload, slots) - payload as u128;
    assert_eq!(offset % 16, 0);
    let units = if slots == 0 { 2 } else { slots + 3 };
    assert_eq!(offset / 16, units as u128);
}

#[cfg(kani)]
#[kani::proof]
fn guest_string_layout() {
    let n = kani::any::<usize>();
    let width = string_bytes(n, true);
    assert_eq!(string_bytes(n, false), 0);
    assert_eq!(width - n as u128, if n < 41 { 25 } else { 33 });
    if n > 0 {
        let growth = width - string_bytes(n - 1, true);
        assert_eq!(growth, if n == 41 { 9 } else { 1 });
    }
}

impl StringCensus {
    fn charge(&mut self, key: super::ByteKey) -> u128 {
        if let super::ByteKey::Shared(bytes) = &key
            && self.external.contains(&Rc::as_ptr(bytes))
        {
            return 0;
        }
        let len = key.as_slice().len();
        let fresh = if len <= 40 {
            self.short.insert(key)
        } else {
            self.long.insert(key.as_slice().as_ptr())
        };
        string_bytes(len, fresh)
    }
}

impl Object {
    fn from_value(value: &Value) -> Option<Self> {
        match value {
            Value::Table(id) | Value::Userdata(id) => Some(Self::Table(*id)),
            Value::Function(id) => Some(Self::Function(*id)),
            Value::Thread(id) => Some(Self::Thread(*id)),
            _ => None,
        }
    }

    fn from_key(key: &Key) -> Option<Self> {
        match key {
            Key::Table(id) | Key::Userdata(id) => Some(Self::Table(*id)),
            Key::Function(id) => Some(Self::Function(*id)),
            Key::Thread(id) => Some(Self::Thread(*id)),
            _ => None,
        }
    }
}

/// An active lexical binding can be mutated by a nested call. Trace the slot
/// itself at collection time, while expression temporaries keep their values.
#[derive(Default)]
pub(super) struct Roots {
    parked: Vec<Parked>,
    slots: Vec<Slot>,
    extras: Vec<super::locals::Extra>,
    objects: Vec<Object>,
    #[cfg(feature = "c-host")]
    host_stacks: Vec<HostStackRoots>,
}

#[cfg(feature = "c-host")]
struct HostStackRoots {
    stack: *const super::test_stack::ApiStack,
    objects: Vec<Object>,
}

// A synchronous caller can retain live to-be-closed variables while
// an inner block or function is running. Its existing root interval
// survives nested root marks, including collections inside a closer.
pub(crate) struct Parked {
    slots: std::ops::Range<usize>,
    pub(crate) thread: usize,
    pub(crate) depth: usize,
    pub(crate) detached: bool,
}

#[derive(Clone, Copy, Default)]
pub(super) struct Mark {
    slots: usize,
    extras: usize,
    objects: usize,
    #[cfg(feature = "c-host")]
    host_stacks: usize,
}

impl Roots {
    pub(super) fn visit_values(&self, mut visit: impl FnMut(&Value)) {
        for slot in &self.slots {
            visit(&slot.borrow());
        }
        for values in &self.extras {
            values.borrow().iter().for_each(&mut visit);
        }
    }

    pub(super) fn frame(
        &mut self,
        previous: Option<Mark>,
        regs: &[Slot],
        captures: &[Slot],
    ) -> Mark {
        let mut base = self.mark();
        if let Some(mark) = previous {
            self.extras.truncate(mark.extras);
            self.objects.truncate(mark.objects);
            #[cfg(feature = "c-host")]
            self.host_stacks.truncate(mark.host_stacks);
            base = self.mark();
            base.slots = base.slots.min(mark.slots);
        }
        root_slots(&mut self.slots, base.slots, regs, captures);
        base
    }

    pub(super) fn mark(&self) -> Mark {
        Mark {
            slots: self.slots.len(),
            extras: self.extras.len(),
            objects: self.objects.len(),
            #[cfg(feature = "c-host")]
            host_stacks: self.host_stacks.len(),
        }
    }

    pub(super) fn restore(&mut self, mark: Mark) {
        self.slots.truncate(mark.slots);
        self.extras.truncate(mark.extras);
        self.objects.truncate(mark.objects);
        #[cfg(feature = "c-host")]
        self.host_stacks.truncate(mark.host_stacks);
    }

    // The active register and its matching root are the only two
    // owners of an unaliased cell. Captures and close slots each hold
    // an additional owner. A stale frame mark must never suffice.
    pub(super) fn temporary(&self, mark: Mark, index: usize, cell: &Slot) -> bool {
        Rc::strong_count(cell) == 2
            && mark
                .slots
                .checked_add(index)
                .and_then(|i| self.slots.get(i))
                .is_some_and(|root| Rc::ptr_eq(root, cell))
    }

    // A nested debug.setlocal may replace a vararg during a call.
    pub(super) fn extra(&mut self, args: &super::locals::Extra) {
        if !args.borrow().is_empty() {
            self.extras.push(args.clone());
        }
    }

    pub(super) fn park(&mut self, targets: &[Slot], thread: usize, depth: usize) {
        let start = self.slots.len();
        self.slots.extend_from_slice(targets);
        self.parked.push(Parked {
            slots: start..self.slots.len(),
            thread,
            depth,
            detached: false,
        });
    }

    #[cold]
    pub(super) fn detach_parked(&mut self, thread: usize, depth: usize) {
        let first = parked_suffix(&self.parked, thread, depth);
        for frame in self.parked[first..].iter_mut().rev() {
            if let Some(cells) = self.slots.get_mut(frame.slots.clone()) {
                <Slot as super::CloseTarget>::detach(cells);
                frame.detached = true;
            }
        }
    }

    pub(super) fn unpark(&mut self, targets: &mut [Slot], failed: bool) {
        if let Some(frame) = self.parked.pop()
            && failed
            && frame.detached
            && let Some(cells) = self.slots.get(frame.slots)
            && let Some(dst) = targets.get_mut(..cells.len())
        {
            dst.clone_from_slice(cells);
        }
    }

    pub(super) fn slot(&mut self, slot: &Slot) {
        self.slots.push(slot.clone());
    }

    pub(super) fn value(&mut self, value: &Value) {
        if let Some(object) = Object::from_value(value) {
            self.objects.push(object);
        }
    }

    pub(super) fn values(&mut self, values: &[Value]) {
        self.objects
            .extend(values.iter().filter_map(Object::from_value));
    }

    // Root an API row until the request ends or a callback needs to
    // edit it. Only the shared cells are roots during that callback.
    #[cfg(feature = "c-host")]
    pub(super) fn host_stack(&mut self, stack: &super::test_stack::ApiStack) {
        self.host_stacks.push(HostStackRoots {
            stack: std::ptr::from_ref(stack),
            objects: stack.values.iter().filter_map(Object::from_value).collect(),
        });
    }

    #[cfg(feature = "c-host")]
    pub(super) fn clear_host_stack(&mut self, stack: &super::test_stack::ApiStack) {
        let identity = std::ptr::from_ref(stack);
        for roots in self
            .host_stacks
            .iter_mut()
            .filter(|roots| roots.stack == identity)
        {
            roots.objects.clear();
        }
    }

    #[cfg(feature = "c-host")]
    pub(super) fn update_host_stack(&mut self, stack: &super::test_stack::ApiStack) {
        let identity = std::ptr::from_ref(stack);
        for roots in self
            .host_stacks
            .iter_mut()
            .filter(|roots| roots.stack == identity)
        {
            roots.objects.clear();
            roots
                .objects
                .extend(stack.values.iter().filter_map(Object::from_value));
        }
    }
}

#[path = "gc_edges.rs"]
mod edges;
#[path = "gc_observation.rs"]
pub(crate) mod observation;

// Lua 5.5 stores GC ratios as an excess-7 float with four fraction bits.
pub(super) fn encode(value: u32) -> u8 {
    let scaled = (value.min(396_800) * 128).div_ceil(100);
    if scaled < 16 {
        return scaled as u8;
    }
    let shift = scaled.ilog2() - 4;
    ((shift << 4) + (scaled >> shift)) as u8
}

pub(super) fn apply(code: u8, x: i64) -> i64 {
    let e = code >> 4;
    let m = i64::from(code & 15) + if e == 0 { 0 } else { 16 };
    let max = i64::MAX / 31;
    if e >= 8 {
        let shift = e - 8;
        if x >= max >> shift {
            return i64::MAX;
        }
        x.wrapping_mul(m) << shift
    } else {
        let shift = 8 - e.max(1);
        if x < max {
            x.wrapping_mul(m) >> shift
        } else if (x >> shift) < max {
            (x >> shift) * m
        } else {
            i64::MAX
        }
    }
}

// Reference order matters: the overflow guards use the maximum
// mantissa even when this particular ratio would still fit. For negative
// inputs specify the VM's two's-complement extension independently of C.
#[cfg(kani)]
#[kani::proof]
fn apply_parameter_order_and_saturation() {
    let code = kani::any::<u8>();
    let x = kani::any::<i64>();
    let exponent = i32::from(code / 16).max(1) - 8;
    let mantissa = i128::from(if code < 16 { code } else { 16 + code % 16 });
    let limit = i128::from(i64::MAX) / 31;
    let input = i128::from(x);
    let product = input * mantissa;
    let expected = if exponent >= 0 {
        if input < limit >> exponent {
            (product << exponent) as i64
        } else {
            i64::MAX
        }
    } else if input < limit {
        (product as i64) >> -exponent
    } else {
        let reduced = input >> -exponent;
        if reduced < limit {
            i64::try_from(reduced * mantissa).unwrap()
        } else {
            i64::MAX
        }
    };
    assert_eq!(apply(code, x), expected);
}

fn parameter(value: u32) -> usize {
    apply(encode(value), 100) as usize
}

// The biased exponent determines the spacing of adjacent representable
// ratios. Check the entire input domain, including the saturation tail.
#[cfg(kani)]
#[kani::proof]
fn parameter_rounding_interval() {
    let value = kani::any::<u32>();
    let capped = value.min(396_800);
    let scaled = (capped * 32).div_ceil(25);
    let code = encode(value);
    let exponent = code >> 4;
    let step = 1u32 << exponent.saturating_sub(1);
    let mantissa = u32::from(code & 15) + if exponent == 0 { 0 } else { 16 };
    let lower = mantissa * step;
    assert!(lower <= scaled && scaled < lower + step);
    assert!(step == 1 || scaled >= 16 * step);
    assert!(scaled < 32 * step);
    assert_eq!(parameter(value), (lower * 25 / 32) as usize);
    assert!(parameter(value) <= capped as usize);
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Generational,
    Incremental,
}

#[cfg(feature = "c-host")]
#[derive(Default)]
struct HostCycle {
    costs: Vec<usize>,
    cursor: usize,
    sweep_steps: usize,
    defer_callbacks: bool,
    pending: Vec<HostGray>,
    prototypes: BTreeMap<ProtoKey, HostPrototype>,
    cells: BTreeMap<*const std::cell::RefCell<Value>, std::rc::Weak<std::cell::RefCell<Value>>>,
    visited: BTreeSet<Object>,
    entered: bool,
    thread_work: Option<usize>,
    running: Option<(usize, usize, Vec<Object>)>,
    stack_objects: Vec<Object>,
    strings: HostStrings,
}

#[cfg(feature = "c-host")]
enum HostGray {
    Arena(Object),
    Prototype(usize, Vec<ProtoKey>),
}

type ProtoKey = *const Vec<u32>;

#[cfg(feature = "c-host")]
struct HostPrototype {
    _owner: std::rc::Weak<Vec<u32>>,
    gray: Option<(usize, Vec<ProtoKey>)>,
}

#[cfg(feature = "c-host")]
impl HostCycle {
    fn discover_prototype(&mut self, key: ProtoKey) {
        if let Some((charge, children)) = self.prototypes.get_mut(&key).and_then(|p| p.gray.take())
        {
            self.pending.push(HostGray::Prototype(charge, children));
        }
    }
}

// Snapshot the reachable tree without borrowing the parent across host
// calls. Queue only its root now. Captured functions can discover a child
// earlier, so each gray pop offers its own children in declaration order.
#[cfg(feature = "c-host")]
fn queue_prototype(function: &super::bytevm::ByteFn, cycle: &mut HostCycle) {
    let mut todo = vec![(&function.proto, &function.origin)];
    while let Some((proto, origin)) = todo.pop() {
        let std::collections::btree_map::Entry::Vacant(entry) =
            cycle.prototypes.entry(Rc::as_ptr(&origin.key))
        else {
            continue;
        };
        let charge = prototype_charge(
            proto.constants.len(),
            proto.upvalues.len(),
            proto.protos.len(),
            proto.debug.locals.len(),
        );
        let children = origin
            .children()
            .iter()
            .map(|child| Rc::as_ptr(&child.key))
            .collect();
        entry.insert(HostPrototype {
            _owner: Rc::downgrade(&origin.key),
            gray: Some((charge, children)),
        });
        let strings = &mut cycle.strings;
        for item in &proto.constants {
            if let crate::chunk::Constant::Bytes(bytes) = item {
                strings.record(super::ByteKey::Shared(bytes.clone()));
            }
        }
        let mut owners = origin.names.iter();
        for name in crate::codegen::Origin::names(proto) {
            if name.len() > crate::chunk::MAX_SHORT_STRING
                && let Some(owner) = owners.next()
            {
                strings.record(super::ByteKey::Shared(owner.clone()));
            } else {
                strings.record(super::ByteKey::Shared(Rc::new(name.clone())));
            }
        }
        todo.extend(proto.protos.iter().zip(origin.children().iter()));
    }
    cycle.discover_prototype(Rc::as_ptr(&function.origin.key));
}

// A weak handle reserves the Rc allocation address across guest writes
// without prolonging the lifetime of an exported string or its buffer.
#[cfg(feature = "c-host")]
#[derive(Default)]
struct HostStrings {
    content: BTreeSet<super::ByteKey>,
    objects: BTreeMap<*const Vec<u8>, std::rc::Weak<Vec<u8>>>,
}

fn fixed_host_string(bytes: &[u8]) -> bool {
    static FIXED: std::sync::OnceLock<BTreeSet<&'static [u8]>> = std::sync::OnceLock::new();
    if bytes.len() > 40 {
        return false;
    }
    FIXED
        .get_or_init(|| {
            let mut names = BTreeSet::from([b"not enough memory".as_slice()]);
            for line in include_str!("../c-host/fixed.inc").lines() {
                let name = line
                    .strip_prefix('"')
                    .and_then(|s| s.strip_suffix("\","))
                    .expect("fixed string literal");
                names.insert(name.as_bytes());
            }
            names
        })
        .contains(bytes)
}

#[cfg(feature = "c-host")]
impl HostStrings {
    fn record(&mut self, key: super::ByteKey) {
        // The host's initial strings live on Lua's fixed list. They
        // never consume an ordinary sweep slot, even as table keys.
        if fixed_host_string(key.as_slice()) {
            return;
        }
        if let super::ByteKey::Shared(bytes) = &key
            && bytes.len() > 40
        {
            self.objects
                .entry(Rc::as_ptr(bytes))
                .or_insert_with(|| Rc::downgrade(bytes));
        } else {
            self.content.insert(key);
        }
    }

    fn count(&self) -> usize {
        self.content.len().saturating_add(self.objects.len())
    }
}

pub(super) struct Collector {
    observations: Option<Box<observation::Observations>>,
    mode: Mode,
    // A minor cycle scans tenured objects as roots. This handles references
    // from old tables and closed-over slots to new objects without barriers.
    old: BTreeSet<Object>,
    base: usize,
    major: bool,
    minors: usize,
    work: Vec<Object>,
    debt: usize,
    // An explicit incremental step stops after the atomic phase, even
    // if no object needs sweeping. Some(0) means immediately due.
    #[cfg(feature = "c-host")]
    after_atomic: Option<u64>,
    #[cfg(feature = "c-host")]
    cycle: HostCycle,
    // Lua allocates a constant cache for every parsed function. These
    // tables are dead by the first subsequent sweep, never gray roots.
    #[cfg(feature = "c-host")]
    pub(super) parser_tables: usize,
    // Allocation order matters when IDs come from the free list.
    // These are observations, not roots. Drop them at every atomic pass.
    #[cfg(feature = "c-host")]
    pub(super) recent_slots: Vec<usize>,
    pause: usize,
    stepmul: usize,
    stepsize: usize,
    minormul: usize,
    majorminor: usize,
    minormajor: usize,
}

#[test]
fn sweep_budget_and_callback_boundaries() {
    let values = [
        0,
        1,
        9,
        10,
        11,
        19,
        20,
        21,
        39,
        40,
        41,
        usize::MAX - 1,
        usize::MAX,
    ];
    for quota in values {
        for remaining in values {
            let (next, available, budget) = sweep_batches(quota, remaining);
            let batches = quota.div_ceil(20);
            assert_eq!(next, remaining.saturating_sub(batches));
            assert_eq!(budget, batches.saturating_mul(20));
            let balance = (quota as u128).saturating_sub(20 * remaining as u128);
            assert_eq!(available as u128, balance);
            for pending in values {
                let count = callback_starts(available, pending);
                assert_eq!(count, available.div_ceil(10).min(pending));
                assert_eq!(
                    sweep_pause(available, count),
                    balance > 10 * pending as u128
                );
                assert_eq!(sweep_pause(available, 0), balance > 0);
            }
        }
    }
}

#[test]
fn sweep_charges_saturate_before_rounding() {
    for n in [0, 1, 19, 20, 21, 40, 41, usize::MAX - 1, usize::MAX] {
        assert_eq!(list_sweeps(n), n.div_ceil(20).max(1));
        assert_eq!(all_sweeps(n, usize::MAX, 0, 0, 0), 7);
    }
    let max = usize::MAX;
    assert_eq!(all_sweeps(max, 1, max, max, max), 3 * max.div_ceil(20) + 4);
}

#[cfg(kani)]
#[kani::proof]
fn signed_step_request() {
    let remaining = kani::any::<u64>();
    let charged = kani::any::<u64>();
    let request = kani::any::<i64>();
    let left = step_credit(remaining, charged, request);
    let total = charged as u128 + request.unsigned_abs() as u128;
    assert_eq!(left == 0, request <= 0 || total >= remaining as u128);
    if left != 0 {
        assert_eq!(left as u128 + total, remaining as u128);
    }
}

impl Default for Collector {
    fn default() -> Self {
        Self {
            observations: None,
            mode: Mode::Generational,
            old: BTreeSet::new(),
            base: 0,
            major: true,
            minors: 0,
            work: Vec::new(),
            debt: 0,
            #[cfg(feature = "c-host")]
            after_atomic: None,
            #[cfg(feature = "c-host")]
            cycle: HostCycle::default(),
            #[cfg(feature = "c-host")]
            parser_tables: 0,
            #[cfg(feature = "c-host")]
            recent_slots: Vec::new(),
            pause: 250,
            stepmul: 200,
            stepsize: 9600,
            minormul: 20,
            majorminor: 50,
            minormajor: 68,
        }
    }
}

#[cfg(kani)]
#[kani::proof]
fn percentage_matches_standard_ceiling() {
    let value = kani::any::<usize>();
    assert_eq!(percent_ceiling(value), value.div_ceil(100));
}

impl Collector {
    // Numeric operands become short strings before concatenation. They
    // leave the stack before the next step but remain in allgc until
    // swept. Use the same content set as the live stack and table scan.
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) fn numeric_operand(&mut self, text: &Rc<Vec<u8>>) {
        if self.mode == Mode::Incremental && self.after_atomic.is_none() {
            self.cycle
                .strings
                .record(super::ByteKey::Shared(text.clone()));
        }
    }

    pub(super) fn observe(&mut self) {
        self.observations.get_or_insert_with(Default::default);
    }
    #[inline]
    pub(super) fn store(&mut self, id: usize, key: &Key, v: &Value) {
        if let Some(obs) = &mut self.observations {
            obs.store(id, key, v)
        }
    }
    pub(super) fn due(&self) -> bool {
        self.debt >= self.threshold()
    }

    // Include the allocation that triggers the next checkpoint.
    pub(super) fn charges_until_due(&self, bytes: usize) -> usize {
        charge_count(self.threshold(), self.debt, bytes)
    }

    pub(super) fn charge(&mut self, bytes: usize) {
        self.debt = self.debt.saturating_add(bytes);
    }

    // A string returned by a call counts as an allocation, so a loop of
    // library calls that build strings reaches the collector.
    pub(super) fn charge_result(&mut self, values: &[super::Value]) {
        if let Some(super::Value::Bytes(data)) = values.first() {
            self.charge(data.len().saturating_add(24));
        }
    }

    fn threshold(&self) -> usize {
        if !self.work.is_empty() {
            return self.stepsize.max(1);
        }
        let ratio = if self.mode == Mode::Generational {
            self.minormul
        } else {
            self.pause.saturating_sub(100)
        };
        let scaled = self.base.saturating_mul(64).saturating_mul(ratio);
        percent_ceiling(scaled).max(1024)
    }

    fn finish_mark(&mut self, full: bool, minor: bool, live: usize) {
        if minor {
            self.minors += 1;
            let growth = live.saturating_sub(self.base);
            self.major = self.minors >= 8
                || growth.saturating_mul(100) > self.base.saturating_mul(self.minormajor);
        } else {
            let growth = self.old.len().saturating_sub(self.base);
            let freed = self.old.len().saturating_sub(live);
            self.major = full || freed.saturating_mul(100) < growth.saturating_mul(self.majorminor);
            self.base = live;
            self.minors = 0;
        }
    }

    fn param(&mut self, args: &[Value]) -> super::Result<Value> {
        let Some(Value::Bytes(key)) = args.get(1) else {
            return Err("GC parameter expected".into());
        };
        let setting = match crate::stdlib::option_name(key) {
            b"minormul" => &mut self.minormul,
            b"majorminor" => &mut self.majorminor,
            b"minormajor" => &mut self.minormajor,
            b"pause" => &mut self.pause,
            b"stepmul" => &mut self.stepmul,
            b"stepsize" => &mut self.stepsize,
            _ => return Err("invalid GC parameter".into()),
        };
        let previous = *setting;
        if let Some(v) = args.get(2)
            && *v != Value::Nil
            && let Ok(n) = u32::try_from(crate::stdlib::integer(v)? as i32)
        {
            *setting = parameter(n);
        }
        Ok(Value::Int(previous as i64))
    }
}

#[derive(Default)]
pub(super) struct Finalizers {
    // Pending batches are popped before newly separated objects.
    deferred: Vec<usize>,
    // The two standard streams start in a shared immutable order.
    // Give this VM its own list when registration or separation changes it.
    order: Cow<'static, [usize]>,
    // Streams and small guest heaps fit in one word. Higher IDs stay
    // sparse, even when the arena has millions of ordinary tables.
    low: u64,
    high: BTreeSet<usize>,
    busy: bool,
    // Lua ends the finalizer phase when an emergency collection inside a
    // callback completes the cycle. The rest wait for the next collection.
    interrupted: bool,
    // Of the running batch, those not yet started. Nothing roots them, so
    // no mark runs while there are any.
    unrun: usize,
}

fn low_registration(low: u64, id: usize, active: bool) -> Option<(u64, bool)> {
    if id >= u64::BITS as usize {
        return None;
    }
    let mask = 1u64 << id;
    let next = if active { low | mask } else { low & !mask };
    Some((next, next != low))
}

impl Finalizers {
    // STREAMS already describes both initial metatable bindings. Their
    // untouched FILE* metatable has __gc, and the VM cannot have a
    // collector observer yet. Register in the same order as open_io.
    pub(super) fn standard_streams() -> Self {
        const OUT: usize = super::STREAMS[0].0;
        const ERR: usize = super::STREAMS[1].0;
        const LOW: u64 = (1u64 << OUT) | (1u64 << ERR);
        const { assert!(OUT != ERR) };
        Self {
            order: Cow::Borrowed(&[OUT, ERR]),
            low: LOW,
            ..Self::default()
        }
    }

    #[inline]
    fn set_registered(&mut self, id: usize, active: bool) -> bool {
        if let Some((next, changed)) = low_registration(self.low, id, active) {
            self.low = next;
            changed
        } else if active {
            self.high.insert(id)
        } else {
            self.high.remove(&id)
        }
    }
}

#[cfg(kani)]
#[kani::proof]
fn finalizer_membership_changes_only_the_requested_id() {
    let low = kani::any::<u64>();
    let id = kani::any::<usize>();
    let active = kani::any::<bool>();
    let Some((next, changed)) = low_registration(low, id, active) else {
        assert!(id >= 64);
        return;
    };
    assert!(id < 64);
    assert_eq!(changed, ((low >> id) & 1 != 0) != active);
    let i = kani::any::<usize>();
    kani::assume(i < 64);
    let expected = if i == id { active } else { (low >> i) & 1 != 0 };
    assert_eq!((next >> i) & 1 != 0, expected);
}

// The order laws verification/reachability.rs assumes as lawful(), on the
// derived impls, for every variant and index.
#[cfg(kani)]
#[kani::proof]
fn object_order_is_lawful() {
    use std::cmp::Ordering::{Equal, Greater, Less};
    let any = || {
        let (tag, id): (u8, usize) = (kani::any(), kani::any());
        match tag % 3 {
            0 => Object::Table(id),
            1 => Object::Function(id),
            _ => Object::Thread(id),
        }
    };
    let (a, b, c) = (any(), any(), any());
    assert!(a.cmp(&a) == Equal);
    assert!((a.cmp(&b) == Equal) == (a == b));
    assert!((a == b) == (b == a));
    if a.cmp(&b) == Equal {
        assert!(a.cmp(&c) == b.cmp(&c) && c.cmp(&a) == c.cmp(&b));
    }
    assert!((a.cmp(&b) == Less) == (b.cmp(&a) == Greater));
    assert!(a.partial_cmp(&b) == Some(a.cmp(&b)));
    if a.cmp(&b) == Less && b.cmp(&c) == Less {
        assert!(a.cmp(&c) == Less);
    }
}

impl Lua {
    pub(super) fn install_metatable(&mut self, id: usize, mt: usize) {
        if let Some(obs) = &mut self.collector.observations {
            obs.metatable(id, mt)
        }
        // A repeated attachment of a standard stream need not materialize
        // the map. Still check registration after any earlier finalization.
        if std::cell::LazyCell::get(&self.metatables).is_some()
            || super::stream_binding(id, super::STREAMS) != Some(mt)
        {
            self.metatables.insert(id, mt);
        }
        // Adding __gc to a metatable later does not mark earlier instances.
        if (self.unopened_file_metatable(mt)
            || self.tables[mt].contains_key(&Key::literal(b"__gc")))
            && self.finalizers.set_registered(id, true)
        {
            self.finalizers.order.to_mut().push(id);
        }
    }

    pub(super) fn finalizing(&self) -> bool {
        self.finalizers.busy
    }

    fn finalize(&mut self, pending: Vec<usize>) {
        let pending = combine_finalizers(pending, &mut self.finalizers.deferred);
        if pending.is_empty() {
            return;
        }
        let Some(pending) = offer(self, pending) else {
            return;
        };
        let original = self.pending_error.take();
        // Finalizer errors are warnings. Keep them out of any enclosing
        // message handler, including its overflow traceback position.
        let failures = crate::kernels::handler_frames::take_failure(
            &mut self.debug_state.failed,
            &mut self.debug_state.failed_at,
            &mut self.debug_state.overflow_site,
        );
        let busy = begin_finalization(&mut self.finalizers.busy, &mut self.debug_state.busy);
        let mark = self.roots.mark();
        self.debug_state.add_guards(1);
        self.finalizers.interrupted = false;
        let mut batch = Batch {
            lua: self,
            mark,
            exit: None,
        };
        run_batch(&mut batch, pending);
        let exit = batch.exit;
        self.debug_state.drop_guard();
        self.exit_request = exit.or(self.exit_request);
        self.debug_state.busy = busy;
        self.finalizers.busy = false;
        self.pending_error = original;
        crate::kernels::handler_frames::restore_failure(
            &mut self.debug_state.failed,
            &mut self.debug_state.failed_at,
            &mut self.debug_state.overflow_site,
            failures,
        );
    }

    // Only at owning shutdown: no subsequent GC step can inspect the
    // registration set. Both this path and the native no-op perform zero
    // ticks, so neither consumes a pending interrupt. Keep the ordinary
    // dispatcher for instrumented states, callbacks and depth errors.
    fn quiet_stream_shutdown(&self, pending: &[usize]) -> bool {
        #[cfg(feature = "c-host")]
        if self.peer.is_some() {
            return false;
        }
        self.depth == 0
            && self.budget.is_none()
            && self.test_heap.is_none()
            && !self.finalizers.busy
            && self.finalizers.deferred.is_empty()
            && !self.debug_state.hook_enabled
            && !self.debug_state.busy
            && !self.debug_state.native_yield
            && self.plain_stream_finalizers(pending, true)
    }

    /// Run pending table finalizers, including those for reachable objects,
    /// and return buffered output. Dropping a VM never executes guest code.
    pub fn close(self) -> Vec<u8> {
        self.close_with_exit().0
    }

    /// As [`Lua::close`], also report an exit requested during finalization.
    /// The embedding process remains in control of termination.
    #[inline]
    pub fn close_with_exit(mut self) -> (Vec<u8>, Option<super::ExitRequest>) {
        if self.quiet_stream_shutdown(&self.finalizers.order) {
            return (self.take_output(), None);
        }
        self.shutdown()
    }

    // Keep the public operation consuming, but let the dispatcher borrow
    // the existing state in place until its ordinary destructor runs.
    #[cold]
    #[inline(never)]
    fn shutdown(&mut self) -> (Vec<u8>, Option<super::ExitRequest>) {
        self.exit_request = None;
        let pending = std::mem::take(&mut self.finalizers.order);
        self.finalize(pending.into_owned());
        // Closing drains the queue even after an emergency collection.
        while std::mem::take(&mut self.finalizers.interrupted) {
            self.finalize(Vec::new());
        }
        (self.take_output(), self.take_exit_request())
    }

    pub(super) fn control_gc(&mut self, args: &[Value]) -> super::Result<Value> {
        if self.finalizers.busy {
            return Ok(Value::Nil);
        }
        let action: &[u8] = match args.first().unwrap_or(&Value::Nil) {
            Value::Nil => b"collect",
            Value::Bytes(b) => crate::stdlib::option_name(b),
            _ => return Err("collectgarbage expects a string".into()),
        };
        match action {
            // Include live prototypes once per lexical definition or
            // independent load, even without a C host.
            b"count" => {
                let mut bytes = (self.tables.len() - self.free_tables.len()) as u128 * 48;
                // UpVals are shared by every closure over the same binding.
                let mut seen = BTreeSet::new();
                let mut charge = |slot: &Slot| cell_cost(seen.insert(Rc::as_ptr(slot)));
                for function in self.byte_functions.values() {
                    bytes += closure_bytes(false, function.upvalues.len());
                    bytes += function.upvalues.iter().map(&mut charge).sum::<u128>();
                }
                for slots in self.callback_slots.values() {
                    bytes += closure_bytes(true, slots.len());
                }
                let mut strings = StringCensus::default();
                // Only the header belongs to Lua. The client keeps the
                // payload until the VM sends a release after collection.
                #[cfg(feature = "c-host")]
                if let Some(peer) = &self.peer {
                    // LP64 Lua 5.5.1 LX = 208-byte state + 8 bytes of
                    // extraspace. The main state shares the global block.
                    // LP64 LG includes the main thread and global state.
                    // The initial string table has 128 pointer buckets.
                    bytes += 1624 + 128 * 8 + peer.thread_cost(&self.threads);
                    bytes += u128::from(peer.extra_string_kib) * 1024;
                    bytes += strings.charge(super::ByteKey::Borrowed(b"not enough memory"));
                    for (length, key) in peer.string_exports() {
                        bytes += match key {
                            Some(key) => strings.charge(key),
                            None => string_bytes(length, true),
                        };
                    }
                    for (ptr, owned) in peer.external_layout() {
                        strings.external.insert(ptr);
                        bytes += super::host_lifetime::external_bytes(owned);
                    }
                }
                if let Some(memory) = &self.test_heap {
                    for text in &memory.fixed_strings {
                        if text.strong_count() != 0 && strings.external.insert(text.as_ptr()) {
                            bytes += 32; // Borrowed TString header, not the fixed payload.
                        }
                    }
                }
                bytes += self.guest_prototype_bytes(&mut strings);
                for (id, table) in self.tables.iter().enumerate() {
                    // Private library templates belong to the adapter.
                    // Sweeping a slot clears its flag before arena reuse.
                    #[cfg(feature = "c-host")]
                    if let Some(peer) = &self.peer
                        && peer.templates.get(id) == Some(&true)
                    {
                        bytes -= 48;
                        continue;
                    }
                    if let Some(payload) = self.test_userdata_len(id) {
                        let slots = self.test_user_slots(id).unwrap_or(0);
                        // Replace the placeholder table header and exclude
                        // its storage, but still visit strings in user values.
                        bytes = bytes - 48 + userdata_bytes(payload, slots);
                    } else {
                        bytes += table.guest_storage_bytes();
                    }
                    for (key, value) in table.stored_entries() {
                        if let Key::Bytes(s) = key {
                            bytes += strings.charge(s);
                        }
                        if let Value::Bytes(s) = value {
                            bytes += strings.charge(super::ByteKey::Shared(s.clone()));
                        }
                    }
                }
                self.visit_frame_values(|value| {
                    if let Value::Bytes(text) = value
                        && !fixed_host_string(text)
                    {
                        bytes += strings.charge(super::ByteKey::Shared(text.clone()));
                    }
                });
                return Ok(Value::Float(guest_kib(bytes)));
            }
            b"stop" => self.gc_paused = true,
            b"restart" => {
                self.gc_paused = false;
                #[cfg(feature = "c-host")]
                if self.peer.is_some() {
                    self.collector.debt = self.collector.threshold();
                    if let Some(credit) = &mut self.collector.after_atomic {
                        *credit = 0;
                    }
                }
            }
            b"collect" => self.collect_live(),
            b"step" => {
                let size = match args.get(1) {
                    None | Some(Value::Nil) => 0,
                    Some(n) => crate::stdlib::integer(n)?,
                };
                #[cfg(feature = "c-host")]
                if self.peer.is_some() {
                    // The C entry already supplied its stack. A Lua call to
                    // collectgarbage reaches this point without that entry.
                    self.plan_host_step(args);
                    return Ok(Value::Bool(self.host_gc_step(size)));
                }
                return Ok(Value::Bool(self.gc_step(size)));
            }
            b"param" => return self.collector.param(args),
            b"generational" | b"incremental" => {
                let previous = self.collector.mode;
                let mode = if action == b"generational" {
                    Mode::Generational
                } else {
                    Mode::Incremental
                };
                if previous != mode {
                    self.sweep(usize::MAX);
                    age(&mut self.collector.old, None);
                    self.collector.major = true;
                    self.collector.mode = mode;
                    #[cfg(feature = "c-host")]
                    {
                        self.collector.after_atomic = None;
                        self.collector.cycle = HostCycle::default();
                    }
                }
                return Ok(super::bytes(match previous {
                    Mode::Generational => "generational",
                    Mode::Incremental => "incremental",
                }));
            }
            b"isrunning" => return Ok(Value::Bool(!self.gc_paused)),
            _ => return Err("bad argument #1 to 'collectgarbage' (invalid option)".into()),
        }
        Ok(Value::Int(0))
    }

    /// Release all roots retained for object handles returned to Rust.
    ///
    /// Discard all previously returned table, function, thread and userdata
    /// handles, including clones, before calling this method. A later collection
    /// may reuse their IDs. Scalars and byte strings remain valid.
    ///
    /// This does not run the collector or call finalizers. Objects reachable
    /// from Lua remain live. Future results are pinned again automatically.
    pub fn clear_exported_values(&mut self) {
        self.exported.clear();
    }

    // Rust handles carry no lifetime, so keep each exported object pinned
    // until the host explicitly releases the whole set or drops this VM.
    pub(super) fn collect_after_chunk(&mut self, returned: &[Value]) {
        // Only the Rust API gets here, and no guest code holds a Lua to call
        // it with: no finalizer batch is running.
        debug_assert!(!self.finalizers.busy);
        self.pending_error = None;
        self.exported
            .extend(returned.iter().filter_map(Object::from_value));
        self.roots.restore(Mark::default());
        // Closing drops the entire arena. Only skip the redundant trace
        // if every pending finalizer is the standard stream no-op. Guest
        // code can replace __gc even on a standard stream via debug.
        let closing = std::mem::take(&mut self.final_script);
        if !self.gc_paused && self.exit_request.is_none() {
            if closing
                && self.finalizers.deferred.is_empty()
                && self.plain_stream_finalizers(&self.finalizers.order, false)
            {
                return;
            }
            self.collect_live();
        }
    }

    #[inline]
    pub(super) fn gc_checkpoint_due(&self) -> bool {
        !self.gc_paused && !self.finalizers.busy && self.collector.due()
    }

    // Called only with the lexical environment or all registers rooted.
    pub(super) fn gc_checkpoint(&mut self) {
        if self.gc_checkpoint_due() {
            self.gc_step(0);
        }
    }

    // The transform loop changes only byte strings, which are not traced
    // objects. Establish its live set with an ordinary major cycle first.
    // No callback, finalizer or observation can intervene on this path.
    pub(super) fn string_loop_checkpoint(&mut self, stable: bool) -> bool {
        if !stable {
            let c = &self.collector;
            // The standard streams have __gc methods, but the collector
            // unconditionally roots stdout and every reader root.
            let may_finalize =
                self.finalizers.order.iter().any(|&id| {
                    id != self.stdout_id && !self.readers.roots().any(|root| root == id)
                });
            if self.finalizers.busy
                || !self.finalizers.deferred.is_empty()
                || may_finalize
                || c.observations.is_some()
                || !c.work.is_empty()
                || c.mode != Mode::Generational
                || !c.major
                || !self.callbacks.is_empty()
                || self.threads.has_thread_records()
            {
                return false;
            }
            // Clearing a weak value may release its key only in the next
            // major cycle, or remove a library reachable via a weak _ENV.
            let mode = Key::literal(b"__mode");
            if self.metatables.values().any(|&id| {
                matches!(self.tables[id].get(&mode), Some(Value::Bytes(v))
                    if v.contains(&b'k') || v.contains(&b'v'))
            }) {
                return false;
            }
            self.gc_step(0);
            return self.collector.work.is_empty();
        }
        // The previous major cycle tenured every reachable object. Every
        // subsequent mark has exactly that live set until this loop exits.
        let c = &mut self.collector;
        c.debt = 0;
        c.finish_mark(false, !c.major, c.old.len());
        true
    }

    #[cfg(feature = "c-host")]
    pub(super) fn interrupt_finalizers(&mut self) {
        // The generational collector drains the whole queue regardless.
        self.finalizers.interrupted = self.collector.mode == Mode::Incremental;
    }

    // Emergency allocation retries must not run arbitrary guest code.
    pub(super) fn emergency_collection(&mut self) {
        #[cfg(feature = "c-host")]
        let checkpoint_due = self.peer.is_some() && !self.gc_paused && self.collector.due();
        debug_assert!(!self.finalizers.busy);
        self.finalizers.busy = true;
        self.collect_live();
        self.finalizers.busy = false;
        // An emergency retry cannot run callbacks. Keep an already due
        // checkpoint due when the retry left finalizers to dispatch.
        #[cfg(feature = "c-host")]
        if checkpoint_due && !self.finalizers.deferred.is_empty() {
            self.collector.debt = self.collector.threshold();
        }
    }

    fn collect_live(&mut self) {
        #[cfg(feature = "c-host")]
        {
            self.collector.after_atomic = None;
            self.collector.parser_tables = 0;
            self.collector.cycle = HostCycle::default();
        }
        if let Some(obs) = &mut self.collector.observations {
            obs.reset()
        }
        self.sweep(usize::MAX);
        self.collector.debt = 0;
        self.mark_live(true);
        self.sweep(usize::MAX);
    }

    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) fn host_gc_running_incrementally(&self) -> bool {
        !self.gc_paused && self.collector.mode == Mode::Incremental && !self.finalizers.busy
    }

    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) fn host_gc_stopped_between_cycles(&self) -> bool {
        self.gc_paused
            && self.collector.mode == Mode::Incremental
            && self.collector.after_atomic.is_none()
            && self.collector.work.is_empty()
            && !self.finalizers.busy
    }

    // Record only arena indices. Intervening mutations are observed by
    // the atomic trace. No slot here can retain a guest object.
    #[cfg(feature = "c-host")]
    pub(super) fn plan_host_step(&mut self, stack: &[Value]) {
        if !start_host_cycle(
            self.collector.mode == Mode::Incremental,
            self.collector.after_atomic.is_some(),
            !self.collector.work.is_empty(),
            !self.collector.cycle.costs.is_empty(),
        ) {
            return;
        }
        let cycle = &mut self.collector.cycle;
        // Lua restarts with the main thread and registry both gray.
        // Primitive metatables are then pushed in Lua tag order.
        // Light userdata is stored last in our primitive array.
        cycle.costs.push(1);
        cycle.visited.insert(Object::Table(self.registry));
        cycle
            .pending
            .push(HostGray::Arena(Object::Table(self.registry)));
        for tag in [0, 1, 6, 2, 3, 4, 5] {
            if let Some(id) = self.primitive_metatables[tag]
                && cycle.visited.insert(Object::Table(id))
            {
                cycle.pending.push(HostGray::Arena(Object::Table(id)));
            }
        }
        let remember = |cycle: &mut HostCycle, value: &Value| {
            if let Some(root) = Object::from_value(value) {
                cycle.stack_objects.push(root);
            } else if let Value::Bytes(bytes) = value {
                cycle.strings.record(super::ByteKey::Shared(bytes.clone()));
            }
        };
        // Direct C calls and the debug stack share function positions.
        // Preserve all remaining caller slots below the projected roots.
        let prefix = self.peer.as_ref().map_or(0, |peer| {
            peer.gc_prefix(self.threads.current, self.debug_state.stack.len())
        });
        let resume = self.threads.host_prefix(self.threads.current);
        for value in resume {
            remember(cycle, value);
        }
        let mut callers = self
            .peer
            .iter()
            .flat_map(|peer| &peer.call_roots)
            .filter(|root| root.0 == self.threads.current)
            .peekable();
        let mut active = 0usize;
        for (i, function) in self.debug_state.stack.iter().enumerate() {
            while callers.peek().is_some_and(|root| root.1 <= i) {
                remember(cycle, &callers.next().unwrap().2);
            }
            let frame = self.debug_state.locals.get(i);
            remember(
                cycle,
                frame.map_or(function, |f| f.original_function(function)),
            );
            active += 1;
            if let Some(frame) = frame {
                frame.visit_host_slots(function, |value| {
                    remember(cycle, value);
                    active += 1;
                });
            }
        }
        for (_, _, value) in callers {
            remember(cycle, value);
        }
        for value in stack {
            remember(cycle, value);
        }
        let charge = host_thread_charge(prefix, resume.len(), active, stack.len());
        if self.threads.current == 0 {
            cycle.thread_work = Some(charge);
        } else {
            // The main stack is parked while the child is running. The
            // active stack becomes gray only when its thread is reached.
            cycle.running = Some((
                self.threads.current,
                charge,
                std::mem::take(&mut cycle.stack_objects),
            ));
            let (base, frames, api) = self
                .threads
                .host_step_row(0, |value| remember(cycle, value));
            cycle.thread_work = Some(host_thread_charge(0, base, frames, api));
        }
    }

    // Process at most one gray object per indivisible propagation charge.
    // Add edges at discovery, so aliases and cycles cost only one visit.
    #[cfg(feature = "c-host")]
    fn propagate_host_objects(&mut self, mut left: usize) -> bool {
        let cycle = &mut self.collector.cycle;
        if cycle.entered {
            return left != 0;
        }
        let slots = |id: usize| self.peer.as_ref()?.objects.get(&id).map(|object| object.2);
        let discover =
            |next: Object, visited: &mut BTreeSet<Object>, pending: &mut Vec<HostGray>| {
                match next {
                    // Light C functions have no separately swept object.
                    Object::Function(id)
                        if self.callback_slots.get(&id).is_none_or(Vec::is_empty)
                            && !self.byte_functions.contains_key(&id) =>
                    {
                        return;
                    }
                    Object::Thread(0) => return,
                    _ => {}
                }
                if !visited.insert(next) {
                    return;
                }
                // Without user values Lua marks the metatable immediately.
                // The userdata is swept but never enters the gray queue.
                if let Object::Table(id) = next
                    && slots(id) == Some(0)
                {
                    if let Some(&mt) = self.metatables.get(&id)
                        && visited.insert(Object::Table(mt))
                    {
                        pending.push(HostGray::Arena(Object::Table(mt)));
                    }
                } else {
                    pending.push(HostGray::Arena(next));
                }
            };
        while left != 0 {
            let Some(object) = cycle.pending.pop() else {
                if let Some(charge) = cycle.thread_work.take() {
                    left = left.saturating_sub(charge);
                    for root in cycle.stack_objects.drain(..) {
                        discover(root, &mut cycle.visited, &mut cycle.pending);
                    }
                    continue;
                }
                cycle.entered = true;
                return left > 1;
            };
            let object = match object {
                HostGray::Prototype(charge, children) => {
                    left = left.saturating_sub(charge);
                    for child in children {
                        cycle.discover_prototype(child);
                    }
                    continue;
                }
                HostGray::Arena(object) => object,
            };
            let mut enqueue = |next: Object| discover(next, &mut cycle.visited, &mut cycle.pending);
            let id = match object {
                Object::Table(id) => id,
                Object::Function(id) => {
                    let captures = if let Some(captures) = self.callback_slots.get(&id) {
                        captures
                    } else {
                        let Some(function) = self.byte_functions.get(&id) else {
                            continue;
                        };
                        queue_prototype(function, cycle);
                        for cell in &function.upvalues {
                            cycle
                                .cells
                                .entry(Rc::as_ptr(cell))
                                .or_insert_with(|| Rc::downgrade(cell));
                        }
                        &function.upvalues
                    };
                    left = left.saturating_sub(1 + captures.len());
                    for slot in captures {
                        let Ok(value) = slot.try_borrow() else {
                            continue;
                        };
                        if let Value::Bytes(bytes) = &*value {
                            cycle.strings.record(super::ByteKey::Shared(bytes.clone()));
                        } else if let Some(child) = Object::from_value(&value) {
                            discover(child, &mut cycle.visited, &mut cycle.pending);
                        }
                    }
                    continue;
                }
                Object::Thread(id) => {
                    if let Some((_, charge, roots)) =
                        cycle.running.take_if(|(thread, _, _)| *thread == id)
                    {
                        left = left.saturating_sub(charge);
                        for root in roots {
                            enqueue(root);
                        }
                        continue;
                    }
                    let (base, frames, api) = self.threads.host_step_row(id, |value| {
                        if let Value::Bytes(bytes) = value {
                            cycle.strings.record(super::ByteKey::Shared(bytes.clone()));
                        } else if let Some(child) = Object::from_value(value) {
                            enqueue(child);
                        }
                    });
                    left = left.saturating_sub(host_thread_charge(0, base, frames, api));
                    continue;
                }
            };
            let table = &self.tables[id];
            let user_slots = slots(id);
            let work = user_slots.map_or_else(|| table.traversal_work(), |n| 1 + n);
            left = left.saturating_sub(work);
            let mut weak = (false, false);
            if let Some(&mt) = self.metatables.get(&id) {
                enqueue(Object::Table(mt));
                if user_slots.is_none()
                    && let Some(Value::Bytes(mode)) = self.tables[mt].get(&Key::literal(b"__mode"))
                {
                    weak = edges::weak_mode(&mode);
                }
            }
            if table.is_range() {
                continue;
            }
            for (key, value) in table.stored_entries() {
                // String objects are swept but never queued as gray.
                if let Key::Bytes(bytes) = &key {
                    cycle.strings.record(bytes.clone());
                }
                if let Value::Bytes(bytes) = value {
                    cycle.strings.record(super::ByteKey::Shared(bytes.clone()));
                }
                let weak_key = weak.0 && Object::from_key(&key).is_some();
                if !weak.0
                    && let Some(k) = Object::from_key(&key)
                {
                    enqueue(k);
                }
                if !weak.1
                    && !weak_key
                    && let Some(v) = Object::from_value(value)
                {
                    enqueue(v);
                }
            }
        }
        false
    }

    // A host charge advances the next checkpoint, not the work quota.
    // Lua signals a pause only after the sweep, never at a minor step.
    #[cfg(feature = "c-host")]
    pub(super) fn host_gc_step(&mut self, size: i64) -> bool {
        if self.collector.mode == Mode::Generational {
            self.gc_step(0);
            return false;
        }
        let c = &mut self.collector;
        if let Some(credit) = c.after_atomic {
            let left = step_credit(credit, c.debt as u64, size);
            c.debt = 0;
            if left > 0 {
                c.after_atomic = Some(left);
                return false;
            }
        }
        let work = (c.stepsize / 8).saturating_mul(c.stepmul) / 100;
        if work == 0 {
            self.collect_live();
            return true;
        }
        c.debt = 0;
        if !c.cycle.costs.is_empty() || (c.after_atomic.is_none() && c.work.is_empty()) {
            c.after_atomic = Some(c.stepsize as u64);
            let (next, left) = advance_work(&c.cycle.costs, c.cycle.cursor, work);
            c.cycle.cursor = next;
            if !self.propagate_host_objects(left) {
                return false;
            }
            // Each sweep list costs at least one batch and a transition.
            // Finish the sweep before reporting a pause, even if there
            // are no unreachable objects in the Rust arena.
            // The first surviving allgc entry is paid during atomic.
            // The main thread balances that subtraction.
            let ordinary = self
                .collector
                .cycle
                .visited
                .len()
                .saturating_add(std::mem::take(&mut self.collector.parser_tables))
                .saturating_add(self.collector.cycle.prototypes.len())
                .saturating_add(self.collector.cycle.cells.len())
                .saturating_add(self.collector.cycle.strings.count());
            // Registered objects live on finobj, not allgc. Unreachable
            // ones move to tobefnz during atomic before any callback.
            let separate = self
                .finalizers
                .order
                .iter()
                .chain(&self.finalizers.deferred)
                .filter(|&&id| self.collector.cycle.visited.contains(&Object::Table(id)))
                .count();
            self.collector.cycle = HostCycle {
                defer_callbacks: true,
                ..HostCycle::default()
            };
            let recent = std::mem::take(&mut self.collector.recent_slots);
            self.mark_live(false);
            self.collector.cycle.defer_callbacks = false;
            // entersweep skips the dead head of allgc to reach a stable
            // live cursor. The candidate vector is in arena order, not
            // allocation order. Move just the known dead suffix to its end.
            let work = &mut self.collector.work;
            let dead: BTreeSet<_> = work.iter().copied().collect();
            let leading: BTreeSet<_> = recent
                .into_iter()
                .rev()
                .map(Object::Table)
                .take_while(|x| dead.contains(x))
                .collect();
            if !leading.is_empty() {
                work.retain(|x| !leading.contains(x));
                work.extend(leading.iter().copied());
                self.sweep_objects(leading.len(), false);
            }
            self.collector.cycle.sweep_steps = all_sweeps(
                ordinary,
                separate,
                self.collector.work.len(),
                self.finalizers.order.len(),
                self.finalizers.deferred.len(),
            );
            return false;
        }
        let (next, available, budget) = sweep_batches(work, c.cycle.sweep_steps);
        c.cycle.sweep_steps = next;
        // Sweep counts objects, not their fields. The marking pass
        // already paid for scanning the live table entries.
        self.sweep_objects(budget, false);
        // Each indivisible finalizer costs ten units. A call consuming
        // the last unit leaves the transition to pause for the next step.
        let pending = self.finalizers.deferred.len();
        let count = callback_starts(available, pending);
        let mut charged = count;
        if count != 0 {
            let mut later = std::mem::take(&mut self.finalizers.deferred);
            let ready = later.split_off(pending - count);
            self.finalize(ready);
            // A failed minimum-stack reservation returns the whole batch
            // to the queue and enters pause without running a callback.
            if !self.finalizers.deferred.is_empty() {
                charged = 0;
            }
            later.append(&mut self.finalizers.deferred);
            self.finalizers.deferred = later;
        }
        let done = sweep_pause(available, charged) && self.collector.work.is_empty();
        self.collector.after_atomic = (!done).then_some(self.collector.stepsize as u64);
        done
    }

    fn gc_step(&mut self, size: i64) -> bool {
        #[cfg(feature = "c-host")]
        {
            self.collector.after_atomic = None;
            self.collector.cycle = HostCycle::default();
        }
        if self.collector.mode == Mode::Incremental
            && (self.collector.stepsize == 0 || self.collector.stepmul == 0)
        {
            self.collect_live();
            return true;
        }
        self.collector.debt = 0;
        if self.collector.work.is_empty() {
            self.mark_live(false);
        }
        let work = step_quota(size, self.collector.stepsize, self.collector.stepmul);
        self.sweep(work);
        self.collector.work.is_empty()
    }

    fn mark_live(&mut self, full: bool) {
        debug_assert!(self.collector.work.is_empty());
        self.trace_live(full, false)
    }
    fn trace_live(&mut self, full: bool, stop_before_atomic: bool) {
        // A first collection can precede all library access. Expose the
        // bootstrap tables that contain other arena references before
        // scanning. This does not root any of them or bypass weak modes.
        for slot in linked_bootstrap() {
            TableSlot::force(&self.tables[slot.id()]);
        }
        let minor = !full && self.collector.mode == Mode::Generational && !self.collector.major;
        let mut heap = Trace {
            lua: self,
            full,
            minor,
            stop_before_atomic,
            weak_tables: Vec::new(),
            mode_key: Key::literal(b"__mode"),
        };
        if stop_before_atomic {
            let mut queue = Vec::new();
            let mut marked = BTreeSet::new();
            seed(&heap, &mut queue);
            propagate(&mut heap, &mut queue, &mut marked, &mut BTreeMap::new());
            if let Some(obs) = &mut self.collector.observations {
                obs.pause_before_atomic(marked)
            }
            return;
        }
        let Some((marked, finalizing)) = collect(&mut heap) else {
            return;
        };
        // Atomic traversal clears inactive stack cells before sweep can
        // release their referents. Live register cells stay rooted.
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if let Some(peer) = &mut heap.lua.peer {
            peer.windows.clear();
        }
        let weak_tables = heap.weak_tables;
        if let Some(obs) = &mut self.collector.observations {
            obs.finish(&marked, full, self.collector.mode == Mode::Generational)
        }
        // Clear dead references before indices can be reused. Strong edges
        // are already marked. Strings and other scalar keys/values are
        // represented inline and are never dropped merely for being weak.
        for (id, _) in weak_tables {
            if self.tables[id].is_range() {
                continue;
            }
            self.tables[id].retain(|key, value| {
                survives(Object::from_key(key), Object::from_value(value), &marked)
            });
        }
        // Free slots are already reusable. Unreachable objects discovered now
        // remain unavailable until their sweep step removes all side metadata.
        #[cfg(feature = "c-host")]
        self.collector.recent_slots.clear();
        self.threads
            .retain(|id| marked.contains(&Object::Thread(id)));
        build_sweep_list::<SetMarks>(
            self.tables.len(),
            self.functions,
            &self.free_tables,
            &self.free_functions,
            marked,
            &mut self.collector.work,
        );
        #[cfg(feature = "c-host")]
        if self.collector.cycle.defer_callbacks {
            self.finalizers.deferred =
                combine_finalizers(finalizing, &mut self.finalizers.deferred);
            return;
        }
        self.finalize(finalizing);
    }

    fn sweep(&mut self, remaining: usize) {
        self.sweep_objects(remaining, true);
    }

    fn sweep_objects(&mut self, remaining: usize, charge_fields: bool) {
        sweep_slice(self, remaining, charge_fields);
        #[cfg(feature = "c-host")]
        if let Some(peer) = &mut self.peer {
            peer.record_sweep();
        }
    }
}

impl Sweeping for Lua {
    #[inline]
    fn next_victim(&mut self) -> Option<Object> {
        self.collector.work.pop()
    }

    #[inline]
    fn release(&mut self, obj: Object) -> usize {
        #[cfg(feature = "c-host")]
        if let Some(peer) = &mut self.peer {
            peer.forget_identity(obj);
        }
        match obj {
            Object::Table(id) => {
                let fields = self.tables[id].len();
                self.tables[id].clear();
                self.metatables.remove(&id);
                if let Some(test) = &mut self.test_heap {
                    test.forget(id);
                }
                #[cfg(feature = "c-host")]
                if let Some(peer) = &mut self.peer
                    && let Some((handle, _, _)) = peer.objects.remove(&id)
                {
                    peer.disposed
                        .push(handle.wire(super::host_lifetime::Kind::Userdata));
                }
                self.readers.remove(id);
                self.free_tables.push(id);
                fields
            }
            Object::Function(id) => {
                self.callbacks.remove(&id);
                self.callback_slots.remove(&id);
                self.api_closures.remove(&id);
                self.threads.forget_wrapper(id);
                self.byte_functions.remove(&id);
                self.upvalue_ids.joined.remove(&id);
                self.free_functions.push(id);
                0
            }
            Object::Thread(_) => 0, // detached atomically during marking
        }
    }
}

impl Lua {
    pub(super) fn test_gc(&mut self, name: &str, arg: Value) -> super::Result<super::Values> {
        match name {
            "T.checkmemory" => {
                let tables: BTreeSet<_> = self.free_tables.iter().copied().collect();
                let functions: BTreeSet<_> = self.free_functions.iter().copied().collect();
                if tables.len() != self.free_tables.len()
                    || functions.len() != self.free_functions.len()
                    || tables.iter().any(|&t| {
                        t >= self.tables.len()
                            || self.tables[t].len() != 0
                            || self.metatables.contains_key(&t)
                    })
                    || functions.iter().any(|&f| {
                        f >= self.functions
                            || self.callback_slots.contains_key(&f)
                            || self.byte_functions.contains_key(&f)
                    })
                {
                    return Err("inconsistent free list".into());
                }
                for (&t, &mt) in self.metatables.iter() {
                    if t >= self.tables.len() || mt >= self.tables.len() || tables.contains(&mt) {
                        return Err("invalid metatable reference".into());
                    }
                }
            }
            "T.gcstate" if arg == Value::Nil => {
                return Ok(vec![super::bytes(
                    self.collector
                        .observations
                        .as_ref()
                        .map_or("pause", |obs| obs.phase()),
                )]);
            }
            "T.gcstate" if self.finalizing() => return Err("collection already in progress".into()),
            "T.gcstate" if arg == super::bytes("propagate") => {
                self.sweep(usize::MAX);
                self.collector
                    .observations
                    .get_or_insert_with(Default::default)
                    .begin();
            }
            "T.gcstate" if arg == super::bytes("enteratomic") => {
                self.sweep(usize::MAX);
                self.trace_live(true, true);
            }
            "T.gcstate" if arg == super::bytes("sweepallgc") => {
                self.sweep(usize::MAX);
                self.collector
                    .observations
                    .get_or_insert_with(Default::default)
                    .before_sweep();
                self.mark_live(true);
            }
            "T.gcstate" if arg == super::bytes("pause") => self.collect_live(),
            "T.gcage" | "T.gccolor" => {
                let obs = self
                    .collector
                    .observations
                    .get_or_insert_with(Default::default);
                return Ok(vec![super::bytes(if name == "T.gcage" {
                    obs.age(&arg)
                } else {
                    obs.color(&arg)
                })]);
            }
            _ => return Err("unsupported collector state".into()),
        }
        Ok(vec![])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn borrowed_table_rows_preserve_object_edges_in_storage_order() {
        let mut table = super::super::storage::Table::new();
        table.install_array([
            Value::Int(7),
            Value::Table(2),
            Value::bytes(b"text".to_vec()),
        ]);
        table.insert(Key::Table(3), Value::Function(4));
        table.insert(Key::Table(5), Value::Int(8));
        table.remove(&Key::Table(3));
        table.insert(Key::literal(b"value"), Value::Thread(6));

        let expected: Vec<_> = table
            .stored_entries()
            .filter_map(|(key, value)| {
                let edges = (Object::from_key(&key), Object::from_value(value));
                (edges.0.is_some() || edges.1.is_some()).then_some(edges)
            })
            .collect();
        assert_eq!(expected.len(), 3);
        let mut rows = TableRows(table.trace_rows());
        assert!(std::iter::from_fn(|| rows.next_row()).eq(expected));
    }

    #[test]
    fn frame_strings_follow_live_owners() -> super::super::Result<()> {
        for source in [
            include_bytes!("../tests/lua/frame-string-count.lua").as_slice(),
            include_bytes!("../tests/lua/saved-string-count.lua").as_slice(),
            include_bytes!("../tests/lua/alias-string-count.lua").as_slice(),
        ] {
            Lua::new().run(source)?;
            let p = crate::codegen::compile_chunk(source, b"=frame-strings")?;
            for strip in [false, true] {
                Lua::new().run_bytecode(&crate::chunk::dump(&p, strip)?)?;
            }
        }
        Ok(())
    }

    #[test]
    fn cell_strings_and_exports_share_the_same_census() {
        let mut census = StringCensus::default();
        let short = Rc::new(vec![0; 40]);
        let long = Rc::new(vec![0; 41]);
        let duplicate = Rc::new((*long).clone());
        let key = super::super::ByteKey::Shared;
        assert_eq!(census.charge(key(short.clone())), 65);
        assert_eq!(census.charge(key(Rc::new((*short).clone()))), 0);
        assert_eq!(census.charge(key(long.clone())), 74);
        assert_eq!(census.charge(key(long.clone())), 0);
        assert_eq!(census.charge(key(duplicate.clone())), 74);
        #[cfg(feature = "c-host")]
        {
            let external = Rc::new(vec![0; 41]);
            census.external.insert(Rc::as_ptr(&external));
            assert_eq!(census.charge(key(external.clone())), 0);
        }
    }

    #[test]
    fn repeated_loads_charge_independent_prototypes() -> super::super::Result<()> {
        let source = include_bytes!("../tests/lua/prototype-count.lua");
        Lua::new().run(source)?;
        let proto = crate::codegen::compile_chunk(source, b"=prototype-count")?;
        for strip in [false, true] {
            Lua::new().run_bytecode(&crate::chunk::dump(&proto, strip)?)?;
        }
        Ok(())
    }

    #[cfg(feature = "c-host")]
    #[test]
    fn shared_prototypes_are_charged_once_per_lexical_definition() -> super::super::Result<()> {
        for load in [
            "make",
            "assert(load(string.dump(make)))",
            "assert(load(string.dump(make,true)))",
        ] {
            let mut vm = Lua::new();
            let script = format!(
                "local function make() return function() end, function() end end
                 local root={load}
                 local a,b=root()
                 local c,d=root()
                 local other=assert(load(string.dump(root)))
                 return root,a,b,c,d,other"
            );
            let values = vm.run(script.as_bytes())?;
            let mut cycle = HostCycle::default();
            for (index, value) in values.iter().enumerate() {
                let Value::Function(id) = value else {
                    return Err("expected function".into());
                };
                queue_prototype(vm.byte_functions.get(id).unwrap(), &mut cycle);
                // Both child closures are offered twice before their parent
                // is scanned. A distinct load of identical code is still fresh.
                assert_eq!(cycle.prototypes.len(), if index < 5 { 3 } else { 6 });
                assert_eq!(cycle.pending.len(), [1, 2, 3, 3, 3, 4][index]);
            }
            let mut charges = Vec::new();
            while let Some(HostGray::Prototype(charge, children)) = cycle.pending.pop() {
                charges.push(charge);
                for child in children {
                    cycle.discover_prototype(child);
                }
            }
            assert_eq!(charges, [3, 1, 1, 1, 1, 3]);
        }
        Ok(())
    }

    #[test]
    fn count_replies_preserve_every_remainder_at_int_boundaries() {
        for whole in [0, 1, 1023, 1024, i32::MAX - 1, i32::MAX] {
            for low in 0..1024 {
                let bytes = (whole as u128) * 1024 + low as u128;
                let kib = guest_kib(bytes);
                assert_eq!(kib, f64::from(whole) + f64::from(low) / 1024.0);
                assert_eq!(count_result(kib, false), i64::from(whole));
                assert_eq!(count_result(kib, true), i64::from(low));
            }
        }
    }

    #[test]
    fn mark_queue_wakes_a_bucket_once_and_preserves_duplicate_order() {
        let mut queue = vec![2, 2];
        let mut marked = BTreeSet::new();
        let mut pending = BTreeMap::from([(2, vec![3, 4, 3]), (7, vec![9])]);
        let mut visits = Vec::new();
        while let Some(visit) = pop_mark(&mut queue, &mut marked, &mut pending) {
            visits.push(visit);
        }
        assert_eq!(
            visits,
            [(2, true), (3, true), (4, true), (3, false), (2, false)]
        );
        assert_eq!(marked, BTreeSet::from([2, 3, 4]));
        assert_eq!(pending, BTreeMap::from([(7, vec![9])]));
    }

    #[test]
    fn sweep_budgets_match_on_both_sides_of_the_bitmap_threshold() {
        for prior in [512, 513] {
            for budget in [0, 1, 2, 4, 5, 6, 7, usize::MAX] {
                let mut vm = Lua::new();
                vm.collect_live();
                let live = vm.alloc();
                let kept = vm.alloc_function();
                vm.set(live, Key::Int(1), Value::Function(kept));
                vm.roots.objects.push(Object::Table(live));
                let base = vm.roots.mark();

                let mut pair = [vm.alloc(), vm.alloc()];
                pair.sort_unstable();
                let [a, b] = pair;
                let f = vm.alloc_function();
                vm.set(a, Key::Int(1), Value::Int(1));
                for i in 1..=3 {
                    vm.set(b, Key::Int(i), Value::Int(i));
                }
                vm.install_metatable(b, live);
                let dead = [Object::Table(a), Object::Table(b), Object::Function(f)];
                vm.roots.objects.extend(dead);

                // Build both free lists through an ordinary full collection.
                for _ in 0..256 {
                    vm.alloc_function();
                }
                for _ in 256..prior {
                    vm.alloc();
                }
                vm.collect_live();
                assert_eq!(vm.free_tables.len() + vm.free_functions.len(), prior);
                vm.roots.restore(base);
                vm.mark_live(true);
                assert!(vm.collector.work == dead);

                // LIFO charges are 1 for f, 4 for b and 2 for a. The
                // last item is removed even if it exhausts the budget.
                vm.sweep(budget);
                let left = match budget {
                    0 => 3,
                    1 => 2,
                    2..=5 => 1,
                    _ => 0,
                };
                assert!(vm.collector.work == dead[..left]);
                let reusable = vm.free_tables.len() + vm.free_functions.len();
                assert_eq!(reusable, prior + 3 - left);
                assert_eq!(vm.metatables.contains_key(&b), left > 1);
                assert_eq!(vm.tables[b].len(), if left > 1 { 3 } else { 0 });
                assert!(!vm.free_tables.contains(&live));
                assert!(!vm.free_functions.contains(&kept));

                vm.sweep(usize::MAX);
                assert!(vm.collector.work.is_empty());
                assert_eq!(vm.alloc(), a);
                assert_eq!(vm.alloc(), b);
                assert_eq!(vm.alloc_function(), f);
                assert_eq!(vm.tables[a].len(), 0);
                assert_eq!(vm.tables[b].len(), 0);
            }
        }
    }

    // A mark that found sweep work or a batch would forget the listed slots
    // and condemn the objects the batch has still to finalize.
    #[test]
    fn a_mark_over_sweep_work_or_a_batch_changes_nothing() {
        let mut vm = Lua::new();
        vm.collect_live();
        vm.alloc();
        vm.finalizers.unrun = 1;
        vm.trace_live(true, false);
        assert!(vm.collector.work.is_empty());
        vm.finalizers.unrun = 0;
        vm.trace_live(true, false);
        let work = vm.collector.work.clone();
        assert!(!work.is_empty());
        vm.alloc();
        vm.trace_live(true, false);
        assert!(vm.collector.work == work);
    }

    // A failed thread keeps its close list in `unwound` until its resume
    // drains it. No guest path is known to mark in between.
    #[test]
    fn a_mark_reads_the_frames_a_failed_thread_still_holds() {
        let mut vm = Lua::new();
        vm.collect_live();
        let id = vm.alloc();
        let value = Value::Table(id);
        vm.threads
            .retain_closers(vec![super::Slot::new(value.into())], false);
        vm.mark_live(true);
        assert!(!vm.collector.work.contains(&Object::Table(id)));
    }

    #[test]
    fn allocation_between_sweep_steps_never_reuses_pending_slots() {
        let mut vm = Lua::new();
        vm.collect_live();
        // Drain any startup free lists so both arenas grow after reuse.
        while !vm.free_tables.is_empty() {
            let id = vm.alloc();
            vm.roots.objects.push(Object::Table(id));
        }
        while !vm.free_functions.is_empty() {
            let id = vm.alloc_function();
            vm.roots.objects.push(Object::Function(id));
        }
        let pending = vm.alloc();
        let table = vm.alloc();
        let function = vm.alloc_function();
        vm.mark_live(true);

        vm.sweep(1);
        let reused_fn = vm.alloc_function();
        let grown_fn = vm.alloc_function();
        assert_eq!(reused_fn, function);
        assert_eq!(grown_fn, function + 1);

        vm.sweep(1);
        let reused = vm.alloc();
        let grown = vm.alloc();
        assert_eq!(reused, table);
        assert_eq!(grown, table + 1);
        assert!(vm.collector.work == [Object::Table(pending)]);
        vm.set(reused, Key::Int(1), Value::Function(reused_fn));
        vm.set(grown, Key::Int(1), Value::Function(grown_fn));
        vm.set(grown, Key::Int(2), Value::Table(reused));
        vm.roots.objects.push(Object::Table(grown));

        vm.sweep(usize::MAX);
        assert_eq!(vm.free_tables, [pending]);
        assert!(vm.free_functions.is_empty());
        vm.collect_live();
        assert_eq!(vm.free_tables, [pending]);
        assert!(vm.free_functions.is_empty());
        assert_eq!(vm.tables[reused].len(), 1);
        assert_eq!(vm.tables[grown].len(), 2);
        assert_eq!(vm.alloc(), pending);
    }

    #[test]
    fn unopened_tables_have_no_hidden_edges_and_keep_their_metatables() {
        let mut vm = Lua::new();
        vm.enable_os();
        let Value::Table(id) = vm.get_literal(0, b"debug") else {
            panic!("missing debug library")
        };
        let mt = vm.alloc();
        vm.install_metatable(id, mt);
        vm.collect_live();
        assert!(!vm.free_tables.contains(&mt));
        assert!(TableSlot::get(&vm.tables[id]).is_none());
        for slot in &vm.tables {
            if TableSlot::get(slot).is_none() {
                for (key, value) in slot.stored_entries() {
                    assert!(Object::from_key(&key).is_none());
                    assert!(Object::from_value(value).is_none());
                }
            }
        }
    }

    #[test]
    fn checkpoint_charges_include_the_triggering_visit() {
        let points = [
            0,
            1,
            2,
            23,
            24,
            25,
            1023,
            1024,
            1025,
            usize::MAX - 1,
            usize::MAX,
        ];
        for threshold in points {
            for debt in points {
                for &bytes in &points[1..] {
                    let n = charge_count(threshold, debt, bytes);
                    assert_eq!(n, threshold.saturating_sub(debt).div_ceil(bytes).max(1));
                    let after = |i: usize| debt.saturating_add(i.saturating_mul(bytes));
                    assert!(after(n) >= threshold);
                    assert!(n == 1 || after(n - 1) < threshold);
                }
            }
        }
    }

    #[test]
    fn initial_finalizers_match_sequential_metatable_installs() {
        for mut vm in [Lua::new(), Lua::new_command()] {
            let initial = std::mem::take(&mut vm.finalizers);
            for id in [vm.stdout_id, vm.readers.stderr_id.unwrap()] {
                vm.install_metatable(id, vm.readers.file_metatable.unwrap());
            }
            assert_eq!(initial.order, vm.finalizers.order);
            assert_eq!(initial.low, vm.finalizers.low);
            assert_eq!(initial.high, vm.finalizers.high);
            assert!(initial.deferred.is_empty() && !initial.busy);
            assert!(std::cell::LazyCell::get(&vm.metatables).is_none());
            for (id, mt) in super::super::STREAMS {
                vm.install_metatable(id, mt);
            }
            assert_eq!(initial.order, vm.finalizers.order);
            assert_eq!(initial.low, vm.finalizers.low);
        }
    }

    #[test]
    fn stream_order_stays_shared_until_registration_changes() -> super::super::Result<()> {
        let mut vm = Lua::new_command();
        let other = Lua::new();
        let order = other.finalizers.order.as_ref();
        assert!(matches!(other.finalizers.order, Cow::Borrowed(_)));
        assert!(matches!(vm.finalizers.order, Cow::Borrowed(_)));
        vm.run(b"collectgarbage()")?;
        assert!(matches!(vm.finalizers.order, Cow::Borrowed(_)));
        assert_eq!(vm.finalizers.order.as_ref(), order);
        vm.run(b"resource = setmetatable({}, {__gc=function() print('close') end})")?;
        assert!(matches!(vm.finalizers.order, Cow::Owned(_)));
        assert_eq!(vm.finalizers.order.len(), order.len() + 1);
        assert!(vm.finalizers.order.starts_with(order));
        assert_eq!(vm.close(), b"close\n");
        assert!(other.close().is_empty());
        Ok(())
    }

    #[test]
    fn unopened_streams_register_and_recheck_replaced_handlers() -> super::super::Result<()> {
        let mut vm = Lua::new_command();
        let mt = vm.readers.file_metatable.unwrap();
        assert!(vm.unopened_file_metatable(mt));
        assert_eq!(
            vm.finalizers.order.as_ref(),
            [vm.stdout_id, vm.readers.stderr_id.unwrap()]
        );
        assert!(vm.quiet_stream_shutdown(&vm.finalizers.order));
        assert!(std::cell::LazyCell::get(&vm.metatables).is_none());
        assert!(vm.unopened_file_metatable(mt));
        vm.run(
            br#"
            debug.getmetatable(io.stdout).__gc = function(f)
                if f == io.stdout then print("out") elseif f == io.stderr then print("err") end
            end
        "#,
        )?;
        assert!(!vm.unopened_file_metatable(mt));
        assert!(!vm.quiet_stream_shutdown(&vm.finalizers.order));
        assert_eq!(vm.close(), b"err\nout\n");
        Ok(())
    }

    #[test]
    fn only_uninstrumented_standard_streams_can_bypass_shutdown_dispatch()
    -> super::super::Result<()> {
        let mut lua = Lua::new();
        let eligible = |vm: &Lua| vm.quiet_stream_shutdown(&vm.finalizers.order);
        assert!(eligible(&lua));
        lua.set_file_loader(|_| Err("stdin should not be read".into()));
        assert!(eligible(&lua));
        assert!(!lua.plain_stream_finalizers(&lua.finalizers.order, false));
        lua.set_budget(Some(0));
        assert!(!eligible(&lua));
        lua.set_budget(None);
        lua.run(b"debug.sethook(function() end, 'cr')")?;
        assert!(!eligible(&lua));
        lua.run(b"debug.sethook() io.write('kept')")?;
        assert!(eligible(&lua));
        assert_eq!(lua.close(), b"kept");
        Ok(())
    }

    #[test]
    fn closing_rechecks_stream_handlers_after_a_later_registration() -> super::super::Result<()> {
        let mut lua = Lua::new();
        lua.run(
            br#"
            last = setmetatable({}, {__gc=function()
                debug.getmetatable(io.stdout).__gc = function(file)
                    print(file == io.stderr and 'stderr' or 'stdout')
                end
            end})
        "#,
        )?;
        assert!(!lua.quiet_stream_shutdown(&lua.finalizers.order));
        assert_eq!(lua.close(), b"stderr\nstdout\n");
        Ok(())
    }

    #[test]
    fn copied_builtin_on_another_metatable_still_warns() -> super::super::Result<()> {
        let mut lua = Lua::new();
        let warnings = Rc::new(std::cell::RefCell::new(Vec::new()));
        let sink = warnings.clone();
        lua.set_warning_handler(move |message| sink.borrow_mut().push(message.to_vec()));
        lua.enable_warnings(true);
        lua.run(
            br#"
            local finish = debug.getmetatable(io.stdout).__gc
            debug.setmetatable(io.stdout, {__gc=finish})
        "#,
        )?;
        assert!(!lua.quiet_stream_shutdown(&lua.finalizers.order));
        lua.close();
        let warnings = warnings.borrow();
        assert_eq!(warnings.len(), 1);
        assert_eq!(
            warnings[0],
            b"error in __gc (bad argument #1 to '__gc' (FILE* expected, got userdata))"
        );
        Ok(())
    }

    #[test]
    fn frame_refresh_preserves_live_slot_identity_and_rolls_back_other_roots() {
        let cell = || Rc::new(std::cell::RefCell::new(Value::Nil));
        let parent = cell();
        let first = cell();
        let old = cell();
        let detached = cell();
        let mut roots = Roots::default();
        roots.slot(&parent);
        let base = roots.frame(
            None,
            &[first.clone(), old.clone()],
            std::slice::from_ref(&old),
        );
        roots.value(&Value::Table(33));
        roots.slot(&cell());
        let live = first.borrow_mut();
        // An equal value in a distinct cell may be mutated independently.
        let base = roots.frame(
            Some(base),
            &[first.clone(), detached.clone()],
            std::slice::from_ref(&old),
        );
        drop(live);
        assert!(roots.objects.is_empty());
        assert_eq!(roots.slots.len(), 4);
        for (got, want) in roots.slots.iter().zip([&parent, &first, &detached, &old]) {
            assert!(Rc::ptr_eq(got, want));
        }
        *old.borrow_mut() = Value::Table(7);
        assert_eq!(*roots.slots[2].borrow(), Value::Nil);
        assert_eq!(*roots.slots[3].borrow(), Value::Table(7));
        let base = roots.frame(Some(base), std::slice::from_ref(&first), &[]);
        assert_eq!(roots.slots.len(), 2);
        roots.restore(base);
        assert_eq!(roots.slots.len(), 1);
        assert!(Rc::ptr_eq(&roots.slots[0], &parent));
    }

    #[test]
    fn finalizers_suppress_debug_hooks_and_restore_the_caller() -> super::super::Result<()> {
        let mut lua = Lua::new();
        lua.run(
            br#"
            local log={}
            local function record(event)
              log[#log+1]=debug.getinfo(2,"n").name or event
            end
            local ran=0
            local function nested() ran=ran+1 end
            collectgarbage("stop")
            do
              local obj=setmetatable({},{__gc=function() nested() end})
              local other=setmetatable({},{__gc=function() nested() error("ignored") end})
            end
            debug.sethook(record,"cr")
            collectgarbage()
            debug.sethook()
            assert(ran==2)
            assert(table.concat(log,",")=="sethook,collectgarbage,collectgarbage,sethook")
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn a_finalizer_batch_keeps_its_rest_while_a_finalizer_asks_for_collections()
    -> super::super::Result<()> {
        let mut lua = Lua::new();
        lua.run(
            br#"
            log={}
            for i=1,3 do
                setmetatable({i},{__gc=function(o)
                    for _=1,3 do collectgarbage("collect"); collectgarbage("step") end
                    assert(load("local t={} for i=1,100 do t[i]={} end"))()
                    log[#log+1]=o[1]
                end})
            end
            collectgarbage()
            assert(table.concat(log,",")=="3,2,1")
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn release_frees_only_its_victim_and_pushes_the_slot() -> super::super::Result<()> {
        let mut lua = Lua::new();
        let made = lua.run(
            b"local function f() local x={} return function() return x end end
              local mt={} return setmetatable({1,2},mt), setmetatable({3},mt), f(), f()",
        )?;
        let [
            Value::Table(a),
            Value::Table(b),
            Value::Function(f),
            Value::Function(g),
        ] = made[..]
        else {
            panic!("{made:?}")
        };
        let (free_tables, free_functions) = (lua.free_tables.clone(), lua.free_functions.clone());
        let metatable = lua.metatables[&b];
        assert_eq!(
            super::Sweeping::release(&mut lua, super::Object::Table(a)),
            2
        );
        assert_eq!(
            super::Sweeping::release(&mut lua, super::Object::Function(f)),
            0
        );
        assert_eq!(lua.free_tables, [free_tables, vec![a]].concat());
        assert_eq!(lua.free_functions, [free_functions, vec![f]].concat());
        assert!(lua.tables[a].len() == 0 && !lua.metatables.contains_key(&a));
        assert!(!lua.byte_functions.contains_key(&f));
        assert!(lua.tables[b].len() == 1 && lua.metatables[&b] == metatable);
        assert!(lua.byte_functions.contains_key(&g));
        assert_eq!(lua.alloc_function(), f);
        assert!(lua.byte_functions.get(&f).is_none());
        let replacement = lua.byte_functions.get(&g).unwrap().clone();
        lua.byte_functions.insert(f, replacement.clone());
        assert!(Rc::ptr_eq(
            lua.byte_functions.get(&f).unwrap(),
            &replacement
        ));
        Ok(())
    }

    #[test]
    fn registrations_and_weak_rows_change_only_as_their_contracts_say() {
        let mut lua = Lua::new();
        let (weak, live, dead) = (lua.alloc(), lua.alloc(), lua.alloc());
        lua.set(weak, Key::Int(1), Value::Table(live));
        lua.set(weak, Key::Int(2), Value::Table(dead));
        lua.set(weak, Key::Int(3), Value::Int(7));
        lua.finalizers.order = super::Cow::Borrowed(&[3, 4]);
        let mut heap = super::Trace {
            lua: &mut lua,
            full: true,
            minor: false,
            stop_before_atomic: false,
            weak_tables: vec![(weak, true)],
            mode_key: Key::literal(b"__mode"),
        };
        let mut marked = super::BTreeSet::from([3, 4].map(super::Object::Table));
        // Nothing to separate: the borrowed list is not copied.
        assert!(super::Collectable::take_registrations(&mut heap, &marked).is_none());
        marked.remove(&super::Object::Table(4));
        let taken = super::Collectable::take_registrations(&mut heap, &marked);
        assert_eq!(taken, Some(vec![3, 4]));
        assert!(heap.lua.finalizers.order.is_empty());
        super::Collectable::restore_registrations(&mut heap, vec![3]);
        assert_eq!(&heap.lua.finalizers.order[..], [3]);
        assert_eq!(super::Collectable::weak_count(&heap), 1);
        assert_eq!(super::Collectable::weak_table(&heap, 0), (weak, true));
        let marked = super::BTreeSet::from([super::Object::Table(live)]);
        super::Collectable::drop_dead_values(&mut heap, weak, &marked);
        assert_eq!(lua.get(weak, Value::Int(1)), Value::Table(live));
        assert_eq!(lua.get(weak, Value::Int(2)), Value::Nil);
        assert_eq!(lua.get(weak, Value::Int(3)), Value::Int(7));
        assert_eq!(lua.tables[weak].len(), 2);
    }

    // The lanes no script can set alone. Each plants a fresh table into one
    // source, and the drop leaves the table to the next cycle. The c-host
    // stacks are covered by the alloc-callbacks comparison of c-host.sh.
    #[test]
    fn every_root_lane_keeps_its_object_until_dropped() {
        use super::Object;
        type Step = fn(&mut Lua, usize);
        let lanes: [(&str, Step, Step); 11] = [
            (
                "exported",
                |lua, id| _ = lua.exported.insert(Object::Table(id)),
                |lua, id| _ = lua.exported.remove(&Object::Table(id)),
            ),
            (
                "values",
                |lua, id| lua.roots.value(&Value::Table(id)),
                |lua, _| lua.roots.restore(Default::default()),
            ),
            (
                "varargs",
                |lua, id| {
                    let extra = std::rc::Rc::new(std::cell::RefCell::new(vec![Value::Table(id)]));
                    lua.roots.extra(&extra)
                },
                |lua, _| lua.roots.restore(Default::default()),
            ),
            (
                "cells",
                |lua, id| {
                    lua.roots
                        .slot(&std::rc::Rc::new(std::cell::RefCell::new(Value::Table(id))))
                },
                |lua, _| lua.roots.restore(Default::default()),
            ),
            (
                "pending error",
                |lua, id| lua.pending_error = Some(Value::Table(id)),
                |lua, _| lua.pending_error = None,
            ),
            (
                "debug",
                |lua, id| lua.debug_state.push(Value::Table(id)),
                |lua, _| lua.debug_state.pop(),
            ),
            (
                "primitives",
                |lua, id| lua.primitive_metatables[0] = Some(id),
                |lua, _| lua.primitive_metatables[0] = None,
            ),
            (
                "streams",
                |lua, id| {
                    lua.exported.insert(Object::Table(lua.stdout_id));
                    lua.stdout_id = id
                },
                |lua, _| lua.stdout_id = 0,
            ),
            (
                "registry",
                |lua, id| {
                    lua.exported.insert(Object::Table(lua.registry));
                    lua.registry = id
                },
                |lua, _| lua.registry = 0,
            ),
            (
                "modules",
                |lua, id| {
                    lua.exported.insert(Object::Table(lua.modules[0]));
                    lua.modules[0] = id
                },
                |lua, _| lua.modules[0] = 0,
            ),
            (
                "deferred",
                |lua, id| lua.finalizers.deferred.push(id),
                |lua, _| lua.finalizers.deferred.clear(),
            ),
        ];
        let globals: (&str, Step, Step) = (
            "globals",
            // _G is also in the registry and the module tables.
            |lua, id| {
                lua.set(0, Key::Int(1), Value::Table(id));
                let empty = lua.alloc();
                (lua.registry, lua.modules) = (empty, [empty; 3]);
            },
            |lua, _| lua.set(0, Key::Int(1), Value::Nil),
        );
        for (name, plant, forget) in lanes.into_iter().chain([globals]) {
            let mut lua = Lua::new();
            let id = lua.alloc();
            plant(&mut lua, id);
            lua.collect_live();
            assert!(!lua.free_tables.contains(&id), "{name} lost");
            forget(&mut lua, id);
            lua.collect_live();
            assert!(lua.free_tables.contains(&id), "{name} kept");
        }
        // The old set is a lane of minor cycles only.
        let mut lua = Lua::new();
        let id = lua.alloc();
        lua.collector.mode = super::Mode::Generational;
        lua.collector.old.insert(Object::Table(id));
        for kept in [true, false] {
            if !kept {
                lua.collector.old.remove(&Object::Table(id));
            }
            lua.collector.major = false;
            lua.mark_live(false);
            lua.sweep(usize::MAX);
            assert_eq!(!lua.free_tables.contains(&id), kept, "tenured");
        }
    }

    // The test library's slots of a thread, which xmove fills.
    #[test]
    fn a_threads_api_slots_keep_their_object_until_moved_out() -> super::super::Result<()> {
        let mut lua = Lua::new();
        lua.enable_test_api()?;
        lua.run(
            br#"
            local w=setmetatable({},{__mode="v"})
            local co=coroutine.create(print)
            local function plant() local o={} w[1]=o T.testC("xmove 0 2 1",co,o) end
            plant()
            collectgarbage() collectgarbage()
            assert(w[1]~=nil,"slot lost")
            T.testC("xmove 2 0 1",co)
            collectgarbage() collectgarbage()
            assert(w[1]==nil,"slot kept")
        "#,
        )?;
        Ok(())
    }

    // The registry also holds the main thread, so it is replaced to leave
    // the lane as the only way to its slots.
    #[test]
    fn the_main_threads_api_slots_keep_their_object_without_the_registry()
    -> super::super::Result<()> {
        let mut lua = Lua::new();
        lua.enable_test_api()?;
        lua.run(
            br#"
            W=setmetatable({},{__mode="v"})
            local function plant()
                local o={} W[1]=o T.testC("xmove 0 2 1",(coroutine.running()),o)
            end
            plant()
        "#,
        )?;
        let empty = lua.alloc();
        (lua.registry, lua.modules) = (empty, [empty; 3]);
        lua.collect_live();
        lua.run(b"collectgarbage() assert(W[1]~=nil,'main thread slot lost')")?;
        lua.run(b"T.testC('xmove 2 0 1',(coroutine.running())) collectgarbage() collectgarbage()")?;
        lua.run(b"assert(W[1]==nil,'main thread slot kept')")?;
        Ok(())
    }

    #[test]
    fn large_free_lists_keep_only_unreachable_slots_and_preserve_reuse_order() {
        let mut lua = Lua::new();
        let tables = (0..1024).map(|_| lua.alloc()).collect::<Vec<_>>();
        let functions = (0..1024).map(|_| lua.alloc_function()).collect::<Vec<_>>();
        lua.set(0, Key::Int(1), Value::Table(tables[511]));
        lua.set(tables[511], Key::Int(1), Value::Function(functions[27]));
        lua.collect_live();
        assert!(!lua.free_tables.contains(&tables[511]));
        assert!(!lua.free_functions.contains(&functions[27]));
        let free_tables = lua.free_tables.clone();
        let free_functions = lua.free_functions.clone();
        lua.collect_live();
        assert_eq!(lua.free_tables, free_tables);
        assert_eq!(lua.free_functions, free_functions);
        lua.set(0, Key::Int(1), Value::Nil);
        lua.collect_live();
        assert_eq!(lua.alloc(), tables[511]);
        assert_eq!(lua.alloc_function(), functions[27]);
    }

    // The register VM gives the main chunk a function handle of its own.
    const MAIN: usize = 1;

    #[test]
    fn collect_cycles_and_trace_keys_and_closed_upvalues() -> super::super::Result<()> {
        let mut lua = Lua::new();
        lua.run(b"local key={42}; local t={[key]=1}; function get() return next(t) end")?;
        let retained = lua.tables.len();
        for _ in 0..5 {
            lua.run(b"local t={}; t.self=t; t.fn=function() return t end")?;
            assert_eq!(lua.tables.len(), retained + 1);
            assert_eq!(lua.free_tables.len(), 1);
            assert_eq!(lua.free_functions.len(), 1 + MAIN);
        }
        assert_eq!(lua.run(b"return get()[1]")?, vec![Value::Int(42)]);
        Ok(())
    }

    #[test]
    fn all_three_node_graphs_match_transitive_closure() {
        // Every directed graph (including cycles and self-loops), crossed
        // with every subset of roots. The oracle uses bit-set propagation
        // instead of the collector's work queue.
        for edges in 0..512u16 {
            for roots in 0..8u16 {
                let mut vm = Lua::new();
                let nodes = [vm.alloc(), vm.alloc(), vm.alloc()];
                for (i, &source) in nodes.iter().enumerate() {
                    if roots & (1 << i) != 0 {
                        vm.set(0, Key::Int(i as i64), Value::Table(source));
                    }
                    for (j, &dest) in nodes.iter().enumerate() {
                        if edges & (1 << (3 * i + j)) != 0 {
                            vm.set(source, Key::Int(j as i64), Value::Table(dest));
                        }
                    }
                }

                let mut reachable = roots;
                for _ in 0..3 {
                    for i in 0..3 {
                        if reachable & (1 << i) != 0 {
                            reachable |= (edges >> (3 * i)) & 7;
                        }
                    }
                }

                vm.collect_after_chunk(&[]);
                for (i, id) in nodes.iter().enumerate() {
                    assert_eq!(
                        vm.free_tables.contains(id),
                        reachable & (1 << i) == 0,
                        "edges={edges} roots={roots} node={i}"
                    );
                }
                let reusable = vm.free_tables.clone();
                vm.collect_after_chunk(&[]);
                assert_eq!(vm.free_tables, reusable);
                let reclaimed: BTreeSet<_> = reusable.iter().map(|_| vm.alloc()).collect();
                assert_eq!(reclaimed, reusable.into_iter().collect::<BTreeSet<_>>());
            }
        }
    }

    #[test]
    fn errors_and_reuse_do_not_leak_metatables_or_closures() -> super::super::Result<()> {
        let mut vm = Lua::new();
        let initial = vm.tables.len();
        let initial_mts = (*vm.metatables).clone();
        for _ in 0..64 {
            vm.set_budget(Some(200));
            vm.set_allocation_budget(Some(2), Some(1));
            assert!(
                vm.run(b"local t = setmetatable({}, {__call=function() end}); error(t)")
                    .is_err()
            );
            assert_eq!(vm.tables.len(), initial + 2);
            assert_eq!(vm.free_tables.len(), 2);
            assert_eq!(vm.free_functions.len(), 1 + MAIN);
            assert_eq!(*vm.metatables, initial_mts);
            assert!(vm.pending_error.is_none());
            vm.set_allocation_budget(Some(1), Some(0));
            vm.run(b"local t = {}; assert(getmetatable(t) == nil and next(t) == nil)")?;
        }
        Ok(())
    }

    #[test]
    fn exported_handles_keep_identity_across_repeated_collections() -> super::super::Result<()> {
        let mut vm = Lua::new();
        let exports = vm.run(b"local t = {123}; return t, function() return t end")?;
        let [Value::Table(t), Value::Function(f)] = exports.as_slice() else {
            return Err("missing exported objects".into());
        };
        for _ in 0..64 {
            vm.run(b"local t = {}; t.self = t; t.fn = function() return t end")?;
            assert!(!vm.free_tables.contains(t));
            assert!(!vm.free_functions.contains(f));
            assert_eq!(vm.get(*t, Value::Int(1)), Value::Int(123));
            assert_eq!(
                vm.call(Value::Function(*f), Vec::new())?,
                [Value::Table(*t)]
            );
        }
        Ok(())
    }

    #[test]
    fn clearing_host_roots_reclaims_cycles_and_preserves_globals() -> super::super::Result<()> {
        let mut vm = Lua::new();
        drop(vm.run(
            br#"
            kept = {42}
            local t = {}
            t.self = t
            t.f = function() return t end
            weak = setmetatable({t, t.f, kept}, {__mode='v'})
            return t, t.f, kept
        "#,
        )?);
        vm.run(b"collectgarbage(); assert(weak[2]() == weak[1])")?;
        vm.clear_exported_values();
        vm.clear_exported_values();
        assert!(vm.exported.is_empty());
        vm.run(
            br#"
            assert(weak[1] ~= nil)
            collectgarbage()
            assert(weak[1] == nil and weak[2] == nil)
            assert(weak[3] == kept and kept[1] == 42)
        "#,
        )?;
        drop(vm.run(b"local t = {}; weak[1] = t; return t")?);
        vm.run(b"collectgarbage(); assert(weak[1] ~= nil)")?;
        Ok(())
    }

    #[test]
    fn weak_values_clear_dead_objects_before_slot_reuse() -> super::super::Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            keep = {}
            weak = setmetatable({
                dead={}, live=keep, word='string', number=7, func=function() end
            }, {__mode='v'})
        "#,
        )?;
        vm.run(
            br#"
            local recycled = {}
            assert(weak.live == keep and weak.dead == nil and weak.func == nil)
            assert(weak.word == 'string' and weak.number == 7)
            keep=nil
        "#,
        )?;
        vm.run(b"assert(weak.live==nil)")?;
        Ok(())
    }

    #[test]
    fn ephemerons_reach_a_fixpoint_without_retaining_dead_cycles() -> super::super::Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            root = {}
            weak = setmetatable({}, {__mode='k'})
            local a, b, dead = {}, {}, {}
            weak[root] = a
            weak[a] = b
            weak[b] = {answer=42}
            weak[dead] = {back=dead}
            weak.word = {answer=33}
        "#,
        )?;
        vm.run(
            br#"
            assert(weak[weak[weak[root]]].answer==42)
            assert(weak.word.answer==33)
            local n=0
            for k, v in pairs(weak) do n=n+1 end
            assert(n==4)
            root=nil
        "#,
        )?;
        vm.run(b"assert(next(weak)=='word' and next(weak,'word')==nil)")?;
        Ok(())
    }

    #[test]
    fn fully_weak_entries_require_both_ends_to_survive() -> super::super::Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            k, v = {}, {}
            weak = setmetatable({}, {__mode='kv'})
            weak[k] = v
            weak[{}] = v
            weak.temp = {}
            weak[function() end] = 7
        "#,
        )?;
        vm.run(b"assert(weak[k]==v and next(weak)==k and next(weak,k)==nil); v=nil")?;
        vm.run(b"assert(next(weak)==nil)")?;
        Ok(())
    }

    #[test]
    fn explicit_collection_rescans_locals_and_clears_weak_values_immediately()
    -> super::super::Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            collectgarbage('stop')
            local refs=setmetatable({}, {__mode='v'})
            local live={n=42}
            refs[1]=live
            refs[2]={}
            collectgarbage()
            assert(refs[1]==live and refs[2]==nil)
            live=nil
            while not collectgarbage('step') do end
            assert(refs[1]==nil and not collectgarbage('isrunning'))
            collectgarbage('restart')
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn active_operands_and_close_results_survive_reentrant_collections() -> super::super::Result<()>
    {
        let mut vm = Lua::new();
        vm.run(
            br#"
            local function pressure()
                collectgarbage()
                local a,b,c,d={},{},{},{}
                return 3
            end
            local function pick(x,...) return x end
            local t = {x=pick({7},pressure()),z=pressure()}
            assert(t.x[1]==7 and t.z==3)
            local obj={method=function(self,arg) return arg+1 end}
            local function erase()
                obj.method=nil
                return pressure()
            end
            assert(obj:method(erase())==4)
            local function closed()
                local a <close> = setmetatable({}, {__close=pressure})
                return {n=42}
            end
            assert(closed().n==42)
            local token={n=5}
            local function swap()
                token={n=6}
                pressure()
            end
            swap()
            assert(token.n==6)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn active_and_suspended_register_frames_keep_their_slots() -> super::super::Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            local f=assert(load(string.dump(function()
                local a={x=17}
                collectgarbage()
                local b={x=8}
                return a.x+b.x
            end)))
            assert(f()==25)
            local function helper(n)
                collectgarbage()
                coroutine.yield(n)
                collectgarbage()
                local garbage={}
                return n+1
            end
            local co=coroutine.create(function()
                local live={n=10}
                local x=helper(7)
                return live.n+x
            end)
            assert(coroutine.resume(co))
            collectgarbage()
            local ok,v=coroutine.resume(co)
            assert(ok and v==18)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn collection_reclaims_unreachable_objects_inside_a_long_chunk() -> super::super::Result<()> {
        let mut vm = Lua::new();
        let base = vm.tables.len();
        vm.run(
            br#"
            for i=1,100 do
                do
                    local t={}
                    t[1]=t
                    t.f=function() return t end
                end
                collectgarbage()
            end
        "#,
        )?;
        assert!(vm.tables.len() <= base + 1);
        assert!(vm.functions <= 1 + MAIN);
        Ok(())
    }

    #[test]
    fn low_and_high_finalizer_ids_are_independent() -> super::super::Result<()> {
        let mut vm = Lua::new();
        assert!(vm.finalizers.high.is_empty());
        assert_eq!(vm.finalizers.low.count_ones(), 2);
        let mut ids = Finalizers::default();
        let mut oracle = BTreeSet::new();
        for id in (0..130).chain([usize::MAX]) {
            for active in [true, true, false, false, true] {
                let changed = if active {
                    oracle.insert(id)
                } else {
                    oracle.remove(&id)
                };
                assert_eq!(ids.set_registered(id, active), changed);
            }
        }
        for id in (0..130).rev().chain([usize::MAX]) {
            assert_eq!(ids.set_registered(id, false), oracle.remove(&id));
        }
        assert_eq!(ids.low, 0);
        assert!(ids.high.is_empty());
        vm.run(
            br#"
            collectgarbage("stop")
            local calls = {}
            local mt = { __gc = function(t) calls[#calls+1] = t.id end }
            do
                local objects = {}
                for i = 1, 96 do
                    local t = setmetatable({ id = i }, mt)
                    objects[i] = setmetatable(t, mt)
                end
            end
            collectgarbage()
            collectgarbage()
            assert(#calls == 96)
            for i = 1, 96 do assert(calls[i] == 97 - i) end
            "#,
        )?;
        Ok(())
    }

    #[test]
    fn finalizers_run_in_reverse_order_and_can_resurrect_objects() -> super::super::Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            log=''
            local mt={__gc=function(t)
                log=log..t.id
                if t.id=='a' then saved=t end
            end}
            do
                local a=setmetatable({id='a',child={42}},mt)
                local b=debug.setmetatable({id='b'},mt)
                a.b=b
                b.a=a
            end
            collectgarbage()
            assert(log=='ba' and saved.child[1]==42)
            collectgarbage()
            assert(saved.b.a==saved)
            saved=nil
            collectgarbage()
            assert(log=='ba')
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn pending_finalizers_keep_weak_keys_but_not_weak_values() -> super::super::Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            local keys=setmetatable({}, {__mode='k'})
            local vals=setmetatable({}, {__mode='v'})
            local observed=false
            local mt={__gc=function(t)
                observed=keys[t].n==42 and vals[1]==nil and collectgarbage()==nil
            end}
            do
                local t=setmetatable({},mt)
                keys[t]={n=42}
                vals[1]=t
            end
            collectgarbage()
            assert(observed and next(keys)~=nil)
            collectgarbage()
            assert(next(keys)==nil)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn registration_requires_gc_field_and_shutdown_runs_remaining_handlers_once()
    -> super::super::Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            local mt={}
            stale=setmetatable({id='stale'},mt)
            mt.__gc=function(t)
                print(t.id)
                if t.id=='b' then error('ignored') end
                if t.id=='once' then revived=t end
            end
            first=setmetatable({id='a'},mt)
            setmetatable(first,mt)
            last=setmetatable({id='b'},mt)
            do local t=setmetatable({id='once'},mt) end
            collectgarbage()
        "#,
        )?;
        assert_eq!(vm.close(), b"once\nb\na\n");
        Ok(())
    }

    #[test]
    fn suspended_frame_keeps_its_function_alive() -> super::super::Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            local weak=setmetatable({}, {__mode='v'})
            local function f() coroutine.yield() end
            weak[1]=f
            local thread=coroutine.create(f)
            f=nil
            assert(coroutine.resume(thread))
            collectgarbage()
            assert(weak[1]~=nil)
            assert(coroutine.resume(thread))
            collectgarbage()
            assert(weak[1]==nil)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn parameter_spacing_and_monotonicity() {
        // Independent construction using an increasing grid, without
        // relying on the runtime exponent encoder or signed shifts.
        let mut previous = 0;
        for value in 0..=396_800u32 {
            let scaled = (value * 32).div_ceil(25);
            let mut step = 1;
            while scaled >= step * 32 {
                step *= 2;
            }
            let expected = scaled / step * step * 25 / 32;
            let actual = parameter(value);
            assert_eq!(actual, expected as usize);
            assert!(previous <= actual && actual <= value as usize);
            assert!(17 * actual >= 16 * value as usize);
            previous = actual;
        }
        assert_eq!(parameter(u32::MAX), previous);
        // Quantization need not be idempotent on integer percentages.
        assert_eq!((parameter(33), parameter(32)), (32, 31));
    }

    #[test]
    fn mode_changes_and_parameter_quantization_match_lua() -> super::super::Result<()> {
        let mut vm = Lua::new();
        vm.run(br#"
            assert(collectgarbage('incremental')=='generational')
            assert(collectgarbage('incremental')=='incremental')
            assert(collectgarbage('generational')=='incremental')
            assert(collectgarbage('generational')=='generational')
            local params={minormul=20,majorminor=50,minormajor=68,pause=250,stepmul=200,stepsize=9600}
            for k,v in pairs(params) do
                assert(collectgarbage('param',k,70)==v)
                assert(collectgarbage('param',k,30000)==68)
                assert(collectgarbage('param',k,0x7fffffff)==28800)
                assert(collectgarbage('param',k,-1)==396800)
                assert(collectgarbage('param',k,0x100000064)==396800)
                assert(collectgarbage('param',k)==100)
            end
            assert(not pcall(collectgarbage,'param','no-such-parameter'))
            assert(not pcall(collectgarbage,'step',1.5))
        "#)?;
        Ok(())
    }

    #[test]
    fn incremental_steps_reclaim_objects_in_bounded_batches() -> super::super::Result<()> {
        let mut vm = Lua::new();
        vm.set_budget(Some(20_000));
        vm.run(
            br#"
            collectgarbage('incremental')
            collectgarbage('stop')
            collectgarbage('param','stepmul',100)
            local function measure(size)
                collectgarbage()
                for i=1,80 do local t={} end
                local before=collectgarbage('count')
                local steps=0
                repeat steps=steps+1 until collectgarbage('step',size)
                assert(collectgarbage('count')<before)
                assert(not collectgarbage('isrunning'))
                return steps
            end
            local slow,fast=measure(2),measure(10)
            assert(slow>fast and fast>1)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn minor_collection_retains_old_generation_and_traces_new_children() -> super::super::Result<()>
    {
        let mut vm = Lua::new();
        vm.run(
            br#"
            collectgarbage('stop')
            local old={}
            local weak=setmetatable({old=old},{__mode='v'})
            collectgarbage()
            assert(collectgarbage('step',10000))
            old.child={n=17}
            weak.child=old.child
            weak.dead={}
            old=nil
            assert(collectgarbage('step',10000))
            assert(weak.dead==nil and weak.old.child==weak.child and weak.child.n==17)
            collectgarbage()
            assert(weak.child==nil and weak.old==nil)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn allocation_debt_triggers_finalization_before_chunk_end() -> super::super::Result<()> {
        let mut vm = Lua::new();
        vm.set_budget(Some(20_000));
        vm.run(
            br#"
            local n=0
            local mt={__gc=function() n=n+1 end}
            do local a=setmetatable({},mt) end
            local keep={42}
            for i=1,512 do
                local garbage={}
                if n>0 then break end
            end
            assert(n==1 and keep[1]==42)
        "#,
        )?;
        Ok(())
    }
}

#[test]
fn parked_slots_freeze_only_the_failing_thread_and_protection_depth() {
    let mut roots = Roots::default();
    let cell = || Rc::new(std::cell::RefCell::new(Value::Int(1)));
    for (thread, depth) in [(0, 2), (1, 1)] {
        let mut outer = [cell()];
        let mut inner = [cell()];
        roots.park(&outer, 0, 1);
        let mark = roots.mark();
        roots.park(&inner, thread, depth);
        roots.detach_parked(thread, depth);
        inner[0].replace(Value::Int(2));
        outer[0].replace(Value::Int(3));
        roots.detach_parked(thread, depth);
        roots.unpark(&mut inner, true);
        roots.restore(mark);
        roots.unpark(&mut outer, true);
        assert_eq!(*inner[0].borrow(), Value::Int(1));
        assert_eq!(*outer[0].borrow(), Value::Int(3));
        assert!(roots.parked.is_empty());
        roots.restore(Mark::default());
    }
}

#[test]
fn parked_suffix_stops_at_each_kind_of_boundary() {
    let mut frames = Vec::new();
    assert_eq!(parked_suffix(&frames, 4, 7), 0);
    for i in 0..6 {
        frames.push(Parked {
            slots: i..i + 1,
            thread: 4,
            depth: 7,
            detached: false,
        });
    }
    assert_eq!(parked_suffix(&frames, 4, 7), 0);
    frames[0].thread = 3;
    assert_eq!(parked_suffix(&frames, 4, 7), 1);
    frames[2].depth = 6;
    assert_eq!(parked_suffix(&frames, 4, 7), 3);
    frames[4].detached = true;
    assert_eq!(parked_suffix(&frames, 4, 7), 5);
    assert_eq!(parked_suffix(&frames, 4, 8), 6);
}
