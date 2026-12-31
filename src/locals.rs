//! View lexical bindings without copying their values. Numeric levels count
//! down from the active native debug call, just like the Lua stack API.
use super::{Env, Key, Lua, Rc, RefCell, Result, Slot, Value, Values, Varargs, at, bytes};

pub(super) type Bindings = Rc<Vec<(Rc<str>, Slot)>>;
pub(super) type Extra = Rc<RefCell<Values>>;

// An empty list has no entry that a debugger could replace. Keep that
// case allocation-free while retaining shared cells for nonempty lists.
pub(super) fn shared_extra(values: Values) -> Option<Extra> {
    (!values.is_empty()).then(|| Rc::new(RefCell::new(values)))
}

pub(super) fn with_extra<T>(extra: Option<&Extra>, read: impl FnOnce(&[Value]) -> T) -> T {
    match extra {
        Some(values) => read(&values.borrow()),
        None => read(&[]),
    }
}

fn extra_index(key: i64, len: usize) -> Option<usize> {
    let offset = usize::try_from(key).ok()?.checked_sub(1)?;
    (offset < len).then_some(offset)
}

fn extra_count_key(key: &[u8]) -> bool {
    key.len() == 1 && key[0] == b'n'
}

pub(super) fn extra_field(extra: Option<&Extra>, key: Option<Key>) -> Value {
    with_extra(extra, |values| match key {
        Some(Key::Int(i)) => {
            extra_index(i, values.len()).map_or(Value::Nil, |offset| values[offset].clone())
        }
        Some(Key::Bytes(name)) if extra_count_key(name.as_slice()) => {
            Value::Int(values.len() as i64)
        }
        _ => Value::Nil,
    })
}

// A lexical CLOSE separates only the leaving stack suffix from captured
// cells. Older bindings must still share edits with surrounding closures.
// Close markers are registered in declaration order.
pub(super) fn detach_scope(env: &mut Env, base: usize, closers: &mut [Slot]) {
    let mut pending = closers.iter_mut().peekable();
    for (_, cell) in Rc::make_mut(&mut env.bindings).iter_mut().skip(base) {
        let copy = Rc::new(RefCell::new(cell.borrow().clone()));
        if let Some(marker) = pending.next_if(|slot| Rc::ptr_eq(slot, cell)) {
            *marker = copy.clone();
        }
        *cell = copy;
    }
}

// A RETURN with active close handlers first separates the stack from
// captured upvalues. Keep the mapping across nested block unwinds so
// later closers and the debugger share the same editable stack slots.
pub(super) struct Returning {
    original: Bindings,
    live: Bindings,
    results: std::ops::Range<usize>,
}

impl Returning {
    pub(super) fn new(env: &Env, exprs: &[super::Expr], values: Values) -> Self {
        let mut live: Vec<_> = env
            .bindings
            .iter()
            .map(|(name, cell)| (name.clone(), Rc::new(RefCell::new(cell.borrow().clone()))))
            .collect();
        // Lua can return a single local from its own slot. All other
        // result lists occupy consecutive temporaries above the locals.
        let local = if let [expr] = exprs {
            let mut value = expr;
            while let super::Expr::Paren(inner) = value {
                value = inner;
            }
            if let super::Expr::Var(name) = value {
                live.iter()
                    .rposition(|(key, _)| key.as_ref() == name.as_str())
            } else {
                None
            }
        } else {
            None
        };
        let results = if let Some(index) = local {
            index..index + 1
        } else {
            let start = live.len();
            if !values.is_empty() {
                let label: Rc<str> = Rc::from("(temporary)");
                live.extend(
                    values
                        .into_iter()
                        .map(|value| (label.clone(), Rc::new(RefCell::new(value)))),
                );
            }
            start..live.len()
        };
        Self {
            original: env.bindings.clone(),
            live: Rc::new(live),
            results,
        }
    }

    // At RETURN the lexical stack has become a detached debug view.
    // Keep its live cells and the closure captures, dropping any stale
    // lexical references to objects overwritten by a close callback.
    pub(super) fn frame(&self, env: &Env) -> Env {
        let mut frame = env.clone();
        frame.bindings = self.live.clone();
        if let Some(closure) = &env.captured {
            frame.locals = closure.locals.clone();
        }
        frame
    }

    pub(super) fn publish(&self, vm: &mut Lua, closers: &mut [Slot]) {
        for cell in closers {
            if let Some(index) = self
                .original
                .iter()
                .position(|(_, slot)| Rc::ptr_eq(slot, cell))
            {
                *cell = self.live[index].1.clone();
            }
        }
        for (_, cell) in self.live.iter() {
            vm.roots.slot(cell);
        }
        if let Some(locals) = vm.debug_state.locals.last_mut() {
            locals.view = None;
            locals.bindings = self.live.clone();
        }
    }

    pub(super) fn values(&self) -> Values {
        self.live[self.results.clone()]
            .iter()
            .map(|(_, cell)| cell.borrow().clone())
            .collect()
    }
}

// A successful write returns only the label. A read returns the label
// and the existing value, including nil.
fn edit_local(name: Value, slot: &mut Value, replacement: Option<Value>) -> Values {
    if let Some(v) = replacement {
        *slot = v;
        vec![name]
    } else {
        vec![name, slot.clone()]
    }
}

fn hook_gap(registers: u8, live: usize) -> usize {
    usize::from(registers).saturating_sub(live)
}

fn hook_cell(stack: usize, level: usize, depth: usize, live: usize, index: usize) -> Option<usize> {
    if stack.checked_sub(level) == Some(depth) {
        index.checked_sub(live)
    } else {
        None
    }
}

// Keep the suffix in the active hook's root scope. A replacement made
// through setlocal must survive collection after that call has returned.
pub(super) struct HookWindow {
    depth: usize,
    source: Option<usize>,
    cells: Extra,
}

impl HookWindow {
    pub(super) fn new(
        depth: usize,
        source: Option<usize>,
        table: Value,
        roots: &mut super::gc::Roots,
    ) -> Self {
        let cells = Rc::new(RefCell::new(vec![table]));
        roots.extra(&cells);
        Self {
            depth,
            source,
            cells,
        }
    }

    // This is called only after normal binding lookup has missed. Source
    // frames have no backing register file. Unknown spare cells start nil.
    fn expand(&mut self, functions: &[Option<Rc<super::Closure>>], live: usize) {
        if let Some(id) = self.source.take()
            && let Some(Some(closure)) = functions.get(id)
            && let Ok(frame) = closure.compile_frame()
        {
            let gap = hook_gap(frame.proto.max_stack, live);
            let mut cells = self.cells.borrow_mut();
            cells.resize(gap + 1, Value::Nil);
            cells.swap(0, gap);
        }
    }
}

struct RegisterView {
    function: Rc<super::bytevm::ByteFn>,
    pc: usize,
    regs: Rc<Vec<Slot>>,
    limit: usize,
}

#[derive(Default)]
pub(super) struct Locals {
    pub(super) redirects: u8,
    pub(super) tail_call: bool,
    pub(super) transfer: (usize, usize),
    pub(super) bindings: Bindings,
    extra: Option<Extra>,
    hidden_fixed: Option<u8>,
    failed_operands: bool,
    original: Option<Box<[Value]>>,
    view: Option<RegisterView>,
}

// VARARGPREP moves the function past its arguments. The old function
// and cleared parameters are distinct from the live copies. The extras
// still alias the callee's negative positions.
fn hidden_offset(index: usize, live: usize, fixed: u8) -> Option<(bool, usize)> {
    let offset = index.checked_sub(live)?;
    if offset <= fixed as usize {
        Some((true, offset))
    } else {
        Some((false, offset - fixed as usize - 1))
    }
}

impl Locals {
    pub(super) fn enter_hidden(&mut self, count: usize) {
        self.hidden_fixed = u8::try_from(count).ok();
    }

    pub(super) fn trace_original(&self, visit: &mut impl FnMut(&Value)) {
        if let Some(slots) = &self.original {
            slots.iter().for_each(visit);
        }
    }

    #[cfg(feature = "c-host")]
    pub(super) fn original_function<'a>(&'a self, function: &'a Value) -> &'a Value {
        self.original.as_ref().map_or(function, |slots| &slots[0])
    }

    fn relocated(
        &mut self,
        function: &Value,
        index: usize,
        live: usize,
        label: &str,
        replacement: Option<Value>,
    ) -> Option<Values> {
        let fixed = self.hidden_fixed?;
        let (prefix, offset) = hidden_offset(index, live, fixed)?;
        if prefix {
            // Ordinary calls need no allocation. The first debugger write
            // makes the discarded prefix observable until this call ends.
            if self.original.is_none() && replacement.is_none() {
                let value = if offset == 0 {
                    function.clone()
                } else {
                    Value::Nil
                };
                return Some(vec![bytes(label), value]);
            }
            let slots = self.original.get_or_insert_with(|| {
                let mut slots = vec![Value::Nil; usize::from(fixed) + 1];
                slots[0] = function.clone();
                slots.into_boxed_slice()
            });
            return Some(edit_local(
                bytes(label),
                slots.get_mut(offset)?,
                replacement,
            ));
        }
        let mut values = self.extra.as_ref()?.borrow_mut();
        Some(edit_local(
            bytes(label),
            values.get_mut(offset)?,
            replacement,
        ))
    }

    pub(super) fn empty(bindings: Bindings) -> Self {
        Self {
            redirects: 0,
            tail_call: false,
            transfer: (0, 0),
            bindings,
            extra: None,
            hidden_fixed: None,
            failed_operands: false,
            original: None,
            view: None,
        }
    }

    // Every nested argument unwinds separately. Only the first failure
    // still has the complete caller prefix, including outer expressions.
    pub(super) fn preserve_operands(&mut self, slots: &[(usize, Value)], depth: usize) {
        if self.failed_operands {
            return;
        }
        self.failed_operands = true;
        let label: Rc<str> = Rc::from("(temporary)");
        let bindings = Rc::make_mut(&mut self.bindings);
        for (owner, value) in slots {
            if *owner == depth {
                bindings.push((label.clone(), Rc::new(RefCell::new(value.clone()))));
            }
        }
    }

    // An enclosing block of a failed frame has fewer live bindings. Keep
    // the innermost view through the rest of the unwind.
    pub(super) fn source_failure(&mut self, env: &Env) {
        self.source(env);
        self.failed_operands = true;
    }

    pub(super) fn source(&mut self, env: &Env) {
        if self.failed_operands {
            return;
        }
        self.view = None;
        self.bindings = env.bindings.clone();
        self.hidden_fixed = match env.varargs {
            Varargs::Hidden(_) => {
                u8::try_from(env.captured.as_ref().map_or(0, |f| f.params.len())).ok()
            }
            _ => None,
        };
        self.extra = match &env.varargs {
            Varargs::Hidden(args) => args.clone(),
            _ => None,
        };
    }

    // Store a shared view of the slots. The common CALL path neither
    // scans the local table nor allocates strings for the debugger.
    pub(super) fn registers(
        &mut self,
        function: &Rc<super::bytevm::ByteFn>,
        pc: usize,
        regs: &Rc<Vec<Slot>>,
        extra: Option<&Extra>,
        limit: usize,
    ) {
        self.hidden_fixed = (function.proto.flags & 1 != 0).then_some(function.proto.num_params);
        self.extra = extra.filter(|_| function.proto.flags & 1 != 0).cloned();
        self.view = Some(RegisterView {
            function: function.clone(),
            pc,
            regs: regs.clone(),
            limit,
        });
    }

    // Return hooks run after the activation's ordinary roots have gone
    // away. Trace the live slots themselves so debug.setlocal remains safe
    // across multiple collections inside the same hook.
    pub(super) fn root_for_hook(&self, roots: &mut super::gc::Roots) {
        for (_, slot) in self.bindings.iter() {
            roots.slot(slot);
        }
        if let Some(values) = &self.extra {
            roots.extra(values);
        }
    }

    pub(super) fn trace_caller(&self, visit: &mut impl FnMut(&Value)) {
        for (_, slot) in self.bindings.iter() {
            visit(&slot.borrow());
        }
        if let Some(extra) = &self.extra {
            extra.borrow().iter().for_each(visit);
        }
    }

    pub(super) fn replace_extra(&mut self, extra: Option<Extra>) -> Option<Extra> {
        std::mem::replace(&mut self.extra, extra)
    }

    // Use the same register prefix as the debugger without replacing
    // its lazy view. A host step must not change subsequent local reads.
    #[cfg(feature = "c-host")]
    pub(super) fn visit_host_slots(&self, function: &Value, mut visit: impl FnMut(&Value)) {
        // Hidden varargs leave the original function and cleared fixed
        // arguments below the extras, then copy the function and params.
        if let Some(fixed) = self.hidden_fixed {
            if let Some(slots) = &self.original {
                slots[1..].iter().for_each(&mut visit);
            } else {
                for _ in 0..fixed {
                    visit(&Value::Nil);
                }
            }
            if let Some(extra) = &self.extra
                && let Ok(values) = extra.try_borrow()
            {
                values.iter().for_each(&mut visit);
            }
            visit(function);
        }
        if let Some(view) = &self.view {
            for slot in view.regs.iter().take(view.limit) {
                if let Ok(value) = slot.try_borrow() {
                    visit(&value);
                }
            }
        } else {
            for (_, slot) in self.bindings.iter() {
                if let Ok(value) = slot.try_borrow() {
                    visit(&value);
                }
            }
        }
    }

    // Lower bound for the part of this frame below its callee. For
    // ordinary register calls the saved A operand is the exact cut.
    pub(super) fn caller_slots(&self, source: bool) -> usize {
        use crate::opcode::{Instruction, Opcode};
        let extra = self
            .extra
            .as_ref()
            .and_then(|args| args.try_borrow().ok())
            .map_or(0, |args| args.len());
        if let Some(view) = &self.view {
            let proto = &view.function.proto;
            let visible = match proto.code.get(view.pc).copied().map(Instruction) {
                Some(i) if matches!(i.opcode(), Ok(Opcode::Call | Opcode::Tailcall)) => {
                    i.a().min(view.limit)
                }
                _ => 0,
            };
            if proto.flags & 1 != 0 {
                // Hidden extras relocate the function and fixed arguments.
                return visible + 1 + usize::from(proto.num_params) + extra;
            }
            return visible;
        }
        if source {
            self.bindings.len() + extra
        } else {
            0
        }
    }

    // A return hook may edit the original register or a transfer cell.
    // Exclude the hook dispatcher's private slots above the Lua window.
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) fn restore_hook_window(&self, owner: usize, frame: &Self, limit: usize) {
        let fixed = usize::from(frame.hidden_fixed.unwrap_or(0));
        with_extra(frame.extra.as_ref(), |extra| {
            let hidden = frame.hidden_fixed.is_some();
            let extra = if hidden { extra } else { &[] };
            let window = std::iter::repeat_n(Value::Nil, fixed)
                .chain(extra.iter().cloned())
                .chain(hidden.then_some(Value::Function(owner)))
                .chain(
                    frame
                        .bindings
                        .iter()
                        .take(limit)
                        .map(|(_, cell)| cell.borrow().clone()),
                );
            self.restore_call_window(owner, window);
        });
    }

    // Lua reuses the slots above CALL's function for the callee.
    // Result transfer then overwrites its requested destination range.
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) fn restore_call_window(&self, owner: usize, child: impl Iterator<Item = Value>) {
        use crate::opcode::{Instruction, Opcode};
        let Some(view) = &self.view else { return };
        let Some(&word) = view.function.proto.code.get(view.pc) else {
            return;
        };
        let ins = Instruction(word);
        let a = ins.a();
        if !matches!(ins.opcode(), Ok(Opcode::Call))
            || a != view.limit
            || !view
                .regs
                .get(a)
                .is_some_and(|cell| matches!(*cell.borrow(), Value::Function(id) if id == owner))
        {
            return;
        }
        for (dst, value) in view.regs[a + 1..].iter().zip(child) {
            dst.replace(value);
        }
    }

    pub(super) fn hook_registers(&self) -> Option<Rc<Vec<Slot>>> {
        self.view.as_ref().map(|view| view.regs.clone())
    }

    pub(super) fn materialize(&mut self) {
        let Some(RegisterView {
            function,
            pc,
            regs,
            limit,
        }) = self.view.take()
        else {
            return;
        };
        let proto = &function.proto;
        let bindings = Rc::make_mut(&mut self.bindings);
        bindings.clear();
        let active = proto.debug.active_locals(pc as u32);
        for (local, slot) in active.zip(regs.iter()) {
            let label = local.name.as_deref().unwrap_or(b"(temporary)");
            bindings.push((
                Rc::from(String::from_utf8_lossy(label).as_ref()),
                slot.clone(),
            ));
        }
        let visible = limit.min(regs.len());
        if visible > bindings.len() {
            let label: Rc<str> = Rc::from("(temporary)");
            bindings.extend(
                regs[bindings.len()..visible]
                    .iter()
                    .map(|slot| (label.clone(), slot.clone())),
            );
        }
    }
}

// getlocal sees all arguments. setlocal truncates its stack to the
// optional thread, level, position and replacement before lookup.
fn temporary(index: usize, argc: usize, write: bool, thread: bool) -> bool {
    index < argc && (!write || index < if thread { 4 } else { 3 })
}

impl Lua {
    pub(super) fn debug_local(
        &mut self,
        write: bool,
        raw: &[Value],
        library: bool,
    ) -> Result<Values> {
        let (thread, args) = match raw {
            [Value::Thread(id), tail @ ..] => (Some(*id), tail),
            _ => (None, raw),
        };
        let function = if write {
            "debug.setlocal"
        } else {
            "debug.getlocal"
        };
        let first = 1 + usize::from(thread.is_some());
        let number = |i: usize| self.debug_position(function, first + i, args.get(i));
        // setlocal checks the level first. getlocal checks the position
        // first and permits a function instead of a level.
        let early = if write { Some(number(0)?) } else { None };
        let n = number(1)?;
        let target = at(args, 0);
        let index = usize::try_from(n.wrapping_sub(1)).unwrap_or(usize::MAX);
        if !write {
            if let Value::Function(id) = target {
                let label = if let Some(f) = self.byte_functions.get(&id) {
                    f.proto
                        .debug
                        .active_locals(0)
                        .nth(index)
                        .and_then(|v| v.name.clone())
                        .map(Value::bytes)
                } else {
                    self.functions[id]
                        .as_ref()
                        .and_then(|f| f.params.get(index))
                        .map(|s| bytes(s))
                };
                return Ok(vec![label.unwrap_or(Value::Nil)]);
            }
            if matches!(target, Value::Native(_)) {
                return Ok(vec![Value::Nil]);
            }
        }
        let level = match early {
            Some(level) => level,
            None => number(0)?,
        };
        let level = usize::try_from(level)
            .map_err(|_| self.argument_error(function, first, "level out of range"))?;
        // lua_getstack precedes luaL_checkany for the replacement.
        if write && args.len() < 3 {
            let depth = match thread {
                Some(id) if id != self.threads.current => {
                    self.threads.saved_debug(id).map_or(0, |s| s.locals.len())
                }
                _ => self.debug_state.locals.len(),
            };
            if level >= depth {
                return Err(self.argument_error(function, first, "level out of range"));
            }
            return Err(self.argument_error(function, first + 2, "value expected"));
        }
        let replacement = write.then(|| args[2].clone());
        #[cfg(feature = "c-host")]
        if let Some(id) = thread {
            let failed = if level == 0 && n > 0 {
                self.threads
                    .failed_lua(id)
                    .map(|frame| frame.host_local(index))
            } else {
                None
            };
            let slots = if level == 0 && (self.threads.visible_yield_slots(id) || failed.is_some())
            {
                Some(self.host_slots(id))
            } else {
                self.threads
                    .host_parent_slots(id, level, self.debug_state.stack.len())
            };
            if let Some(slots) = slots {
                let Some(slot) = slots.get_mut(index) else {
                    return Ok(vec![Value::Nil]);
                };
                let (name, cell) = match failed {
                    Some((name, cell)) => (Value::bytes(name), cell),
                    None => (bytes("(C temporary)"), None),
                };
                if let Some(value) = replacement {
                    if let Some(cell) = cell {
                        cell.replace(value);
                        *slot = Value::Nil;
                    } else {
                        *slot = value;
                    }
                    return Ok(vec![name]);
                }
                let value = match cell {
                    Some(cell) => cell.borrow().clone(),
                    None => slot.clone(),
                };
                return Ok(vec![name, value]);
            }
        }
        if library && level == 0 && thread.is_none_or(|id| id == self.threads.current) {
            if !temporary(index, raw.len(), write, thread.is_some()) {
                return Ok(vec![Value::Nil]);
            }
            // This call's own C temporaries expire as it returns. For a
            // write only the name remains observable to the caller.
            let name = bytes("(C temporary)");
            return Ok(if write {
                vec![name]
            } else {
                vec![name, raw[index].clone()]
            });
        }
        let state = if let Some(thread) = thread {
            self.threads.debug_for(thread, &mut self.debug_state)
        } else {
            &mut self.debug_state
        };
        let Some(frame) = state.locals.iter_mut().rev().nth(level) else {
            return Err(self.argument_error(function, first, "level out of range"));
        };
        if frame.transfer.0 == 0
            && n > 0
            && frame.bindings.len() == index
            && matches!(
                (state.stack.iter().rev().nth(level), index),
                (Some(Value::Native("pcall")), 0) | (Some(Value::Native("xpcall")), 2)
            )
        {
            Rc::make_mut(&mut frame.bindings).push((
                Rc::from("(C temporary)"),
                Rc::new(RefCell::new(Value::Bool(true))),
            ));
        }
        frame.materialize();
        if n < 0 {
            let Some(extra) = &frame.extra else {
                return Ok(vec![Value::Nil]);
            };
            let mut values = extra.borrow_mut();
            let Some(slot) = values.get_mut((n.unsigned_abs() - 1) as usize) else {
                return Ok(vec![Value::Nil]);
            };
            return Ok(edit_local(bytes("(vararg)"), slot, replacement));
        }
        let Some((name, slot)) = frame.bindings.get(index) else {
            let mut live = frame.bindings.len();
            if n > 0 {
                for (depth, value) in &mut state.operands {
                    if Some(*depth) == state.stack.len().checked_sub(level) {
                        if index == live {
                            return Ok(edit_local(bytes("(temporary)"), value, replacement));
                        }
                        live += 1;
                    }
                }
            }
            if n > 0
                && let Some(window) = &mut state.hook_window
                && let Some(cell) = hook_cell(state.stack.len(), level, window.depth, live, index)
            {
                window.expand(&self.functions, live);
                let mut cells = window.cells.borrow_mut();
                if let Some(slot) = cells.get_mut(cell) {
                    return Ok(edit_local(bytes("(temporary)"), slot, replacement));
                }
            }
            if n > 0 && level > 0 {
                let native = match state.stack.iter().rev().nth(level) {
                    Some(Value::Native(_)) => true,
                    Some(Value::Function(id)) => self.callbacks.contains_key(id),
                    _ => false,
                };
                let label = if native {
                    "(C temporary)"
                } else {
                    "(temporary)"
                };
                if let Some(function) = state.stack.iter().rev().nth(level - 1)
                    && let Some(child) = state.locals.iter_mut().rev().nth(level - 1)
                    && let Some(values) = child.relocated(function, index, live, label, replacement)
                {
                    return Ok(values);
                }
            }
            return Ok(vec![Value::Nil]);
        };
        let value = if let Some(v) = replacement {
            slot.replace(v);
            None
        } else {
            Some(slot.borrow().clone())
        };
        let label = if name.contains('\u{fffd}') {
            let text = name.clone();
            match state.register_name(&self.byte_functions, level, index) {
                Some(raw) if String::from_utf8_lossy(raw) == text.as_ref() => {
                    Value::bytes(raw.to_vec())
                }
                _ => bytes(&text),
            }
        } else {
            bytes(name)
        };
        Ok(match value {
            Some(value) => vec![label, value],
            None => vec![label],
        })
    }
}

#[test]
fn joined_frames_release_detached_values_without_other_captures() -> Result<()> {
    let src = br#"
        local function run()
            local weak=setmetatable({}, {__mode="v"})
            local function make()
                local x={value=1}
                weak[1]=x
                return function(self,src,pause)
                    if false then return x end
                    if pause then coroutine.yield() end
                    debug.upvaluejoin(self,1,src,1)
                    collectgarbage();collectgarbage()
                    assert(weak[1]==nil)
                    return x.value
                end
            end
            local y={value=2}
            local function g() return y end
            local f=make()
            assert(debug.getupvalue(f,1)=="x")
            assert(f(f,g,false)==2)
            local suspended=make()
            local co=coroutine.create(suspended)
            assert(coroutine.resume(co,suspended,g,true))
            debug.upvaluejoin(suspended,1,g,1)
            collectgarbage();collectgarbage()
            assert(weak[1]==nil)
            local ok,v=coroutine.resume(co)
            assert(ok and v==2)
        end
        run()
        coroutine.wrap(run)()

        local function run()
            local weak=setmetatable({}, {__mode="v"})
            local y=10
            local function donor() return y end
            local function join(self)
                debug.upvaluejoin(self,1,donor,1)
                collectgarbage();collectgarbage()
                assert(weak[1]==nil)
                return 22
            end
            local function make()
                local x={}
                weak[1]=x
                return function(self)
                    if false then return x end
                    x=join(self)
                end
            end
            local f=make()
            f(f)
            assert(y==22)
            local function shadow()
                local x={}
                weak[1]=x
                return function(self)
                    if false then return x end
                    local n=0
                    ::again::
                    if n==1 then return x end
                    local x=33
                    join(self)
                    assert(x==33)
                    n=n+1
                    goto again
                end
            end
            f=shadow()
            assert(f(f)==22)
        end
        run()
        coroutine.wrap(run)()
    "#;
    Lua::new().run(src)?;
    let proto = crate::codegen::compile_chunk(src, b"=joined-gc")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}

#[test]
fn upvalue_join_retargets_the_main_environment_after_collection() -> Result<()> {
    let src = br#"
        local d,check,collect = debug,assert,collectgarbage
        local current=d.getinfo(1,"f").func
        local original=_ENV
        local function initial() return _ENV end
        local function environment(t)
            local _ENV=t
            return function() return marker end
        end
        local replacement={marker=42}
        local donor=environment(replacement)
        d.upvaluejoin(current,1,donor,1)
        collect()
        check(d.getinfo(1,"f").func==current)
        check(_ENV==replacement and marker==42)
        local function later() return marker end
        marker=99
        check(donor()==99 and later()==99 and initial()==original)
        d.upvaluejoin(current,1,initial,1)
        check(_ENV==original and later()==99)
    "#;
    Lua::new().run(src)?;
    let proto = crate::codegen::compile_chunk(src, b"=main-join")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}

#[test]
fn joined_upvalues_keep_distinct_assignment_locations() -> Result<()> {
    let src = br#"
        local function run()
            local x,y={},{}
            local old=x
            local function pair(t) x.hit,y=11,t end
            assert(debug.getupvalue(pair,1)=="x")
            assert(debug.getupvalue(pair,2)=="y")
            debug.upvaluejoin(pair,2,pair,1)
            local new={}
            pair(new)
            assert(old.hit==nil and new.hit==11)
            local function same(t) x.seen,x=22,t end
            local prior=x
            local newer={}
            same(newer)
            assert(prior.seen==22 and newer.seen==nil)
            local function mixed(self,tab)
                if false then return y end
                local function donor() return tab end
                debug.upvaluejoin(self,1,donor,1)
                tab.hit,y=33,{}
                assert(tab.hit==33)
            end
            mixed(mixed,{})
        end
        run()
        coroutine.wrap(run)()

        local function group()
            local t={}
            local prior=t
            t[t],t.name,t[1],t=11,22,33,{}
            assert(prior[prior]==11 and prior.name==22 and prior[1]==33)
            assert(next(t)==nil)
            local k=3
            prior[k],k=44,8
            assert(prior[3]==44 and k==8)
            local check=assert
            local _ENV={}
            local env=_ENV
            marker,_ENV=55,{}
            check(env.marker==55 and marker==nil)
        end
        group()
        coroutine.wrap(group)()
    "#;
    Lua::new().run(src)?;
    let proto = crate::codegen::compile_chunk(src, b"=joined-assignment")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}

#[test]
fn upvalue_join_retargets_active_and_suspended_frames() -> Result<()> {
    let src = br#"
        local function run()
            local x,y=10,20
            local function g() return y end
            local function f()
                local old=x
                local function prior() return x end
                debug.upvaluejoin(f,1,g,1)
                local now=x
                local function after() return x end
                do local x=33; assert(x==33) end
                x=41
                return old,now,prior,after
            end
            local old,now,prior,after=f()
            assert(old==10 and now==20)
            assert(x==10 and y==41)
            assert(prior()==10 and after()==41)
            assert(debug.upvalueid(after,1)==debug.upvalueid(g,1))
            assert(debug.upvalueid(prior,1)~=debug.upvalueid(after,1))
            local h
            local function rhs()
                debug.upvaluejoin(h,1,g,1)
                return 77
            end
            h=function()
                local before=x
                x=rhs()
                return before,x
            end
            local a,b=h()
            assert(a==10 and b==77 and y==77 and x==10)
            local function suspended()
                local old=x
                coroutine.yield(old)
                return x
            end
            local co=coroutine.create(suspended)
            local success,v=coroutine.resume(co)
            assert(success and v==10)
            debug.upvaluejoin(suspended,1,g,1)
            collectgarbage()
            success,v=coroutine.resume(co)
            assert(success and v==77)
        end
        run()
        coroutine.wrap(run)()
    "#;
    Lua::new().run(src)?;
    let proto = crate::codegen::compile_chunk(src, b"=live-join")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}

#[test]
fn upvalue_arguments_select_the_stack_top_and_validate_pairs_in_order() -> Result<()> {
    let src = br#"
        local x = 1
        local function f() return x end
        assert(debug.setupvalue(f,1,2,3,4)=="x" and x==4)
        assert(debug.setupvalue(f,1,5,nil)=="x" and f()==nil)
        assert(select('#',debug.setupvalue(f,2,9))==0)
        assert(select('#',debug.getupvalue(print,1))==0)
        assert(debug.upvalueid(print,1)==nil)
        local function check(f,expected,...)
            local ok,message=pcall(debug[f],...)
            assert(not ok and message==expected,message)
        end
        check("setupvalue","bad argument #3 to 'debug.setupvalue' (value expected)",false,true)
        check("getupvalue","bad argument #2 to 'debug.getupvalue' (number expected, got string)",false,"!")
        check("upvalueid","bad argument #1 to 'debug.upvalueid' (function expected, got boolean)",false,1)
        check("upvaluejoin","bad argument #2 to 'debug.upvaluejoin' (invalid upvalue index)",f,2,false,true)
        check("upvaluejoin","bad argument #4 to 'debug.upvaluejoin' (number expected, got no value)",f,1)
        check("upvaluejoin","bad argument #3 to 'debug.upvaluejoin' (function expected, got boolean)",f,1,false,1)
        check("upvaluejoin","bad argument #4 to 'debug.upvaluejoin' (invalid upvalue index)",f,1,print,1)

        local function run()
            local x,y=11,22
            local function pair() return x,y end
            local function old() return x end
            local function alias() return y end
            debug.upvaluejoin(pair,1,pair,2)
            assert(debug.upvalueid(pair,1)==debug.upvalueid(pair,2))
            assert(debug.setupvalue(pair,0x100000001,33,44)=="x")
            local a,b=pair()
            assert(a==44 and b==44 and old()==11 and alias()==44)
            debug.upvaluejoin(pair,2,pair,2)
            collectgarbage()
            assert(debug.upvalueid(pair,2)==debug.upvalueid(alias,1))
        end
        run()
        coroutine.wrap(run)()
    "#;
    Lua::new().run(src)?;
    let proto = crate::codegen::compile_chunk(src, b"=debug-upvalues")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}

#[test]
fn debug_local_argument_errors_follow_lua_check_order() -> Result<()> {
    let src = br#"
        local self = coroutine.running()
        local function check(f,expected,...)
            local ok,message = pcall(debug[f],...)
            assert(not ok and message == expected, message)
        end
        check("getlocal","bad argument #2 to 'debug.getlocal' (number expected, got boolean)",false,false)
        check("setlocal","bad argument #1 to 'debug.setlocal' (number expected, got boolean)",false,false)
        check("getlocal","bad argument #3 to 'debug.getlocal' (number expected, got no value)",self,1)
        check("setlocal","bad argument #3 to 'debug.setlocal' (number has no integer representation)",self,99,1.5)
        check("getlocal","bad argument #1 to 'debug.getlocal' (level out of range)",-1,2)
        check("setlocal","bad argument #2 to 'debug.setlocal' (level out of range)",self,99,1)
        check("setlocal","bad argument #4 to 'debug.setlocal' (value expected)",self,0,2)
        check("setlocal","bad argument #3 to 'debug.setlocal' (value expected)",0,2)
    "#;
    Lua::new().run(src)?;
    let proto = crate::codegen::compile_chunk(src, b"=debug-local-errors")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}

#[test]
fn debug_positions_narrow_before_slot_selection() -> Result<()> {
    let src = br#"
        local big = 0x100000001
        local function inspect(a, ...)
            local name,v = debug.getlocal(big,big)
            assert(name=="a" and v==11)
            assert(debug.getinfo(big, "u").nparams==1)
            assert(debug.setlocal(big,big,42)=="a" and a==42)
            name,v = debug.getlocal(1,math.maxinteger)
            assert(name=="(vararg)" and v==23)
            assert(debug.setlocal(1,-big,33)=="(vararg)" and (...)==33)
            assert(debug.getlocal(1,math.mininteger)==nil)
            assert(debug.getlocal(1,0x80000000)==nil)
            assert(debug.getinfo(math.maxinteger)==nil)
        end
        inspect(11,23)
        assert(debug.getlocal(inspect,big)=="a")
        local function make(n) return function() return n end end
        local left,right = make(1),make(2)
        assert(debug.getupvalue(left,big)=="n")
        assert(debug.setupvalue(left,big,3)=="n" and left()==3)
        assert(debug.upvalueid(left,big)==debug.upvalueid(left,1))
        debug.upvaluejoin(left,big,right,big)
        assert(left()==2)

        local function run()
            local self = coroutine.running()
            local tag = "(C temporary)"
            local k,v = debug.getlocal(self,0,1)
            assert(k==tag and v==self)
            k,v = debug.getlocal(0,4,"extra",false)
            assert(k==tag and v==false)
            k,v = debug.getlocal(self,0,4,"extra")
            assert(k==tag and v=="extra")
            assert(debug.setlocal(0,1,"discarded")==tag)
            assert(debug.setlocal(0,3,nil)==tag)
            assert(debug.setlocal(0,4,true,"extra")==nil)
            assert(debug.setlocal(self,0,4,nil)==tag)
            assert(debug.setlocal(self,0,5,true,"extra")==nil)
            assert(debug.setlocal(0,-1,nil)==nil)
            assert(debug.setlocal(self,0,0,nil)==nil)
        end
        run()
        coroutine.wrap(run)()

        local co = coroutine.create(function(a,...)
            local function capture() return a end
            coroutine.yield(capture)
            return a,...
        end)
        local ok, captured = coroutine.resume(co,11,42)
        assert(ok and captured()==11)
        local name,v = debug.getlocal(co,0x100000001,0x100000001)
        assert(name=="a" and v==11)
        assert(debug.setlocal(co,0x100000001,1,33)=="a")
        assert(captured()==33)
        local tag,x = debug.getlocal(co,1,-1)
        assert(tag=="(vararg)" and x==42)
        assert(debug.setlocal(co,1,math.maxinteger,77)=="(vararg)")
        local ok,a,v = coroutine.resume(co)
        assert(ok and a==33 and v==77)
    "#;
    Lua::new().run(src)?;
    let proto = crate::codegen::compile_chunk(src, b"=debug-indices")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}

#[test]
fn inspect_live_values_and_parameters() -> Result<()> {
    let src = br#"
        local function f(a,b,...)
            local d=debug
            assert(d.getlocal(1,1)=='a')
            assert(d.getlocal(1,3)=='(vararg table)' and d.getlocal(1,4)=='d')
            assert(d.setlocal(1,2,20)=='b')
            local k,v=d.getlocal(1,-1)
            assert(k=='(vararg)' and v==9)
            assert(d.setlocal(1,-1,22)=='(vararg)')
            return b+(...)
        end
        assert(debug.getlocal(f,2)=='b' and f(1,2,9)==42)
    "#;
    Lua::new().run(src)?;
    let proto = crate::codegen::compile_chunk(src, b"@test.lua")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}

#[test]
fn repeat_bindings_live_through_closing_handlers() -> Result<()> {
    Lua::new().run(
        br#"
        local observations={}
        local function visit(done)
            repeat
                local x=11
                local guard <close> = setmetatable({}, {__close=function()
                    local name,value=debug.getlocal(2,2)
                    assert(name=='x' and value==11)
                    observations[#observations+1]=debug.getlocal(2,3)
                    done=true
                end})
            until done
        end
        visit(false)
        assert(#observations==2 and observations[1]=='guard' and observations[2]=='guard')
    "#,
    )?;
    Ok(())
}

#[test]
fn debug_replaced_varargs_survive_nested_collection() -> Result<()> {
    let source = br#"
        local function replace()
            assert(debug.setlocal(2, -1, {answer=42}))
            collectgarbage("collect")
        end
        local function inspect(...)
            replace()
            assert((...).answer==42)
        end
        inspect(false)
    "#;
    Lua::new().run(source)?;
    let proto = crate::codegen::compile_chunk(source, b"@gc.lua")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}

#[test]
fn normal_closes_detach_lexical_cells_but_keep_outer_bindings_live() -> Result<()> {
    let source = br#"
        local function implicit(x)
            local guard <close> = setmetatable({},{__close=function()
                x=11
                local name,v=debug.getlocal(2,1)
                assert(name=="x" and v==1)
                assert(debug.setlocal(2,1,42)=="x" and x==11)
            end})
        end
        implicit(1)
        local function scopes()
            local y=2
            do
                local x=1
                local guard <close> = setmetatable({},{__close=function()
                    x=11
                    y=22
                    assert(select(2,debug.getlocal(2,1))==22)
                    assert(select(2,debug.getlocal(2,2))==1)
                    debug.setlocal(2,1,42)
                    debug.setlocal(2,2,43)
                    assert(x==11 and y==42)
                end})
            end
            assert(y==42)
            ::retry::
            local x=1
            local guard <close> = setmetatable({},{__close=function()
                x=11
                assert(select(2,debug.getlocal(2,2))==1)
                debug.setlocal(2,2,43)
                assert(x==11)
            end})
            y=y+1
            if y==43 then goto retry end
        end
        scopes()
        local function rep()
            repeat
                local x=1
                local guard <close> = setmetatable({},{__close=function()
                    x=11
                    assert(select(2,debug.getlocal(2,1))==1)
                    debug.setlocal(2,1,43)
                    assert(x==11)
                end})
            until true
        end
        rep()
    "#;
    Lua::new().run(source)?;
    let p = crate::codegen::compile_chunk(source, b"=scope-close")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&p, false)?)?;
    Ok(())
}

#[test]
fn returning_debug_edits_release_replaced_weak_values() -> Result<()> {
    let source = br#"
        local weak=setmetatable({}, {__mode='v'})
        local function f()
            local x={}
            weak[1]=x
            local guard <close> = setmetatable({},{__close=function()
                collectgarbage()
                assert(weak[1]~=nil)
                assert(debug.setlocal(2,1,42)=='x')
                collectgarbage()
                collectgarbage()
                assert(weak[1]==nil)
            end})
            return x
        end
        assert(f()==42)
        assert(coroutine.wrap(f)()==42)
    "#;
    Lua::new().run(source)?;
    let p = crate::codegen::compile_chunk(source, b"=weak-return")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&p, false)?)?;
    Ok(())
}
