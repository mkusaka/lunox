//! Call/return hooks and inspection of active Lua functions.
use super::{Key, Lua, Result, Slot, Value, Values, at, bytes, render};
use crate::stdlib::integer;
use std::borrow::Cow;

#[path = "traceback.rs"]
mod traceback;

// Lua's debug library narrows each stack level and position to C int
// before distinguishing local slots from negative vararg positions.
pub(super) fn debug_integer(n: i64) -> i64 {
    n as i32 as i64
}

// lua_setupvalue pops the topmost argument after checking that the
// third argument exists. Additional arguments are therefore observable.
fn upvalue_replacement(argc: usize) -> Option<usize> {
    if argc < 3 { None } else { Some(argc - 1) }
}

struct DebugUpvalue {
    function: usize,
    index: usize,
    label: Value,
    slot: Slot,
}

#[derive(Default)]
pub(super) struct UpvalueIds {
    // Frames already executing or suspended may still hold the previous
    // closure snapshot. Only joined functions need a live override.
    pub(super) joined: super::DeferredMap<usize, Vec<Slot>>,
    entries: Vec<(std::rc::Weak<std::cell::RefCell<Value>>, u64)>,
    next: u64,
}

// The C client represents ordinary light userdata by negative signed
// handles. Keep generated upvalue identities in the positive half.
fn next_upvalue(current: u64) -> Option<u64> {
    if current < i64::MAX as u64 {
        Some(current + 1)
    } else {
        None
    }
}

impl UpvalueIds {
    // Never return a host address. Weak handles do not keep captured values
    // alive and expired identities are not recycled.
    pub(super) fn get(&mut self, slot: &Slot) -> Result<Value> {
        let key = std::rc::Rc::downgrade(slot);
        self.entries.retain(|(s, _)| s.strong_count() > 0);
        if let Some((_, id)) = self.entries.iter().find(|(s, _)| s.ptr_eq(&key)) {
            return Ok(Value::UpvalueId(*id));
        }
        self.next = next_upvalue(self.next).ok_or("upvalue identity limit")?;
        self.entries.push((key, self.next));
        Ok(Value::UpvalueId(self.next))
    }
}

type CallName = (Cow<'static, [u8]>, &'static str);

fn overflow_site(previous: Option<Vec<u8>>, success: bool, location: Vec<u8>) -> Option<Vec<u8>> {
    if success {
        None
    } else if previous.is_some() {
        previous
    } else {
        Some(location)
    }
}

fn frame_name(function: Option<&Value>, name: &[u8]) -> Cow<'static, [u8]> {
    if let Some(&Value::Native(full)) = function {
        if name == full.as_bytes() {
            return Cow::Borrowed(full.as_bytes());
        }
        if let Some((_, field)) = full.rsplit_once('.')
            && name == field.as_bytes()
        {
            return Cow::Borrowed(field.as_bytes());
        }
    }
    Cow::Owned(name.to_owned())
}

#[cfg(all(feature = "c-host", target_os = "linux"))]
pub(super) struct LoaderCaller {
    pub(super) debug_index: usize,
    pub(super) api_index: usize,
    pub(super) close_prefix: usize,
}

#[derive(Default)]
pub(super) struct DebugState {
    // Highest activation count since the client last trimmed its cached
    // call records. Lua keeps one CallInfo for each of these levels.
    #[cfg(feature = "c-host")]
    pub(super) call_peak: usize,
    // Levels already reached when the client installed its allocator.
    #[cfg(feature = "c-host")]
    pub(super) call_base: usize,
    pub(super) root_chunk: Option<std::rc::Rc<super::Closure>>,
    pub(super) root_source: Option<std::rc::Rc<Vec<u8>>>,
    pub(super) hook_enabled: bool,
    // Positive handles refer to C hooks interned by the client. The Lua
    // debug library has a single distinct hook (-1) and owns _HOOKKEY.
    pub(super) hook_token: i64,
    pub(super) hook_mask: u8,
    // The API reports the caller’s signed count even without MASKCOUNT.
    pub(super) hook_count: i32,
    mask: Vec<u8>,
    count: u32,
    remaining: u32,
    pub(super) busy: bool,
    pub(super) yieldable_hook: bool,
    pub(super) parked_nonyieldable: bool,
    pub(super) hook_yield: bool,
    pub(super) native_yield: bool,
    pub(super) stack: Values,
    pub(super) operands: Vec<(usize, Value)>,
    sites: Vec<CallSite>,
    pub(super) locals: Vec<super::locals::Locals>,
    empty_bindings: Option<super::locals::Bindings>,
    pub(super) failed: Option<Vec<FailedFrame>>,
    pub(super) failed_at: Option<usize>,
    pub(super) retry_depth: Option<usize>,
    // On a failed unprotected require, its C slots and the Lua frames
    // above them remain inspectable until the thread is reset.
    #[cfg(feature = "c-host")]
    pub(super) require_base: Option<usize>,
    #[cfg(feature = "c-host")]
    pub(super) require_prefix: Option<Value>,
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) require_closers: Vec<super::Slot>,
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) require_close_depth: Option<usize>,
    // A synchronous lua_call inside a loader callback has no guest
    // protection boundary. Keep its Lua depth and inner close prefix.
    #[cfg(feature = "c-host")]
    pub(super) require_bridge: Option<(usize, usize)>,
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) bridge_entry: Option<usize>,
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) loader_callers: Vec<LoaderCaller>,
    pub(super) hook_window: Option<super::locals::HookWindow>,
    // A mutable named vararg table is prepared before its entry hook.
    // Carry its identity into binding, even if the hook disables itself.
    hook_vararg: Option<(usize, Value)>,
    // A present empty prefix denotes a native throw.
    pub(super) overflow_site: Option<Vec<u8>>,
    argument_bytes: std::cell::Cell<Option<Box<[u8]>>>,
}

// Keep the common native spelling in the same space as the byte
// position. Only an alias needs storage for its distinct label.
enum NativeKind {
    Global,
    Local,
    Upvalue,
    Field,
    Method,
}

// A call's position and lexical name always share a lifetime, including
// across suspension, failed-call capture, and handler inspection.
struct CallSite {
    position: Position,
    name: Option<CallName>,
}

impl Default for CallSite {
    fn default() -> Self {
        Self {
            position: Position::Line(-1),
            name: None,
        }
    }
}

impl CallSite {
    fn line(&self) -> i64 {
        self.position.line()
    }
}

// Defer line-table decoding to inspection. Most calls never ask for it.
enum Position {
    Line(i64),
    NativeTail(i64, NativeKind),
    AliasedTail(i64, Box<CallName>),
    Byte(std::rc::Rc<super::bytevm::ByteFn>, usize),
}

impl Position {
    fn called_name(&self, target: &Value) -> Option<(&[u8], &'static str)> {
        match self {
            Self::Line(_) => None,
            Self::Byte(f, pc) => super::symbols::call_site(&f.proto, *pc),
            Self::AliasedTail(_, site) => Some((site.0.as_ref(), site.1)),
            Self::NativeTail(_, kind) => {
                let Value::Native(native) = *target else {
                    return None;
                };
                let class = match kind {
                    NativeKind::Global => "global",
                    NativeKind::Local => "local",
                    NativeKind::Upvalue => "upvalue",
                    NativeKind::Field => "field",
                    NativeKind::Method => "method",
                };
                Some((native.rsplit('.').next()?.as_bytes(), class))
            }
        }
    }

    fn line(&self) -> i64 {
        match self {
            Self::Line(n) | Self::NativeTail(n, _) | Self::AliasedTail(n, _) => *n,
            Self::Byte(f, pc) => {
                let p = &f.proto;
                let debug = &p.debug;
                let count = debug
                    .absolute_lines
                    .partition_point(|&(i, _)| i as usize <= *pc);
                let (start, mut line) = match debug.absolute_lines[..count].last() {
                    Some(&(index, line)) => (index as usize + 1, i64::from(line)),
                    None => (0, i64::from(p.line_defined)),
                };
                let Some(deltas) = debug.line_deltas.get(start..(*pc + 1)) else {
                    return -1;
                };
                for &delta in deltas {
                    if delta == i8::MIN {
                        return -1;
                    }
                    line += i64::from(delta);
                }
                line
            }
        }
    }
}

// A failed ordinary call can still be inspected by xpcall before
// protected unwind. Heap-overflow positions carry only rendered text.
pub(super) struct FailedFrame {
    text: Vec<u8>,
    activation: Option<Box<FailedActivation>>,
}

struct FailedActivation {
    function: Value,
    site: CallSite,
    locals: super::locals::Locals,
}

pub(super) struct SuspendedFrames {
    stack: Values,
    sites: Vec<CallSite>,
    pub(super) locals: Vec<super::locals::Locals>,
}

impl DebugState {
    pub(super) fn set_host_hook(&mut self, token: i64, mask: u8, count: i32) {
        // C disables a hook before narrowing the mask to a byte. The
        // retained pointer may thus be non-null with no enabled events.
        self.hook_token = token;
        self.hook_mask = mask;
        self.hook_count = count;
        self.mask.clear();
        if mask & 1 != 0 {
            self.mask.push(b'c');
        }
        if mask & 2 != 0 {
            self.mask.push(b'r');
        }
        if mask & 4 != 0 {
            self.mask.push(b'l');
        }
        self.count = if mask & 8 != 0 {
            count.max(0) as u32
        } else {
            0
        };
        self.remaining = self.count;
        self.hook_enabled = mask != 0;
    }

    // Lua discards failed call frames before running __close handlers
    // under the protection of pcall/xpcall.
    pub(super) fn suspend_failed(&mut self) -> Option<SuspendedFrames> {
        let top = self
            .stack
            .iter()
            .rposition(|f| matches!(f, Value::Native("pcall" | "xpcall")))?
            + 1;
        Some(SuspendedFrames {
            stack: self.stack.split_off(top),
            sites: self.sites.split_off(top),
            locals: self.locals.split_off(top),
        })
    }

    pub(super) fn restore_failed(&mut self, frames: SuspendedFrames) {
        self.stack.extend(frames.stack);
        self.sites.extend(frames.sites);
        self.locals.extend(frames.locals);
    }

    // A native tail call keeps the Lua caller alive. Keep its source
    // position without changing the transfer path or the Flow payload.
    // The usual module.field spelling needs no additional allocation.
    pub(super) fn native_tail_site(&mut self, target: &Value, label: &[u8], kind: &'static str) {
        let Some(CallSite { position: pos, .. }) = self.sites.last_mut() else {
            return;
        };
        let line = pos.line();
        *pos = if let Value::Native(native) = target
            && native.rsplit('.').next().map(str::as_bytes) == Some(label)
        {
            Position::NativeTail(
                line,
                match kind {
                    "global" => NativeKind::Global,
                    "local" => NativeKind::Local,
                    "upvalue" => NativeKind::Upvalue,
                    "method" => NativeKind::Method,
                    _ => NativeKind::Field,
                },
            )
        } else {
            let site = (frame_name(Some(target), label), kind);
            Position::AliasedTail(line, Box::new(site))
        };
    }

    // Rust error propagation carries a String. Preserve the original Lua
    // bytes only for a non-UTF-8 diagnostic and restore them before unwind.
    #[cold]
    pub(super) fn argument_text(&self, bytes: Vec<u8>) -> String {
        match String::from_utf8(bytes) {
            Ok(text) => text,
            Err(error) => {
                let raw = error.into_bytes();
                let text = String::from_utf8_lossy(&raw).into_owned();
                self.argument_bytes.set(Some(raw.into_boxed_slice()));
                text
            }
        }
    }

    pub(super) fn operand_bytes(&self, text: &str) -> Option<Box<[u8]>> {
        self.argument_bytes
            .take()
            .filter(|raw| String::from_utf8_lossy(raw) == text)
    }

    // Both the chunk name and the function alias can contain arbitrary
    // Lua bytes. Join them before rendering the Rust error text.
    #[cold]
    pub(super) fn located_argument(&self, mut prefix: Vec<u8>, message: String) -> String {
        if let Some(raw) = self.argument_bytes.take()
            && String::from_utf8_lossy(&raw) == message
        {
            prefix.extend_from_slice(&raw);
        } else {
            prefix.extend_from_slice(message.as_bytes());
        }
        self.argument_text(prefix)
    }

    // A root chunk or parameterless closure can borrow the same empty
    // binding list as its debugger frame. Env::bind splits it on a write.
    pub(super) fn initial_bindings(&mut self, fixed: usize) -> super::locals::Bindings {
        if fixed == 0 {
            self.empty_bindings.get_or_insert_default().clone()
        } else {
            std::rc::Rc::new(Vec::with_capacity(fixed.max(4).next_power_of_two()))
        }
    }

    pub(super) fn push(&mut self, f: Value) {
        self.stack.push(f);
        #[cfg(feature = "c-host")]
        {
            self.call_peak = self.call_peak.max(self.stack.len());
        }
        self.sites.push(CallSite::default());
        let bindings = self.initial_bindings(0);
        self.locals.push(super::locals::Locals::empty(bindings));
    }

    pub(super) fn set_call_name(&mut self, name: Option<(&str, &'static str)>) {
        self.set_lexical_name(name.map(|(n, k)| (n.as_bytes(), k)));
    }

    fn set_lexical_name(&mut self, name: Option<(&[u8], &'static str)>) {
        if let Some(site) = self.sites.last_mut() {
            site.name = name.map(|(n, k)| (frame_name(self.stack.last(), n), k));
        }
    }

    #[cfg(feature = "c-host")]
    pub(super) fn sole_base_throw(&self) -> bool {
        self.failed.as_ref().is_some_and(|trace| {
            trace.len() == 1
                && matches!(
                    trace[0].activation.as_deref().map(|frame| &frame.function),
                    Some(Value::Native("error" | "assert"))
                )
        })
    }

    #[cfg(feature = "c-host")]
    pub(super) fn nested_base_throw(&self) -> bool {
        self.failed.as_ref().is_some_and(|trace| {
            trace.len() > 1
                && matches!(
                    trace[0].activation.as_deref().map(|frame| &frame.function),
                    Some(Value::Native("error" | "assert"))
                )
        })
    }

    pub(super) fn take_hook_vararg(&mut self) -> Option<Value> {
        take_named(&mut self.hook_vararg, self.stack.len())
    }

    pub(super) fn pop(&mut self) {
        // A failed dispatch may have stopped before binding the table.
        if self.hook_vararg.is_some() {
            let _ = self.take_hook_vararg();
        }
        self.stack.pop();
        #[cfg(feature = "c-host")]
        if self.require_base == Some(self.stack.len()) {
            self.require_base = None;
        }
        self.sites.pop();
        self.locals.pop();
    }

    // Register bindings use Rust text for the ordinary lexical view.
    // Keep arbitrary Lua byte names observable without adding a second
    // label table to every frame.
    pub(super) fn register_name<'a>(
        &'a self,
        functions: &'a super::DeferredMap<usize, super::Rc<super::bytevm::ByteFn>>,
        level: usize,
        index: usize,
    ) -> Option<&'a [u8]> {
        let site = self.sites.iter().rev().nth(level)?;
        if let Position::Byte(function, pc) = &site.position {
            return function
                .proto
                .debug
                .active_locals(*pc as u32)
                .nth(index)?
                .name
                .as_deref();
        }
        // A call hook temporarily replaces the bytecode position with
        // the entry line and exposes the incoming parameter transfer.
        let (base, count) = self.locals.iter().rev().nth(level)?.transfer;
        let offset = index.checked_sub(base.checked_sub(1)?)?;
        if offset > count {
            return None;
        }
        let Value::Function(id) = self.stack.iter().rev().nth(level)? else {
            return None;
        };
        let proto = &functions.get(id)?.proto;
        if offset == count && proto.flags & 3 == 0 {
            return None;
        }
        proto.debug.locals.get(offset)?.name.as_deref()
    }

    pub(super) fn source_line(&mut self, line: u32) {
        if let Some(top) = self.sites.last_mut() {
            top.position = Position::Line(i64::from(line));
        }
    }

    pub(super) fn byte_line(&mut self, f: std::rc::Rc<super::bytevm::ByteFn>, pc: usize) {
        if let Some(top) = self.sites.last_mut() {
            top.position = Position::Byte(f, pc);
        }
    }
}

// FunctionLines stores statements in lexical preorder, independent of
// control flow. Only walk this metadata when source line hooks are active.
fn statement_line(
    body: &super::Block,
    target: usize,
    lines: &mut std::slice::Iter<'_, u32>,
) -> Option<u32> {
    use super::Stmt;
    for stmt in body {
        let line = *lines.next()?;
        if std::ptr::from_ref(stmt).addr() == target {
            return Some(line);
        }
        let nested = match stmt {
            Stmt::Do(body)
            | Stmt::While(_, body)
            | Stmt::Repeat(body, _)
            | Stmt::For(_, _, _, _, body)
            | Stmt::ForIn(_, _, body) => statement_line(body, target, lines),
            Stmt::If(branches, otherwise) => branches
                .iter()
                .find_map(|(_, branch)| statement_line(branch, target, lines))
                .or_else(|| statement_line(otherwise, target, lines)),
            _ => None,
        };
        if nested.is_some() {
            return nested;
        }
    }
    None
}

// Lua's level zero denotes the most recent frame. The C host stores
// an index plus one so nested calls preserve existing frame tokens.
pub(super) fn frame_index(depth: usize, level: i64) -> Option<usize> {
    if level < 0 || level as u64 >= depth as u64 {
        None
    } else {
        Some(depth - 1 - level as usize)
    }
}

// Return the validated prefix before the C string terminator.
fn info_extent(options: &[u8]) -> Option<usize> {
    let mut i = 0usize;
    while i < options.len() && options[i] != 0 {
        if !matches!(
            options[i],
            b'f' | b'l' | b'n' | b'S' | b'L' | b'r' | b't' | b'u'
        ) {
            return None;
        }
        i += 1;
    }
    Some(i)
}

fn hook_flags(mask: &[u8]) -> u8 {
    let mut call = false;
    let mut ret = false;
    let mut line = false;
    let mut i = 0usize;
    while i < mask.len() && mask[i] != 0 {
        match mask[i] {
            b'c' => call = true,
            b'r' => ret = true,
            b'l' => line = true,
            _ => {}
        }
        i += 1;
    }
    (call as u8) + 2 * (ret as u8) + 4 * (line as u8)
}

// A debugger can write false into a successful status cell. Consult
// the original outcome before exposing the edited value to a hook.
fn transfer_status(status: &mut Value, success: Value) -> Option<Value> {
    if matches!(status, Value::Bool(false)) {
        Some(success)
    } else {
        *status = success;
        None
    }
}

fn take_named(pending: &mut Option<(usize, Value)>, depth: usize) -> Option<Value> {
    match pending.take() {
        Some((owner, value)) if owner == depth => Some(value),
        other => {
            *pending = other;
            None
        }
    }
}

fn hook_top(live: usize, registers: usize, args: usize, fixed: bool) -> usize {
    let protected = if fixed && args > registers {
        args
    } else {
        registers
    };
    live.max(protected)
}

// Hook callbacks suppress recursive delivery, but their own instructions
// still advance the counter and reload it when a period elapses.
fn count_event(remaining: &mut u32, period: u32, busy: bool) -> bool {
    if *remaining == 0 {
        return false;
    }
    *remaining -= 1;
    if *remaining != 0 {
        return false;
    }
    *remaining = period;
    !busy
}

impl DebugState {
    // A successful pcall returns its live status cell. On failure that
    // cell stays below the new false/error pair. Until first inspection
    // it is implicitly true and requires no stack allocation.
    pub(super) fn pop_success(&mut self, name: &str) -> Value {
        let length = if name == "xpcall" { 3 } else { 1 };
        if let Some(frame) = self.locals.last_mut()
            && frame.bindings.len() == length
            && let Some((_, slot)) = std::rc::Rc::make_mut(&mut frame.bindings).pop()
        {
            return slot.borrow().clone();
        }
        Value::Bool(true)
    }

    // The active error function is a stack index, so a debugger can
    // replace it after entry, including while the target is suspended.
    pub(super) fn handler_slot(&self) -> Option<Slot> {
        for (function, frame) in self.stack.iter().zip(&self.locals).rev() {
            match function {
                Value::Native("pcall") => break,
                Value::Native("xpcall") => {
                    return frame.bindings.get(1).map(|(_, slot)| slot.clone());
                }
                _ => {}
            }
        }
        None
    }

    pub(super) fn trace_protected(&self, mut visit: impl FnMut(&Value)) {
        // Between the call hook and parameter binding the handoff owns
        // this value. Afterwards only the live slot should keep it alive.
        if let Some((_, value)) = &self.hook_vararg {
            visit(value);
        }
        for (_, value) in &self.operands {
            visit(value);
        }
        for (function, frame) in self.stack.iter().zip(&self.locals) {
            frame.trace_original(&mut visit);
            if matches!(function, Value::Native("pcall" | "xpcall")) {
                for (_, slot) in frame.bindings.iter() {
                    visit(&slot.borrow());
                }
            }
        }
    }

    pub(super) fn return_slots(&self) -> bool {
        self.hook_enabled && !self.busy && self.mask.contains(&b'r')
    }

    pub(super) fn retain_native(&mut self, values: impl Iterator<Item = Value>) {
        use std::{cell::RefCell, rc::Rc};
        if let Some(frame) = self.locals.last_mut() {
            let slots = Rc::make_mut(&mut frame.bindings);
            for value in values {
                slots.push((Rc::from("(C temporary)"), Rc::new(RefCell::new(value))));
            }
        }
    }

    // sort checks the length before it truncates or supplies a comparator.
    // The length may come from __len, so never evaluate it a second time.
    pub(super) fn sort_prefix(&mut self, args: &[Value], len: i64) {
        if self.return_slots() {
            let count = if len < 2 { args.len() } else { 2 };
            self.retain_native((0..count).map(|i| at(args, i)));
        }
    }

    pub(super) fn operand_event(&self, line: u32) -> bool {
        self.hook_enabled
            && !self.busy
            && self.mask.contains(&b'l')
            && self.sites.last().map_or(-1, CallSite::line) != i64::from(line)
    }

    pub(super) fn counting_callback(&self) -> bool {
        self.busy && self.count != 0
    }
}

impl Lua {
    #[inline]
    pub(super) const fn open_registry(factories: &mut super::TableFactories) {
        use super::Builtin;
        factories[Builtin::Registry.id()] = || {
            let mut table = super::Table::new();
            table.reserve_fields(3);
            for (key, value) in [
                ("_PRELOAD", Value::Table(Builtin::Preload.id())),
                ("_LOADED", Value::Table(Builtin::Loaded.id())),
                ("_IO_output", Value::Userdata(Builtin::Stdout.id())),
            ] {
                table.install_field(key.as_bytes(), value);
            }
            table.install_array([Value::Bool(false), Value::Table(0), Value::Thread(0)]);
            table
        };
    }

    pub(super) fn hook_function(&self, thread: usize) -> Value {
        match self.get_literal(self.registry, b"_HOOKKEY") {
            Value::Table(id) => self.get(id, Value::Thread(thread)),
            _ => Value::Nil,
        }
    }

    pub(super) fn hook(&mut self, event: &str) -> Result<()> {
        let flag = if event == "tail call" {
            b'c'
        } else {
            event.as_bytes()[0]
        };
        if self.debug_state.busy || (event != "count" && !self.debug_state.mask.contains(&flag)) {
            return Ok(());
        }
        #[cfg(feature = "c-host")]
        let external = self.debug_state.hook_token > 0;
        #[cfg(not(feature = "c-host"))]
        let external = false;
        let f = if external {
            Value::Nil
        } else {
            self.hook_function(self.threads.current)
        };
        if external || matches!(f, Value::Function(_) | Value::Native(_)) {
            self.debug_state.busy = true;
            let line = if event == "line" {
                self.debug_state
                    .sites
                    .last()
                    .map(CallSite::line)
                    .filter(|line| *line >= 0)
                    .map_or(Value::Nil, Value::Int)
            } else {
                Value::Nil
            };
            self.debug_state.yieldable_hook = matches!(event, "line" | "count");
            // Register transfers already include the hook table. For
            // instruction events and source calls, keep the suffix apart
            // so ordinary hooks need no source lowering or slot expansion.
            let source = match self.debug_state.stack.last() {
                Some(Value::Function(id))
                    if self.functions.get(*id).is_some_and(Option::is_some)
                        && !self.byte_functions.contains_key(id) =>
                {
                    Some(*id)
                }
                _ => None,
            };
            let instruction = matches!(event, "line" | "count")
                && matches!(
                    self.debug_state.sites.last().map(|s| &s.position),
                    Some(Position::Byte(..))
                );
            let extra = if !external
                && (instruction || source.is_some())
                && let table @ Value::Table(_) = self.get_literal(self.registry, b"_HOOKKEY")
            {
                let mark = self.roots.mark();
                self.debug_state.hook_window = Some(super::locals::HookWindow::new(
                    self.debug_state.stack.len(),
                    if instruction { None } else { source },
                    table,
                    &mut self.roots,
                ));
                Some(mark)
            } else {
                None
            };
            #[cfg(feature = "c-host")]
            let result = if external {
                self.host_hook(self.debug_state.hook_token, event, line)
            } else {
                self.library_name(event.as_bytes()).and_then(|()| {
                    let args = vec![bytes(event), line];
                    self.with_native_call(|vm| vm.call_named(f, args, Some(("?", "hook"))))
                })
            };
            #[cfg(not(feature = "c-host"))]
            let result = self.with_native_call(|vm| {
                vm.call_named(f, vec![bytes(event), line], Some(("?", "hook")))
            });
            if let Some(mark) = extra {
                self.debug_state.hook_window = None;
                self.roots.restore(mark);
            }
            self.debug_state.yieldable_hook = false;
            if result.is_err() {
                self.debug_state.hook_yield = false;
            }
            self.debug_state.busy = false;
            result?;
        }
        Ok(())
    }

    pub(super) fn count_hook(&mut self) -> Result<()> {
        let state = &mut self.debug_state;
        if count_event(&mut state.remaining, state.count, state.busy) {
            self.hook("count")?;
        }
        Ok(())
    }

    pub(super) fn expression_hook(&mut self, line: u32) -> Result<()> {
        if self.debug_state.busy || !self.debug_state.mask.contains(&b'l') {
            return Ok(());
        }
        let previous = self.debug_state.sites.last().map_or(-1, CallSite::line);
        self.debug_state.source_line(line);
        if previous != i64::from(line) {
            self.hook("line")?;
        }
        Ok(())
    }

    pub(super) fn implicit_return_hook(&mut self, env: &super::Env, line: u32) -> Result<()> {
        if self.debug_state.busy || !self.debug_state.hook_enabled {
            return Ok(());
        }
        // The final statement can introduce new locals. Its pre-execution
        // snapshot is stale by the time the implicit return runs.
        if let Some(frame) = self.debug_state.locals.last_mut() {
            frame.source(env);
        }
        let previous = self.debug_state.sites.last().map_or(-1, CallSite::line);
        self.debug_state.source_line(line);
        // The block's statement roots have already been released. A
        // count or line hook can collect before the return transfer.
        let mark = self.roots.mark();
        let owner = env.active_owner(self);
        self.roots.env(env, owner);
        let result = self.count_hook().and_then(|()| {
            if previous != i64::from(line) {
                self.hook("line")?;
            }
            Ok(())
        });
        self.roots.restore(mark);
        result
    }

    pub(super) fn statement_hook(
        &mut self,
        env: &super::Env,
        stmt: &super::Stmt,
        back: bool,
    ) -> Result<()> {
        if self.debug_state.busy || !self.debug_state.hook_enabled {
            return Ok(());
        }
        if let Some(locals) = self.debug_state.locals.last_mut() {
            locals.source(env);
        }
        if self.debug_state.remaining != 1
            && !self.debug_state.mask.contains(&b'l')
            && !self.debug_state.mask.contains(&b'r')
        {
            return self.count_hook();
        }
        let Some(closure) = &env.captured else {
            return self.count_hook();
        };
        if let Some(line) = statement_line(
            &closure.body,
            std::ptr::from_ref(stmt).addr(),
            &mut closure.lines.statements.iter(),
        ) {
            let previous = self.debug_state.sites.last().map_or(-1, CallSite::line);
            self.debug_state.source_line(line);
            // A count hook can replace the mask. A newly enabled line
            // hook starts on the next instruction, as for register code.
            let line_enabled = self.debug_state.mask.contains(&b'l');
            self.count_hook()?;
            if line_enabled && (back || previous != i64::from(line)) {
                // A declaration's initializers run before its names are visible.
                if let super::Stmt::Local(names, _) = stmt
                    && let Some(locals) = self.debug_state.locals.last_mut()
                {
                    use std::{cell::RefCell, rc::Rc};
                    let bindings = Rc::make_mut(&mut locals.bindings);
                    for _ in names {
                        bindings.push((Rc::from("(temporary)"), Rc::new(RefCell::new(Value::Nil))));
                    }
                }
                self.hook("line")?;
                // Those spare slots belonged only to this instruction.
                // During evaluation the actual initializer operands start
                // immediately after the pre-declaration bindings.
                if matches!(stmt, super::Stmt::Local(..))
                    && let Some(locals) = self.debug_state.locals.last_mut()
                {
                    locals.source(env);
                }
            }
        } else {
            self.count_hook()?;
        }
        Ok(())
    }

    pub(super) fn line_hook(
        &mut self,
        f: &std::rc::Rc<super::bytevm::ByteFn>,
        pc: usize,
    ) -> Result<()> {
        // VARARGPREP runs before the source function starts.
        if pc == 0 && f.proto.flags & 3 != 0 {
            return Ok(());
        }
        if self.debug_state.busy {
            return self.count_hook();
        }
        // Count handlers inspect the current instruction, even when line
        // hooks are disabled. Avoid decoding line deltas on count-only runs.
        if !self.debug_state.mask.contains(&b'l') {
            self.debug_state.byte_line(f.clone(), pc);
            return self.count_hook();
        }
        let previous = self.debug_state.sites.last().map_or(-1, CallSite::line);
        let back = matches!(self.debug_state.sites.last().map(|s| &s.position), Some(Position::Byte(_, last)) if pc <= *last);
        self.debug_state.byte_line(f.clone(), pc);
        // Returning from the count hook restores Lua's saved PC to this
        // instruction. With both masks enabled, the line hook follows it
        // even if the previous instruction was on the same source line.
        let counted = self.debug_state.remaining == 1;
        self.count_hook()?;
        let next = self.debug_state.sites.last().map_or(-1, CallSite::line);
        if counted || back || previous != next || pc == usize::from(f.proto.flags & 3 != 0) {
            self.hook("line")?;
        }
        Ok(())
    }

    /// The current native frame is level zero. Hide absolute host directories
    /// in error locations even when the caller supplied an absolute file name.
    pub(super) fn error_location(&self, level: usize) -> Option<Vec<u8>> {
        let index = self
            .debug_state
            .stack
            .len()
            .checked_sub(level.checked_add(1)?)?;
        let line = self.debug_state.sites.get(index)?.line();
        if line <= 0 {
            return None;
        }
        let source: &[u8] = match self.debug_state.stack.get(index)? {
            Value::Nil => self.debug_state.root_source.as_ref()?,
            Value::Function(id) => {
                if let Some(func) = self.byte_functions.get(id) {
                    func.proto.source.as_deref()?
                } else {
                    self.functions.get(*id)?.as_ref()?.lines.source.as_ref()?
                }
            }
            _ => return None,
        };
        if source == b"=?" {
            return None;
        }
        let mut prefix = error_source(source);
        prefix.extend_from_slice(format!(":{line}: ").as_bytes());
        Some(prefix)
    }

    // During call and return events Lua exposes the transferred values as
    // numbered stack slots. Changes made by debug.setlocal affect the call.
    pub(super) fn transfer_hook(&mut self, event: &str, values: &mut Values) -> Result<()> {
        self.transfer_values(event, values).map(|_| ())
    }

    // Report exposure directly. A call hook may uninstall itself while
    // replacing a parameter, so rechecking the mask afterwards is unsound.
    fn transfer_values(&mut self, event: &str, values: &mut Values) -> Result<bool> {
        use std::{cell::RefCell, rc::Rc};
        let returning = event == "return";
        let mut saved_status = None;
        if returning
            && let Some(Value::Native(name @ ("pcall" | "xpcall"))) =
                self.debug_state.stack.last().cloned()
            && let Some(status) = values.first_mut()
        {
            let success = self.debug_state.pop_success(name);
            saved_status = transfer_status(status, success);
        }
        let flag = if returning { b'r' } else { b'c' };
        if self.debug_state.busy || !self.debug_state.mask.contains(&flag) {
            return Ok(false);
        }
        // ldblib's Lua hook dispatcher keeps the registry hook table
        // below its own call. External C hooks do not use this dispatcher.
        let hook_table =
            (self.debug_state.hook_token < 0).then(|| self.get_literal(self.registry, b"_HOOKKEY"));
        let mut vararg_name = None;
        let mut lua = false;
        let mut register_top = None;
        let mut fixed_arguments = false;
        let mut hidden_arguments = false;
        let mut entry_line = None;
        let mut names = Vec::<Rc<str>>::new();
        if let Some(Value::Function(id)) = self.debug_state.stack.last() {
            if let Some(f) = self.byte_functions.get(id) {
                lua = true;
                fixed_arguments = !returning && f.proto.flags & 3 == 0;
                hidden_arguments = !returning && f.proto.flags & 1 != 0;
                register_top = Some(usize::from(f.proto.max_stack));
                if !returning {
                    let pc = usize::from(f.proto.flags & 3 != 0);
                    entry_line = Some(Position::Byte(f.clone(), pc).line());
                    if pc != 0 && f.proto.line_defined != 0 {
                        let name = f
                            .proto
                            .debug
                            .locals
                            .get(usize::from(f.proto.num_params))
                            .and_then(|v| v.name.as_deref())
                            .unwrap_or(b"(temporary)");
                        vararg_name = Some(Rc::<str>::from(String::from_utf8_lossy(name).as_ref()));
                    }
                    for i in 0..usize::from(f.proto.num_params) {
                        let name = f
                            .proto
                            .debug
                            .locals
                            .get(i)
                            .and_then(|v| v.name.as_deref())
                            .unwrap_or(b"(temporary)");
                        names.push(Rc::from(String::from_utf8_lossy(name).as_ref()));
                    }
                }
            } else if let Some(Some(f)) = self.functions.get(*id) {
                lua = true;
                fixed_arguments = !returning && f.variadic.is_none();
                hidden_arguments = !returning
                    && f.variadic
                        .as_ref()
                        .is_some_and(|name| name.is_empty() || f.indexed_only);
                if !returning {
                    entry_line = Some(i64::from(
                        *f.lines.statements.first().unwrap_or(&f.lines.return_line),
                    ));
                    names.extend(f.params.iter().map(|name| Rc::from(name.as_str())));
                    if f.lines.first != 0
                        && let Some(name) = &f.variadic
                    {
                        vararg_name = Some(Rc::from(if name.is_empty() {
                            "(vararg table)"
                        } else {
                            name.as_str()
                        }));
                    }
                }
            }
        }
        let temporary = if lua { "(temporary)" } else { "(C temporary)" };
        let count = if !returning && lua {
            names.len()
        } else {
            values.len()
        };
        let vararg_slot = if let Some(name) = vararg_name {
            let value = if hidden_arguments {
                Value::Nil
            } else {
                let args = values.get(count..).unwrap_or_default().to_vec();
                at(&self.table_lib("table.pack", args)?, 0)
            };
            Some((name, Rc::new(RefCell::new(value))))
        } else {
            None
        };
        let Some(frame) = self.debug_state.locals.last_mut() else {
            return Ok(false);
        };
        // VARARGPREP precedes the call hook. Its negative-index slots
        // already exist even though ntransfer counts only fixed arguments.
        let saved_extra = hidden_arguments.then(|| {
            frame.enter_hidden(count);
            let tail = values.get(count..).unwrap_or_default();
            frame.replace_extra(super::locals::shared_extra(tail.to_vec()))
        });
        let registers = frame.hook_registers();
        frame.materialize();
        let slots = Rc::make_mut(&mut frame.bindings);
        let retained = slots.len();
        // Protected calls preserve slots for the message handler and
        // failed call's status. Transfer indexes are one-based.
        if returning {
            let missing = slots.is_empty();
            let mut append = |v| slots.push((Rc::from(temporary), Rc::new(RefCell::new(v))));
            match self.debug_state.stack.last() {
                Some(Value::Native("pcall" | "xpcall")) => {
                    if let Some(success) = saved_status {
                        append(success);
                        append(at(values, 1));
                    }
                }
                Some(Value::Native("pairs" | "dofile")) if missing => append(Value::Nil),
                _ => {}
            }
        }
        let base = slots.len();
        let prefix = base - retained;
        frame.transfer = (base + 1, count);
        for i in 0..count {
            slots.push((
                names.get(i).cloned().unwrap_or_else(|| Rc::from(temporary)),
                Rc::new(RefCell::new(at(values, i))),
            ));
        }
        if let Some(slot) = &vararg_slot {
            slots.push(slot.clone());
        }
        // A Lua hook protects the entire register window. On entry to
        // fixed-arity calls, explicit surplus arguments also remain visible.
        if let Some(top) = register_top.or(fixed_arguments.then_some(0)) {
            let limit = hook_top(slots.len(), top, values.len(), fixed_arguments);
            for i in slots.len()..limit {
                let value = if fixed_arguments {
                    at(values, i)
                } else {
                    registers
                        .as_ref()
                        .and_then(|r| r.get(i))
                        .map_or(Value::Nil, |cell| cell.borrow().clone())
                };
                slots.push((Rc::from(temporary), Rc::new(RefCell::new(value))));
            }
        }
        // The hook table itself is never part of the transfer. Draining
        // the temporary suffix below discards any replacements.
        if (!lua || register_top.is_some())
            && let Some(table @ Value::Table(_)) = hook_table
        {
            slots.push((Rc::from(temporary), Rc::new(RefCell::new(table))));
        }
        let mark = self.roots.mark();
        frame.root_for_hook(&mut self.roots);
        // A coroutine call hook precedes construction of its register frame.
        // Trailing varargs are not part of the fixed parameter transfer.
        if !returning && values.len() > count {
            self.roots.values(&values[count..]);
        }
        // Call hooks can inspect the entry line. Restore the original
        // position so the subsequent first line event still fires.
        let previous = entry_line.and_then(|line| {
            self.debug_state
                .sites
                .last_mut()
                .map(|p| std::mem::replace(&mut p.position, Position::Line(line)))
        });
        let result = self.hook(event);
        if let (Some(old), Some(p)) = (previous, self.debug_state.sites.last_mut()) {
            p.position = old;
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if returning
            && lua
            && result.is_ok()
            && self.bridge_entry()
            && let Some(regs) = registers
            && let Some(Value::Function(owner)) = self.debug_state.stack.last()
            && let [.., caller, frame] = self.debug_state.locals.as_slice()
        {
            let limit = register_top.unwrap_or(base + count).min(regs.len());
            caller.restore_hook_window(*owner, frame, limit);
        }
        self.roots.restore(mark);
        if let Some(frame) = self.debug_state.locals.last_mut() {
            if values.len() < count {
                values.resize(count, Value::Nil);
            }
            for (value, (_, slot)) in values
                .iter_mut()
                .take(count)
                .zip(Rc::make_mut(&mut frame.bindings).drain(base..))
            {
                *value = slot.borrow().clone();
            }
            if let Some(saved) = saved_extra
                && let Some(extra) = frame.replace_extra(saved)
            {
                for (value, edit) in values.iter_mut().skip(count).zip(extra.borrow().iter()) {
                    value.clone_from(edit);
                }
            }
            if prefix > 0 {
                Rc::make_mut(&mut frame.bindings).truncate(base - prefix);
            }
            frame.transfer = (0, 0);
        }
        if result.is_ok()
            && !hidden_arguments
            && let Some((_, slot)) = vararg_slot
        {
            let value = slot.borrow().clone();
            self.debug_state.hook_vararg = Some((self.debug_state.stack.len(), value));
        }
        result.map(|_| true)
    }

    // A call hook can inspect the resolved callback and replace any
    // receiver before invocation. Resolve raw __call links once before
    // exposing the transfer. A hook can also change the metatable or
    // collect garbage, so retain the selected callback independently.
    fn peer_entry(&mut self, mut target: Value, args: &mut Values) -> Result<(Value, u8)> {
        let mut redirects = 0;
        while !matches!(target, Value::Function(_) | Value::Native(_)) {
            let method = self.call_redirect(&target, &mut redirects)?;
            args.insert(0, target);
            target = method;
            self.roots.value(&target);
        }
        if let Some(frame) = self.debug_state.stack.last_mut() {
            *frame = target.clone();
        }
        if let Some(locals) = self.debug_state.locals.last_mut() {
            locals.redirects = redirects;
        }
        Ok((target, redirects))
    }

    // The return hook sees the stack left by the native, including
    // arguments converted in place by luaL_checklstring.
    fn native_prefix(&mut self, name: &str, args: &[Value]) {
        let n = args.len();
        let mut suffix = None;
        let count = match name {
            "math.floor" | "math.ceil" | "math.modf"
                if matches!(args.first(), Some(Value::Int(_))) =>
            {
                0
            }
            "tonumber" if matches!(args.first(), Some(Value::Int(_) | Value::Float(_))) => 0,
            "next" | "rawget" => 1,
            "table.insert" => n.saturating_sub(1),
            "select" if !matches!(args.first(), Some(Value::Bytes(s)) if s.first() == Some(&b'#')) =>
            {
                let Some(i) = args.first().and_then(|v| integer(v).ok()) else {
                    return;
                };
                super::selector_prefix(i, n).unwrap_or(0)
            }
            "getmetatable" => {
                if let Some(v) = args.first()
                    && self.metamethod(v, "__metatable").is_some()
                {
                    suffix = self.raw_metatable(v).map(Value::Table);
                }
                n
            }
            "type" | "tonumber" | "tostring" | "rawlen" | "rawequal" | "pairs" | "ipairs"
            | "ipairsaux" | "select" | "print" | "table.unpack" | "table.move" | "table.concat"
            | "table.remove" | "string.byte" | "string.char" | "string.len" | "string.reverse"
            | "string.rep" | "string.lower" | "string.upper" | "string.sub" | "string.find"
            | "string.match" | "string.format" | "string.packsize" | "string.unpack"
            | "utf8.len" | "utf8.offset" | "utf8.codepoint" | "utf8.codes"
            | "utf8.codes.strict" | "utf8.codes.lax" | "utf8.char" => n,
            _ if name.starts_with("math.") => n,
            _ => return,
        };
        let retained = args.iter().take(count).enumerate().map(|(i, v)| {
            let string = match i {
                0 => {
                    (name.starts_with("string.") && name != "string.char")
                        || (name.starts_with("utf8.") && name != "utf8.char")
                }
                1 => matches!(
                    name,
                    "string.find" | "string.match" | "string.unpack" | "table.concat"
                ),
                2 => name == "string.rep",
                _ => false,
            };
            if string && matches!(v, Value::Int(_) | Value::Float(_)) {
                Value::bytes(render(v))
            } else {
                v.clone()
            }
        });
        self.debug_state.retain_native(retained.chain(suffix));
    }

    // Keep hook-only peer redirection, prefix retention and string
    // arithmetic temporaries out of the ordinary invocation frame.
    #[inline(never)]
    fn hooked_entry(
        &mut self,
        f: Value,
        mut args: Values,
        caller: super::gc::Mark,
    ) -> Result<Values> {
        let (f, redirects) =
            if !matches!(f, Value::Function(_) | Value::Native(_)) && self.tail_keeps_caller(&f) {
                self.peer_entry(f, &mut args)?
            } else {
                (f, 0)
            };
        let exposed = self.transfer_values("call", &mut args)?;
        if self.debug_state.return_slots()
            && let Value::Native(name) = f
        {
            self.native_prefix(name, &args);
        }
        // The string arithmetic library leaves the original arguments
        // below its result. UNM consumes only the second conversion.
        if !self.debug_state.busy
            && self.debug_state.mask.contains(&b'r')
            && let Value::Native(event) = f
            && event.starts_with("__")
            && let Some(x) = args.first().and_then(crate::stdlib::numeric)
            && args
                .get(1)
                .is_none_or(|v| crate::stdlib::numeric(v).is_some())
            && let Some(frame) = self.debug_state.locals.last_mut()
        {
            use std::{cell::RefCell, rc::Rc};
            let slots = Rc::make_mut(&mut frame.bindings);
            for v in args.iter().cloned().chain((event == "__unm").then_some(x)) {
                slots.push((Rc::from("(C temporary)"), Rc::new(RefCell::new(v))));
            }
        }
        self.dispatch(f, args, !exposed, redirects, caller)
    }

    pub(super) fn debug_call(
        &mut self,
        f: Value,
        args: Values,
        name: Option<(&[u8], &'static str)>,
        retain_failure: bool,
        caller: super::gc::Mark,
    ) -> Result<Values> {
        if self.test_heap.is_some()
            && matches!(f, Value::Function(_))
            && self.debug_state.stack.len() == self.debug_state.stack.capacity()
        {
            self.test_alloc(self.debug_state.stack.capacity().max(4) * size_of::<Value>())?;
        }
        self.debug_state.push(f.clone());
        self.debug_state.set_lexical_name(name);
        let entry = if self.debug_state.hook_enabled {
            self.hooked_entry(f, args, caller)
        } else {
            // Without entry hooks the rooted inputs have not changed.
            match f {
                Value::Native(name) => self.native_at(name, args, Some(&caller)),
                _ => self.dispatch(f, args, true, 0, caller),
            }
        };
        // A native can enable return hooks during the call.
        let result = entry.and_then(|mut v| {
            if !self.debug_state.native_yield && self.debug_state.hook_enabled {
                // Native return values become editable hook cells before
                // any guest code runs. A second snapshot would keep values
                // alive after the hook has overwritten their only slot.
                if !matches!(self.debug_state.stack.last(), Some(Value::Native(_))) {
                    self.roots.values(&v);
                }
                self.transfer_hook("return", &mut v)?;
            }
            Ok(v)
        });
        if let Some(raw) = self.debug_state.argument_bytes.take()
            && let Err(message) = &result
            && self.pending_error.is_none()
            && let Some(prefix) = message.strip_suffix(String::from_utf8_lossy(&raw).as_ref())
        {
            // A file operation may have prepended its source location.
            self.pending_error = Some(Value::bytes([prefix.as_bytes(), raw.as_ref()].concat()));
        }
        // The next recursive error at this depth originates at the
        // innermost throwing frame. Preserve its line before popping it.
        if self.native_depth == super::NATIVE_LIMIT - 1 {
            let previous = self.debug_state.overflow_site.take();
            let location = if result.is_err() && previous.is_none() {
                self.error_location(0).unwrap_or_default()
            } else {
                Vec::new()
            };
            self.debug_state.overflow_site = overflow_site(previous, result.is_ok(), location);
        }
        // A recursive message handler runs before the failed handler's
        // frame is discarded. Its caller owns cleanup of these frames.
        if result.is_err() && retain_failure {
            return result;
        }
        if result.is_err() && self.debug_state.failed.is_some() {
            self.record_failed_call();
        }
        if !self.debug_state.native_yield {
            self.debug_state.pop();
        }
        result
    }

    pub(super) fn debug_position(
        &self,
        function: &str,
        index: usize,
        arg: Option<&Value>,
    ) -> Result<i64> {
        let Some(value) = arg else {
            return Err(self.base_type_error(function, index, "number", None));
        };
        integer(value).map(debug_integer).map_err(|reason| {
            if reason == "integer expected" {
                self.base_type_error(function, index, "number", Some(value))
            } else {
                self.argument_error(function, index, &reason)
            }
        })
    }

    fn debug_upvalue(
        &self,
        name: &str,
        args: &[Value],
        base: usize,
    ) -> Result<Option<DebugUpvalue>> {
        let n = self.debug_position(name, base + 2, args.get(base + 1))?;
        let index = n.wrapping_sub(1) as usize;
        let id = match args.get(base) {
            Some(Value::Function(id)) => *id,
            Some(Value::Native(_)) => return Ok(None),
            other => return Err(self.base_type_error(name, base + 1, "function", other)),
        };
        Ok(self
            .upvalue_at(id, index)
            .map(|(label, slot)| DebugUpvalue {
                function: id,
                index,
                label,
                slot,
            }))
    }

    fn upvalue_at(&self, id: usize, index: usize) -> Option<(Value, Slot)> {
        if let Some(f) = self.byte_functions.get(&id) {
            let name = f
                .proto
                .debug
                .upvalue_names
                .get(index)
                .and_then(Option::as_ref)
                .cloned()
                .unwrap_or_else(|| b"(no name)".to_vec());
            return Some((Value::bytes(name), f.upvalues.get(index)?.clone()));
        }
        if let Some(slots) = self.callback_slots.get(&id) {
            return Some((Value::bytes(vec![]), slots.get(index)?.clone()));
        }
        let f = self.functions.get(id)?.as_ref()?;
        if f.lines.first == 0 && index == 0 {
            return Some((bytes("_ENV"), f.locals.get("_ENV")?.clone()));
        }
        let frame = f.compile_frame().ok()?;
        let name = frame.proto.debug.upvalue_names.get(index)?.as_ref()?;
        Some((
            Value::bytes(name.clone()),
            frame.upvalues.get(index)?.clone(),
        ))
    }

    fn active_lines(&mut self, index: usize) -> Result<Value> {
        let func = if let Some(f) = self.byte_functions.get(&index) {
            f.clone()
        } else if let Some(f) = self.functions[index].as_ref() {
            std::rc::Rc::new(f.compile_frame()?)
        } else {
            return Ok(Value::Nil);
        };
        let table = self.guest_table()?;
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            self.host_new_table(table, 0, 0)?;
        }
        let mut line = i64::from(func.proto.line_defined);
        let mut anchors = func.proto.debug.absolute_lines.iter();
        for (pc, &d) in func.proto.debug.line_deltas.iter().enumerate() {
            if d == i8::MIN {
                let &(at, absolute) = anchors.next().ok_or("missing line anchor")?;
                if at as usize != pc {
                    return Err("invalid line anchor".into());
                }
                line = i64::from(absolute);
            } else {
                line += i64::from(d);
            }
            if pc != 0 || func.proto.flags & 3 == 0 {
                self.checked_set(table, Key::Int(line), Value::Bool(true))?;
            }
        }
        Ok(Value::Table(table))
    }

    fn wide_method(&self, state: &DebugState, index: usize, key: &[u8]) -> bool {
        let Some(parent) = index.checked_sub(1) else {
            return false;
        };
        // Register calls resolve SELF vs GETTABLE from their instruction.
        // A forwarded tail can also occupy the current frame itself.
        if matches!(
            state.sites.get(parent).map(|s| &s.position),
            Some(Position::Byte(..))
        ) || matches!(
            state.sites.get(index).map(|s| &s.position),
            Some(Position::Byte(..) | Position::AliasedTail(..))
        ) && state
            .locals
            .get(index)
            .is_some_and(|frame| frame.redirects != 0)
        {
            return false;
        }
        let caller = match state.stack.get(parent) {
            Some(Value::Function(id)) => self.functions.get(*id).and_then(Option::as_deref),
            Some(Value::Nil) => state.root_chunk.as_deref(),
            _ => None,
        };
        super::diagnostics::uses_field(caller, key)
    }

    fn inspected_name<'a>(
        &self,
        state: &'a DebugState,
        index: usize,
    ) -> Option<(&'a [u8], &'static str)> {
        let (name, kind) = state
            .sites
            .get(index)?
            .name
            .as_ref()
            .map(|(s, k)| (s.as_ref(), *k))
            .or_else(|| {
                state
                    .sites
                    .get(index.checked_sub(1)?)?
                    .position
                    .called_name(state.stack.get(index)?)
            })?;
        let kind = if kind == "method" && self.wide_method(state, index, name) {
            "field"
        } else {
            kind
        };
        // lua_Debug.name is a C string even for binary table keys.
        Some((crate::stdlib::option_name(name), kind))
    }

    fn info(&mut self, thread: Option<usize>, args: &[Value], publish: bool) -> Result<Value> {
        let offset = usize::from(thread.is_some());
        let function = "debug.getinfo";
        // luaL_optstring and the leading '>' check precede lua_getstack.
        // Other invalid options are diagnosed only for an existing frame.
        let converted;
        let options: &[u8] = match args.get(offset + 1) {
            None | Some(Value::Nil) => b"flnSrtu",
            Some(Value::Bytes(v)) => v,
            Some(v @ (Value::Int(_) | Value::Float(_))) => {
                converted = render(v);
                &converted
            }
            value => {
                return Err(self.base_type_error(function, offset + 2, "string", value));
            }
        };
        if options.first() == Some(&b'>') {
            return Err(self.argument_error(function, offset + 2, "invalid option '>'"));
        }
        let extent = info_extent(options);
        let opts = &options[..extent.unwrap_or_default()];
        let mut currentline = -1;
        let mut extraargs = 0;
        let mut tail_call = false;
        let mut transfer = (0, 0);
        let mut name = Value::Nil;
        let mut name_owner = None;
        let mut namewhat = "";
        let mut root_source = None;
        let f = match args.get(offset) {
            Some(target @ (Value::Native(_) | Value::Function(_))) => target.clone(),
            target => {
                let level = self.debug_position(function, offset + 1, target)?;
                let state = if let Some(id) = thread.filter(|id| *id != self.threads.current) {
                    let Some(state) = self.threads.saved_debug(id) else {
                        return Ok(Value::Nil);
                    };
                    state
                } else {
                    &self.debug_state
                };
                let Some(index) = frame_index(state.stack.len(), level) else {
                    return Ok(Value::Nil);
                };
                let f = &state.stack[index];
                // The nil placeholder belongs to the selected thread.
                // It may not have materialized a guest function yet.
                if *f == Value::Nil {
                    root_source = state.root_source.clone();
                }
                if opts.contains(&b'n')
                    && let Some((label, kind)) = self.inspected_name(state, index)
                {
                    let text = std::rc::Rc::new(label.to_vec());
                    if publish
                        && label.len() > crate::chunk::MAX_SHORT_STRING
                        && let Some(parent) = index.checked_sub(1)
                    {
                        let field = matches!(kind, "global" | "method" | "field");
                        name_owner =
                            self.frame_identifier(state, &state.stack[parent], &text, field);
                    }
                    name = Value::Bytes(text);
                    namewhat = kind;
                }
                if let Some(locals) = state.locals.iter().rev().nth(level as usize) {
                    extraargs = i64::from(locals.redirects);
                    tail_call = locals.tail_call;
                    transfer = locals.transfer;
                }
                currentline = state
                    .sites
                    .iter()
                    .rev()
                    .nth(level as usize)
                    .map_or(-1, CallSite::line);
                f.clone()
            }
        };
        if extent.is_none() {
            return Err(self.argument_error(function, offset + 2, "invalid option"));
        }
        // Create a guest handle only when inspection requests the main
        // function. Subsequent inspections reuse the rooted stack entry.
        let f = if f == Value::Nil && (opts.contains(&b'f') || opts.contains(&b'L')) {
            let state = if let Some(id) = thread {
                self.threads.debug_for(id, &mut self.debug_state)
            } else {
                &mut self.debug_state
            };
            if let Some(chunk) = state.root_chunk.clone() {
                let handle = Value::Function(self.guest_function(Some(chunk))?);
                let state = if let Some(id) = thread {
                    self.threads.debug_for(id, &mut self.debug_state)
                } else {
                    &mut self.debug_state
                };
                if let Some(root) = state.stack.first_mut() {
                    *root = handle.clone();
                }
                handle
            } else {
                f
            }
        } else {
            f
        };
        let id = self.guest_table()?;
        let mut what = "C";
        let mut source = bytes("=[C]");
        // lua_getinfo borrows the function's source. The Lua library
        // pushes it with lua_pushlstring, giving long labels a new owner
        // for every table. A bytecode label below already gets copied.
        let source_field = |label: std::rc::Rc<Vec<u8>>| {
            if publish && label.len() > crate::chunk::MAX_SHORT_STRING && opts.contains(&b'S') {
                Value::bytes((*label).clone())
            } else {
                Value::Bytes(label)
            }
        };
        let (mut first, mut last, mut nups, mut params, mut vararg) = (-1, -1, 0, 0, true);
        if f == Value::Nil {
            // Top-level executions have no guest function handle.
            what = "main";
            source = root_source.map(source_field).unwrap_or_else(|| bytes("=?"));
            first = 0;
            last = 0;
            nups = 1;
        } else if let Value::Function(index) = f {
            if let Some(func) = self.byte_functions.get(&index) {
                let p = &func.proto;
                first = i64::from(p.line_defined);
                last = i64::from(p.last_line_defined);
                what = if first == 0 { "main" } else { "Lua" };
                source = p
                    .source
                    .clone()
                    .map(Value::bytes)
                    .unwrap_or_else(|| bytes("=?"));
                nups = p.upvalues.len();
                params = usize::from(p.num_params);
                vararg = p.flags & 3 != 0;
            } else if let Some(slots) = self.callback_slots.get(&index) {
                nups = slots.len();
            } else if let Some(func) = self.functions[index].as_ref() {
                first = i64::from(func.lines.first);
                last = i64::from(func.lines.last);
                what = if first == 0 { "main" } else { "Lua" };
                source = func
                    .lines
                    .source
                    .clone()
                    .map(source_field)
                    .unwrap_or_else(|| bytes("=?"));
                if opts.contains(&b'u') {
                    nups = if first == 0 {
                        1
                    } else {
                        func.compile_frame()?.upvalues.len()
                    };
                }
                params = func.params.len();
                vararg = func.variadic.is_some();
            }
        }
        if opts.contains(&b'L')
            && let Value::Function(index) = f
        {
            // Constructing or growing the line table can collect.
            let mark = self.roots.mark();
            self.roots.value(&Value::Table(id));
            self.roots.value(&f);
            let lines = self.active_lines(index);
            self.roots.restore(mark);
            self.set(id, Key::literal(b"activelines"), lines?);
        }
        if opts.contains(&b'S')
            && let Value::Bytes(label) = &source
        {
            let text = short_source(label);
            let short = if publish {
                Value::Bytes(self.source_labels.short_src(text))
            } else {
                Value::bytes(text)
            };
            self.set(id, Key::literal(b"short_src"), short);
        }
        // The Lua library pushes the name after short_src. A borrowed
        // C descriptor never changes the cache.
        if let Some(owner) = name_owner {
            name = Value::Bytes(self.source_labels.intern(&owner));
        }
        for (flag, key, value) in [
            (b'S', "what", bytes(what)),
            (b'S', "source", source),
            (b'S', "linedefined", Value::Int(first)),
            (b'S', "lastlinedefined", Value::Int(last)),
            (b'f', "func", f),
            (b'u', "nups", Value::Int(nups as i64)),
            (b'u', "nparams", Value::Int(params as i64)),
            (b'u', "isvararg", Value::Bool(vararg)),
            (b'l', "currentline", Value::Int(currentline)),
            (b'r', "ftransfer", Value::Int(transfer.0 as i64)),
            (b'r', "ntransfer", Value::Int(transfer.1 as i64)),
            (b't', "extraargs", Value::Int(extraargs)),
            (b't', "istailcall", Value::Bool(tail_call)),
            (b'n', "name", name),
            (b'n', "namewhat", bytes(namewhat)),
        ] {
            if opts.contains(&flag) {
                self.set(id, Key::bytes(key.as_bytes().to_vec()), value);
            }
        }
        Ok(Value::Table(id))
    }

    fn debug_uservalue(&mut self, name: &str, args: &[Value]) -> Result<Values> {
        let write = name == "debug.setuservalue";
        // Check the optional integer even when the target is not userdata.
        let position = if write { 3 } else { 2 };
        let index = match args.get(position - 1) {
            None | Some(Value::Nil) => 1,
            arg => self.debug_position(name, position, arg)?,
        };
        let Some(&Value::Userdata(id)) = args.first() else {
            if write {
                return Err(self.base_type_error(name, 1, "userdata", args.first()));
            }
            return Ok(vec![Value::Nil]);
        };
        if write && args.len() < 2 {
            return Err(self.argument_error(name, 2, "value expected"));
        }
        if index <= 0 || self.test_user_slots(id).is_none_or(|n| index as usize > n) {
            return Ok(vec![Value::Nil]);
        }
        if write {
            self.set(id, Key::Int(index), args[1].clone());
            Ok(vec![Value::Userdata(id)])
        } else {
            Ok(vec![self.get(id, Value::Int(index)), Value::Bool(true)])
        }
    }

    pub(super) fn debug_library(&mut self, name: &str, args: &[Value]) -> Result<Values> {
        self.debug_query(name, args, true)
    }

    // The C library pushes local and upvalue names via lua_pushstring.
    // Resolve a materialized frame name back to its scanner or decoder
    // owner before selecting the cache row. The source label is separate.
    fn identifier_owner(
        &self,
        args: &[Value],
        label: &std::rc::Rc<Vec<u8>>,
    ) -> Option<std::rc::Rc<Vec<u8>>> {
        let (state, args) = match args {
            [Value::Thread(id), args @ ..] if *id != self.threads.current => {
                (self.threads.saved_debug(*id)?, args)
            }
            [Value::Thread(_), args @ ..] => (&self.debug_state, args),
            _ => (&self.debug_state, args),
        };
        let target = match args.first()? {
            f @ Value::Function(_) => f,
            level => {
                let index = frame_index(state.stack.len(), debug_integer(integer(level).ok()?))?;
                state.stack.get(index)?
            }
        };
        self.frame_identifier(state, target, label, false)
    }

    fn frame_identifier(
        &self,
        state: &DebugState,
        target: &Value,
        label: &std::rc::Rc<Vec<u8>>,
        field: bool,
    ) -> Option<std::rc::Rc<Vec<u8>>> {
        let closure = match target {
            Value::Function(id) => {
                if let Some(f) = self.byte_functions.get(id) {
                    if field {
                        return f.proto.constants.iter().find_map(|c| match c {
                            crate::chunk::Constant::Bytes(key) if key == label => Some(key.clone()),
                            _ => None,
                        });
                    }
                    let source = f
                        .proto
                        .source
                        .as_ref()
                        .is_some_and(|s| s.len() > crate::chunk::MAX_SHORT_STRING);
                    return f
                        .origin
                        .names
                        .iter()
                        .skip(usize::from(source))
                        .find(|s| *s == label)
                        .cloned();
                }
                self.functions.get(*id)?.as_ref()?
            }
            Value::Nil => state.root_chunk.as_ref()?,
            _ => return None,
        };
        closure.identifiers.as_ref()?.get(label).cloned()
    }

    pub(super) fn debug_query(
        &mut self,
        name: &str,
        args: &[Value],
        publish: bool,
    ) -> Result<Values> {
        let mut values = self.debug_entry(name, args, publish).map_err(|message| {
            // luaL_argerror reports the library caller. Propagated
            // error objects and allocator failures retain their identity.
            if self.pending_error.is_some() || message == "not enough memory" {
                message
            } else {
                self.caller_location(message)
            }
        })?;
        if publish
            && matches!(
                name,
                "debug.getlocal" | "debug.setlocal" | "debug.getupvalue" | "debug.setupvalue"
            )
            && let Some(Value::Bytes(label)) = values.first_mut()
            && (label.len() > crate::chunk::MAX_SHORT_STRING || label.contains(&0))
        {
            let owner = self.identifier_owner(args, label);
            *label = self.source_labels.intern(owner.as_ref().unwrap_or(label));
        }
        Ok(values)
    }

    fn debug_entry(&mut self, name: &str, args: &[Value], publish: bool) -> Result<Values> {
        let first = at(args, 0);
        let result = match name {
            "debug.getlocal" | "debug.setlocal" => {
                return self.debug_local(name == "debug.setlocal", args, true);
            }
            "debug.getuservalue" | "debug.setuservalue" => return self.debug_uservalue(name, args),
            "debug.getmetatable" => {
                if args.is_empty() {
                    return Err(self.argument_error(name, 1, "value expected"));
                }
                self.raw_metatable(&first)
                    .map(Value::Table)
                    .unwrap_or(Value::Nil)
            }
            "debug.setmetatable" => {
                let mt = match args.get(1) {
                    Some(Value::Nil) => None,
                    Some(Value::Table(mt)) => Some(*mt),
                    arg => {
                        return Err(self.base_type_error(name, 2, "nil or table", arg));
                    }
                };
                self.set_raw_metatable(&first, mt);
                first
            }
            "debug.getinfo" => match first {
                Value::Thread(id) => self.info(Some(id), args, publish)?,
                _ => self.info(None, args, publish)?,
            },
            "debug.upvalueid" => {
                let Some(up) = self.debug_upvalue(name, args, 0)? else {
                    return Ok(vec![Value::Nil]);
                };
                self.upvalue_ids.get(&up.slot)?
            }
            "debug.upvaluejoin" => {
                let dest = self
                    .debug_upvalue(name, args, 0)?
                    .ok_or_else(|| self.argument_error(name, 2, "invalid upvalue index"))?;
                let src = self
                    .debug_upvalue(name, args, 2)?
                    .ok_or_else(|| self.argument_error(name, 4, "invalid upvalue index"))?;
                for (id, position) in [(dest.function, 1), (src.function, 3)] {
                    if self.callbacks.contains_key(&id) {
                        return Err(self.argument_error(name, position, "Lua function expected"));
                    }
                }
                let slots = if let Some(f) = self.byte_functions.get_mut(&dest.function) {
                    std::rc::Rc::make_mut(f).upvalues[dest.index] = src.slot;
                    f.upvalues.clone()
                } else {
                    let f = self.functions[dest.function]
                        .as_mut()
                        .ok_or("Lua function expected")?;
                    let Value::Bytes(key) = dest.label else {
                        return Err("missing upvalue name".into());
                    };
                    let key = std::str::from_utf8(&key).map_err(|_| "invalid upvalue name")?;
                    let mut slots = f.compile_frame()?.upvalues;
                    let Some(cell) = slots.get_mut(dest.index) else {
                        return Err("invalid upvalue index".into());
                    };
                    *cell = src.slot.clone();
                    std::rc::Rc::make_mut(f).locals.insert(key.into(), src.slot);
                    slots
                };
                self.upvalue_ids.joined.insert(dest.function, slots);
                return Ok(vec![]);
            }
            "debug.getupvalue" | "debug.setupvalue" => {
                let replacement = if name == "debug.setupvalue" {
                    Some(
                        upvalue_replacement(args.len())
                            .ok_or_else(|| self.argument_error(name, 3, "value expected"))?,
                    )
                } else {
                    None
                };
                let Some(up) = self.debug_upvalue(name, args, 0)? else {
                    return Ok(vec![]);
                };
                if let Some(index) = replacement {
                    up.slot.replace(args[index].clone());
                    up.label
                } else {
                    return Ok(vec![up.label, up.slot.borrow().clone()]);
                }
            }
            "debug.getregistry" => Value::Table(self.registry),
            "debug.sethook" | "debug.gethook" => {
                let first = if matches!(args.first(), Some(Value::Thread(_))) {
                    2
                } else {
                    1
                };
                let (id, args) = match args {
                    [Value::Thread(id), rest @ ..] => (*id, rest),
                    _ => (self.threads.current, args),
                };
                if name == "debug.gethook" {
                    let f = self.hook_function(id);
                    let state = self.threads.debug_for(id, &mut self.debug_state);
                    if state.hook_token == 0 {
                        return Ok(vec![Value::Nil]);
                    }
                    #[cfg(feature = "c-host")]
                    let f = if state.hook_token > 0 {
                        bytes("external hook")
                    } else {
                        f
                    };
                    let count = i64::from(state.hook_count);
                    return Ok(vec![f, Value::bytes(state.mask.clone()), Value::Int(count)]);
                }
                let (f, mask, count) = match at(args, 0) {
                    Value::Nil => (Value::Nil, 0, 0),
                    f => {
                        // luaL_checkstring runs before the callback type check.
                        let flags = match args.get(1) {
                            Some(Value::Bytes(mask)) => hook_flags(mask),
                            Some(Value::Int(_) | Value::Float(_)) => 0,
                            Some(other) => {
                                return Err(self.bad_argument(name, first + 1, "string", other));
                            }
                            None => {
                                return Err(self.argument_error(
                                    name,
                                    first + 1,
                                    "string expected, got no value",
                                ));
                            }
                        };
                        if !matches!(f, Value::Native(_) | Value::Function(_)) {
                            return Err(self.bad_argument(name, first, "function", &f));
                        }
                        let count = match args.get(2) {
                            None | Some(Value::Nil) => 0,
                            Some(n) => integer(n).map_err(|reason| {
                                if reason == "integer expected" {
                                    self.bad_argument(name, first + 2, "number", n)
                                } else {
                                    self.argument_error(name, first + 2, &reason)
                                }
                            })? as i32,
                        };
                        (f, flags | if count > 0 { 8 } else { 0 }, count)
                    }
                };
                let hooks = match self.get(self.registry, bytes("_HOOKKEY")) {
                    Value::Table(t) => t,
                    _ => {
                        #[cfg(feature = "c-host")]
                        let t = {
                            self.library_name(b"_HOOKKEY")?;
                            let t = self.library_table(0)?;
                            self.roots.value(&Value::Table(t));
                            self.library_name(b"k")?;
                            t
                        };
                        #[cfg(not(feature = "c-host"))]
                        let t = self.guest_table()?;
                        self.checked_set(t, Key::literal(b"__mode"), bytes("k"))?;
                        self.install_metatable(t, t);
                        self.checked_set(
                            self.registry,
                            Key::literal(b"_HOOKKEY"),
                            Value::Table(t),
                        )?;
                        t
                    }
                };
                self.checked_set(hooks, Key::Thread(id), f)?;
                let state = self.threads.debug_for(id, &mut self.debug_state);
                state.set_host_hook(if mask == 0 { 0 } else { -1 }, mask, count);
                return Ok(vec![]);
            }
            "debug.traceback" => self.traceback(args)?,
            _ => return Err("unknown debug function".into()),
        };
        Ok(vec![result])
    }
}

#[test]
fn inspection_and_hook_reentrancy() -> Result<()> {
    Lua::new().run(
        br#"
        local d = require'debug'
        local t,mt = {},{__metatable='private'}
        assert(d.setmetatable(t,mt)==t and getmetatable(t)=='private' and d.getmetatable(t)==mt)
        local function f(a,b,...) return a+b end
        local i=d.getinfo(f,'ufS')
        assert(i.func==f and i.nparams==2 and i.isvararg and i.what=='Lua')
        local count=0
        local function hook(e) assert(e=='call' or e=='return') count=count+1 end
        d.sethook(hook,'cr')
        assert(d.gethook()==hook)
        f(1,2)
        d.sethook()
        assert(count>2 and d.gethook()==nil)
        local g=load('return x',nil,nil,{x=3})
        assert(d.setupvalue(g,1,{x=42})=='_ENV' and g()==42)
        assert(d.traceback('hello'):match('^hello'))
    "#,
    )?;
    Ok(())
}

#[test]
fn call_lines_match_across_multiline_returns_and_nested_calls() -> Result<()> {
    let source = b"local function probe()\n return [[\nabc\n]], debug.getinfo(1).currentline\nend\nprint(probe())\nlocal function f()\n return debug.getinfo(1)\nend\nprint(f().currentline)\nprint(debug.getinfo\n(1).currentline)\nprint(debug.getinfo(1).currentline)\nlocal function g()\n return debug.getinfo(2).currentline\nend\nprint(g())";
    let mut vm = Lua::new();
    vm.run(source)?;
    let expected = b"abc\n\t4\n8\n12\n13\n17\n";
    assert_eq!(vm.take_output(), expected);
    let proto = crate::codegen::compile_chunk(source, b"=lines")?;
    vm.run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    assert_eq!(vm.take_output(), expected);
    vm.run_bytecode(&crate::chunk::dump(&proto, true)?)?;
    assert_eq!(vm.take_output(), b"abc\n\t-1\n-1\n-1\n-1\n-1\n");
    Ok(())
}

#[test]
fn loaded_chunks_track_mixed_newlines_and_absolute_records() -> Result<()> {
    let mut vm = Lua::new();
    for (literal, line) in [("'a\\z  \n\n\nb'", 4), ("[[\rabc\n\rdef\r\n]]", 4)] {
        let source = format!(
            "local f=assert(load([==[return {literal}, require'debug'.getinfo(1).currentline]==])) local _,n=f() assert(n=={line})"
        );
        vm.run(source.as_bytes())?;
    }
    let source = format!("{}print(debug.getinfo(1).currentline)", "\n".repeat(300));
    let proto = crate::codegen::compile_chunk(source.as_bytes(), b"=long")?;
    vm.run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    assert_eq!(vm.take_output(), b"301\n");
    Ok(())
}

#[test]
fn lexical_upvalues_and_function_ranges_survive_dumping() -> Result<()> {
    let source = br#"local a,b=1,2
local function capture()
    return b,a
end
local function again() return b end
local function separate() local b=42 return function() return b end end
local d=debug.getinfo(capture)
assert(d.linedefined==2 and d.lastlinedefined==4 and d.nups==2)
assert(debug.getupvalue(capture,1)=='b' and debug.getupvalue(capture,2)=='a')
local id=debug.upvalueid(capture,1)
assert(type(id)=='userdata' and id==debug.upvalueid(again,1))
assert(id~=debug.upvalueid(separate(),1))
assert(debug.setupvalue(capture,1,7)=='b' and again()==7)
assert(debug.upvalueid(capture,3)==nil and debug.upvalueid(print,1)==nil)
assert(not pcall(debug.upvaluejoin,capture,0,again,1))
assert(not pcall(debug.upvaluejoin,capture,1,print,1))
debug.upvaluejoin(capture,2,again,1)
assert(debug.upvalueid(capture,2)==id)
assert(debug.setupvalue(again,1,9)=='b')
local x,y=capture()
assert(x==9 and y==9)
local iter=string.gmatch('ab','.')
assert(debug.upvalueid(iter,1) and debug.upvalueid(iter,1)~=debug.upvalueid(iter,2))
local rebuilt=assert(load(string.dump(capture)))
assert(debug.getinfo(rebuilt).linedefined==2)
"#;
    let mut vm = Lua::new();
    vm.run(source)?;
    let proto = crate::codegen::compile_chunk(source, b"=capture")?;
    vm.run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}

#[test]
fn close_only_receives_second_argument_on_error() -> Result<()> {
    let source = br#"
        local seen={}
        local mt={__close=function(...) seen[#seen+1]=select('#',...) end}
        local function f(fail)
            local x <close> = setmetatable({},mt)
            if fail then error('failure') end
        end
        f(false)
        assert(not pcall(f,true))
        assert(seen[1]==1 and seen[2]==2)
    "#;
    let mut vm = Lua::new();
    vm.run(source)?;
    let proto = crate::codegen::compile_chunk(source, b"=close")?;
    vm.run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}

pub(super) fn error_source(source: &[u8]) -> Vec<u8> {
    match source {
        [b'@', path @ ..]
            if path.starts_with(b"/") || path.starts_with(b"\\") || path.get(1) == Some(&b':') =>
        {
            path.rsplit(|b| matches!(b, b'/' | b'\\'))
                .next()
                .unwrap_or_default()
                .to_vec()
        }
        _ => short_source(source),
    }
}

pub(super) fn current_statement_line(env: &super::Env) -> Option<u32> {
    let closure = env.captured.as_ref()?;
    statement_line(
        &closure.body,
        env.statement,
        &mut closure.lines.statements.iter(),
    )
}

pub(super) fn statement_location(env: &super::Env, line: Option<u32>) -> Option<Vec<u8>> {
    let closure = env.captured.as_ref()?;
    let source = closure.lines.source.as_ref()?;
    if source.as_slice() == b"=?" {
        return None;
    }
    let line = line.or_else(|| current_statement_line(env))?;
    let mut prefix = error_source(source);
    prefix.extend_from_slice(format!(":{line}: ").as_bytes());
    Some(prefix)
}

fn short_span(source: &[u8]) -> (usize, usize, bool) {
    let n = source.len();
    if !source.is_empty() && source[0] == b'=' {
        return (1, n.min(60), false);
    }
    if !source.is_empty() && source[0] == b'@' {
        if n > 60 {
            return (n - 56, n, true);
        }
        return (1, n, false);
    }
    let mut end = 0;
    while end < n && end < 45 && source[end] != b'\n' {
        end += 1;
    }
    (0, end, end < n || end == 45)
}

pub(super) fn short_source(source: &[u8]) -> Vec<u8> {
    let (start, end, dots) = short_span(source);
    let text = &source[start..end];
    let mut result = if start != 0 {
        if dots {
            [b"...", text].concat()
        } else {
            text.to_vec()
        }
    } else {
        let mut result = b"[string \"".to_vec();
        result.extend_from_slice(text);
        if dots {
            result.extend_from_slice(b"...");
        }
        result.extend_from_slice(b"\"]");
        result
    };
    // A dumped prototype carries an explicit byte length. An embedded
    // zero ends the C result, after selecting the path suffix or line.
    result.truncate(crate::stdlib::option_name(&result).len());
    result
}

#[test]
fn source_labels_and_active_code_lines() -> Result<()> {
    Lua::new().run(
        br#"
        local info = debug.getinfo
        assert(info(print).short_src == '[C]')
        assert(info(print,'L').activelines==nil)
        assert(info(print,'u\0?').isvararg and not pcall(info,print,'u?\0'))
        local f = load('return function()\n return 42\nend','@fixture.lua')()
        local d = info(f,'SL')
        assert(d.short_src=='fixture.lua' and d.activelines[2])
        assert(info(load('return 1')).short_src=='[string "return 1"]')
        assert(info(load('return 1','=test')).short_src=='test')
        assert(info(load('return 1','@'..('a'):rep(75))).short_src=='...'..('a'):rep(56))
        assert(next(info(load(string.dump(f,true)), 'L').activelines)==nil)
    "#,
    )?;
    Ok(())
}

#[cfg(test)]
#[test]
fn hooks_trace_control_flow_and_preserve_active_frames() -> Result<()> {
    let mut vm = Lua::new();
    vm.run(
        br#"
        local function probe(input,expected)
            local f=assert(load(input))
            local lines={}
            local function trace(event,line)
                assert(event=='line')
                lines[#lines+1]=line
            end
            debug.sethook(trace,'l'); f(); debug.sethook()
            assert(table.concat(lines,',')==expected,table.concat(lines,','))
        end
        probe('local n=0\nwhile n<2 do\nn=n+1\nend', '1,2,3,2,3,2,4')
        probe('local n=0\nrepeat\nn=n+1\nuntil n==2', '1,3,4,3,4')
        probe('for i=1,2 do\nlocal a=i\nend', '1,2,1,2,1,3')
    "#,
    )?;
    Ok(())
}

#[cfg(test)]
#[test]
fn lua_hooks_consume_one_native_level() -> Result<()> {
    let source = br#"
local function count(run)
    local n=0
    local function rec() n=n+1; string.gsub('a','.',rec) end
    local ok,e=pcall(run,rec)
    assert(not ok and tostring(e):find('C stack overflow'))
    return n
end
assert(count(function(rec) rec() end)==197)
assert(count(function(rec)
    local err
    debug.sethook(function()
        debug.sethook()
        local _
        _,err=pcall(rec)
    end,'l')
    local x=1
    debug.sethook()
    error(err,0)
end)==195)
"#;
    Lua::new_command().run(source)?;
    let proto = crate::codegen::compile_chunk(source, b"=hook-depth")?;
    Lua::new_command().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}

#[test]
fn hooks_count_progress_and_disable_without_recursion() -> Result<()> {
    let source = br#"
        local count=0
        local function hook() count=count+1 end
        debug.sethook(hook,'',4)
        count=0
        for i=1,1000 do end
        local seen=count
        local f,m,n=debug.gethook()
        debug.sethook()
        assert(f==hook and m=='' and n==4)
        assert(seen>250 and seen<255,seen)
        assert(debug.gethook()==nil)
        debug.sethook(hook,'',2^24-1)
        assert(select(3,debug.gethook())==2^24-1)
        debug.sethook()
    "#;
    let mut vm = Lua::new();
    vm.run(source)?;
    let proto = crate::codegen::compile_chunk(source, b"=hooks")?;
    vm.run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}

#[cfg(test)]
#[test]
fn multiline_operators_use_their_source_positions_in_both_engines() -> Result<()> {
    let mut vm = Lua::new();
    vm.run(br#"
        local source='local b={1}\na=b[1]'..string.rep('\n',130)..'+'..string.rep('\n',300)..'b[1]\nb=4'
        local f=assert(load(source))
        local function inspect(run)
            local lines={}
            local function trace(e,line) lines[#lines+1]=line end
            debug.sethook(trace,'l'); run(); debug.sethook()
            assert(table.concat(lines,',')=='1,132,432,132,432,433',table.concat(lines,','))
        end
        inspect(f)
        inspect(assert(load(string.dump(f))))
    "#)?;
    Ok(())
}

#[cfg(test)]
#[test]
fn suspended_main_source_is_stable_before_and_after_materialization() -> Result<()> {
    let source = br#"local main=coroutine.running()
local child=assert(load([[
    local main = ...
    local before = debug.getinfo(main, 1, 'S')
    collectgarbage()
    local handle = debug.getinfo(main, 1, 'f').func
    local after = debug.getinfo(handle, 'S')
    print(before.what, before.source, after.source)
]], '=child'))
assert(coroutine.resume(coroutine.create(child), main))
"#;
    let mut vm = Lua::new();
    vm.run_script_named(source, &[], b"=outer")?;
    assert_eq!(vm.take_output(), b"main\t=outer\t=outer\n");
    let p = crate::codegen::compile_chunk(source, b"=outer")?;
    vm.run_bytecode(&crate::chunk::dump(&p, false)?)?;
    assert_eq!(vm.take_output(), b"main\t=outer\t=outer\n");
    Ok(())
}

#[cfg(test)]
#[test]
fn registry_weakly_tracks_threads_and_hook_frames_survive_collection() -> Result<()> {
    let mut vm = Lua::new();
    vm.run(
        br#"
        local reg=debug.getregistry()
        assert(reg[2]==_G and reg[3]==coroutine.running())
        assert(reg._PRELOAD==package.preload and reg._LOADED==package.loaded)
        local calls=0
        local function hook()
            collectgarbage()
            assert(debug.getinfo(1).namewhat=='hook')
            assert(debug.traceback():match('hook'))
            calls=calls+1
        end
        debug.sethook(hook,'l')
        local n=1
        n=n+1
        debug.sethook()
        assert(n==2 and calls==3)
        do
            local th=coroutine.create(function() end)
            debug.sethook(th,hook,'l')
            assert(reg._HOOKKEY[th]==hook)
        end
        collectgarbage()
        assert(getmetatable(reg._HOOKKEY).__mode=='k')
        for key in pairs(reg._HOOKKEY) do assert(type(key)~='thread') end
    "#,
    )?;
    Ok(())
}

#[cfg(test)]
#[test]
fn tail_hooks_replace_the_callers_identity_and_preserve_parent_frames() -> Result<()> {
    let input = br#"
        local events={}
        local function child()
            local frame=debug.getinfo(1,'tf')
            return frame.istailcall,frame.func
        end
        local function bridge() return child() end
        local function trace(event)
            if event=='tail call' then
                local info=debug.getinfo(2,'tf')
                assert(info.istailcall and info.func==child)
            end
            events[#events+1]=event
        end
        debug.sethook(trace,'c')
        local tail,f=bridge()
        debug.sethook()
        assert(tail and f==child)
        assert(events[1]=='call' and events[2]=='tail call')
    "#;
    let mut vm = Lua::new();
    vm.run(input)?;
    let p = crate::codegen::compile_chunk(input, b"=tail")?;
    vm.run_bytecode(&crate::chunk::dump(&p, false)?)?;
    Ok(())
}

#[test]
fn hooks_see_fixed_parameters_and_returned_values() -> Result<()> {
    let input = br#"
        local function f(a,...) return ... end
        local got_call,got_return=false,false
        debug.sethook(function(event)
            local info=debug.getinfo(2,"fr")
            if info.func==f then
                local first=info.ftransfer
                local key,x=debug.getlocal(2,first)
                if event=="call" then
                    got_call=true
                    assert(info.ntransfer==1 and key=="a" and x==10,"call")
                else
                    got_return=true
                    assert(info.ntransfer==2 and x==20,"return")
                end
            end
        end,"cr")
        f(10,20,30)
        debug.sethook()
        assert(got_call and got_return,"events")
        local stripped=load(string.dump(f,true))
        local line=true
        debug.sethook(function(_,n) line=n end,"l")
        stripped(10,20); debug.sethook()
        assert(line==nil,"stripped")
    "#;
    let mut vm = Lua::new();
    vm.run(input)?;
    let p = crate::codegen::compile_chunk(input, b"=transfer")?;
    vm.run_bytecode(&crate::chunk::dump(&p, false)?)?;
    Ok(())
}

#[test]
fn register_hooks_count_paired_branches_as_one_instruction() -> Result<()> {
    let input = br#"
        local function choose(x)
            assert(debug.getlocal(1,-1)==nil)
            if x then return 1 else return 2 end
        end
        local function tally(x)
            local n=0
            debug.sethook(function() n=n+1 end,"",1)
            choose(x,17)
            debug.sethook()
            return n
        end
        assert(tally(false)==tally(true))
    "#;
    let p = crate::codegen::compile_chunk(input, b"=paired")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&p, false)?)?;
    Ok(())
}

#[test]
fn suspended_call_sites_keep_names_with_positions() {
    let mut state = DebugState::default();
    state.push(Value::Native("xpcall"));
    state.source_line(12);
    state.set_call_name(Some(("xpcall", "global")));
    for i in 0..10 {
        state.push(Value::Native("print"));
        state.source_line(90 + i);
        state.set_call_name(Some((&format!("alias{i}"), "local")));
    }
    let saved = state.suspend_failed().unwrap();
    assert_eq!(state.sites.len(), 1);
    assert_eq!(state.sites[0].line(), 12);
    state.push(Value::Native("warn"));
    state.source_line(42);
    state.set_call_name(Some(("handler", "method")));
    state.pop();
    state.restore_failed(saved);
    assert_eq!(state.sites.len(), state.stack.len());
    for i in (0..10).rev() {
        let site = state.sites.last().unwrap();
        assert_eq!(site.line(), 90 + i);
        let (label, kind) = site.name.as_ref().unwrap();
        assert_eq!(label.as_ref(), format!("alias{i}").as_bytes());
        assert_eq!(*kind, "local");
        state.pop();
    }
    assert_eq!(state.sites[0].name.as_ref().unwrap().0.as_ref(), b"xpcall");
}

#[test]
fn empty_frames_share_storage_without_aliasing_writes_or_call_names() {
    use std::rc::Rc;
    let mut state = DebugState::default();
    state.push(Value::Native("string.reverse"));
    state.set_call_name(Some(("reverse", "field")));
    let (name, _) = state.sites[0].name.as_ref().unwrap();
    assert!(matches!(name, Cow::Borrowed(bytes) if *bytes == b"reverse"));
    state.push(Value::Native("print"));
    let alias = String::from("display");
    state.set_call_name(Some((&alias, "method")));
    drop(alias);
    let (label, kind) = state.sites[1].name.as_ref().unwrap();
    assert_eq!(label.as_ref(), b"display");
    assert_eq!(*kind, "method");
    let [first, second] = state.locals.as_mut_slice() else {
        panic!("missing frame")
    };
    assert!(Rc::ptr_eq(&first.bindings, &second.bindings));
    let slot = Rc::new(std::cell::RefCell::new(Value::Int(1)));
    Rc::make_mut(&mut second.bindings).push((Rc::from("x"), slot));
    assert!(first.bindings.is_empty());
    state.pop();
    assert_eq!(
        state.sites[0].name,
        Some((Cow::Borrowed(b"reverse".as_slice()), "field"))
    );
}

#[test]
fn native_entry_keeps_the_frame_and_checks_return_hooks_after_dispatch() -> Result<()> {
    let src = br#"
        local n = 0
        debug.sethook(function(e) if e == "return" then n = n + 1 end end, "r")
        local first = n
        debug.sethook()
        assert(first == 1)
        local hits = 0
        local target = setmetatable({}, {__call = function(_, n) return n + 2 end})
        debug.sethook(function(event)
            if event == "call" and debug.getinfo(2, "f").func == type then
                hits = hits + 1
                debug.sethook()
                collectgarbage()
            end
        end, "cr")
        assert(type(target) == "table" and target(2) == 4 and hits == 1)
        local t = setmetatable({}, {__tostring = function()
            collectgarbage()
            assert(debug.getinfo(2, "f").func == tostring)
            return "alive"
        end})
        assert(tostring(t) == "alive")
    "#;
    Lua::new().run(src)?;
    let p = crate::codegen::compile_chunk(src, b"=native-entry")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&p, false)?)?;
    Ok(())
}

#[test]
fn return_hook_roots_live_locals_and_replacements() -> Result<()> {
    let src = br#"
        local function sample(...)
            local x={label='local'}
            return 2
        end
        local seen=false
        debug.sethook(function()
            if debug.getinfo(2,'f').func ~= sample then return end
            seen=true
            collectgarbage()
            local name,x=debug.getlocal(2,2)
            assert(name=='x' and x.label=='local')
            debug.setlocal(2,2,{label='replacement'})
            debug.setlocal(2,-1,{label='vararg'})
            collectgarbage()
            local _,y=debug.getlocal(2,2)
            local _,z=debug.getlocal(2,-1)
            assert(y.label=='replacement' and z.label=='vararg')
        end,'r')
        assert(sample(0)==2)
        debug.sethook()
        assert(seen)
    "#;
    Lua::new().run(src)?;
    let p = crate::codegen::compile_chunk(src, b"=roots")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&p, false)?)?;
    Ok(())
}

#[test]
fn coroutine_hooks_expose_transferred_slots() -> Result<()> {
    Lua::new().run(
        br#"
        local function sum(a,b)
            coroutine.yield(a)
            return a+b
        end
        local co=coroutine.create(sum)
        local events=0
        debug.sethook(co,function(event)
            local info=debug.getinfo(2,'fr')
            if info.func~=sum then return end
            events=events+1
            local name,value=debug.getlocal(2,info.ftransfer)
            if event=='call' then
                assert(info.ftransfer==1 and info.ntransfer==2)
                assert(name=='a' and value==11)
                debug.setlocal(2,1,12)
            else
                assert(info.ftransfer==3 and info.ntransfer==1)
                assert(name=='(temporary)' and value==34)
            end
        end,'cr')
        local ok,yielded=coroutine.resume(co,11,22)
        assert(ok and yielded==12)
        local done,result=coroutine.resume(co)
        assert(done and result==34 and events==2)
    "#,
    )?;
    Ok(())
}

#[test]
fn coroutine_hooks_cover_protected_native_frames() -> Result<()> {
    let source = br#"
local function work(a)
    local ok,x=pcall(function() return coroutine.yield(a) end)
    local failed,e=xpcall(function() error(10,0) end,function(v)return v+1 end)
    return ok,x,failed,e
end
local co=coroutine.create(work)
local seen={}
debug.sethook(co,function(event)
    local i=debug.getinfo(2,'frl')
    local kind=i.func==pcall and 'p' or i.func==xpcall and 'x'
    if kind then
        local _,v=debug.getlocal(2,i.ftransfer)
        local e=event..kind..i.ftransfer..'/'..i.ntransfer
        if event=='return' then e=e..':'..tostring(v) end
        seen[#seen+1]=e
    elseif i.func==work then
        assert(i.currentline>0)
    end
end,'cr')
local a,b=coroutine.resume(co,7)
assert(a and b==7)
local ok,success,value,status,err=coroutine.resume(co,32)
assert(ok and success and value==32 and not status and err==11)
assert(table.concat(seen,',')=='callp1/1,returnp1/2:true,callx1/2,returnx5/2:false')
    "#;
    Lua::new().run(source)?;
    let p = crate::codegen::compile_chunk(source, b"=hooks")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&p, false)?)?;
    Ok(())
}

#[test]
fn count_only_hooks_observe_the_current_instruction() -> Result<()> {
    let source = br#"
local function worker(n)
    local value=n+1
    value=value+2
    return value
end
local co=coroutine.create(worker)
local previous,events=0,0
debug.sethook(co,function(event)
    local info=debug.getinfo(2,"fl")
    if info.func==worker then
        local line=info.currentline
        assert(line>0)
        if event=='count' and line~=previous then
            previous=line
            events=events+1
        end
    end
end,"cr",1)
local ok,v=coroutine.resume(co,4)
assert(ok and v==7 and events==3)
    "#;
    Lua::new().run(source)?;
    let p = crate::codegen::compile_chunk(source, b"=hooks")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&p, false)?)?;
    Ok(())
}

#[test]
fn count_and_line_hooks_include_only_executed_arithmetic_helpers() -> Result<()> {
    Lua::new().run(
        br#"
local function sum(a,b)
    return a+b
end
local mt=getmetatable("")
local function trace(value)
    local co=coroutine.create(sum)
    local counts,lines,offset=0,0,0
    debug.sethook(co,function(event)
        local i=debug.getinfo(2,'fr')
        if i.func==sum then
            if event=='count' then counts=counts+1 end
            if event=='line' then lines=lines+1 end
        elseif i.func==mt.__add and event=='return' then
            offset=i.ftransfer
        end
    end,'rl',1)
    local ok,result=coroutine.resume(co,value,3)
    assert(ok and result==5 and counts==lines)
    return counts,offset
end
local n=trace(2)
local m,offset=trace("2")
assert(m==n+1 and offset==3)
    "#,
    )?;
    Ok(())
}

#[cfg(test)]
#[test]
fn implicit_return_exposes_final_locals_across_collection() -> Result<()> {
    Lua::new().run(
        br#"
        local function f(a)
            local x = {n=a + 1}
            local y = {n=x.n + 1}
        end
        local function check(fn)
            local hits = 0
            debug.sethook(function(event)
                if event ~= "return" or debug.getinfo(2, "f").func ~= fn then return end
                collectgarbage()
                local nx,x = debug.getlocal(2, 2)
                local ny,y = debug.getlocal(2, 3)
                assert(nx == "x" and x.n == 8)
                assert(ny == "y" and y.n == 9)
                hits = hits + 1
            end, "r")
            fn(7)
            debug.sethook()
            assert(hits == 1)
        end
        check(f)
        check(assert(load(string.dump(f))))
        "#,
    )?;
    Ok(())
}
