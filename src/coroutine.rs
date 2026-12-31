//! Cooperative suspension of register frames. No replay or host threads.
use super::bytevm::{ByteExit, Frame, Step};
use super::gmatch::{SubstitutionFrame, SubstitutionStep};
use super::{DeferredMap, Lua, Rc, Result, Slot, Value, Values, bytes, locals::Bindings};

enum Activation {
    Pairs(PairsSlots),
    Substitution(Box<SubstitutionFrame>),
    Forward,
    Lua(Box<Frame>),
    Api(Box<super::test_api::ApiContinuation>),
    // A host protection boundary belongs to the already active callback.
    // Only a Lua pcall/xpcall owns a separate debug frame.
    Protected(Option<ProtectedHandler>, Option<usize>),
    // A suspended lua_callk keeps its return depth but cannot catch.
    #[cfg(feature = "c-host")]
    Call(usize),
    // A protected error survives a successful, possibly yielding, __close.
    // An error in that handler replaces this one.
    Closing(Value, String),
}

struct PairsSlots(Bindings, bool);

impl Drop for PairsSlots {
    fn drop(&mut self) {
        for (_, slot) in self.0.iter() {
            slot.replace(Value::Nil);
        }
    }
}

type Stack = Vec<Activation>;

enum ProtectedHandler {
    Value(Value),
    #[cfg(feature = "c-host")]
    Slot(super::Slot),
}

impl ProtectedHandler {
    fn trace(&self, mut visit: impl FnMut(&Value)) {
        match self {
            Self::Value(value) => visit(value),
            #[cfg(feature = "c-host")]
            Self::Slot(cell) => visit(&cell.borrow()),
        }
    }

    fn resolve(&self) -> (Value, Option<super::Slot>) {
        match self {
            Self::Value(value) => (value.clone(), None),
            #[cfg(feature = "c-host")]
            Self::Slot(cell) => (cell.borrow().clone(), Some(cell.clone())),
        }
    }

    fn activate(&self, roots: &mut super::gc::Roots) {
        match self {
            Self::Value(value) => roots.value(value),
            #[cfg(feature = "c-host")]
            Self::Slot(cell) => roots.slot(cell),
        }
    }
}

// With a positive level luaB_error retains the original string below
// the concatenated one, even when luaL_where supplies an empty prefix.
#[cfg(feature = "c-host")]
fn base_error_prefix(target: &Value, args: &[Value]) -> Option<Value> {
    let original = match target {
        Value::Native("error") => {
            if let Some(level) = args.get(1)
                && *level != Value::Nil
                && crate::stdlib::integer(level).ok()? as i32 <= 0
            {
                return None;
            }
            args.first()?
        }
        Value::Native("assert") if args.first().is_some_and(|v| !super::truth(v)) => {
            let Some(message) = args.get(1) else {
                return Some(bytes("assertion failed!"));
            };
            message
        }
        _ => return None,
    };
    matches!(original, Value::Bytes(_)).then(|| original.clone())
}

// A fresh host request starts at index zero. Once parked behind an
// API record it has left the native stack, even when it still catches.
fn charged_boundary(index: usize, base: Option<usize>) -> bool {
    index == 0 || base.is_none()
}

pub(super) fn forward_protected_overflow(full: bool, handler: bool, yieldable: bool) -> bool {
    full || (!handler && !yieldable)
}

fn charged_depth(stack: &[Activation]) -> usize {
    let mut i = stack.len();
    let mut count = 0;
    while i != 0 {
        i -= 1;
        let Activation::Protected(_, base) = &stack[i] else {
            continue;
        };
        if charged_boundary(i, *base) {
            count += 1;
        }
    }
    count
}

fn protected_boundary(stack: &[Activation]) -> Option<(usize, Option<usize>)> {
    let mut i = stack.len();
    while i != 0 {
        i -= 1;
        if let Activation::Protected(_, base) = &stack[i] {
            return Some((i, *base));
        }
    }
    None
}

// The failed guest call may be inside a normal CLOSE or RETURN.
// A protected unwind has already left that native invocation.
fn normal_close_depth(stack: &[Activation]) -> usize {
    let mut i = stack.len();
    let mut count = 0;
    while i != 0 {
        i -= 1;
        match &stack[i] {
            Activation::Closing(..) | Activation::Protected(..) => return count,
            Activation::Lua(frame) if frame.normal_close() && !frame.native_dispatch => count += 1,
            _ => {}
        }
    }
    count
}

fn recovery_handler(frame: &Activation, resumed: bool) -> Option<&ProtectedHandler> {
    if resumed {
        return None;
    }
    match frame {
        Activation::Protected(handler, _) => handler.as_ref(),
        _ => None,
    }
}

fn suspend_closer(
    stack: &mut Stack,
    method: Option<Value>,
    value: Value,
    error: Value,
    message: String,
) -> ByteExit {
    stack.push(Activation::Closing(error.clone(), message));
    ByteExit::TailCall(
        method.unwrap_or(Value::Nil),
        super::close_arguments(value, Some(error)),
    )
}

fn resume_closer(
    stack: &mut Stack,
    pending: &mut Option<Value>,
    resumed: &mut bool,
) -> Option<String> {
    if !matches!(stack.last(), Some(Activation::Closing(..))) {
        return None;
    }
    let Activation::Closing(error, message) = stack.pop()? else {
        return None;
    };
    *resumed = true;
    *pending = Some(error);
    Some(message)
}

/// Diagnostics keep an empty allocation for subsequent deep calls. Never
/// retain an activation (and thus never extend a guest object's lifetime).
#[derive(Default)]
pub(super) struct TestFrames {
    spare: Stack,
    active: (usize, usize),
}

impl TestFrames {
    pub(super) fn usage(&self) -> (usize, usize) {
        (self.active.0, self.active.1 + self.spare.capacity())
    }
}

const FRAME_LIMIT: usize = 4096;
const ERROR_RESERVE: usize = 200;

pub(super) const STACK_OVERFLOW: &str = "coroutine stack overflow";

enum Failure {
    Runtime,
    Memory,
    // After lua_resume the API stack owns the ordinary error object.
    // The host can pop it or supply a replacement before either close.
    #[cfg(feature = "c-host")]
    Exposed,
}

enum State {
    New(Value),
    Active,
    Suspended(Stack),
    Failed(Stack, Value, Failure),
    Dead,
}

#[cfg(feature = "c-host")]
#[derive(Default)]
pub(super) struct FailedCallback {
    pub(super) id: usize,
    pub(super) unprotected: usize,
    // These parents stayed in the debug stack across the yield.
    pub(super) resume_prefix: usize,
    base_error_depth: Option<usize>,
    pub(super) failed_calls: Values,
    pub(super) require_frame: Option<Box<Frame>>,
    pub(super) bridge_frames: Vec<Frame>,
    pub(super) require_peer: bool,
    pub(super) deferred: Vec<super::test_api::ApiContinuation>,
}

#[cfg(feature = "c-host")]
impl FailedCallback {
    fn replace_prefix(&mut self, next: (usize, usize)) -> (usize, usize) {
        let saved = (self.unprotected, self.resume_prefix);
        self.unprotected = next.0;
        self.resume_prefix = next.1;
        saved
    }
}

#[derive(Default)]
pub(super) struct Threads {
    pub(super) current: usize,
    pub(super) overflow_handler: Option<usize>,
    debug: DeferredMap<usize, super::debug::DebugState>,
    self_close: Option<usize>,
    pub(super) yield_depth: Option<usize>,
    next: usize,
    states: DeferredMap<usize, State>,
    wrappers: DeferredMap<usize, usize>,
    // Host API slots are separate from the private register frames. xmove
    // and resume transfer only the explicitly exposed suffix.
    test_slots: DeferredMap<usize, Values>,
    // Reentrant lua_callk runs until return, error, or its first yield.
    // At a yield, splice the suspended callee above the C continuation.
    #[cfg(feature = "c-host")]
    peer_callee: Stack,
    // Recovery unwinds to the current lua_resume, even for a pcallk
    // error raised before the first suspension.
    #[cfg(feature = "c-host")]
    pub(super) peer_recovered: bool,
    #[cfg(feature = "c-host")]
    pub(super) peer_resume_depth: usize,
    #[cfg(feature = "c-host")]
    pub(super) peer_failure: Option<FailedCallback>,
    // Slots below a resumed function are hidden while its activation
    // is suspended. They still belong to the coroutine and are GC roots.
    #[cfg(feature = "c-host")]
    peer_prefix: DeferredMap<usize, Values>,
    pub(super) api_request: Option<(Option<Value>, Box<super::test_api::ApiContinuation>)>,
}

impl Threads {
    // Copy the base count, never a partially elapsed period. A disabled
    // hook can retain a nonzero count observable through lua_gethookcount.
    fn inherit_hook(&mut self, id: usize, parent: &super::debug::DebugState) {
        if parent.hook_token != 0 || parent.hook_count != 0 {
            self.debug.entry(id).or_default().set_host_hook(
                parent.hook_token,
                parent.hook_mask,
                parent.hook_count,
            );
        }
    }

    #[cfg(feature = "c-host")]
    pub(super) fn failed_lua(&self, id: usize) -> Option<&Frame> {
        let State::Failed(stack, ..) = self.states.get(&id)? else {
            return None;
        };
        let Activation::Lua(frame) = stack.last()? else {
            return None;
        };
        frame.exposed_error.is_some().then_some(frame.as_ref())
    }

    #[cfg(feature = "c-host")]
    pub(super) fn visible_callback(&self, id: usize) -> bool {
        let stack = match self.states.get(&id) {
            Some(State::Suspended(stack)) if self.peer_prefix.contains_key(&id) => stack,
            Some(State::Failed(stack, ..)) => stack,
            _ => return false,
        };
        matches!(stack.last(), Some(Activation::Api(frame)) if frame.direct)
    }

    // coroutine.yield exposes its results without an API continuation.
    // They can be read or replaced through the debugger, but they own
    // no saved callback close markers.
    #[cfg(feature = "c-host")]
    pub(super) fn visible_yield_slots(&self, id: usize) -> bool {
        self.visible_callback(id)
            || (matches!(self.states.get(&id), Some(State::Suspended(_)))
                && self.peer_prefix.contains_key(&id)
                && matches!(
                    self.debug.get(&id).and_then(|debug| debug.stack.last()),
                    Some(Value::Native("coroutine.yield"))
                ))
    }

    #[cfg(feature = "c-host")]
    pub(super) fn host_parent_slots(
        &mut self,
        id: usize,
        level: usize,
        current_depth: usize,
    ) -> Option<&mut Values> {
        if level == 0 {
            return None;
        }
        let state = self.states.get_mut(&id)?;
        let failed = matches!(state, State::Failed(..));
        match state {
            State::Failed(stack, ..) | State::Suspended(stack) => {
                // A parked call has no extra Lua debug frame. Synchronous
                // failures above it can also leave direct API frames.
                let depth = if self.current == id {
                    current_depth
                } else {
                    self.debug.get(&id)?.stack.len()
                };
                let target = depth.checked_sub(level)?;
                let position = stack.windows(2).position(|pair| {
                    matches!(pair[1], Activation::Protected(_, Some(base)) | Activation::Call(base)
                        if base == target)
                });
                let Some(position) = position else {
                    // Lua helpers can separate two failed C callbacks.
                    // Their debug levels do not count C records alone.
                    #[cfg(target_os = "linux")]
                    if failed
                        && let Some(debug) = self.debug.get(&id)
                        && debug.loader_callers.len() > 1
                    {
                        let row = debug
                            .loader_callers
                            .iter()
                            .find(|row| row.debug_index.checked_add(1) == Some(target))?;
                        return stack
                            .iter_mut()
                            .rev()
                            .filter_map(|activation| match activation {
                                Activation::Api(frame) if frame.direct => Some(frame.peer_values()),
                                _ => None,
                            })
                            .nth(row.api_index);
                    }
                    let level = if let Some((inner, _)) =
                        self.debug.get(&id).and_then(|debug| debug.require_bridge)
                    {
                        if matches!(stack.last(), Some(Activation::Lua(_))) {
                            level
                        } else {
                            level.checked_sub(inner)?.checked_add(1)?
                        }
                    } else {
                        level
                    };
                    if failed
                        && let Some(Activation::Api(frame)) = stack.iter_mut().rev().nth(level)
                        && frame.direct
                    {
                        return Some(frame.peer_values());
                    }
                    return None;
                };
                let Activation::Api(frame) = &mut stack[position] else {
                    return None;
                };
                if frame.shares_peer_prefix() {
                    // The debug frame owns the same cells during
                    // suspension and active execution of the callee.
                    None
                } else {
                    Some(frame.peer_values())
                }
            }
            _ => None,
        }
    }

    #[cfg(feature = "c-host")]
    pub(super) fn direct_frame(
        &mut self,
        id: usize,
    ) -> Option<&mut super::test_api::ApiContinuation> {
        let (State::Suspended(stack) | State::Failed(stack, ..)) = self.states.get_mut(&id)? else {
            return None;
        };
        let Activation::Api(frame) = stack.last_mut()? else {
            return None;
        };
        frame.direct.then_some(frame.as_mut())
    }

    #[cfg(feature = "c-host")]
    fn swap_peer_slots(&mut self, id: usize, slots: &mut Values) {
        if let Some(frame) = self.direct_frame(id) {
            frame.swap_peer_slots(slots);
        }
    }

    #[cfg(feature = "c-host")]
    fn expose_peer_slots(&mut self, id: usize, slots: &mut Values) {
        self.swap_peer_slots(id, slots);
        // The exposed slots are now also the debugger's locals.
        // Stale duplicates would keep overwritten arguments alive.
        if self.visible_callback(id)
            && let Some(locals) = self.debug.get_mut(&id).and_then(|d| d.locals.last_mut())
        {
            locals.bindings = Rc::default();
        }
    }

    // Even with no visible prefix in lua_resume, the body occupies
    // a function position below its arguments until it returns.
    #[cfg(feature = "c-host")]
    pub(super) fn resumed_prefix(&self, id: usize) -> usize {
        match self.peer_prefix.get(&id) {
            Some(row) => row.len() + 1,
            None => 1,
        }
    }

    #[cfg(feature = "c-host")]
    pub(super) fn has_thread(&self, id: usize) -> bool {
        id == 0 || self.states.contains_key(&id)
    }

    pub(super) fn visit_values(&self, mut visit: impl FnMut(&Value)) {
        self.trace(0, &mut visit);
        for &id in self.states.keys() {
            self.trace(id, &mut visit);
        }
    }

    // A direct resume or reset can install a record for thread zero.
    // The main thread already exists even when that record is absent.
    pub(super) fn test_count(&self) -> usize {
        let n = self.states.len();
        if self.states.contains_key(&0) {
            n
        } else {
            n + 1
        }
    }

    pub(super) fn has_thread_records(&self) -> bool {
        !self.states.is_empty()
    }

    pub(super) fn closing_self(&self) -> bool {
        self.self_close == Some(self.current)
    }

    pub(super) fn saved_debug(&self, id: usize) -> Option<&super::debug::DebugState> {
        self.debug.get(&id)
    }

    pub(super) fn debug_for<'a>(
        &'a mut self,
        id: usize,
        current: &'a mut super::debug::DebugState,
    ) -> &'a mut super::debug::DebugState {
        if id == self.current {
            current
        } else {
            self.debug.entry(id).or_default()
        }
    }

    fn enter(
        &mut self,
        id: usize,
        depth: usize,
        state: &mut super::debug::DebugState,
    ) -> (usize, bool) {
        // A plain lua_call can have a nonyieldable caller without an
        // active lua_resume. Record the boundary with the parked frames.
        let blocked = depth != 0 && self.yield_depth != Some(depth);
        let previous = std::mem::replace(&mut state.parked_nonyieldable, blocked);
        (self.switch(id, state), previous)
    }

    fn leave(&mut self, (id, previous): (usize, bool), state: &mut super::debug::DebugState) {
        self.switch(id, state);
        state.parked_nonyieldable = previous;
    }

    fn switch(&mut self, id: usize, state: &mut super::debug::DebugState) -> usize {
        // A host may resume the main thread directly. It already owns
        // the current hooks and any suspended or failed debug frames.
        if self.current == id {
            return id;
        }
        let previous = std::mem::replace(&mut self.current, id);
        let next = self.debug.remove(&id).unwrap_or_default();
        self.debug.insert(previous, std::mem::replace(state, next));
        previous
    }

    #[cfg(feature = "c-host")]
    pub(super) fn host_prefix(&self, id: usize) -> &[Value] {
        self.peer_prefix.get(&id).map_or(&[], Vec::as_slice)
    }

    // A direct yield exposes the editable callback slots. The values
    // below the resumed function and the function itself remain hidden.
    // An unstarted coroutine may still hold its body outside the API row.
    #[cfg(feature = "c-host")]
    pub(super) fn host_step_row(
        &self,
        id: usize,
        mut visit: impl FnMut(&Value),
    ) -> (usize, usize, usize) {
        let prefix = self.host_prefix(id);
        prefix.iter().for_each(&mut visit);
        let mut active = 0;
        match self.states.get(&id) {
            Some(State::New(value)) if !matches!(value, Value::Nil) => {
                visit(value);
                active = 1;
            }
            Some(State::Suspended(stack)) if self.visible_yield_slots(id) => {
                if let Some(debug) = self.debug.get(&id) {
                    // Each nested host call parks its caller immediately
                    // before a call boundary tagged by debug depth.
                    let mut parents = stack
                        .windows(2)
                        .filter_map(|pair| match pair {
                            [
                                Activation::Api(frame),
                                Activation::Protected(_, Some(depth)) | Activation::Call(depth),
                            ] => Some((*depth, frame)),
                            _ => None,
                        })
                        .peekable();
                    for (i, function) in debug.stack.iter().enumerate() {
                        active += 1;
                        // Only the innermost callback exposes its slots
                        // in the editable API row below.
                        if i + 1 == debug.stack.len() {
                            visit(function);
                            break;
                        }
                        if let Some((_, frame)) = parents.next_if(|(depth, _)| *depth == i + 1) {
                            visit(function);
                            active += frame.visit_peer_values(&mut visit);
                        } else if let Some(frame) = debug.locals.get(i) {
                            visit(frame.original_function(function));
                            frame.visit_host_slots(function, |value| {
                                visit(value);
                                active += 1;
                            });
                        } else {
                            visit(function);
                        }
                    }
                }
            }
            _ => {}
        }
        let row = self.test_slots.get(&id).map_or(&[][..], Vec::as_slice);
        row.iter().for_each(visit);
        (prefix.len(), active, row.len())
    }

    pub(super) fn trace(&self, id: usize, mut visit: impl FnMut(&Value)) {
        #[cfg(feature = "c-host")]
        if let Some(values) = self.peer_prefix.get(&id) {
            values.iter().for_each(&mut visit);
        }
        #[cfg(feature = "c-host")]
        if let Some(failure) = &self.peer_failure
            && failure.id == id
        {
            failure.failed_calls.iter().for_each(&mut visit);
            if let Some(frame) = &failure.require_frame {
                frame.trace(&mut visit);
            }
            #[cfg(target_os = "linux")]
            for frame in &failure.bridge_frames {
                frame.trace(&mut visit);
            }
            for frame in &failure.deferred {
                frame.trace(&mut visit);
            }
        }
        if let Some(values) = self.test_slots.get(&id) {
            values.iter().for_each(&mut visit);
        }
        if let Some(debug) = self.debug.get(&id) {
            // A suspended native test closure exposes its argument slots
            // through debug.getlocal and debug.setlocal.
            if let Some(frame) = debug.locals.last() {
                for (_, slot) in frame.bindings.iter() {
                    visit(&slot.borrow());
                }
            }
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            for marker in &debug.require_closers {
                visit(&marker.borrow());
            }
            #[cfg(feature = "c-host")]
            if let Some(base) = debug.require_base
                && let Some(callers) = debug.locals.get(base..debug.locals.len().saturating_sub(1))
            {
                for frame in callers {
                    frame.trace_caller(&mut visit);
                }
            }
            debug.trace_protected(&mut visit);
            for value in &debug.stack {
                visit(value);
            }
        }
        let stack = match self.states.get(&id) {
            Some(State::New(f)) => return visit(f),
            Some(State::Failed(stack, e, _)) => {
                visit(e);
                stack
            }
            Some(State::Suspended(stack)) => stack,
            _ => return,
        };
        for activation in stack {
            match activation {
                Activation::Lua(f) => f.trace(&mut visit),
                Activation::Api(f) => f.trace(&mut visit),
                Activation::Substitution(f) => f.trace(&mut visit),
                Activation::Closing(handler, _) => visit(handler),
                Activation::Protected(Some(handler), _) => handler.trace(&mut visit),
                Activation::Pairs(row) => {
                    for (_, slot) in row.0.iter() {
                        visit(&slot.borrow());
                    }
                }
                Activation::Forward | Activation::Protected(None, _) => {}
                #[cfg(feature = "c-host")]
                Activation::Call(_) => {}
            }
        }
    }

    pub(super) fn retain(&mut self, mut live: impl FnMut(usize) -> bool) {
        self.states.retain(|id, _| live(*id));
        self.debug.retain(|id, _| live(*id));
        self.test_slots.retain(|id, _| live(*id));
        #[cfg(feature = "c-host")]
        self.peer_prefix.retain(|id, _| live(*id));
    }

    pub(super) fn wrapper(&self, id: usize) -> Option<usize> {
        self.wrappers.get(&id).copied()
    }

    pub(super) fn forget_wrapper(&mut self, id: usize) {
        self.wrappers.remove(&id);
    }

    // Lua 5.5 auxstatus also inspects the stack of a thread with LUA_OK.
    // A host can supply or remove its next function, including on main.
    #[cfg(feature = "c-host")]
    fn host_lua_status(&self, id: usize) -> &'static str {
        if id == self.current {
            return "running";
        }
        match self.states.get(&id) {
            Some(State::Suspended(_)) => "suspended",
            Some(State::Failed(..)) => "dead",
            Some(State::Active) => "normal",
            _ if matches!(self.debug.get(&id), Some(d) if !d.stack.is_empty()) => "normal",
            Some(State::New(Value::Nil) | State::Dead) | None => {
                if matches!(self.test_slots.get(&id), Some(slots) if !slots.is_empty()) {
                    "suspended"
                } else {
                    "dead"
                }
            }
            Some(State::New(_)) => "suspended",
        }
    }

    fn is_yieldable(&self, id: usize, depth: usize) -> bool {
        let state = self.states.get(&id);
        // Only a host resume or reset installs a main-thread state.
        // Both clear the original non-yieldable base in Lua 5.5.
        if id == 0 && state.is_none() {
            false
        } else if id == self.current {
            self.yield_depth == Some(depth)
                || (id == 0 && depth == 0 && !matches!(state, Some(State::Active)))
        } else {
            !matches!(self.debug.get(&id), Some(frame) if frame.parked_nonyieldable)
        }
    }

    fn status(&self, id: usize) -> &'static str {
        if id == self.current {
            return "running";
        }
        if id == 0 {
            return "normal";
        }
        match self.states.get(&id) {
            Some(State::New(_) | State::Suspended(_)) => "suspended",
            Some(State::Active) => "normal",
            _ => "dead",
        }
    }
}

enum Stop {
    Yield(Values),
    Return(Values),
}

impl Lua {
    // Keep the failing activation stack alive while running a message
    // handler. Native calls from the handler can use a smaller heap stack.
    // The ordinary frame buffer is restored when protection returns.
    fn with_overflow_stack<T>(&mut self, stack: &Stack, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.test_heap.as_mut().map(|memory| {
            let (top, capacity) = memory.frames.active;
            std::mem::replace(
                &mut memory.frames,
                TestFrames {
                    spare: Stack::with_capacity(ERROR_RESERVE),
                    active: (
                        top + stack.len().saturating_sub(1),
                        capacity + stack.capacity(),
                    ),
                },
            )
        });
        let result = f(self);
        if let Some(frames) = saved {
            self.test_heap_mut().frames = frames;
        }
        result
    }

    // Deep non-tail recursion uses the same heap frames as a coroutine.
    // This entry point cannot suspend across a host or AST boundary.
    pub(super) fn run_deep_call(&mut self, target: Value, args: Values) -> Result<Values> {
        let mut stack = self
            .test_heap
            .as_mut()
            .map(|m| std::mem::take(&mut m.frames.spare))
            .unwrap_or_default();
        let result = match self.run_protected_stack(&mut stack, ByteExit::TailCall(target, args)) {
            Ok(Stop::Return(values)) => {
                if let Some(memory) = &mut self.test_heap
                    && stack.capacity() > memory.frames.spare.capacity()
                {
                    debug_assert!(stack.is_empty());
                    stack.clear();
                    memory.frames.spare = stack;
                }
                return Ok(values);
            }
            Ok(Stop::Yield(_)) => Err("attempt to yield across a non-yieldable boundary".into()),
            Err(message) => Err(message),
        };
        // A nested unprotected loader keeps its Lua frames until reset,
        // including the heap part of a deeply recursive call.
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let park_bridge = self.bridge_entry()
            && !self.threads.closing_self()
            && self.pending_error.is_none()
            && result
                .as_ref()
                .is_err_and(|message| message != STACK_OVERFLOW)
            && !stack.is_empty()
            && stack.iter().all(|activation| {
                matches!(activation, Activation::Lua(f)
                if f.owner.is_some() && !f.normal_close() && f.last_instruction().is_some())
            });
        // The first heap activation already occupies the caller's debug
        // slot. Retain the other Lua positions for the outer xpcall handler.
        if self.debug_state.failed.is_some() {
            // Preserve live Lua cells for a normal xpcall. An overflow
            // uses the existing emergency path and its rendered trace.
            let inspectable = result
                .as_ref()
                .is_err_and(|message| message != STACK_OVERFLOW || self.pending_error.is_some())
                && self.captures_failures()
                && stack
                    .iter()
                    .all(|frame| matches!(frame, Activation::Lua(_)));
            for pair in stack.windows(2).rev() {
                if let [parent, Activation::Lua(frame)] = pair {
                    let caller = match parent {
                        Activation::Lua(parent) => parent.last_instruction(),
                        _ => None,
                    };
                    self.debug_state
                        .record_failed_frame(frame, caller, inspectable);
                }
            }
            if let Some(Activation::Lua(first)) = stack.first()
                && let Some((f, pc)) = first.last_instruction()
            {
                if inspectable && let Some(locals) = self.debug_state.locals.last_mut() {
                    *locals = first.failed_locals(pc);
                }
                self.debug_state.byte_line(f, pc);
            }
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if park_bridge
            && let Some(failure) = &mut self.threads.peer_failure
            && failure.id == self.threads.current
            && failure.deferred.is_empty()
        {
            for activation in stack.into_iter().rev() {
                if let Activation::Lua(mut frame) = activation {
                    frame.park_bridge(&mut self.roots, failure.bridge_frames.is_empty());
                    failure.bridge_frames.push(*frame);
                }
            }
            return result;
        }
        // Explicit base throws keep their own error frame. Preserve
        // the enclosing Lua cells in the same order as direct calls.
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.debug_state.bridge_entry.is_some()
            && self.pending_error.is_some()
            && (self.debug_state.sole_base_throw() || self.debug_state.nested_base_throw())
            && stack
                .iter()
                .all(|entry| matches!(entry, Activation::Lua(frame) if !frame.normal_close()))
        {
            for entry in stack.iter_mut().rev() {
                if let Activation::Lua(frame) = entry {
                    frame.retain_throw_closers(self);
                }
            }
        }
        // run_protected_stack has restored its caller's native depth.
        // Reconstruct only the still active named calls for the handler,
        // after recording the failing frames and before running closers.
        let dispatches = self.sync_dispatches;
        self.sync_dispatches += stack
            .iter()
            .filter(|entry| match entry {
                Activation::Lua(frame) => frame.native_dispatch,
                Activation::Pairs(row) => row.1,
                _ => false,
            })
            .count();
        if let Err(message) = &result
            && message == STACK_OVERFLOW
            && self.pending_error.is_none()
            && self.close_handler.is_some()
        {
            // The handler runs before unwinding the live source callers.
            // Insert the captured heap segment above their debug slots.
            let top = self.debug_state.stack.len();
            let previous = self.debug_state.failed_at.replace(top);
            let handled = self.with_overflow_stack(&stack, |vm| vm.prepare_close_error(message));
            self.debug_state.failed_at = previous;
            if handled && let Some(handler) = &mut self.close_handler {
                handler.transformed = true;
            }
        } else if self.sync_dispatches != dispatches
            && let Err(message) = &result
        {
            let transformed = self.prepare_close_error(message);
            super::record_close_success(&mut self.close_handler, transformed);
        }
        self.sync_dispatches = dispatches;
        stack
            .into_iter()
            .rev()
            .fold(result, |outcome, activation| match activation {
                Activation::Lua(frame) => frame.close(self, outcome),
                Activation::Api(_) => outcome,
                #[cfg(feature = "c-host")]
                Activation::Call(_) => outcome,
                Activation::Substitution(_)
                | Activation::Pairs(_)
                | Activation::Forward
                | Activation::Protected(_, _)
                | Activation::Closing(..) => outcome,
            })
    }

    // The outer native call already has a debug frame. Nested substitutions
    // and their Lua callbacks own separate slots in the same execution loop.
    pub(super) fn run_substitution(&mut self, frame: Box<SubstitutionFrame>) -> Result<Values> {
        let floor = self.native_depth;
        let dispatches = self.sync_dispatches;
        let mut stack = vec![Activation::Substitution(frame)];
        let mut traced = Vec::new();
        self.library_dispatches += 1;
        let result = self.resume_traced(
            &mut stack,
            ByteExit::Return(Vec::new()),
            floor,
            false,
            &mut traced,
            true,
        );
        self.library_dispatches -= 1;
        // The enclosing synchronous xpcall sees the stopped frames and the
        // actual depth at the point that the callback failed.
        if let Err(message) = &result {
            self.sync_dispatches += self.native_depth - floor;
            self.native_depth = floor;
            let transformed = self.prepare_close_error(message);
            super::record_close_success(&mut self.close_handler, transformed);
        }
        self.native_depth = floor;
        self.sync_dispatches = dispatches;
        for _ in traced {
            self.debug_state.pop();
        }
        match result {
            Ok(Stop::Return(values)) => Ok(values),
            Ok(Stop::Yield(_)) => Err("attempt to yield across a C-call boundary".into()),
            Err(message) => {
                self.detach_failed_region(&mut stack, 0);
                let mut outcome = Err(message);
                for activation in stack.into_iter().rev() {
                    match activation {
                        Activation::Lua(frame) => outcome = frame.close(self, outcome),
                        Activation::Substitution(frame) => self.roots.restore(frame.mark()),
                        _ => {}
                    }
                }
                outcome
            }
        }
    }

    fn detach_failed_region(&mut self, stack: &mut Stack, base: usize) {
        let mut changed = false;
        for activation in &mut stack[base..] {
            if let Activation::Lua(frame) = activation {
                changed |= frame.detach_failed_closers();
            }
        }
        if changed {
            self.activate_stack(stack);
        }
    }

    fn activate_stack(&mut self, stack: &mut Stack) {
        for activation in stack {
            match activation {
                Activation::Lua(frame) => frame.activate(self),
                Activation::Api(frame) => frame.activate(&mut self.roots),
                Activation::Substitution(frame) => frame.activate(&mut self.roots),
                Activation::Closing(handler, _) => self.roots.value(handler),
                Activation::Protected(Some(handler), _) => handler.activate(&mut self.roots),
                Activation::Pairs(row) => {
                    for (_, slot) in row.0.iter() {
                        self.roots.slot(slot);
                    }
                }
                Activation::Forward | Activation::Protected(None, _) => {}
                #[cfg(feature = "c-host")]
                Activation::Call(_) => {}
            }
        }
    }

    // Park the native activation before entering the callee. A direct
    // yield has no callee, so resume arguments go to the continuation.
    fn park_api(
        &mut self,
        stack: &mut Stack,
        args: Values,
    ) -> Result<std::result::Result<ByteExit, Stop>> {
        let (callee, continuation) = self
            .threads
            .api_request
            .take()
            .ok_or("missing API continuation")?;
        continuation.activate(&mut self.roots);
        stack.push(Activation::Api(continuation));
        #[cfg(feature = "c-host")]
        if !self.threads.peer_callee.is_empty() {
            let mut callee = std::mem::take(&mut self.threads.peer_callee);
            self.activate_stack(&mut callee);
            stack.append(&mut callee);
        }
        Ok(match callee {
            Some(f) => Ok(ByteExit::TailCall(f, args)),
            None => Err(Stop::Yield(args)),
        })
    }

    // Synchronous heap dispatch reuses its first debug slot. During a
    // return hook publish the intervening Lua callers and put the live
    // return view (including the transfer base) on the returning function.
    fn heap_return_hook(
        &mut self,
        stack: &[Activation],
        frame: &Frame,
        values: &mut Values,
    ) -> Result<()> {
        let Some((owner, (func, pc))) = frame.owner.zip(frame.last_instruction()) else {
            return Ok(());
        };
        if stack.is_empty() || !stack.iter().all(|a| {
            matches!(a, Activation::Lua(f) if f.owner.is_some() && f.last_instruction().is_some())
        }) {
            return Ok(());
        }
        let Some(current) = self.debug_state.locals.last_mut() else {
            return Ok(());
        };
        let returning = std::mem::take(current);
        for (i, activation) in stack.iter().enumerate() {
            let Activation::Lua(parent) = activation else {
                unreachable!()
            };
            if i != 0 {
                self.debug_state
                    .push(Value::Function(parent.owner.unwrap()));
            }
            let (f, pos) = parent.last_instruction().unwrap();
            self.debug_state.byte_line(f, pos);
            *self.debug_state.locals.last_mut().unwrap() = parent.failed_locals(pos);
        }
        self.debug_state.push(Value::Function(owner));
        self.debug_state.byte_line(func, pc);
        *self.debug_state.locals.last_mut().unwrap() = returning;
        let result = self.transfer_hook("return", values);
        for _ in stack {
            self.debug_state.pop();
        }
        result
    }

    // The initial synchronous function already owns a debug slot.
    // Remember later slots through return or recovery even if the hook
    // uninstalls itself, without charging debug slots to suspended calls.
    fn trace_heap_entry(
        &self,
        stack: &[Activation],
        traced: &mut Vec<usize>,
        synchronous_library: bool,
    ) -> bool {
        if self.threads.yield_depth == Some(self.depth + 1) {
            return true;
        }
        if synchronous_library {
            traced.push(stack.len());
            return true;
        }
        if !self.debug_state.hook_enabled
            || self.debug_state.busy
            || !matches!(
                stack.last(),
                Some(
                    Activation::Lua(_)
                        | Activation::Protected(_, None)
                        | Activation::Pairs(_)
                        | Activation::Forward
                )
            )
        {
            return false;
        }
        traced.push(stack.len());
        true
    }

    fn run_stack(
        &mut self,
        stack: &mut Stack,
        mut action: ByteExit,
        resumed_error: &mut bool,
        native_floor: usize,
        traced: &mut Vec<usize>,
        synchronous_library: bool,
    ) -> Result<Stop> {
        let mut redirects = 0;
        let mut tail = false;
        let mut name = None;
        let recovering = self.threads.overflow_handler == Some(self.threads.current);
        // The first heap activation already has a debug slot. Charge the
        // older source frames too, so xpcall consumes exactly one slot
        // regardless of where dispatch switched to the heap.
        let limit = if recovering {
            ERROR_RESERVE
        } else if self.threads.yield_depth == Some(self.depth + 1) {
            FRAME_LIMIT
        } else {
            FRAME_LIMIT.saturating_sub(self.debug_state.stack.len().saturating_sub(1))
        };
        loop {
            if stack.len() > limit
                || (stack.len() == limit
                    && matches!(action, ByteExit::TailCall(Value::Function(_), _)))
            {
                // A second overflow while handling the first exhausts
                // Lua's reserve for error handling on this thread.
                return Err(
                    if self.threads.overflow_handler == Some(self.threads.current) {
                        "error in error handling"
                    } else {
                        STACK_OVERFLOW
                    }
                    .into(),
                );
            }
            match action {
                ByteExit::TailCall(Value::Native("dofile"), mut args) => {
                    if self.trace_heap_entry(stack, traced, synchronous_library) {
                        self.debug_state.push(Value::Native("dofile"));
                        self.transfer_hook("call", &mut args)?;
                    }
                    // This resumable entry skips call_named. Capture a
                    // rejected filename at the current depth instead.
                    #[cfg(feature = "c-host")]
                    let capture = self.threads.peer_failure.is_some()
                        && self.debug_state.require_base.is_none()
                        && protected_boundary(stack).is_none();
                    #[cfg(feature = "c-host")]
                    if capture {
                        self.threads.peer_failure.as_mut().unwrap().base_error_depth =
                            Some(self.depth);
                    }
                    let result = self.dofile_chunk(args);
                    #[cfg(feature = "c-host")]
                    if capture {
                        self.threads.peer_failure.as_mut().unwrap().base_error_depth = None;
                    }
                    let target = result?;
                    stack.push(Activation::Forward);
                    action = ByteExit::TailCall(target, vec![]);
                    continue;
                }
                ByteExit::TailCall(target @ Value::Native("pairs"), mut args)
                    if !args.is_empty() =>
                {
                    let visible = self.trace_heap_entry(stack, traced, synchronous_library);
                    if visible {
                        self.debug_state.push(target.clone());
                        self.transfer_hook("call", &mut args)?;
                    }
                    if !tail
                        && redirects == 0
                        && let Some(Activation::Lua(caller)) = stack.last()
                    {
                        caller.release_arguments(self, &target, &args);
                    }
                    let value = args[0].clone();
                    let method = self.metamethod(&value, "__pairs");
                    let bindings = if visible {
                        self.debug_state.retain_native(args.into_iter());
                        self.debug_state.locals.last().unwrap().bindings.clone()
                    } else {
                        Rc::new(
                            args.into_iter()
                                .map(|value| (Rc::from("(C temporary)"), Slot::new(value.into())))
                                .collect(),
                        )
                    };
                    for (_, slot) in bindings.iter() {
                        self.roots.slot(slot);
                    }
                    let charged = method.is_some();
                    if charged {
                        if super::native_call_full(self.native_depth, self.sync_dispatches) {
                            return Err("C stack overflow".into());
                        }
                        self.native_depth += 1;
                    }
                    stack.push(Activation::Pairs(PairsSlots(bindings, charged)));
                    action = if let Some(method) = method {
                        ByteExit::TailCall(method, vec![value])
                    } else {
                        ByteExit::Return(vec![Value::Native("next"), value, Value::Nil, Value::Nil])
                    };
                    continue;
                }
                ByteExit::TailCall(Value::Native("coroutine.yield"), mut args)
                    if self.library_dispatches == 0
                        || self.threads.yield_depth == Some(self.depth + 1) =>
                {
                    if self.threads.yield_depth == Some(self.depth + 1) {
                        self.roots.values(&args);
                        self.debug_state.push(Value::Native("coroutine.yield"));
                        self.transfer_hook("call", &mut args)?;
                    }
                    return Ok(Stop::Yield(args));
                }
                ByteExit::TailCall(Value::Native(name @ ("pcall" | "xpcall")), mut args)
                    if Self::valid_protection(name, &args) =>
                {
                    if self.trace_heap_entry(stack, traced, synchronous_library) {
                        self.debug_state.push(Value::Native(name));
                        self.transfer_hook("call", &mut args)?;
                        if name == "xpcall" {
                            self.debug_state.retain_native(args.iter().take(2).cloned());
                        }
                    }
                    // A call hook may have replaced the message handler.
                    if name == "xpcall" && !Self::valid_protection(name, &args) {
                        return self
                            .base_argument(name, args, 2, Some("function"))
                            .map(Stop::Return);
                    }
                    // The protected frame retains its own handler. The
                    // callee takes the remaining operands, just as for CALL.
                    if !tail
                        && redirects == 0
                        && let Some(Activation::Lua(caller)) = stack.last()
                    {
                        caller.release_arguments(self, &Value::Native(name), &args);
                    }
                    let mut args = args.into_iter();
                    let target = args.next().ok_or("function expected")?;
                    let handler = if name == "xpcall" { args.next() } else { None };
                    let overflow =
                        super::protected_native_error(self.native_depth, self.sync_dispatches);
                    if let Some(error) = overflow
                        && forward_protected_overflow(
                            stack.len() == limit,
                            handler.is_some(),
                            self.threads.yield_depth == Some(self.depth + 1),
                        )
                    {
                        stack.push(Activation::Forward);
                        action = ByteExit::Return(vec![Value::Bool(false), bytes(error)]);
                        continue;
                    }
                    self.native_depth += 1;
                    if let Some(f) = &handler {
                        self.roots.value(f);
                    }
                    // A full stack cannot push the protected marker. Return
                    // its failure directly instead of overflowing a second
                    // time on the way back from the handler.
                    if stack.len() == limit {
                        let message = if recovering {
                            "error in error handling"
                        } else {
                            STACK_OVERFLOW
                        };
                        let error = match handler {
                            Some(handler) => self.with_overflow_stack(stack, |vm| {
                                vm.apply_handler(handler, message)
                            }),
                            None => bytes(message),
                        };
                        self.native_depth -= 1;
                        let mut values = vec![Value::Bool(false), error];
                        let traced_return = traced.last() == Some(&stack.len());
                        if self.threads.yield_depth == Some(self.depth + 1) || traced_return {
                            self.transfer_hook("return", &mut values)?;
                            self.debug_state.pop();
                            if traced_return {
                                traced.pop();
                            }
                        }
                        action = ByteExit::Return(values);
                        continue;
                    }
                    stack.push(Activation::Protected(
                        handler.map(ProtectedHandler::Value),
                        None,
                    ));
                    if let Some(error) = overflow {
                        // Recovery runs the installed handler. When the
                        // call is yieldable it also restores the resumer's
                        // depth before continuing the coroutine.
                        return Err(error.into());
                    }
                    action = ByteExit::TailCall(target, args.collect());
                    continue;
                }
                ByteExit::TailCall(target @ Value::Native("string.gsub"), mut args)
                    if synchronous_library =>
                {
                    let mark = self.roots.mark();
                    self.roots.values(&args);
                    self.trace_heap_entry(stack, traced, true);
                    self.debug_state.push(target.clone());
                    self.debug_state.set_call_name(name.take());
                    self.transfer_hook("call", &mut args)?;
                    if !tail
                        && redirects == 0
                        && let Some(Activation::Lua(caller)) = stack.last()
                    {
                        caller.release_arguments(self, &target, &args);
                    }
                    self.pattern_arguments("string.gsub", &mut args)?;
                    if self.standalone_substitution(&args) {
                        stack.push(Activation::Substitution(
                            self.substitution_frame(args, Some(mark))?,
                        ));
                        action = ByteExit::Return(Vec::new());
                    } else {
                        let mut values = self.substitute_inline(args, Some(mark))?;
                        self.transfer_hook("return", &mut values)?;
                        self.debug_state.pop();
                        traced.pop();
                        self.roots.restore(mark);
                        self.roots.values(&values);
                        action = ByteExit::Return(values);
                    }
                    continue;
                }
                ByteExit::TailCall(target, mut args)
                    if !matches!(target, Value::Native(_) | Value::Function(_))
                        // Let ordinary dispatch count every implicit receiver
                        // in the callback's own frame for lua_getinfo.
                        && (synchronous_library
                            && self.check_call_chain(&target).is_ok_and(|resolved| {
                                resolved == Value::Native("string.gsub")
                            })
                            || !self.forwarded_native(&target, true)) =>
                {
                    let method = self.call_redirect(&target, &mut redirects);
                    #[cfg(feature = "c-host")]
                    if let Err(message) = &method
                        && stack.is_empty()
                        && self.debug_state.stack.is_empty()
                        && let Some(failure) = &self.threads.peer_failure
                        && failure.id == self.threads.current
                    {
                        // No call frame was entered. Keep the entire base,
                        // including receivers inserted by earlier redirects.
                        let id = failure.id;
                        let mut slots = self.threads.peer_prefix.remove(&id).unwrap_or_default();
                        // A missing handler inserts nothing. An overlong
                        // chain already inserted the final raw handler.
                        slots.extend(self.metamethod(&target, "__call"));
                        slots.push(target);
                        slots.extend(args);
                        // No debug_call ran to restore a binary __name.
                        let error = if let Some(raw) = self.debug_state.operand_bytes(message) {
                            self.diagnostic_value(Value::bytes(raw.into_vec()))
                        } else {
                            self.generated_diagnostic(message)
                        };
                        if !self.host_allocation_error(&error) {
                            slots.push(error.clone());
                        }
                        self.pending_error = Some(error);
                        self.threads.test_slots.insert(id, slots);
                        return Err(message.clone());
                    }
                    let method = method?;
                    args.insert(0, target);
                    action = ByteExit::TailCall(method, args);
                    continue;
                }
                ByteExit::TailCall(target, mut args) => {
                    let f = if let Value::Function(id) = target {
                        if let Some(f) = self.byte_functions.get(&id) {
                            Some(f.clone())
                        } else if let Some(Some(f)) = self.functions.get(id) {
                            Some(Rc::new(f.compile_frame()?))
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    if let Some(f) = f {
                        if self.trace_heap_entry(stack, traced, synchronous_library) {
                            self.debug_state.push(target.clone());
                            self.debug_state.set_call_name(name.take());
                            if let Some(locals) = self.debug_state.locals.last_mut() {
                                locals.redirects = redirects;
                                locals.tail_call = tail;
                            }
                            self.transfer_hook(if tail { "tail call" } else { "call" }, &mut args)?;
                        }
                        // The entry hook is finished. Transfer ownership
                        // before suspension can publish a stale argument.
                        if !tail
                            && redirects == 0
                            && let Some(Activation::Lua(caller)) = stack.last()
                        {
                            caller.release_arguments(self, &target, &args);
                        }
                        let mut frame = Frame::new(f, args)?;
                        if let Value::Function(id) = target {
                            frame.owner = Some(id);
                        }
                        stack.push(Activation::Lua(Box::new(frame)));
                    } else {
                        // A reader catches errors locally. Synchronous library
                        // callbacks must also expose edited native slots to
                        // the nearest handler before the callback unwinds.
                        let reader = matches!(target, Value::Native("load"))
                            && matches!(args.first(), Some(Value::Function(_) | Value::Native(_)));
                        let library = matches!(
                            target,
                            Value::Native(
                                "ipairsaux"
                                    | "math.min"
                                    | "math.max"
                                    | "tostring"
                                    | "table.concat"
                                    | "table.insert"
                                    | "table.move"
                                    | "table.remove"
                                    | "table.sort"
                                    | "table.unpack"
                                    | "string.gsub"
                            )
                        );
                        let saved = if reader || library {
                            stack.iter().rev().find_map(|activation| {
                                let Activation::Protected(handler, base) = activation else {
                                    return None;
                                };
                                let lua = base.is_none()
                                    && (synchronous_library
                                        || self.threads.yield_depth == Some(self.depth + 1));
                                let active = handler.as_ref().map(|handler| {
                                    let (value, slot) = handler.resolve();
                                    let mut active = self.active_handler(value, lua);
                                    if slot.is_some() {
                                        active.slot = slot;
                                    }
                                    active
                                });
                                Some(std::mem::replace(&mut self.close_handler, active))
                            })
                        } else {
                            None
                        };
                        let trace_library = library
                            && saved.is_some()
                            && self.close_handler.is_some()
                            && self.debug_state.failed.is_none();
                        if trace_library {
                            self.debug_state.failed = Some(Vec::new());
                        }
                        // Coroutine frames already have debug slots. The first
                        // non-yieldable activation also occupies a caller slot.
                        let previous_usage = if let Some(memory) = &mut self.test_heap
                            && self.threads.yield_depth != Some(self.depth + 1)
                        {
                            let (depth, capacity) = memory.frames.active;
                            memory.frames.active = (
                                depth + stack.len().saturating_sub(1),
                                capacity + stack.capacity(),
                            );
                            Some((depth, capacity))
                        } else {
                            None
                        };
                        #[cfg(feature = "c-host")]
                        let original = if self.peer.is_some() {
                            base_error_prefix(&target, &args)
                        } else {
                            None
                        };
                        #[cfg(feature = "c-host")]
                        // API-style native errors may leave a partial stack.
                        // Only the unprotected activation publishes it.
                        let capture = matches!(target, Value::Native(_) | Value::Function(_))
                            && self.threads.peer_failure.is_some()
                            && self.debug_state.require_base.is_none()
                            && protected_boundary(stack).is_none();
                        #[cfg(feature = "c-host")]
                        if capture {
                            self.threads.peer_failure.as_mut().unwrap().base_error_depth =
                                Some(self.depth + 1);
                        }
                        #[cfg(feature = "c-host")]
                        let trace_nested = capture
                            && self.threads.yield_depth == Some(self.depth + 1)
                            && self.debug_state.failed.is_none()
                            && self.debug_state.retry_depth.is_none()
                            && (self.host_require_target(&target)
                                || matches!(target, Value::Native("math.min" | "math.max")));
                        #[cfg(feature = "c-host")]
                        if trace_nested {
                            // A loader or an ordering metamethod can throw from
                            // a nested Lua activation. Retain the innermost error
                            // or assert frame, respecting inner protected calls.
                            self.debug_state.require_base = Some(self.debug_state.stack.len());
                            self.debug_state.failed = Some(Vec::new());
                            self.debug_state.retry_depth = Some(self.native_depth);
                        }
                        // Named Lua calls on the heap charge native depth even
                        // though they introduce no protection boundary. Keep
                        // the base throw inspectable across just those calls.
                        #[cfg(all(feature = "c-host", target_os = "linux"))]
                        let bridge_depth = if matches!(target, Value::Native("error" | "assert"))
                            && self.debug_state.bridge_entry.is_some()
                            && let Some(depth) = self.debug_state.retry_depth
                            && depth < self.native_depth
                            && stack.iter().all(|entry| matches!(entry, Activation::Lua(_)))
                            && stack.iter().filter(|entry| {
                                matches!(entry, Activation::Lua(f) if f.native_dispatch)
                            }).count() == self.native_depth - depth
                        {
                            self.debug_state.retry_depth.replace(self.native_depth)
                        } else {
                            None
                        };
                        // An unprotected native entry has not pushed its
                        // own function yet. A continuation below already has.
                        #[cfg(feature = "c-host")]
                        let saved_prefix = if capture
                            && let Value::Function(id) = &target
                            && matches!(self.callbacks.get(id), Some(super::Callback::Peer(h)) if *h > 0)
                            && let Some(failure) = &mut self.threads.peer_failure
                        {
                            let prefix = self.debug_state.stack.len();
                            Some(failure.replace_prefix((prefix, prefix)))
                        } else {
                            None
                        };
                        let result = if !tail
                            && redirects == 0
                            && name.is_none()
                            && matches!(
                                target,
                                Value::Native(
                                    "coroutine.resume"
                                        | "string.gsub"
                                        | "string.format"
                                        | "print"
                                        | "tostring"
                                        | "ipairsaux"
                                        | "math.min"
                                        | "math.max"
                                ) | Value::Function(_)
                            )
                            && let Some(Activation::Lua(caller)) = stack.last()
                            && caller.release_arguments(self, &target, &args)
                        {
                            let outcome = self.invoke_transferred(target.clone(), args);
                            if let Ok(values) = &outcome {
                                self.roots.values(values);
                            }
                            outcome
                        } else {
                            let label = name
                                .take()
                                .map(|(n, k): (&str, &'static str)| (n.as_bytes(), k));
                            let outcome = self.invoke_scoped(target.clone(), args, label, false);
                            if let Ok(values) = &outcome {
                                self.roots.values(values);
                            }
                            outcome
                        };
                        #[cfg(feature = "c-host")]
                        if let Some(saved) = saved_prefix
                            && let Some(failure) = &mut self.threads.peer_failure
                        {
                            failure.replace_prefix(saved);
                        }
                        #[cfg(all(feature = "c-host", target_os = "linux"))]
                        if let Some(depth) = bridge_depth {
                            self.debug_state.retry_depth = Some(depth);
                        }
                        #[cfg(feature = "c-host")]
                        let restored =
                            trace_nested && self.finish_require_trace(result.is_err(), stack);
                        #[cfg(not(feature = "c-host"))]
                        let restored = false;
                        #[cfg(feature = "c-host")]
                        if capture {
                            self.threads.peer_failure.as_mut().unwrap().base_error_depth = None;
                        }
                        if let Some(usage) = previous_usage {
                            self.test_heap_mut().frames.active = usage;
                        }
                        if trace_library {
                            self.debug_state.failed = None;
                        }
                        if let Some(previous) = saved {
                            if library && result.is_err() {
                                *resumed_error =
                                    self.close_handler.as_ref().is_some_and(|h| h.transformed);
                            }
                            self.close_handler = previous;
                        }
                        if std::mem::take(&mut self.debug_state.native_yield) {
                            action = match self.park_api(stack, result?)? {
                                Ok(next) => next,
                                Err(stop) => return Ok(stop),
                            };
                            continue;
                        }
                        if result.is_err()
                            && matches!(target, Value::Native("error"))
                            && self.pending_error.is_some()
                            && let Some(Activation::Lua(frame)) = stack.last()
                        {
                            frame.release_error_argument();
                        }
                        if result.is_err() && self.threads.yield_depth == Some(self.depth + 1) {
                            #[cfg(feature = "c-host")]
                            if (restored || matches!(target, Value::Native("error" | "assert")))
                                && let Some(error) = &self.pending_error
                                && protected_boundary(stack).is_none()
                                && let Some(failure) = &mut self.threads.peer_failure
                                && failure.id == self.threads.current
                                && failure.deferred.is_empty()
                            {
                                // luaB_error leaves the thrown object on its own
                                // stack before lua_resume appends another copy.
                                let original = if restored {
                                    self.debug_state.require_prefix.take()
                                } else {
                                    original
                                };
                                let mut values: Values = original.into_iter().collect();
                                values.push(Self::protected_error(error.clone()));
                                let slots = super::test_stack::ApiStack::new(&[], values)?;
                                failure
                                    .deferred
                                    .push(super::test_api::ApiContinuation::peer(
                                        slots,
                                        vec![],
                                        None,
                                    ));
                            }
                            // Unhandled coroutine errors retain the failing native
                            // frame until coroutine.close releases the stack.
                            if !restored {
                                self.debug_state.push(target);
                            }
                        }
                        action = ByteExit::Return(result?);
                        continue;
                    }
                }
                ByteExit::Return(mut values) => match stack.last_mut() {
                    Some(Activation::Lua(frame)) => {
                        if std::mem::take(&mut frame.native_dispatch)
                            && self.native_depth > native_floor
                        {
                            self.native_depth -= 1;
                        }
                        self.collector.charge_result(&values);
                        frame.accept(values)?;
                    }
                    Some(Activation::Substitution(frame)) => {
                        if std::mem::take(&mut frame.charged) {
                            self.sync_dispatches -= 1;
                            frame.accept(self, super::at(&values, 0))?;
                        }
                        action = match frame.advance(self)? {
                            SubstitutionStep::Call(target, args, event) => {
                                if super::native_call_full(self.native_depth, self.sync_dispatches)
                                {
                                    return Err("C stack overflow".into());
                                }
                                self.sync_dispatches += 1;
                                frame.charged = true;
                                name = event.map(|event| (event, "metamethod"));
                                redirects = 0;
                                tail = false;
                                ByteExit::TailCall(target, args)
                            }
                            SubstitutionStep::Return(mut values) => {
                                let mark = frame.mark();
                                if traced.last() == Some(&(stack.len() - 1)) {
                                    self.transfer_hook("return", &mut values)?;
                                    self.debug_state.pop();
                                    traced.pop();
                                }
                                stack.pop();
                                self.roots.restore(mark);
                                self.roots.values(&values);
                                ByteExit::Return(values)
                            }
                        };
                        continue;
                    }
                    Some(Activation::Api(_)) => {
                        let Some(Activation::Api(continuation)) = stack.pop() else {
                            return Err("missing API frame".into());
                        };
                        #[cfg(feature = "c-host")]
                        let saved_prefix = if let Some(failure) = &mut self.threads.peer_failure
                            && protected_boundary(stack).is_none()
                        {
                            let prefix = self.debug_state.stack.len().saturating_sub(1);
                            Some(failure.replace_prefix((prefix, prefix)))
                        } else {
                            None
                        };
                        let out = self.guarded(|vm| {
                            continuation.prepare_resume(&mut vm.roots, &values);
                            continuation.resume(vm, values)
                        });
                        #[cfg(feature = "c-host")]
                        if let Some(saved) = saved_prefix
                            && let Some(failure) = &mut self.threads.peer_failure
                        {
                            failure.replace_prefix(saved);
                        }
                        let mut out = out?;
                        if std::mem::take(&mut self.debug_state.native_yield) {
                            action = match self.park_api(stack, out)? {
                                Ok(next) => next,
                                Err(stop) => return Ok(stop),
                            };
                            continue;
                        }
                        self.transfer_hook("return", &mut out)?;
                        self.debug_state.pop();
                        action = ByteExit::Return(out);
                        continue;
                    }
                    #[cfg(feature = "c-host")]
                    Some(Activation::Call(_)) => {
                        stack.pop();
                        values.insert(0, Value::Bool(true));
                        action = ByteExit::Return(values);
                        continue;
                    }
                    Some(
                        Activation::Pairs(_) | Activation::Forward | Activation::Protected(_, _),
                    ) => {
                        let _pairs = match stack.pop() {
                            Some(Activation::Pairs(row)) => {
                                if row.1 && self.native_depth > native_floor {
                                    self.native_depth -= 1;
                                }
                                values.resize(4, Value::Nil);
                                Some(row)
                            }
                            Some(Activation::Protected(_, base)) => {
                                if self.native_depth > native_floor
                                    && charged_boundary(stack.len(), base)
                                {
                                    self.native_depth -= 1;
                                }
                                values.insert(0, Value::Bool(true));
                                if base.is_some() {
                                    action = ByteExit::Return(values);
                                    continue;
                                }
                                None
                            }
                            _ => None,
                        };
                        let traced_return = traced.last() == Some(&stack.len());
                        if self.threads.yield_depth == Some(self.depth + 1) || traced_return {
                            self.transfer_hook("return", &mut values)?;
                            self.debug_state.pop();
                            if traced_return {
                                traced.pop();
                            }
                        }
                        action = ByteExit::Return(values);
                        continue;
                    }
                    Some(Activation::Closing(..)) => {
                        let message = resume_closer(stack, &mut self.pending_error, resumed_error)
                            .ok_or("missing close continuation")?;
                        return Err(message);
                    }
                    None => return Ok(Stop::Return(values)),
                },
            }
            redirects = 0;
            tail = false;
            let Some(Activation::Lua(frame)) = stack.last_mut() else {
                return Err("missing coroutine frame".into());
            };
            action = match self.step_frame(frame)? {
                Step::HookYield => return Ok(Stop::Yield(vec![])),
                Step::Call(target, args, call_name) => {
                    // Lua enters metamethods and generic iterators through
                    // luaD_call. Ordinary CALL (including __call redirects)
                    // continues in the interpreter without that native level.
                    if call_name.is_some() {
                        if super::native_call_full(self.native_depth, self.sync_dispatches) {
                            if let Some((f, pc)) = frame.last_instruction() {
                                self.debug_state.byte_line(f, pc);
                            }
                            let mut site = self.error_location(0);
                            if site.is_none()
                                && frame
                                    .last_instruction()
                                    .is_some_and(|(f, _)| f.proto.source.is_none())
                            {
                                site = Some(b"?:?: ".to_vec());
                            }
                            return Err(self.operand_error(site, "C stack overflow".into(), None));
                        }
                        self.native_depth += 1;
                        frame.native_dispatch = true;
                    }
                    name = call_name;
                    ByteExit::TailCall(target, args)
                }
                Step::End(mut exit) => {
                    let Some(Activation::Lua(frame)) = stack.pop() else {
                        return Err("missing coroutine frame".into());
                    };
                    tail = matches!(exit, ByteExit::TailCall(Value::Function(_), _));
                    if self.threads.yield_depth == Some(self.depth + 1) {
                        if let ByteExit::Return(values) = &mut exit {
                            self.transfer_hook("return", values)?;
                        }
                        self.debug_state.pop();
                    }
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    if matches!(exit, ByteExit::Return(_))
                        && self.bridge_entry()
                        && let Some(owner) = frame.owner
                    {
                        if let Some(Activation::Lua(parent)) = stack.last()
                            && let Some((_, pc)) = parent.last_instruction()
                        {
                            frame.restore_caller(owner, &parent.failed_locals(pc));
                        } else if stack.is_empty()
                            && self.threads.yield_depth != Some(self.depth + 1)
                            && let [.., caller, _] = self.debug_state.locals.as_slice()
                        {
                            frame.restore_caller(owner, caller);
                        }
                    }
                    if traced.last() == Some(&stack.len()) {
                        if let ByteExit::Return(values) = &mut exit {
                            self.transfer_hook("return", values)?;
                        }
                        self.debug_state.pop();
                        traced.pop();
                    } else if self.debug_state.return_slots()
                        && self.threads.yield_depth != Some(self.depth + 1)
                        && let ByteExit::Return(values) = &mut exit
                    {
                        self.heap_return_hook(stack, &frame, values)?;
                    }
                    frame.close(self, Ok(exit))?
                }
            };
        }
    }

    fn run_protected_stack(&mut self, stack: &mut Stack, action: ByteExit) -> Result<Stop> {
        // A fresh synchronous entry includes the host protection record.
        // Only this native invocation pays for it.
        let outer = self.native_depth;
        self.native_depth += charged_depth(stack);
        let result = self.resume_protected(stack, action, outer, false);
        self.native_depth = outer;
        result
    }

    fn resume_protected(
        &mut self,
        stack: &mut Stack,
        action: ByteExit,
        native_floor: usize,
        coroutine_resume: bool,
    ) -> Result<Stop> {
        // Preserve traced callers across inner pcall recovery. Unwind
        // only the slots owned by this synchronous dispatch at exit.
        let mut traced = Vec::new();
        let result = self.resume_traced(
            stack,
            action,
            native_floor,
            coroutine_resume,
            &mut traced,
            false,
        );
        for _ in traced {
            self.debug_state.pop();
        }
        result
    }

    fn resume_traced(
        &mut self,
        stack: &mut Stack,
        mut action: ByteExit,
        native_floor: usize,
        coroutine_resume: bool,
        traced: &mut Vec<usize>,
        synchronous_library: bool,
    ) -> Result<Stop> {
        'resume: loop {
            let mut resumed_error = false;
            let mut message = match self.run_stack(
                stack,
                action,
                &mut resumed_error,
                native_floor,
                traced,
                synchronous_library,
            ) {
                Ok(stop) => return Ok(stop),
                Err(msg) => msg,
            };
            // Closing the running thread bypasses pcall recovery points.
            if self.threads.closing_self() {
                return Err(message);
            }
            let Some((index, base)) = protected_boundary(stack) else {
                return Err(message);
            };
            // xpcall inspects the failing frames before unwinding. A
            // successful __close resumes an already transformed error.
            #[cfg(feature = "c-host")]
            let resumed_error = resumed_error
                || self
                    .pending_error
                    .as_ref()
                    .is_some_and(|e| self.host_allocation_error(e));
            if let Some(handler) = recovery_handler(&stack[index], resumed_error) {
                // API protection has no Lua xpcall frame of its own.
                let (handler, slot) = handler.resolve();
                let slot = slot.or_else(|| {
                    if base.is_none()
                        && (synchronous_library || self.threads.yield_depth == Some(self.depth + 1))
                    {
                        self.debug_state.handler_slot()
                    } else {
                        None
                    }
                });
                let outer = self.native_depth;
                if !coroutine_resume {
                    self.native_depth += normal_close_depth(stack);
                }
                self.pending_error = Some(if synchronous_library {
                    self.with_dispatch_depth(|vm| vm.retry_handler(handler, slot, &message))
                } else {
                    self.retry_handler(handler, slot, &message)
                });
                self.native_depth = outer;
            }
            // lua_resume catches the throw outside the native calls. The
            // message handler saw the failing depth, while recovery runs
            // from the resumer's saved level, even without an earlier yield.
            if coroutine_resume {
                self.native_depth = native_floor;
                for entry in stack.iter_mut() {
                    if let Activation::Pairs(row) = entry {
                        row.1 = false;
                    }
                }
            } else {
                for entry in &mut stack[index + 1..] {
                    if let Activation::Substitution(frame) = entry
                        && std::mem::take(&mut frame.charged)
                    {
                        self.sync_dispatches -= 1;
                    }
                    let charged = match entry {
                        Activation::Lua(frame) => std::mem::take(&mut frame.native_dispatch),
                        Activation::Pairs(row) => std::mem::take(&mut row.1),
                        _ => false,
                    };
                    if charged && self.native_depth > native_floor {
                        self.native_depth -= 1;
                    }
                }
            }
            // Keep the register frames for pending closers, but remove
            // failed activations from the debugger before entering __close.
            while traced.last().is_some_and(|slot| *slot > index) {
                traced.pop();
                self.debug_state.pop();
            }
            if let Some(depth) = base {
                while self.debug_state.stack.len() > depth {
                    self.debug_state.pop()
                }
            } else if self.threads.yield_depth == Some(self.depth + 1) {
                drop(self.debug_state.suspend_failed());
            }
            self.detach_failed_region(stack, index + 1);
            while stack.len() > index + 1 {
                if let Some(Activation::Lua(frame)) = stack.last_mut()
                    && let Some(value) = frame.next_closer()
                {
                    // A deleted method still attempts a call. Dispatch
                    // nil through __call or raise a fresh protected error.
                    let method = self.metamethod(&value, "__close");
                    let error = self.take_protected_error(&message);
                    self.roots.value(&error);
                    if coroutine_resume {
                        self.native_depth += 1;
                    }
                    action = suspend_closer(stack, method, value, error, message);
                    continue 'resume;
                }
                if matches!(stack.last(), Some(Activation::Api(_))) {
                    if let Some(Activation::Api(frame)) = stack.pop() {
                        message = frame
                            .unwind(self, Err(message))
                            .err()
                            .ok_or("missing coroutine error")?;
                    }
                    continue;
                }
                match stack.pop() {
                    Some(Activation::Lua(frame)) => {
                        message = frame
                            .close::<()>(self, Err(message))
                            .err()
                            .ok_or("missing coroutine error")?;
                    }
                    Some(Activation::Substitution(frame)) => self.roots.restore(frame.mark()),
                    _ => {}
                }
            }
            let error = self.take_protected_error(&message);
            // The protected region has ended, but pcall's return hook is
            // still observable. An error there belongs to the outer caller.
            if base.is_some() {
                stack.pop();
            } else {
                stack[index] = Activation::Forward;
            }
            if self.native_depth > native_floor && charged_boundary(index, base) {
                self.native_depth -= 1;
            }
            #[cfg(feature = "c-host")]
            if self.debug_state.require_base.is_some()
                && self.debug_state.retry_depth == Some(self.native_depth)
                && let Some(trace) = &mut self.debug_state.failed
            {
                // A loader's inner pcall recovered. Its frames cannot
                // belong to a later failure of the enclosing require.
                trace.clear();
            }
            action = ByteExit::Return(vec![Value::Bool(false), error]);
        }
    }

    fn resume_thread(&mut self, id: usize, args: Values) -> std::result::Result<Values, Value> {
        #[cfg(feature = "c-host")]
        if self.peer.is_some() {
            return match self.threads.host_lua_status(id) {
                "suspended" => self.resume_from_lua(id, args),
                "dead" => Err(bytes("cannot resume dead coroutine")),
                _ => Err(bytes("cannot resume non-suspended coroutine")),
            };
        }
        self.resume_target(id, args, false)
    }

    fn resume_target(
        &mut self,
        id: usize,
        args: Values,
        remote_main: bool,
    ) -> std::result::Result<Values, Value> {
        self.with_dispatch_depth(|vm| vm.resume_with_depth(id, args, remote_main))
    }

    fn resume_with_depth(
        &mut self,
        id: usize,
        args: Values,
        remote_main: bool,
    ) -> std::result::Result<Values, Value> {
        if (id == 0 && !remote_main) || matches!(self.threads.states.get(&id), Some(State::Active))
        {
            return Err(bytes("cannot resume non-suspended coroutine"));
        }
        if !remote_main && self.threads.status(id) != "suspended" {
            return Err(bytes("cannot resume dead coroutine"));
        }
        let (mut stack, mut action) = match self.threads.states.insert(id, State::Active) {
            Some(State::New(target)) => (Vec::new(), ByteExit::TailCall(target, args)),
            Some(State::Suspended(stack)) => (stack, ByteExit::Return(args)),
            _ => return Err(bytes("invalid coroutine state")),
        };
        let caller = self.threads.enter(id, self.depth, &mut self.debug_state);
        let mark = self.roots.mark();
        self.roots.value(&Value::Thread(id));
        self.activate_stack(&mut stack);
        let depth = self.threads.yield_depth.replace(self.depth + 1);
        // Hook yields have no native activation to return from. Resume the
        // interrupted instruction without consuming any values as results.
        let hook = matches!(stack.last(), Some(Activation::Lua(frame)) if frame.paused_hook())
            || matches!(stack.last(),Some(Activation::Api(frame)) if frame.direct);
        let start = if let ByteExit::Return(values) = &mut action
            && !hook
        {
            let result = self.transfer_hook("return", values);
            self.debug_state.pop();
            result
        } else {
            Ok(())
        };
        #[cfg(feature = "c-host")]
        let saved = self.peer.as_ref().map(|_| {
            self.threads.peer_failure.replace(FailedCallback {
                id,
                ..FailedCallback::default()
            })
        });
        // lua_resume enters one native level even on the remote main state.
        let outer_depth = self.native_depth;
        self.native_depth += 1;
        #[cfg(feature = "c-host")]
        let parent = (
            std::mem::take(&mut self.threads.peer_recovered),
            std::mem::replace(&mut self.threads.peer_resume_depth, self.native_depth),
        );
        // A yield has unwound the native calls of all parked handlers.
        // They still catch errors, but only new calls above this floor
        // can add or remove a native level during this resume.
        let native_floor = self.native_depth;
        let mut outcome =
            start.and_then(|()| self.resume_protected(&mut stack, action, native_floor, true));
        #[cfg(feature = "c-host")]
        {
            (self.threads.peer_recovered, self.threads.peer_resume_depth) = parent;
        }
        self.native_depth = outer_depth;
        for entry in &mut stack {
            if let Activation::Pairs(row) = entry {
                row.1 = false;
            }
        }
        #[cfg(feature = "c-host")]
        if let Some(saved) = saved {
            let mut frame = std::mem::replace(&mut self.threads.peer_failure, saved).unwrap();
            if let Err(message) = &mut outcome {
                // Only the innermost failed callback exposes its stack.
                // Self-close has reset the thread to its base instead.
                let mut slots = if stack.is_empty() {
                    self.threads.test_slots.remove(&id).unwrap_or_default()
                } else {
                    Vec::new()
                };
                #[cfg(target_os = "linux")]
                if let Some(leaf) = frame.bridge_frames.first()
                    && let Some(caller) = frame.deferred.first_mut()
                {
                    // The C caller forwarded the leaf's diagnostic. Expose
                    // the real Lua register row and remove that duplicate.
                    let error = caller.peer_values().pop();
                    slots = leaf.bridge_error_slots(error.as_ref());
                    slots.extend(error);
                }
                if !self.threads.closing_self()
                    && frame.bridge_frames.is_empty()
                    && let Some(inner) = frame.deferred.first_mut()
                {
                    inner.swap_peer_slots(&mut slots);
                    if matches!(self.pending_error, Some(Value::Nil))
                        && let Some(top) = slots.last_mut()
                    {
                        // luaG_errormsg substitutes only after the handler.
                        // A failed substitution leaves the original nil.
                        let replacement = self.generated_diagnostic("<no error object>");
                        *top = if self.host_allocation_error(&replacement) {
                            Value::Nil
                        } else {
                            replacement.clone()
                        };
                        self.pending_error = Some(replacement);
                    }
                    // The outer callback remains in the debug stack.
                    // Native call boundaries popped the failed callees.
                    for function in frame.failed_calls.into_iter().rev() {
                        self.debug_state.push(function);
                    }
                } else if !self.threads.closing_self()
                    && frame.bridge_frames.is_empty()
                    && self.pending_error.is_none()
                    && let Some(Activation::Lua(inner)) = stack.last_mut()
                    && let Some(registers) = inner.host_error_slots(&mut self.debug_state, message)
                {
                    slots = registers;
                    let error = self.generated_diagnostic(message);
                    if !self.host_allocation_error(&error) {
                        slots.push(error.clone());
                    }
                    self.pending_error = Some(error);
                }
                // C callbacks exited innermost first. Rebuild their stack
                // order so finish_close passes each error to the next slot.
                for pending in frame.deferred.into_iter().rev() {
                    pending.trace(|v| self.roots.value(v));
                    stack.push(Activation::Api(Box::new(pending)));
                }
                #[cfg(target_os = "linux")]
                for leaf in frame.bridge_frames.into_iter().rev() {
                    stack.push(Activation::Lua(Box::new(leaf)));
                }
                self.threads.test_slots.insert(id, slots);
            }
        }
        let closing_self = self.threads.closing_self();
        if closing_self {
            self.pending_error = None;
            self.threads.yield_depth = None;
            outcome = self
                .finish_close(std::mem::take(&mut stack), Ok(()))
                .map(|()| Stop::Return(Vec::new()));
            // The initiating C callback has already unwound. Shrink
            // its backing stack here even if a closer raised an error.
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if let Err(message) = self.host_reset_stack(id)
                && outcome.is_ok()
            {
                outcome = Err(message);
            }
            // Reset discards the caller prefix after its close methods run.
            #[cfg(feature = "c-host")]
            self.threads.peer_prefix.remove(&id);
        }
        self.threads.yield_depth = depth;
        self.roots.restore(mark);
        self.threads.leave(caller, &mut self.debug_state);
        let (state, result) = match outcome {
            Ok(Stop::Yield(values)) => {
                // Ordinary coroutine yields need no continuation scan.
                if self.test_heap.is_some() {
                    for activation in &mut stack {
                        if let Activation::Api(frame) = activation {
                            frame.suspended = true;
                        }
                    }
                }
                (State::Suspended(stack), Ok(values))
            }
            Ok(Stop::Return(values)) => (State::Dead, Ok(values)),
            Err(msg) => {
                let memory_error = self.pending_error.is_none() && msg == "not enough memory";
                let error = self.take_protected_error(&msg);
                #[cfg(feature = "c-host")]
                if closing_self && self.peer.is_some() {
                    // Reset leaves the close error at the base before
                    // lua_resume pushes its own error result.
                    self.threads.test_slots.insert(id, vec![error.clone()]);
                }
                #[cfg(feature = "c-host")]
                let memory_error = memory_error || self.host_allocation_error(&error);
                let kind = if memory_error {
                    Failure::Memory
                } else {
                    Failure::Runtime
                };
                (State::Failed(stack, error.clone(), kind), Err(error))
            }
        };
        self.threads.states.insert(id, state);
        result
    }

    fn finish_close(&mut self, mut stack: Stack, mut outcome: Result<()>) -> Result<()> {
        self.detach_failed_region(&mut stack, 0);
        self.threads.self_close = None;
        // Release interrupted call records before any close method
        // enters C. Stack capacity changes only after cleanup.
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        self.host_reset_frames()?;
        #[cfg(feature = "c-host")]
        let base = self.take_base_closers();
        // Reset discards the suspended call chain before running any
        // cleanup. The activated stack still roots the resources.
        while !self.debug_state.stack.is_empty() {
            self.debug_state.pop();
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let mut markers = std::mem::take(&mut self.debug_state.require_closers);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let boundary = self
            .debug_state
            .require_close_depth
            .take()
            .unwrap_or(stack.len());
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        for marker in &markers {
            self.roots.slot(marker);
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let initial_prefix = markers.len();
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if let Some((_, count)) = self.debug_state.require_bridge.take() {
            // The nested Lua scope sits above the C caller's own slots.
            let inner = markers.drain(..count).rev().collect();
            outcome = self.unwind(inner, outcome);
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let mut callers = std::mem::take(&mut self.debug_state.loader_callers)
            .into_iter()
            .peekable();
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let mut api_index = 0;
        // Visit every boundary, including zero after the last pop.
        // A pending require buffer may need closing on an empty stack.
        for _ in 0..=stack.len() {
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if !markers.is_empty() && stack.len() == boundary {
                // Capture encounters nested buffers innermost first,
                // while unwind consumes its input from the opposite end.
                markers.reverse();
                outcome = self.unwind(std::mem::take(&mut markers), outcome);
            }
            let Some(activation) = stack.pop() else {
                break;
            };
            if let Activation::Api(frame) = activation {
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if frame.direct {
                    if callers.peek().is_some_and(|row| row.api_index == api_index) {
                        let prefix = callers.next().unwrap().close_prefix;
                        let already_closed = initial_prefix - markers.len();
                        let count = prefix.saturating_sub(already_closed).min(markers.len());
                        if count > 0 {
                            outcome = self.unwind(markers.drain(..count).rev().collect(), outcome);
                        }
                    }
                    api_index += 1;
                }
                outcome = frame.close(self, outcome);
            } else if let Activation::Lua(frame) = activation {
                outcome = frame.close(self, outcome);
                if self.threads.closing_self() {
                    self.threads.self_close = None;
                    self.pending_error = None;
                    outcome = Ok(());
                }
            }
        }
        #[cfg(feature = "c-host")]
        if !base.is_empty() {
            outcome = self.unwind(base, outcome);
        }
        outcome
    }

    fn close_thread(&mut self, id: usize) -> Result<Option<Value>> {
        #[cfg(feature = "c-host")]
        if self.peer.is_some() && id != self.threads.current {
            if self.threads.host_lua_status(id) == "normal" {
                return Err("cannot close a normal coroutine".into());
            }
            let exposed = matches!(
                self.threads.states.get(&id),
                Some(State::Failed(_, _, Failure::Exposed))
            );
            if (exposed || self.threads.visible_callback(id))
                && let Some(mut slots) = self.threads.test_slots.remove(&id)
            {
                if exposed {
                    if let Some(frame) = self.threads.failed_lua(id) {
                        let _ = frame.load_error_slots(&mut slots);
                    }
                    let _ = self.close_error(id, &slots);
                }
                self.threads.swap_peer_slots(id, &mut slots);
            }
            let result = self.close_target(id, id == 0, false)?;
            #[cfg(target_os = "linux")]
            self.host_reset_stack(id)?;
            self.threads.test_slots.remove(&id);
            return Ok(result);
        }
        self.close_target(id, false, false)
    }

    fn close_target(
        &mut self,
        id: usize,
        remote_main: bool,
        shutdown: bool,
    ) -> Result<Option<Value>> {
        if !remote_main && id == self.threads.current {
            if id == 0 {
                return Err("cannot close main thread".into());
            }
            self.threads.self_close = Some(id);
            return Err("coroutine closed itself".into());
        }
        if !remote_main && id == 0 {
            return Err("cannot close a normal coroutine".into());
        }
        if matches!(self.threads.states.get(&id), Some(State::Active)) {
            return Err(format!(
                "cannot close a {} coroutine",
                self.threads.status(id)
            ));
        }
        let (mut stack, outcome) = match self.threads.states.insert(id, State::Active) {
            Some(State::Suspended(stack)) => (stack, Ok(())),
            // lua_close starts with LUA_OK even for an errored main thread.
            Some(State::Failed(stack, _, _)) if shutdown => (stack, Ok(())),
            Some(State::Failed(stack, error, _)) => {
                self.pending_error = Some(error);
                (stack, Err("coroutine failed".to_owned()))
            }
            _ => (Vec::new(), Ok(())),
        };
        let caller = self.threads.enter(id, self.depth, &mut self.debug_state);
        let mark = self.roots.mark();
        self.roots.value(&Value::Thread(id));
        self.activate_stack(&mut stack);
        let depth = self.threads.yield_depth.take();
        let outcome = self.finish_close(stack, outcome);
        self.threads.yield_depth = depth;
        self.roots.restore(mark);
        self.threads.leave(caller, &mut self.debug_state);
        self.threads.states.insert(id, State::Dead);
        #[cfg(feature = "c-host")]
        if self.threads.peer_prefix.remove(&id).is_some() {
            self.threads.test_slots.remove(&id);
        }
        Ok(outcome.err().map(|msg| self.take_protected_error(&msg)))
    }

    pub(super) fn api_thread(
        &mut self,
        s: &mut super::test_stack::ApiStack,
        command: &str,
    ) -> Result<()> {
        let id = |s: &mut super::test_stack::ApiStack, allow_zero: bool| {
            let i = s.index()?;
            match s.get(i) {
                Value::Thread(id) => Ok(Some(id)),
                _ if allow_zero && i == 0 => Ok(None),
                _ => Err(String::from("thread expected")),
            }
        };
        if command == "newthread" {
            self.test_alloc(size_of::<State>())?;
            self.threads.next = self.threads.next.checked_add(1).ok_or("too many threads")?;
            let id = self.threads.next;
            self.threads.states.insert(id, State::New(Value::Nil));
            self.threads.inherit_hook(id, &self.debug_state);
            self.roots.value(&Value::Thread(id));
            s.values.push(Value::Thread(id));
            return Ok(());
        }
        if command == "xmove" {
            let from = id(s, true)?;
            let to = id(s, true)?;
            let n = usize::try_from(s.number()?).map_err(|_| "negative count")?;
            if from == to {
                return Ok(());
            }
            let source = if let Some(id) = from {
                self.threads.test_slots.entry(id).or_default()
            } else {
                &mut s.values
            };
            let at = if n == 0 {
                0
            } else {
                source.len().checked_sub(n).ok_or("stack underflow")?
            };
            let tail = source.split_off(at);
            self.roots.values(&tail);
            let dest = if let Some(id) = to {
                self.threads.test_slots.entry(id).or_default()
            } else {
                &mut s.values
            };
            if dest.len().saturating_add(tail.len()) > 68000 {
                return Err("stack overflow".into());
            }
            dest.extend(tail);
            return Ok(());
        }
        let target = id(s, false)?.ok_or("thread expected")?;
        if command == "isyieldable" {
            let mut result =
                self.coroutine("coroutine.isyieldable", vec![Value::Thread(target)])?;
            s.values.append(&mut result);
            return Ok(());
        }
        let nargs = usize::try_from(s.number()?).map_err(|_| "negative count")?;
        let same = target == self.threads.current;
        // A separate test state has no active Rust/Lua caller. Its main
        // thread may be driven through lua_resume like an ordinary thread.
        let remote_main = same && target == 0 && self.depth == 0;
        let mut slots = if same {
            std::mem::take(&mut s.values)
        } else {
            self.threads.test_slots.remove(&target).unwrap_or_default()
        };
        let at = slots.len().checked_sub(nargs).ok_or("stack underflow")?;
        let args = slots.split_off(at);
        self.roots.values(&slots);
        if (!same || remote_main)
            && matches!(
                self.threads.states.get(&target),
                None | Some(State::New(Value::Nil) | State::Dead)
            )
            && let Some(body) = slots.pop()
        {
            self.threads.states.insert(target, State::New(body));
        }
        let result = self.resume_target(target, args, remote_main);
        let yielded = matches!(self.threads.states.get(&target), Some(State::Suspended(_)));
        if remote_main {
            if yielded {
                self.threads
                    .test_slots
                    .insert(target, std::mem::take(&mut slots));
            } else if let Some(saved) = self.threads.test_slots.remove(&target) {
                slots = saved;
            }
        }
        match result {
            Ok(out) => {
                s.status = if yielded { "YIELD" } else { "OK" }.into();
                self.roots.values(&out);
                slots.extend(out);
            }
            Err(err) => {
                s.status = "ERRRUN".into();
                slots.push(err);
            }
        }
        if same {
            s.values = slots
        } else {
            self.threads.test_slots.insert(target, slots);
        }
        Ok(())
    }

    pub(super) fn test_resume(&mut self, args: Values) -> Result<Values> {
        let Some(&Value::Thread(id)) = args.first() else {
            return Err("coroutine expected".into());
        };
        Ok(match self.resume_thread(id, Vec::new()) {
            Ok(_) => vec![Value::Bool(true)],
            // coresume in ltests.c inserts false below the caller's last
            // argument. The error remains on the failed thread.
            Err(_) => vec![
                Value::Bool(false),
                args.last().cloned().unwrap_or(Value::Nil),
            ],
        })
    }

    // auxresume moves the arguments off the parent. The child call
    // or return hook roots its transfer slots, then Frame::new or
    // Frame::accept installs them before executing another instruction.
    // The adapter parks the independent C caller frame in
    // host_coroutine_caller. A Lua caller moves its operands even when
    // a peer is connected. C entries do not supply a transfer mark.
    pub(super) fn transfer_resume(&mut self, id: usize, caller: super::gc::Mark) {
        let direct = match self.threads.states.get(&id) {
            Some(State::New(Value::Function(f))) => {
                self.byte_functions.contains_key(f)
                    || self.functions.get(*f).is_some_and(Option::is_some)
            }
            Some(State::Suspended(stack)) => {
                matches!(stack.last(), Some(Activation::Lua(frame)) if !frame.paused_hook())
            }
            _ => false,
        };
        if direct {
            self.roots.restore(caller);
            self.roots.value(&Value::Thread(id));
        }
    }

    fn library_resume(
        &mut self,
        id: usize,
        args: Values,
        _wrapped: Option<&[super::Slot]>,
    ) -> std::result::Result<Values, Value> {
        #[cfg(feature = "c-host")]
        if self.peer.is_some() {
            // auxresume has already moved all supplied arguments to the
            // child. Only coroutine.resume keeps the explicit receiver.
            let frame = if _wrapped.is_some() {
                vec![]
            } else {
                vec![Value::Thread(id)]
            };
            return self.host_coroutine_caller(frame, _wrapped, |vm| vm.resume_thread(id, args));
        }
        self.resume_thread(id, args)
    }

    fn library_close(
        &mut self,
        id: usize,
        _args: &[Value],
        _wrapped: Option<&[super::Slot]>,
    ) -> Result<Option<Value>> {
        #[cfg(feature = "c-host")]
        if self.peer.is_some() {
            return self.host_coroutine_caller(_args.to_vec(), _wrapped, |vm| vm.close_thread(id));
        }
        self.close_thread(id)
    }

    pub(super) fn resume_wrapped(&mut self, id: usize, args: Values) -> Result<Values> {
        self.resume_wrapped_from(id, args, None)
    }

    pub(super) fn resume_wrapped_from(
        &mut self,
        id: usize,
        args: Values,
        wrapper: Option<&[super::Slot]>,
    ) -> Result<Values> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let prior = self.host_refusal_status(id);
        match self.library_resume(id, args, wrapper) {
            Ok(values) => Ok(values),
            Err(error) => {
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if let Some(status) = prior {
                    self.reserve_refusal(id, status, &error)?;
                }
                // Lua never prefixes an allocator failure with a location.
                // Keep the identity so a closer can still replace the error.
                let memory_error = match self.threads.states.get(&id) {
                    Some(State::Failed(_, Value::Bytes(bytes), Failure::Memory)) => {
                        Some(bytes.clone())
                    }
                    _ => None,
                };
                let failed = matches!(self.threads.states.get(&id), Some(State::Failed(..)));
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                let original = (failed && self.peer.is_some()).then(|| error.clone());
                let error = if failed {
                    // auxwrap moves the failed result to the caller before
                    // asking the child to run its pending close methods.
                    self.library_close(id, std::slice::from_ref(&error), wrapper)?
                        .unwrap_or(error)
                } else {
                    error
                };
                let memory = matches!(&error, Value::Bytes(s)
                    if memory_error.as_ref().is_some_and(|v| Rc::ptr_eq(v, s)));
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if self.peer.is_some() {
                    return self.host_wrapper_error(original, error, memory);
                }
                if let Value::Bytes(message) = &error
                    && !memory
                    && let Some(mut prefix) = self.error_location(1)
                {
                    prefix.extend_from_slice(message);
                    return self.raise(Value::bytes(prefix));
                }
                self.raise(error)
            }
        }
    }

    fn register_wrapper(&mut self, function: usize, thread: usize) -> Result<()> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            return self.host_wrapper(function, thread);
        }
        self.threads.wrappers.insert(function, thread);
        Ok(())
    }

    pub(super) fn coroutine(&mut self, name: &str, mut args: Values) -> Result<Values> {
        let current = self.threads.current;
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let implicit = args.is_empty();
        match name {
            "coroutine.running" => {
                return Ok(vec![Value::Thread(current), Value::Bool(current == 0)]);
            }
            "coroutine.isyieldable" | "coroutine.close" if args.is_empty() => {
                args.push(Value::Thread(current));
            }
            "coroutine.yield" => {
                // Raise a native error object so a stripped Lua caller
                // cannot add a synthetic source location to this diagnostic.
                let error = self.generated_diagnostic(if current == 0 {
                    "attempt to yield from outside a coroutine"
                } else {
                    "attempt to yield across a C-call boundary"
                });
                return self.raise(error);
            }
            "coroutine.create" | "coroutine.wrap" => {
                if !matches!(args.first(), Some(Value::Function(_) | Value::Native(_))) {
                    return self.base_argument(name, args, 1, Some("function"));
                }
                let target = args.into_iter().next().unwrap();
                self.test_alloc(size_of::<State>())?;
                self.threads.next = self.threads.next.checked_add(1).ok_or("too many threads")?;
                let id = self.threads.next;
                let result = if name == "coroutine.wrap" {
                    Value::Function(self.guest_function(None)?)
                } else {
                    Value::Thread(id)
                };
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if self.peer.is_some() {
                    self.host_register_thread(id)?;
                }
                if let Value::Function(f) = result {
                    self.register_wrapper(f, id)?;
                }
                self.threads.states.insert(id, State::New(target));
                self.threads.inherit_hook(id, &self.debug_state);
                return Ok(vec![result]);
            }
            _ => {}
        }
        let Some(&Value::Thread(id)) = args.first() else {
            return self.base_argument(name, args, 1, Some("thread"));
        };
        match name {
            #[cfg(feature = "c-host")]
            "coroutine.status" if self.peer.is_some() => {
                Ok(vec![bytes(self.threads.host_lua_status(id))])
            }
            "coroutine.status" => Ok(vec![bytes(self.threads.status(id))]),
            "coroutine.isyieldable" => {
                Ok(vec![Value::Bool(self.threads.is_yieldable(id, self.depth))])
            }
            "coroutine.resume" => {
                args.remove(0);
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                let prior = self.host_refusal_status(id);
                match self.library_resume(id, args, None) {
                    Ok(mut values) => {
                        values.insert(0, Value::Bool(true));
                        Ok(values)
                    }
                    Err(error) => {
                        #[cfg(all(feature = "c-host", target_os = "linux"))]
                        if let Some(status) = prior {
                            self.reserve_refusal(id, status, &error)?;
                        }
                        Ok(vec![Value::Bool(false), error])
                    }
                }
            }
            "coroutine.close" => match self.library_close(id, &args, None) {
                Ok(Some(error)) => Ok(vec![Value::Bool(false), error]),
                Ok(None) => Ok(vec![Value::Bool(true)]),
                Err(message) if message.starts_with("cannot close ") => {
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    if self.peer.is_some() {
                        // The running case pushes the main thread from
                        // the registry. An omitted argument has no slot.
                        if id == current && !implicit {
                            args.push(Value::Thread(0));
                        }
                        return self.host_located_error(args, message.into_bytes());
                    }
                    Err(self.caller_location(message))
                }
                Err(message) => Err(message),
            },
            _ => Err("unknown coroutine operation".into()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn thread_inventory_counts_main_once() {
        let mut threads = Threads::default();
        assert_eq!(threads.test_count(), 1);
        assert!(!threads.has_thread_records());
        threads.states.insert(0, State::Active);
        assert_eq!(threads.test_count(), 1);
        assert!(threads.has_thread_records());
        threads.states.insert(1, State::Dead);
        threads.states.insert(0, State::Dead);
        assert_eq!(threads.test_count(), 2);
        threads.states.remove(&0);
        assert_eq!(threads.test_count(), 2);
    }

    #[test]
    fn coroutine_argument_locations() -> Result<()> {
        for (source, detail) in [
            (
                "coroutine.create()",
                "bad argument #1 to 'create' (function expected, got no value)",
            ),
            (
                "coroutine.create(nil)",
                "bad argument #1 to 'create' (function expected, got nil)",
            ),
            (
                "coroutine.wrap(23)",
                "bad argument #1 to 'wrap' (function expected, got number)",
            ),
            (
                "coroutine.resume(false)",
                "bad argument #1 to 'resume' (thread expected, got boolean)",
            ),
            (
                "coroutine.isyieldable(nil)",
                "bad argument #1 to 'isyieldable' (thread expected, got nil)",
            ),
            (
                "coroutine.status()",
                "bad argument #1 to 'status' (thread expected, got no value)",
            ),
            (
                "coroutine.close({})",
                "bad argument #1 to 'close' (thread expected, got table)",
            ),
            ("coroutine.close()", "cannot close main thread"),
            (
                "local t={x=coroutine.wrap};t:x()",
                "calling 'x' on bad self (function expected, got table)",
            ),
            (
                "local t=setmetatable({},{__name='sample',__call=coroutine.create});t()",
                "bad extra argument #1 to 't' (function expected, got sample)",
            ),
            (
                "local m=coroutine.running();local w=coroutine.wrap(function() coroutine.close(m) end); w()",
                "stream:1: cannot close a normal coroutine",
            ),
        ] {
            let expected = format!("stream:1: {detail}");
            let source = source.as_bytes();
            assert_eq!(
                Lua::new()
                    .run_script_named(source, &[], b"=stream")
                    .unwrap_err(),
                expected
            );
            let proto = crate::codegen::compile_chunk(source, b"=stream")?;
            let image = crate::chunk::dump(&proto, false)?;
            assert_eq!(Lua::new().run_bytecode(&image).unwrap_err(), expected);
        }
        Ok(())
    }

    #[test]
    fn nested_yields_preserve_state_across_chunks() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            local n=0
            local function pause(i)
                n=n+1
                local x,y=coroutine.yield(i,n)
                return x+y
            end
            co=coroutine.create(function(limit)
                local state={sum=0}
                for i=1,limit do state.sum=state.sum+pause(i) end
                return state.sum,n
            end)
            assert(type(co)=='thread')
            assert(coroutine.status(co)=='suspended')
            local ok,x,y=coroutine.resume(co,2)
            assert(ok and x==1 and y==1)
            collectgarbage()
        "#,
        )?;
        vm.run(
            br#"
            local ok,x,y=coroutine.resume(co,5,10)
            assert(ok and x==2 and y==2)
        "#,
        )?;
        vm.run(
            br#"
            local ok,total,n=coroutine.resume(co,3,4)
            assert(ok and total==22 and n==2)
            assert(coroutine.status(co)=='dead')
            assert(not coroutine.resume(co))
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn wrapped_tail_yield_and_protected_yield_preserve_multireturn() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            f=coroutine.wrap(function()
                local ok,err=pcall(function()
                    local a=coroutine.yield('ready')
                    error(a)
                end)
                assert(not ok and err==42)
                return coroutine.yield(1,nil,3)
            end)
            assert(f()=='ready')
        "#,
        )?;
        vm.run(
            br#"
            local x,y,z=f(42)
            assert(x==1 and y==nil and z==3)
            assert(f(7)==7)
            assert(not pcall(f))
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn thread_status_and_nested_resumption() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            local main,ismain=coroutine.running()
            assert(ismain and not coroutine.isyieldable())
            assert(not pcall(coroutine.yield))
            local co=coroutine.create(function()
                local self,ismain=coroutine.running()
                assert(not ismain and coroutine.isyieldable())
                assert(coroutine.status(self)=='running')
                assert(coroutine.status(main)=='normal')
                local inner=coroutine.create(function()
                    assert(coroutine.status(self)=='normal')
                    assert(not coroutine.resume(self))
                    return 5
                end)
                local ok,v=coroutine.resume(inner)
                assert(ok and v==5)
            end)
            assert(coroutine.resume(co))
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn close_unwinds_suspended_or_failed_coroutines_once() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            local log={}
            local err={}
            local function body(fail)
                local x <close> = setmetatable({}, {__close=function(t,e)
                    log[#log+1]=e or 'ok'
                end})
                if fail then error(err) end
                coroutine.yield(7)
            end
            local a,b=coroutine.create(body),coroutine.create(body)
            assert(coroutine.resume(a,false))
            local ok,e=coroutine.resume(b,true)
            assert(not ok and e==err and #log==0)
            assert(coroutine.close(a))
            assert(log[1]=='ok')
            local closed,reason=coroutine.close(b)
            assert(not closed and reason==err and log[2]==err)
            assert(coroutine.close(b) and #log==2)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn thread_identity_weak_tables_and_gc() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            threads=setmetatable({}, {__mode='k'})
            local t=coroutine.create(function() coroutine.yield() end)
            threads[t]=t
            assert(coroutine.resume(t))
        "#,
        )?;
        assert!(vm.threads.states.is_empty());
        vm.run(b"assert(next(threads)==nil)")?;
        Ok(())
    }

    #[test]
    fn hook_state_is_local_to_the_resumed_thread() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            local events={}
            local function hook(event,line)
                events[#events+1]=event
                if event=='line' then assert(line>0) end
            end
            local thread=coroutine.create(function()
                coroutine.yield()
                return 4
            end)
            debug.sethook(thread,hook,'clr')
            assert(debug.gethook()==nil and debug.gethook(thread)==hook)
            assert(coroutine.resume(thread))
            collectgarbage()
            local ok,value=coroutine.resume(thread)
            assert(ok and value==4)
            assert(table.concat(events,',')=='call,line,call,return,line,return')
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn native_boundaries_preserve_parent_yieldability() -> Result<()> {
        for source in [
            include_bytes!("../tests/lua/native-boundary.lua").as_slice(),
            include_bytes!("../tests/lua/yield-callbacks.lua").as_slice(),
            include_bytes!("../tests/lua/yield-handler.lua").as_slice(),
            include_bytes!("../tests/lua/nested-close-yields.lua").as_slice(),
        ] {
            Lua::new().run(source)?;
            Lua::new().run_script(
                b"local f = assert(load(...)); assert(load(string.dump(f, true)))()",
                &[source.to_vec()],
            )?;
        }
        Ok(())
    }

    #[test]
    fn close_self_aborts_protected_calls_and_unwinds_in_nonyieldable_context() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            local closed=false
            local co=coroutine.create(function()
                local resource <close> = setmetatable({}, {__close=function()
                    assert(not coroutine.isyieldable())
                    closed=true
                end})
                string.gsub("x","x",function()
                    assert(not coroutine.isyieldable())
                    pcall(coroutine.close)
                    error('unreachable')
                end)
            end)
            local ok,v=coroutine.resume(co)
            assert(ok and v==nil and closed and coroutine.status(co)=='dead')
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn suspended_metamethods_resume_the_original_destination() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            local mt={
                __call=function(t,n) coroutine.yield('call') return n end,
                __newindex=function(t,k,v) coroutine.yield('write') rawset(t,k,v) end,
                __index=function(t,k) coroutine.yield('read') return 3 end,
                __add=function(a,b) coroutine.yield('add') return a.x+b end,
                __lt=function(a,b) coroutine.yield('lt') return a.x<b end,
                __concat=function(a,b) coroutine.yield('concat') return a.x..b end
            }
            local t=setmetatable({},mt)
            local f=coroutine.wrap(function()
                t.x=t(2)
                local n=t+t.y
                if t<n then return 'v'..t..n end
            end)
            for _,kind in ipairs({'call','write','read','add','lt','concat'}) do
                assert(f()==kind)
                collectgarbage()
            end
            assert(f()=='v25')
        "#,
        )?;
        Ok(())
    }
}

#[test]
fn close_can_suspend_during_return_and_protected_error() -> Result<()> {
    Lua::new().run(
        br#"
        local function resource(label)
            return setmetatable({}, {__close=function(_, err)
                coroutine.yield(label, err)
                if label == "b" and err then error(42) end
            end})
        end
        local function f(fail)
            local a <close> = resource("a")
            local b <close> = resource("b")
            if fail then error(10) end
            return 1,nil,3
        end
        local co = coroutine.wrap(function()
            do local x <close> = resource("scope") end
            coroutine.yield(pcall(f,false))
            return pcall(f,true)
        end)
        assert(co()=="scope")
        assert(co()=="b")
        collectgarbage()
        assert(co()=="a")
        local ok,x,y,z=co()
        assert(ok and x==1 and y==nil and z==3)
        local s,n=co()
        assert(s=="b" and n==10)
        s,n=co()
        assert(s=="a" and n==42)
        ok,n=co()
        assert(not ok and n==42)
    "#,
    )?;
    Ok(())
}

#[test]
fn repeated_close_yields_transform_only_the_replacement_error() -> Result<()> {
    Lua::new().run(
        br#"
        local original, replacement={}, {}
        local n=0
        local function transform(e)
            n=n+1
            return {source=e, n=n}
        end
        local function resource(name, fail)
            return setmetatable({}, {__close=function(_,e)
                coroutine.yield(name,e)
                collectgarbage()
                coroutine.yield(name,e)
                if fail then error(replacement,0) end
            end})
        end
        local co=coroutine.wrap(function()
            return xpcall(function()
                local a <close> = resource('a')
                local b <close> = resource('b',true)
                local c <close> = resource('c')
                error(original,0)
            end,transform)
        end)
        local first, second
        for _,label in ipairs{'c','c','b','b','a','a'} do
            local actual,e=co()
            assert(label==actual)
            if label=='a' then
                second=second or e
                assert(e==second and e.source==replacement and e.n==2 and n==2)
            else
                first=first or e
                assert(e==first and e.source==original and e.n==1 and n==1)
            end
            collectgarbage()
        end
        local ok,e=co()
        assert(not ok and e==second and n==2)
    "#,
    )?;
    Ok(())
}

#[test]
fn failed_close_discards_the_return_and_unwinds_outer_resources_once() -> Result<()> {
    let source = br#"
        for _,returning in ipairs{false,true} do
            local fault={}
            local handled={}
            local calls=0
            local function transform(e)
                calls=calls+1
                assert(e==fault)
                return handled
            end
            local function closer(name)
                return setmetatable({}, {__close=function(_,e)
                    coroutine.yield(name,e)
                    if name=="middle" then error(fault,0) end
                    return "ignored"
                end})
            end
            local function test()
                local a <close> = closer("outer")
                do
                    local b <close> = closer("middle")
                    local c <close> = closer("inner")
                    if returning then return 11,nil,33 end
                end
                error("unexpected fallthrough")
            end
            local co=coroutine.wrap(function() return xpcall(test,transform) end)
            local name,e=co()
            assert(name=="inner" and e==nil and calls==0)
            name,e=co()
            assert(name=="middle" and e==nil and calls==0)
            collectgarbage()
            name,e=co()
            assert(name=="outer" and e==handled and calls==1)
            local result=table.pack(co())
            assert(result.n==2 and result[1]==false and result[2]==handled and calls==1)
        end
    "#;
    Lua::new().run(source)?;
    let p = crate::codegen::compile_chunk(source, b"=interrupted-close")?;
    crate::validate::validate(&p)?;
    Lua::new().run_bytecode(&crate::chunk::dump(&p, true)?)?;
    Ok(())
}

#[test]
fn removed_close_method_dispatches_nil_or_raises_a_new_error() -> Result<()> {
    let source = br#"
        for _,wrap in ipairs{false,true} do
            for _,fail in ipairs{false,true} do
                for _,callable in ipairs{false,true} do
                    local count,calls=0,0
                    local original,replacement={},{}
                    local marker={__close=function() end}
                    local inner=setmetatable({},marker)
                    local function handler(e)
                        count=count+1
                        if e==original then return original end
                        if fail then
                            assert(e=="attempt to call a nil value")
                        else
                            assert(e:find("attempt to call a nil value (metamethod 'close')",1,true))
                        end
                        return replacement
                    end
                    if callable then
                        debug.setmetatable(nil,{__call=function(self,v,e)
                            assert(self==nil and v==inner)
                            calls=calls+1
                            assert(e==(fail and original or nil))
                        end})
                    end
                    local seen
                    local function test()
                        local outer <close> = setmetatable({}, {__close=function(_,e) seen=e end})
                        local x <close> = inner
                        marker.__close=nil
                        if fail then error(original,0) end
                        return 42
                    end
                    local function go() return xpcall(test,handler) end
                    local ok,e
                    if wrap then ok,e=coroutine.wrap(go)() else ok,e=go() end
                    if callable then
                        debug.setmetatable(nil,nil)
                        assert(calls==1 and count==(fail and 1 or 0))
                        assert(ok==not fail and e==(fail and original or 42))
                        assert(seen==(fail and original or nil))
                    else
                        assert(not ok and e==replacement and seen==replacement)
                        assert(count==(fail and 2 or 1))
                    end
                end
            end
        end

        local function run(n, fail)
            local marker={__close=function() end}
            local item=setmetatable({},marker)
            local count=0
            local function invoked(...)
                count=select('#',...)
                for i=1,n do assert(select(i,...).index==i) end
                assert(select(n+1,...)==nil and select(n+2,...)==item)
                assert(count==n+(fail and 3 or 2))
                if fail then assert(select(count,...)=="body") end
            end
            local receiver=invoked
            if n=="cycle" then
                receiver={}
                setmetatable(receiver,{__call=receiver})
            else
                for i=1,n do receiver=setmetatable({index=i},{__call=receiver}) end
            end
            debug.setmetatable(nil,{__call=receiver})
            local ok,msg=pcall(function()
                local x <close> = item
                marker.__close=nil
                if fail then error("body",0) end
            end)
            debug.setmetatable(nil,nil)
            if n=="cycle" or n>=15 then
                assert(not ok and count==0 and msg:find("'__call' chain too long",1,true))
            else
                assert(ok==not fail and count>0)
                if fail then assert(msg=="body") end
            end
        end
        for _,n in ipairs{0,1,14,15,16,"cycle"} do
            for _,fail in ipairs{false,true} do
                run(n,fail)
                coroutine.wrap(run)(n,fail)
            end
        end
    "#;
    Lua::new().run(source)?;
    let p = crate::codegen::compile_chunk(source, b"=removed-close")?;
    crate::validate::validate(&p)?;
    Lua::new().run_bytecode(&crate::chunk::dump(&p, true)?)?;
    Ok(())
}

#[test]
fn protected_handler_observes_frames_before_unwind() -> Result<()> {
    Lua::new().run(
        br#"
        local run=coroutine.wrap(function()
            local t=setmetatable({}, {__newindex=function() error('denied',0) end})
            local ok,msg=xpcall(function() t.x=3 end,debug.traceback)
            assert(not ok and msg:find("'newindex'"))
            local count=0
            local ok,err=xpcall(function()
                local x <close> = setmetatable({},{__close=function(_,e)
                    coroutine.yield(e)
                end})
                error('bad',0)
            end,function(e) count=count+1; return e..'!' end)
            assert(not ok and count==1 and err=='bad!')
            return 42
        end)
        assert(run()=='bad!' and run()==42)
    "#,
    )?;
    Ok(())
}

#[test]
fn native_budget_is_shared_by_recursive_protected_calls() -> Result<()> {
    let source = br#"
        local count = 0
        local function recurse()
            count = count + 1
            assert(pcall(recurse))
        end
        local ok, msg = pcall(recurse)
        assert(not ok and msg:find('C stack overflow'))
        assert(count > 150 and count < 201)
        local co = coroutine.wrap(function()
            local ok,value=pcall(function() coroutine.yield(1) return 2 end)
            assert(ok)
            return value
        end)
        assert(co()==1 and co()==2)
    "#;
    let mut vm = Lua::new();
    let initial = vm.native_depth;
    vm.run(source)?;
    assert_eq!(vm.native_depth, initial);
    let proto = crate::codegen::compile_chunk(source, b"=recursive")?;
    vm.run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    assert_eq!(vm.native_depth, initial);
    Ok(())
}

#[test]
fn protected_overflow_restores_the_full_caller_stack() -> Result<()> {
    let mut vm = Lua::new();
    vm.enable_test_api()?;
    vm.run(
        br#"
        local level, limit, cap, handled = 0, -1, nil, 0
        local function handler(message)
            local _, during = T.stacklevel()
            assert(message:find("stack overflow") and during == cap + 200)
            handled = handled + 1
            return true
        end
        local function recurse()
            local top
            top, cap = T.stacklevel()
            if level == limit then
                local ok, caught = xpcall(recurse, handler)
                assert(not ok and caught == true)
                local after, restored = T.stacklevel()
                assert(after == top and restored == cap)
                return
            end
            level = level + 1
            recurse()
        end
        local before, initial = T.stacklevel()
        local ok, caught = xpcall(recurse, handler)
        assert(not ok and caught == true)
        local after, restored = T.stacklevel()
        assert(after == before and restored < 2 * initial)
        limit, level = level, 0
        recurse()
        assert(handled == 2)
        "#,
    )?;
    Ok(())
}

// Lua 5.5 leaves the output parameter untouched on a resume
// precondition failure. Only yields count a suffix of the visible stack.
#[cfg(feature = "c-host")]
fn resume_count(entered: bool, yielded: bool, top: usize, n: usize) -> Option<i64> {
    if !entered {
        return Some(-1);
    }
    let count = if yielded { n } else { top };
    if count > i32::MAX as usize || count > top {
        None
    } else {
        Some(count as i64)
    }
}

#[cfg(feature = "c-host")]
impl Lua {
    pub(super) fn bridge_entry(&self) -> bool {
        #[cfg(target_os = "linux")]
        if let Some(base) = self.debug_state.bridge_entry {
            return self.debug_state.stack.len() > base
                && self.debug_state.retry_depth == Some(self.native_depth)
                && self.debug_state.failed.as_ref().is_some_and(|trace| {
                    self.threads
                        .peer_failure
                        .as_ref()
                        .is_some_and(|failure| failure.bridge_frames.len() == trace.len())
                });
        }
        false
    }

    pub(super) fn direct_loader_frame(&self) -> bool {
        self.debug_state.require_base.is_some_and(|base| {
            self.debug_state.stack.len().checked_sub(2) == Some(base)
                && self.debug_state.retry_depth == Some(self.native_depth)
                && self.debug_state.failed.is_some()
        })
    }

    fn finish_require_trace(&mut self, failed: bool, stack: &mut Stack) -> bool {
        let base = self.debug_state.stack.len();
        let registers = self
            .threads
            .peer_failure
            .as_mut()
            .and_then(|failure| failure.require_frame.take());
        let direct = registers.is_some()
            && self.pending_error.is_none()
            && self
                .debug_state
                .failed
                .as_ref()
                .is_some_and(|trace| trace.len() == 2);
        // Instruction failures (such as IDIV by zero) have no explicit
        // error object. Keep the nested Lua owners of deferred slots.
        #[cfg(target_os = "linux")]
        let direct = direct
            || (self.pending_error.is_none()
                && !self.debug_state.require_closers.is_empty()
                && self
                    .debug_state
                    .failed
                    .as_ref()
                    .is_some_and(|trace| trace.len() > 1));
        let thrown = self.pending_error.is_some() && self.debug_state.nested_base_throw();
        let peer = self
            .threads
            .peer_failure
            .as_ref()
            .is_some_and(|frame| frame.require_peer);
        // resume_target restores the peer from failed_calls. Keep the Lua
        // loaders and intervening require frames in the handler trace.
        if peer && self.debug_state.require_bridge.is_some() {
            // The full trace already contains the failed C caller.
            if let Some(frame) = &mut self.threads.peer_failure {
                frame.failed_calls.clear();
            }
        } else if peer
            && let Some(trace) = &mut self.debug_state.failed
            && trace.len() > 1
        {
            trace.remove(0);
        }
        if failed
            && !self.threads.closing_self()
            && self.threads.peer_failure.as_ref().is_some_and(|frame| {
                frame.id == self.threads.current
                    && (peer || ((direct || thrown) && frame.deferred.is_empty()))
            })
        {
            self.restore_handler_frames();
        }
        self.debug_state.failed = None;
        self.debug_state.retry_depth = None;
        if self.debug_state.stack.len() > base {
            // Both Lua and C loader resources sit above require's
            // buffer and below the innermost error temporaries.
            #[cfg(target_os = "linux")]
            if (registers.is_some() || peer) && !self.debug_state.require_closers.is_empty() {
                self.debug_state.require_close_depth = Some(stack.len());
            }
            if let Some(frame) = registers {
                stack.push(Activation::Lua(frame));
            }
            if direct {
                self.debug_state.require_prefix = None;
            }
            self.debug_state.require_base = Some(base);
            true
        } else {
            self.debug_state.require_base = None;
            self.debug_state.require_prefix = None;
            false
        }
    }

    // Record the exact luaB_error / luaB_assert stack if a temporary
    // string cannot be created. Nested handlers have their own depth.
    #[cfg(target_os = "linux")]
    pub(super) fn host_error_part(
        &mut self,
        text: &Value,
        prefix: impl FnOnce() -> Values,
    ) -> Result<()> {
        let result = self.host_string_result(text);
        if result.is_err() {
            self.host_error_frame(prefix)?;
        }
        result
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_error_frame(&mut self, prefix: impl FnOnce() -> Values) -> Result<()> {
        self.host_error_with_marker(None, prefix).map(drop)
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_error_with_marker(
        &mut self,
        marker: Option<usize>,
        prefix: impl FnOnce() -> Values,
    ) -> Result<bool> {
        if let Some(failure) = &mut self.threads.peer_failure
            && failure.id == self.threads.current
            && failure.base_error_depth == Some(self.depth)
            && failure.deferred.is_empty()
        {
            let slots = super::test_stack::ApiStack::new(&[], prefix())?;
            let closing = marker.into_iter().collect();
            failure
                .deferred
                .push(super::test_api::ApiContinuation::peer(slots, closing, None));
            return Ok(true);
        }
        Ok(false)
    }

    // Conversion diagnostics already copied the visible stack. Mark
    // the registered format slot only when this activation owns it.
    #[cfg(target_os = "linux")]
    pub(super) fn host_format_marker(&mut self, top: usize, boxed: &Value) -> bool {
        if let Some(failure) = &mut self.threads.peer_failure
            && failure.id == self.threads.current
            && failure.base_error_depth == Some(self.depth)
            && let Some(frame) = failure.deferred.first_mut()
            && frame.peer_values().get(top) == Some(boxed)
        {
            frame.restore_peer_closing(vec![top + 1]);
            return true;
        }
        false
    }

    // Mirror the loaded-name search while retaining the table identities
    // exposed by an interrupted nested lookup. A direct key needs no join.
    #[cfg(target_os = "linux")]
    fn host_loaded_slots(&self) -> Option<([Value; 5], Value)> {
        let target = self.debug_state.stack.last()?;
        let Value::Table(loaded) = self.tables.get(self.registry)?.get_name(b"_LOADED")? else {
            return None;
        };
        for (module, value) in self.tables.get(loaded)?.named_entries() {
            if value == target {
                return None;
            }
            if let Value::Table(id) = value
                && let Some((key, _)) = self
                    .tables
                    .get(*id)?
                    .named_entries()
                    .find(|(_, v)| *v == target)
            {
                let lookup = [
                    target.clone(),
                    Value::Table(loaded),
                    Value::bytes(module.to_vec()),
                    value.clone(),
                    Value::bytes(key.to_vec()),
                ];
                return Some((lookup, Value::bytes([module, b".", key].concat())));
            }
        }
        None
    }

    // luaL_typeerror and luaL_argerror leave their arguments and
    // successfully pushed intermediates on the interrupted C stack.
    #[cfg(target_os = "linux")]
    pub(super) fn host_argument_frame(
        &mut self,
        mut slots: Values,
        typed: Option<(usize, Vec<u8>)>,
        body: Vec<u8>,
        loaded: Option<Vec<u8>>,
    ) -> Result<Values> {
        if let Some((index, detail)) = typed {
            let value = slots.get(index - 1).unwrap_or(&Value::Nil);
            if let Some(label) = self.metamethod(value, "__name") {
                slots.push(label);
            }
            let detail = Value::bytes(detail);
            self.host_error_part(&detail, || slots.clone())?;
            slots.push(detail);
        }
        if let Some(label) = loaded {
            // pushglobalfuncname has already pushed the function and
            // _LOADED when it checks six spare slots for findfield.
            if !self.host_result_space(slots.len() + 2, 6)? {
                slots.push(self.debug_state.stack.last().cloned().unwrap_or(Value::Nil));
                slots.push(
                    self.tables[self.registry]
                        .get_name(b"_LOADED")
                        .unwrap_or(Value::Nil),
                );
                return self
                    .host_located_error(slots, b"stack overflow (not enough stack)".to_vec());
            }
            // display_name strips _G. only after the lookup. findfield
            // first joins the actual module and field on the Lua stack.
            if let Some((lookup, full)) = self.host_loaded_slots() {
                // findfield replaces its module slot with the separator
                // before concatenating module, separator and field.
                let start = slots.len();
                slots.extend(lookup);
                let separator = bytes(".");
                self.host_error_part(&separator, || slots.clone())?;
                slots[start + 3] = separator;
                self.host_error_part(&full, || slots.clone())?;
                slots.truncate(start);
            }
            slots.push(Value::bytes(label));
        }
        self.host_located_error(slots, body)
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_located_error(
        &mut self,
        mut slots: Values,
        body: Vec<u8>,
    ) -> Result<Values> {
        let location = Value::bytes(self.error_location(1).unwrap_or_default());
        self.host_error_part(&location, || slots.clone())?;
        slots.push(location);
        // luaL_error continues with lua_concat even if lua_pushvfstring
        // returned NULL. In that case the previous slot is its left operand.
        let text = Rc::new(body);
        if !self.peer.as_ref().unwrap().custom_allocator
            || self.host_try_copy_string(&text, Some(&text))?.is_some()
        {
            slots.push(Value::Bytes(text));
        }
        let pair = slots
            .len()
            .checked_sub(2)
            .ok_or("missing diagnostic operands")?;
        let error = match self.binary_op("..", slots[pair].clone(), slots[pair + 1].clone()) {
            Ok(error) => error,
            Err(message) => {
                self.host_error_frame(|| slots)?;
                return Err(message);
            }
        };
        self.host_error_frame(|| {
            slots.truncate(pair);
            slots.push(error.clone());
            slots
        })?;
        self.host_thrown_value(&error);
        self.raise(error)
    }

    #[cfg(target_os = "linux")]
    fn host_refusal_status(&self, id: usize) -> Option<&'static str> {
        self.peer
            .as_ref()
            .filter(|peer| peer.custom_allocator)
            .map(|_| self.threads.host_lua_status(id))
            .filter(|status| *status != "suspended")
    }

    #[cfg(target_os = "linux")]
    fn host_wrapper_error(
        &mut self,
        original: Option<Value>,
        mut error: Value,
        memory: bool,
    ) -> Result<Values> {
        // auxresume has transferred the original error. If closing the
        // child was necessary, its final error follows in a second slot.
        let slots = |tail: Values| original.iter().cloned().chain(tail).collect();
        if let Value::Bytes(message) = &error
            && !memory
            && !self.host_allocation_error(&error)
        {
            let location = self.error_location(1);
            let text = Value::bytes(location.clone().unwrap_or_default());
            self.host_error_part(&text, || slots(vec![error.clone()]))?;
            if let Some(mut prefix) = location {
                prefix.extend_from_slice(message);
                let decorated = Value::bytes(prefix);
                self.host_error_part(&decorated, || slots(vec![text, error.clone()]))?;
                error = decorated;
            }
        }
        self.host_error_frame(|| slots(vec![error.clone()]))?;
        self.host_thrown_value(&error);
        self.raise(error)
    }

    pub(super) fn host_nested_call(
        &mut self,
        target: Value,
        args: Values,
        handler: Option<Value>,
        handler_slot: Option<super::Slot>,
        protected: bool,
    ) -> Result<(bool, Values)> {
        if self.native_depth + 1 >= super::NATIVE_LIMIT {
            return Ok((false, vec![Value::Bool(false), bytes("C stack overflow")]));
        }
        let original = self.debug_state.stack.len();
        let handler = match handler_slot {
            Some(cell) => Some(ProtectedHandler::Slot(cell)),
            None => handler.map(ProtectedHandler::Value),
        };
        let mut frames = vec![Activation::Protected(handler, Some(original))];
        let depth = self.threads.yield_depth.replace(self.depth + 1);
        let result = self.run_protected_stack(&mut frames, ByteExit::TailCall(target, args));
        self.threads.yield_depth = depth;
        match result {
            Ok(Stop::Yield(values)) => {
                // The temporary boundary only services the original
                // synchronous request. After a yield, only pcallk catches.
                if !protected {
                    frames[0] = Activation::Call(original);
                }
                self.threads.peer_callee = frames;
                Ok((true, values))
            }
            Ok(Stop::Return(values)) => Ok((false, values)),
            Err(e) => {
                let mut outcome = Err(e);
                if self.threads.closing_self() {
                    // A self-close bypasses the continuation. Transfer the
                    // interrupted callee's closers before dropping its stack.
                    for activation in frames.into_iter().rev() {
                        outcome = match activation {
                            Activation::Lua(frame) => frame.close(self, outcome),
                            Activation::Api(frame) => frame.close(self, outcome),
                            _ => outcome,
                        };
                    }
                }
                while self.debug_state.stack.len() > original {
                    self.debug_state.pop()
                }
                outcome.map(|()| (false, vec![]))
            }
        }
    }
    // A direct API operation on a sibling can itself enter Lua or C.
    // Select that thread's hooks and stack without resuming its body or
    // inheriting the caller's permission to yield across an API boundary.
    pub(super) fn on_host_thread<T>(&mut self, id: usize, run: impl FnOnce(&mut Self) -> T) -> T {
        if id == self.threads.current {
            return run(self);
        }
        let caller = self.threads.enter(id, self.depth, &mut self.debug_state);
        let saved = self.threads.yield_depth.take();
        let result = run(self);
        self.threads.yield_depth = saved;
        self.threads.leave(caller, &mut self.debug_state);
        result
    }

    // These markers predate lua_resume. The callback stack exposed by
    // a yield or failure is distinct from the caller's base slots.
    fn take_base_closers(&mut self) -> Values {
        let id = self.threads.current;
        let Some(markers) = self.peer.as_mut().and_then(|peer| peer.closing.remove(&id)) else {
            return vec![];
        };
        if markers.is_empty() {
            return vec![];
        }
        let prefix = self.threads.peer_prefix.get(&id);
        let slots = prefix.or_else(|| self.threads.test_slots.get(&id));
        let base: Values = markers
            .into_iter()
            .filter_map(|index| slots?.get(index.checked_sub(1)?).cloned())
            .collect();
        self.roots.values(&base);
        if prefix.is_none() {
            self.threads.test_slots.remove(&id);
        }
        base
    }

    pub(super) fn host_slots(&mut self, id: usize) -> &mut Values {
        let slots = self.threads.test_slots.entry(id).or_default();
        // coroutine.create puts its function on the new thread. Transfer
        // the dormant value to the editable C stack on first exposure.
        if let Some(State::New(body)) = self.threads.states.get_mut(&id)
            && !matches!(body, Value::Nil)
        {
            slots.insert(0, std::mem::replace(body, Value::Nil));
        }
        slots
    }
    // Lua and C can alternate as callers. Lua consumes exactly the
    // yielded suffix. On completion it receives the whole caller frame.
    fn resume_from_lua(&mut self, id: usize, args: Values) -> std::result::Result<Values, Value> {
        if matches!(
            self.threads.states.get(&id),
            None | Some(State::New(Value::Nil) | State::Dead)
        ) {
            let mut slots = self.threads.test_slots.remove(&id).unwrap_or_default();
            let Some(body) = slots.pop() else {
                return Err(bytes("cannot resume dead coroutine"));
            };
            self.threads.states.insert(id, State::New(body));
            if !slots.is_empty() {
                self.threads.peer_prefix.insert(id, slots);
            }
        } else if self.threads.peer_prefix.contains_key(&id) {
            let mut slots = self.threads.test_slots.remove(&id).unwrap_or_default();
            self.threads.swap_peer_slots(id, &mut slots);
        }
        let outcome = self.resume_target(id, args, id == 0);
        if self.host_status(id) == 1 {
            let mut slots = Vec::new();
            self.threads.peer_prefix.entry(id).or_default();
            self.threads.expose_peer_slots(id, &mut slots);
            self.threads.test_slots.insert(id, slots);
        } else if outcome.is_ok()
            && let Some(mut prefix) = self.threads.peer_prefix.remove(&id)
            && !prefix.is_empty()
        {
            prefix.extend(outcome?);
            return Ok(prefix);
        }
        outcome
    }

    fn begin_refusal_reset(&mut self, id: usize, memory: Value) {
        if let Some(State::Failed(_, error, kind)) = self.threads.states.get_mut(&id) {
            *error = memory;
            *kind = Failure::Memory;
        } else {
            self.threads
                .states
                .insert(id, State::Failed(vec![], memory, Failure::Memory));
        }
    }

    fn finish_refusal_reset(&mut self, id: usize, error: &Value) {
        self.host_thrown_value(error);
        let (saved, kind) = if self.host_allocation_error(error) {
            (error.clone(), Failure::Memory)
        } else {
            (Value::Nil, Failure::Exposed)
        };
        self.threads
            .states
            .insert(id, State::Failed(vec![], saved, kind));
    }

    // The refusal string is built before the child's protected body.
    // A failed reservation therefore escapes to the caller. A dead child
    // has no active protection and is reset by luaD_throw first.
    #[cfg(target_os = "linux")]
    fn reserve_refusal(&mut self, id: usize, status: &str, message: &Value) -> Result<()> {
        let result = self.host_string_result(message);
        if result.is_err()
            && status == "dead"
            && let Some(memory) = self.pending_error.take()
        {
            self.begin_refusal_reset(id, memory.clone());
            let error = self
                .library_close(id, &[Value::Thread(id)], None)?
                .unwrap_or(memory);
            self.finish_refusal_reset(id, &error);
            self.host_slots(id).push(error.clone());
            self.pending_error = Some(error);
        }
        result
    }

    pub(super) fn host_status(&self, id: usize) -> i64 {
        match self.threads.states.get(&id) {
            Some(State::Suspended(_)) => 1,
            Some(State::Failed(_, _, Failure::Memory)) => 4,
            Some(State::Failed(..)) => 2,
            _ => 0,
        }
    }
    pub(super) fn host_resume(
        &mut self,
        id: usize,
        stack: &mut super::test_stack::ApiStack,
        nargs: usize,
        closing: &mut Vec<usize>,
    ) -> Result<(i64, Vec<u8>)> {
        let slots = &mut stack.values;
        let i = slots.len().checked_sub(nargs).ok_or("stack underflow")?;
        let args = slots.split_off(i);
        let main = id == 0 && self.depth == 0;
        let state = self.threads.states.get(&id);
        let needs_body = matches!(state, None | Some(State::New(Value::Nil) | State::Dead));
        let active =
            (!main && id == self.threads.current) || self.threads.host_lua_status(id) == "normal";
        let refusal = if active {
            Some("cannot resume non-suspended coroutine")
        } else if matches!(state, Some(State::Failed(..))) || (needs_body && slots.is_empty()) {
            Some("cannot resume dead coroutine")
        } else {
            None
        };
        if let Some(message) = refusal {
            let diagnostic = self.generated_diagnostic(message);
            let status = if !self.host_allocation_error(&diagnostic) {
                slots.push(diagnostic);
                2
            } else if active {
                slots.push(diagnostic);
                -4
            } else {
                // No protected body has started. Reset before rethrowing
                // on main, allowing a closer to replace the memory error.
                self.begin_refusal_reset(id, diagnostic);
                self.host_reset(id, slots, closing, false)?;
                self.finish_refusal_reset(id, slots.last().ok_or("missing reset error")?);
                -self.host_status(id)
            };
            let count = resume_count(false, false, slots.len(), 0).unwrap();
            return Ok((status, count.to_le_bytes().to_vec()));
        }
        // C entry checks space before allocating its first CallInfo.
        // A refused growth therefore exposes the entire unentered base,
        // including its function and arguments, followed by the error.
        #[cfg(target_os = "linux")]
        if needs_body
            && let Some(Value::Function(function)) = slots.last()
            && matches!(self.callbacks.get(function), Some(super::Callback::Peer(h)) if *h > 0)
            && !self.callback_space(id, slots.len(), nargs)?
        {
            let memory = bytes("not enough memory");
            self.begin_refusal_reset(id, memory.clone());
            slots.extend(args);
            slots.push(memory);
            let n = resume_count(true, false, slots.len(), 0).ok_or("stack overflow")?;
            return Ok((4, n.to_le_bytes().to_vec()));
        }
        if needs_body && let Some(body) = slots.pop() {
            self.threads.states.insert(id, State::New(body));
        }
        // Keep the prefix with the thread across yields and collections.
        // A self-close can discard it before returning to this request.
        match self.threads.peer_prefix.entry(id) {
            std::collections::hash_map::Entry::Occupied(_) => {
                self.threads.swap_peer_slots(id, slots);
                slots.clear();
            }
            std::collections::hash_map::Entry::Vacant(entry) => {
                if !slots.is_empty() {
                    entry.insert(std::mem::take(slots));
                }
            }
        }
        // A self-close can consume the base markers before resume returns.
        let parked = !closing.is_empty();
        if parked {
            self.peer
                .as_mut()
                .unwrap()
                .closing
                .insert(id, std::mem::take(closing));
        }
        // The thread now owns the prefix and the continuing frame.
        // Keeping the exposed row would pin replaced continuation slots.
        self.roots.clear_host_stack(stack);
        let outcome = self.resume_target(id, args, main);
        let slots = &mut stack.values;
        if parked {
            *closing = self
                .peer
                .as_mut()
                .unwrap()
                .closing
                .remove(&id)
                .unwrap_or_default();
        }
        let (status, values) = match outcome {
            Ok(out) => (self.host_status(id), out),
            Err(err) => {
                let status = self.host_status(id);
                slots.clear();
                let mut frame = self.threads.test_slots.remove(&id).unwrap_or_default();
                frame.push(err);
                if let Some(State::Failed(_, saved, kind @ Failure::Runtime)) =
                    self.threads.states.get_mut(&id)
                {
                    *saved = Value::Nil;
                    *kind = Failure::Exposed;
                }
                (status, frame)
            }
        };
        let yielded = values.len();
        if status == 1 {
            self.threads.peer_prefix.entry(id).or_default();
            self.threads.expose_peer_slots(id, slots);
        } else if status == 0
            && let Some(prefix) = self.threads.peer_prefix.remove(&id)
        {
            *slots = prefix;
        }
        slots.extend(values);
        let n = resume_count(true, status == 1, slots.len(), yielded).ok_or("stack overflow")?;
        Ok((status, n.to_le_bytes().to_vec()))
    }
    fn close_error(&mut self, id: usize, slots: &[Value]) -> Option<Rc<Vec<u8>>> {
        match self.threads.states.get_mut(&id) {
            Some(State::Failed(_, Value::Bytes(s), Failure::Memory)) => Some(s.clone()),
            Some(State::Failed(_, error, Failure::Runtime | Failure::Exposed)) => {
                // luaD_seterrorobj reads top - 1 for LUA_ERRRUN. If the
                // caller popped every slot, that is the failed function.
                let top = slots.last().or_else(|| {
                    if id == self.threads.current {
                        self.debug_state.stack.last()
                    } else {
                        self.threads
                            .debug
                            .get(&id)
                            .and_then(|state| state.stack.last())
                    }
                });
                if let Some(value) = top {
                    *error = value.clone();
                }
                None
            }
            _ => None,
        }
    }

    pub(super) fn host_reset(
        &mut self,
        id: usize,
        slots: &mut Values,
        closing: &mut Vec<usize>,
        shutdown: bool,
    ) -> Result<i64> {
        // A main state driven by lua_resume has a base recovery point
        // too. Limit this exception to the active C host entry.
        if id == 0
            && self.threads.current == id
            && self
                .threads
                .peer_failure
                .as_ref()
                .is_some_and(|f| f.id == id)
        {
            self.threads.self_close = Some(id);
            return Err("coroutine closed itself".into());
        }
        let failed = self.close_error(id, slots);
        let main = id == 0 && self.depth == 0;
        if !closing.is_empty()
            && (id != self.threads.current || main)
            && !matches!(self.threads.states.get(&id), Some(State::Active))
        {
            self.threads
                .peer_prefix
                .entry(id)
                .or_insert_with(|| slots.clone());
            self.peer
                .as_mut()
                .unwrap()
                .closing
                .insert(id, std::mem::take(closing));
        }
        if self.threads.visible_callback(id) {
            self.threads.swap_peer_slots(id, slots);
        }
        let err = self.close_target(id, main, shutdown)?;
        *slots = Vec::new();
        if let Some(e) = err {
            // A closer can replace the original error. Preserve the
            // allocator status only if the same object survived.
            let same = matches!(&e, Value::Bytes(s)
                if failed.is_some_and(|original| Rc::ptr_eq(&original, s)));
            let status = if same || self.host_allocation_error(&e) {
                4
            } else {
                2
            };
            slots.push(e);
            Ok(status)
        } else {
            Ok(0)
        }
    }
}

#[cfg(test)]
#[test]
fn normal_and_unwinding_close_failures_charge_different_handler_depths() -> super::Result<()> {
    let source = br#"
        local function run(kind, depth)
            local active
            local counts={}
            local function handler(e)
               if e=="body" or e=="inner" or e=="outer" then
                  active=e
                  counts[e]=0
               end
               counts[active]=counts[active]+1
               if e=="C stack overflow" then return active end
               error("retry",0)
            end
            local function f()
               local outer <close> = setmetatable({},{__close=function() error("outer",0) end})
               local inner <close> = setmetatable({},{__close=function() error("inner",0) end})
               if kind=="error" then error("body",0) end
            end
            local ok,r=xpcall(f,handler)
            assert(not ok and r=="outer")
            assert(counts.outer==depth, "outer "..counts.outer)
            if kind=="error" then
                assert(counts.body==depth and counts.inner==depth)
            else
                assert(counts.inner==depth-1, "inner "..counts.inner)
            end
        end
        for _,k in ipairs{"normal","error"} do
            run(k,197)
            coroutine.wrap(run)(k,196)
            assert(pcall(run,k,196))
        end
    "#;
    Lua::new().run(source)?;
    let p = crate::codegen::compile_chunk(source, b"=close-depth")?;
    crate::validate::validate(&p)?;
    Lua::new().run_bytecode(&crate::chunk::dump(&p, false)?)?;
    Ok(())
}

#[test]
fn error_closers_see_the_markers_after_the_handler_and_before_upvalue_writes() -> Result<()> {
    let source = br#"
local mt={__close=function(s,e) result=s.tag end}
local capture
local function f(mode)
    local first <close> = setmetatable({tag='old'},mt)
    capture=function() return first end
    local second <close> = setmetatable({}, {__close=function()
        debug.setupvalue(capture,1,setmetatable({tag='new'},mt))
        collectgarbage()
    end})
    if mode=='pause' then coroutine.yield('pause') end
    error('bad',0)
end
local function go()
    result=nil
    local ok,e=pcall(f)
    assert(not ok and e=='bad' and result=='old' and capture().tag=='new')
    result=nil
    ok,e=xpcall(f,function(e)
        debug.setupvalue(capture,1,setmetatable({tag='handler'},mt))
        return 'changed'
    end)
    assert(not ok and e=='changed' and result=='handler' and capture().tag=='new')
end
go()
coroutine.wrap(go)()
for _,mode in ipairs{'pause','fail'} do
    result=nil
    local c=coroutine.create(f)
    local ok,e=coroutine.resume(c,mode)
    if mode=='pause' then assert(ok and e=='pause') else assert(not ok and e=='bad') end
    ok,e=coroutine.close(c)
    if mode=='pause' then assert(ok) else assert(not ok and e=='bad') end
    assert(result=='old' and capture().tag=='new')
end
"#;
    Lua::new().run(source)?;
    let p = crate::codegen::compile_chunk(source, b"=error-slots")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&p, false)?)?;
    Ok(())
}

#[test]
fn reset_clears_debug_callers_and_only_normal_close_has_a_metamethod_name() -> Result<()> {
    let source = br#"
local seen=0
local function f(mode)
    local guard <close> = setmetatable({},{__close=function()
        local here=debug.getinfo(1,'n')
        local caller=debug.getinfo(2,'S')
        if mode=='return' then
            assert(here.name=='close' and here.namewhat=='metamethod')
            assert(caller.what=='Lua')
        else
            assert(here.name==nil and here.namewhat=='')
            if mode=='caught' then assert(caller.what=='C')
            else assert(caller==nil) end
        end
        seen=seen+1
    end})
    if mode=='pause' then coroutine.yield('pause') end
    if mode=='self' then coroutine.close(coroutine.running()) end
    if mode=='fail' or mode=='caught' then error('bad',0) end
end
f('return')
local ok,e=pcall(f,'caught')
assert(not ok and e=='bad')
for _,mode in ipairs{'pause','fail','self'} do
    local co=coroutine.create(f)
    local success=coroutine.resume(co,mode)
    assert(success==(mode~='fail'))
    local closed=coroutine.close(co)
    assert(closed==(mode~='fail'))
end
assert(seen==5)
"#;
    Lua::new().run(source)?;
    let p = crate::codegen::compile_chunk(source, b"=close-names")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&p, false)?)?;
    Ok(())
}
