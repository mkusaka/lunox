//! Cooperative suspension of register frames. No replay or host threads.
use super::bytevm::{ByteExit, Frame};
use super::gmatch::{SubstitutionFrame, SubstitutionStep};
use super::{
    DeferredMap, ExtremeScan, ExtremeStep, Lua, Rc, Result, Slot, Value, Values, bytes,
    locals::Bindings, truth,
};
use crate::collectable::ThreadParts;
use crate::kernels::accounting::{
    DispatchDepth, enter_dispatch_depth, enter_run, leave_dispatch_depth, protected_dispatch_floor,
    repay_boundary, repay_call, repay_region, repay_substitution,
};
use crate::kernels::handler_frames::{
    pop_heap_rows, pop_traced_row, trace_entry, traced_at, trim_traced_rows,
};
#[cfg(feature = "c-host")]
use crate::kernels::host_threads::resume_count;
use crate::kernels::iterator_return::iterator_prefix;
pub(super) use crate::kernels::protected::forward_protected_overflow;
use crate::kernels::protected::{normal_close_depth, recovery_handler, resume_closer};
use crate::kernels::reachability::{ThreadPart, scan_thread};
use crate::kernels::return_route::{ReturnTo, return_to};
use crate::kernels::scoped::scoped;
use crate::kernels::transitions::{
    ChildStep, Failure, Follow, ResetStep, SpareStack, State, Unwound, admit_library_callback,
    admit_substitution, begin_thread_close, catching_boundary, close_refusal, drive_children,
    enter_pairs, enter_protected, enter_protected_run, enter_resume_guards, enter_resume_level,
    exchange, follow, kind, leave_boundary, leave_frame, leave_protected_run, native_reply,
    new_spare_stack, pairs_results, park_activation, park_child, pop_frame, publish, push_frame,
    rebase_pairs, recover_closer, recover_frames, rejoin_unwound, reset_frames, resume_body_error,
    resume_reply, resume_thread_state, return_success, store_state,
};
#[cfg(feature = "c-host")]
use crate::kernels::transitions::{host_entry, protected_count};

pub(crate) enum Activation {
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
    // A synchronous scope ended. Its targets wait in declaration order.
    // Coroutine recovery owns detached cells that it clears as it consumes them.
    Closers(Vec<Slot>, bool),
}

impl Activation {
    fn trace(&self, visit: &mut impl FnMut(&Value)) {
        match self {
            Self::Lua(f) => f.trace(visit),
            Self::Api(f) => f.trace(visit),
            Self::Substitution(f) => f.trace(visit),
            Self::Closing(handler, _) => visit(handler),
            Self::Protected(Some(handler), _) => handler.trace(visit),
            Self::Pairs(row) => {
                for (_, slot) in row.0.iter() {
                    visit(&slot.borrow());
                }
            }
            Self::Closers(slots, _) => {
                for slot in slots {
                    visit(&slot.borrow());
                }
            }
            Self::Forward | Self::Protected(None, _) => {}
            #[cfg(feature = "c-host")]
            Self::Call(_) => {}
        }
    }
}

// Library callbacks park editable operands and use the same native charge.
pub(crate) struct PairsSlots(Bindings, pub(crate) bool, Option<LibraryCallback>);

struct LibraryCallback {
    mark: super::gc::Mark,
    continuation: LibraryContinuation,
}

enum LibraryContinuation {
    Iterator { prefix: usize },
    Extreme(ExtremeScan),
}

impl Drop for PairsSlots {
    fn drop(&mut self) {
        for (_, slot) in self.0.iter() {
            slot.replace(Value::Nil);
        }
    }
}

pub(crate) type Stack = Vec<Activation>;

// Copy live close registrations into private cells before recovery. Root
// the resulting cells only after this handoff, so consuming one can clear it.
fn detach_recovery_slots(stack: &mut [Activation]) -> bool {
    let mut changed = false;
    for activation in stack {
        match activation {
            Activation::Lua(frame) => changed |= frame.detach_failed_closers(),
            Activation::Closers(slots, detached) if !*detached => {
                for slot in slots {
                    let value = slot.borrow().clone();
                    *slot = Slot::new(value.into());
                }
                *detached = true;
                changed = true;
            }
            _ => {}
        }
    }
    changed
}

pub(crate) enum ProtectedHandler {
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

/// Diagnostics keep an empty allocation for subsequent deep calls. Never
/// retain an activation (and thus never extend a guest object's lifetime).
pub(super) struct TestFrames {
    spare: SpareStack,
    active: usize,
}

impl Default for TestFrames {
    fn default() -> Self {
        Self {
            spare: new_spare_stack(0),
            active: 0,
        }
    }
}

impl TestFrames {
    pub(super) fn capacity(&self) -> usize {
        self.active + self.spare.buffer().capacity()
    }
}

const ERROR_RESERVE: usize = 200;

pub(super) const STACK_OVERFLOW: &str = "stack overflow";

pub(super) fn is_stack_overflow(message: &str) -> bool {
    message == STACK_OVERFLOW || message.ends_with(": stack overflow")
}

struct Parts<'a, F> {
    threads: &'a Threads,
    id: usize,
    visit: F,
}

impl<F: FnMut(&Value)> ThreadParts for Parts<'_, F> {
    #[inline]
    fn part(&mut self, part: ThreadPart) {
        let (threads, id, visit) = (self.threads, self.id, &mut self.visit);
        match part {
            ThreadPart::Prefix =>
            {
                #[cfg(feature = "c-host")]
                if let Some(values) = threads.peer_prefix.get(&id) {
                    values.iter().for_each(visit);
                }
            }
            ThreadPart::Unwound => {
                if id == threads.current {
                    for entry in &threads.unwound {
                        entry.trace(visit);
                    }
                }
            }
            ThreadPart::Slots => {
                if let Some(values) = threads.test_slots.get(&id) {
                    values.iter().for_each(visit);
                }
            }
            ThreadPart::Debug => {
                if let Some(debug) = threads.debug.get(&id) {
                    debug.trace(visit);
                }
            }
            ThreadPart::State => {
                let stack = match threads.states.get(&id) {
                    Some(State::New(f)) => return visit(f),
                    Some(State::Failed(stack, e, _)) => {
                        visit(e);
                        stack
                    }
                    Some(State::Suspended(stack)) => stack,
                    _ => return,
                };
                for activation in stack {
                    activation.trace(visit);
                }
            }
        }
    }
}

#[derive(Default)]
pub(super) struct Threads {
    pub(super) current: usize,
    pub(super) overflow_handler: Option<usize>,
    debug: DeferredMap<usize, super::debug::DebugState>,
    self_close: Option<usize>,
    // The native level of the latest self-close. Its reset runs from there.
    self_close_depth: usize,
    // The thread whose frames finish_close is closing.
    resetting: Option<usize>,
    // The next C close list run belongs to a frame that a reset discards.
    pub(super) reset_list: bool,
    pub(super) yield_depth: Option<usize>,
    next: usize,
    states: DeferredMap<usize, State>,
    // Frames of the running thread that failed with no recovery point,
    // innermost first. lua_resume hands them to the failed state.
    unwound: Stack,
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
    // Slots below a resumed function are hidden while its activation
    // is suspended. They still belong to the coroutine and are GC roots.
    #[cfg(feature = "c-host")]
    peer_prefix: DeferredMap<usize, Values>,
    pub(super) api_request: Option<(Option<Value>, Box<super::test_api::ApiContinuation>)>,
}

impl Threads {
    pub(super) fn retain_closers(&mut self, slots: Vec<Slot>, detached: bool) {
        push_frame(&mut self.unwound, Activation::Closers(slots, detached));
    }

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
                    // Lua and native frames can separate failed C calls.
                    // Each retained row records its own debug position.
                    if !failed {
                        return None;
                    }
                    return stack.iter_mut().rev().find_map(|entry| match entry {
                        Activation::Api(frame)
                            if frame.debug_index.is_some_and(|i| i + 1 == target) =>
                        {
                            Some(frame.peer_values())
                        }
                        _ => None,
                    });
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

    #[cfg(feature = "c-host")]
    pub(super) fn unwinding(&self) -> bool {
        !self.unwound.is_empty()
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

    pub(super) fn trace(&self, id: usize, visit: impl FnMut(&Value)) {
        scan_thread(&mut Parts {
            threads: self,
            id,
            visit,
        });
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
    // A resume that the run loop performs without Rust recursion.
    Resume(ResumeRequest),
}

struct ResumeRequest {
    thread: usize,
    args: Values,
    call: ResumeCall,
}

// The part of a library resume call that outlives the resumed thread's run.
struct ResumeCall {
    target: Value,
    wrapper: bool,
    rows: usize,
    mark: super::gc::Mark,
}

// What entering a thread changed, for leaving it.
struct Entry {
    id: usize,
    caller: (usize, bool),
    mark: super::gc::Mark,
    yield_depth: Option<usize>,
    guards: Option<usize>,
    outer_depth: usize,
    native_floor: usize,
    #[cfg(feature = "c-host")]
    parent: (bool, usize),
}

// A resumed thread, run while its resumer waits on the heap.
struct Child {
    stack: Stack,
    entry: Entry,
    call: ResumeCall,
    dispatch_depth: DispatchDepth,
}

pub(crate) trait FailedRows<T> {
    fn inspectable(entry: &T) -> bool;
    fn publish_failed(&mut self, entry: T) -> bool;
}

pub(crate) trait HeapRows {
    fn pop_heap_row(&mut self);
}

impl HeapRows for super::debug::DebugState {
    #[inline(always)]
    fn pop_heap_row(&mut self) {
        self.pop();
    }
}

pub(crate) trait ChildLoop<C, A, R, S> {
    fn step(&mut self, children: &mut Vec<C>, action: A) -> ChildStep<R, S>;
    fn push_child(&mut self, children: &mut Vec<C>, request: R) -> A;
    fn resume_parent(&mut self, child: C, stop: S) -> A;
}

struct ResumeDriver<'a> {
    vm: &'a mut Lua,
    root: &'a mut Stack,
    floor: usize,
    coroutine: bool,
    traced: &'a mut Vec<usize>,
    synchronous: bool,
}

impl ChildLoop<Child, Result<ByteExit>, ResumeRequest, Result<Stop>> for ResumeDriver<'_> {
    #[inline(always)]
    fn step(
        &mut self,
        children: &mut Vec<Child>,
        action: Result<ByteExit>,
    ) -> ChildStep<ResumeRequest, Result<Stop>> {
        // A resumed thread is yieldable, so it records no traced rows.
        let mut untraced = Vec::new();
        let (stack, floor, coroutine, traced, synchronous) = match children.last_mut() {
            Some(child) => (
                &mut child.stack,
                child.entry.native_floor,
                true,
                &mut untraced,
                false,
            ),
            None => (
                &mut *self.root,
                self.floor,
                self.coroutine,
                &mut *self.traced,
                self.synchronous,
            ),
        };
        match self
            .vm
            .run_thread(stack, action, floor, coroutine, traced, synchronous)
        {
            Ok(Stop::Resume(request)) => ChildStep::Resume(request),
            stop => ChildStep::Stop(stop),
        }
    }

    #[inline(always)]
    fn push_child(
        &mut self,
        children: &mut Vec<Child>,
        request: ResumeRequest,
    ) -> Result<ByteExit> {
        self.vm.enter_child(request, children)
    }

    #[inline(always)]
    fn resume_parent(&mut self, child: Child, stop: Result<Stop>) -> Result<ByteExit> {
        self.vm.leave_child(child, stop)
    }
}

pub(crate) trait RecoveryClosing<T> {
    fn recovery_step(
        &mut self,
        stack: &mut Stack,
        step: Unwound,
        message: String,
    ) -> std::result::Result<String, T>;
}

type RecoveryAction = Result<(ByteExit, Option<&'static str>)>;

struct Recovering<'a> {
    vm: &'a mut Lua,
    coroutine: bool,
}

impl RecoveryClosing<RecoveryAction> for Recovering<'_> {
    fn recovery_step(
        &mut self,
        stack: &mut Stack,
        step: Unwound,
        message: String,
    ) -> std::result::Result<String, RecoveryAction> {
        let vm = &mut *self.vm;
        match step {
            Unwound::Closer(value) => {
                // A deleted method still attempts a call. Dispatch nil
                // through __call or raise a fresh protected error.
                let method = vm.metamethod(&value, "__close");
                let error = vm.take_protected_error(&message);
                vm.roots.value(&error);
                Err(Ok(recover_closer(
                    stack,
                    &mut vm.native_depth,
                    vm.sync_dispatches,
                    self.coroutine,
                    method,
                    value,
                    (error, message),
                )))
            }
            Unwound::Frame(Activation::Api(frame)) => frame
                .unwind(vm, Err(message))
                .err()
                .ok_or_else(|| Err("missing coroutine error".into())),
            Unwound::Frame(Activation::Lua(mut frame)) => {
                let outer = exchange(&mut vm.close_dispatch_floor, vm.sync_dispatches);
                let result = frame.close::<()>(vm, Err(message));
                vm.close_dispatch_floor = outer;
                result
                    .err()
                    .ok_or_else(|| Err("missing coroutine error".into()))
            }
            Unwound::Frame(Activation::Substitution(frame)) => {
                vm.roots.restore(frame.mark());
                Ok(message)
            }
            Unwound::Frame(Activation::Pairs(PairsSlots(
                _,
                _,
                Some(LibraryCallback { mark, .. }),
            ))) => {
                vm.roots.restore(mark);
                Ok(message)
            }
            Unwound::Frame(_) => Ok(message),
        }
    }
}

pub(crate) trait ResetClosing {
    fn close_step(&mut self, step: Unwound, outcome: Result<()>) -> ResetStep;
}

impl ResetClosing for Lua {
    fn close_step(&mut self, step: Unwound, outcome: Result<()>) -> ResetStep {
        let outcome = match step {
            // The call of the close method is itself a native level.
            Unwound::Closer(value) => {
                match close_refusal(self.native_depth, self.sync_dispatches) {
                    Some(error) => {
                        self.pending_error = None;
                        Err(error.into())
                    }
                    None => self.unwind(vec![value], outcome),
                }
            }
            Unwound::Frame(Activation::Api(frame)) => {
                self.threads.reset_list = true;
                let closed = frame.close(self, outcome);
                self.threads.reset_list = false;
                closed
            }
            Unwound::Frame(Activation::Lua(mut frame)) => frame.close(self, outcome),
            Unwound::Frame(_) => return ResetStep::Continue(outcome),
        };
        if self.threads.closing_self() {
            self.threads.self_close = None;
            self.native_depth = self.threads.self_close_depth + 1;
            self.sync_dispatches = 0;
            self.pending_error = None;
            drop(outcome);
            let mut frames = std::mem::take(&mut self.threads.unwound);
            self.activate_stack(&mut frames);
            self.detach_failed_region(&mut frames, 0);
            ResetStep::Restart(frames)
        } else {
            ResetStep::Continue(outcome)
        }
    }
}

impl Lua {
    // Keep the failing activation stack alive while running a message
    // handler. Native calls from the handler can use a smaller heap stack.
    // The ordinary frame buffer is restored when protection returns.
    fn with_overflow_stack<T>(&mut self, stack: &Stack, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.test_heap.as_mut().map(|memory| {
            let active = memory.frames.active + stack.capacity();
            let spare = new_spare_stack(ERROR_RESERVE);
            exchange(&mut memory.frames, TestFrames { spare, active })
        });
        let result = f(self);
        if let Some(frames) = saved {
            exchange(&mut self.test_heap_mut().frames, frames);
        }
        result
    }

    // Deep non-tail recursion uses the same heap frames as a coroutine.
    // This entry point cannot suspend across a host or AST boundary.
    pub(super) fn run_deep_call(&mut self, target: Value, args: Values) -> Result<Values> {
        let mut stack = self
            .test_heap
            .as_mut()
            .map(|m| m.frames.spare.take())
            .unwrap_or_default();
        let action = ByteExit::TailCall(target, args);
        let result = match self.run_protected_stack(&mut stack, action) {
            Ok(Stop::Return(values)) => {
                if let Some(memory) = &mut self.test_heap
                    && stack.capacity() > memory.frames.spare.buffer().capacity()
                {
                    debug_assert!(stack.is_empty());
                    memory.frames.spare.store(stack);
                }
                return Ok(values);
            }
            Ok(Stop::Yield(_) | Stop::Resume(_)) => {
                Err("attempt to yield across a non-yieldable boundary".into())
            }
            Err(message) => Err(message),
        };
        if result.is_err() && self.unrecoverable() {
            self.threads.unwound.extend(stack.into_iter().rev());
            return result;
        }
        // The first heap activation already occupies the caller's debug
        // slot. Retain the other Lua positions for the outer xpcall handler.
        if self.debug_state.failed.is_some() {
            // Preserve live Lua cells for a normal xpcall. An overflow
            // uses the existing emergency path and its rendered trace.
            let inspectable = result
                .as_ref()
                .is_err_and(|message| !is_stack_overflow(message) || self.pending_error.is_some())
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
            && is_stack_overflow(message)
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
        if result.as_ref().is_err_and(|e| is_stack_overflow(e)) {
            self.debug_state.shrink_slots();
        }
        stack
            .into_iter()
            .rev()
            .fold(result, |outcome, activation| match activation {
                Activation::Lua(mut frame) => frame.close(self, outcome),
                Activation::Api(_) => outcome,
                #[cfg(feature = "c-host")]
                Activation::Call(_) => outcome,
                Activation::Substitution(_)
                | Activation::Pairs(_)
                | Activation::Forward
                | Activation::Protected(_, _)
                | Activation::Closing(..)
                | Activation::Closers(..) => outcome,
            })
    }

    // An error with no recovery point ends the running coroutine. Lua
    // keeps its frames and close list until the thread is reset.
    pub(super) fn unrecoverable(&self) -> bool {
        self.debug_state.guards == Some(0)
            && !self.threads.closing_self()
            && self.exit_request.is_none()
    }

    pub(super) fn retain_frame(&mut self, frame: Frame) {
        self.threads.unwound.push(Activation::Lua(Box::new(frame)));
    }

    // The outer native call already has a debug frame. Nested library calls
    // and their Lua callbacks own separate slots in the same execution loop.
    pub(super) fn run_substitution(&mut self, frame: Box<SubstitutionFrame>) -> Result<Values> {
        self.run_library_callback(
            vec![Activation::Substitution(frame)],
            ByteExit::Return(Vec::new()),
        )
    }

    pub(super) fn run_unnamed_library_callback(
        &mut self,
        method: Value,
        args: Values,
    ) -> Result<Values> {
        self.sync_dispatches += 1;
        let result =
            self.run_library_callback(vec![Activation::Forward], ByteExit::TailCall(method, args));
        self.sync_dispatches -= 1;
        result
    }

    fn run_library_callback(&mut self, mut stack: Stack, action: ByteExit) -> Result<Values> {
        let floor = enter_run(&mut self.native_depth, 0);
        let dispatches = self.sync_dispatches;
        let mut traced = Vec::new();
        self.library_dispatches += 1;
        let mut result = self.resume_traced(&mut stack, action, floor, false, &mut traced, true);
        self.library_dispatches -= 1;
        if let Err(message) = result {
            if self.unrecoverable() {
                self.native_depth = floor;
                self.sync_dispatches = dispatches;
                self.threads.unwound.extend(stack.into_iter().rev());
                return Err(message);
            }
            result = Err(message);
        }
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
        pop_heap_rows(&mut self.debug_state, traced.len());
        match result {
            Ok(Stop::Return(values)) => Ok(values),
            Ok(Stop::Yield(_) | Stop::Resume(_)) => {
                Err("attempt to yield across a C-call boundary".into())
            }
            Err(message) => {
                self.detach_failed_region(&mut stack, 0);
                let mut outcome = Err(message);
                for activation in stack.into_iter().rev() {
                    match activation {
                        Activation::Lua(mut frame) => outcome = frame.close(self, outcome),
                        Activation::Substitution(frame) => self.roots.restore(frame.mark()),
                        Activation::Pairs(PairsSlots(_, _, Some(LibraryCallback { mark, .. }))) => {
                            self.roots.restore(mark)
                        }
                        _ => {}
                    }
                }
                outcome
            }
        }
    }

    fn detach_failed_region(&mut self, stack: &mut Stack, base: usize) {
        if detach_recovery_slots(&mut stack[base..]) {
            self.activate_stack(stack);
        }
    }

    fn activate_stack(&mut self, stack: &mut Stack) {
        self.activate_frames::<false>(stack);
    }

    fn activate_frames<const RESUMING: bool>(&mut self, stack: &mut Stack) {
        for activation in stack {
            match activation {
                Activation::Lua(frame) => {
                    if RESUMING {
                        crate::kernels::continuation::resume_native_tail(
                            &mut frame.suspension.waiting,
                        );
                    }
                    frame.activate(self);
                }
                Activation::Api(frame) => frame.activate(&mut self.roots),
                Activation::Substitution(frame) => frame.activate(&mut self.roots),
                Activation::Closing(handler, _) => self.roots.value(handler),
                Activation::Protected(Some(handler), _) => handler.activate(&mut self.roots),
                Activation::Pairs(row) => {
                    for (_, slot) in row.0.iter() {
                        self.roots.slot(slot);
                    }
                }
                Activation::Closers(slots, _) => {
                    for slot in slots {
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
        #[cfg(feature = "c-host")]
        let peer_callee = {
            let mut frames = std::mem::take(&mut self.threads.peer_callee);
            if !frames.is_empty() {
                self.activate_stack(&mut frames);
                self.debug_state.add_guards(protected_count(&frames));
            }
            frames
        };
        #[cfg(not(feature = "c-host"))]
        let peer_callee = Vec::new();
        Ok(park_activation(
            stack,
            Activation::Api(continuation),
            peer_callee,
            callee,
            args,
        )
        .map_err(Stop::Yield))
    }

    // The initial synchronous function already owns a debug slot. Every
    // later activation gets its own, and keeps it through return or
    // recovery.
    fn trace_heap_entry(&self, stack: &[Activation], traced: &mut Vec<usize>) -> bool {
        trace_entry(
            traced,
            stack.len(),
            self.threads.yield_depth == Some(self.depth + 1),
        )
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
        debug_assert!(native_floor <= self.native_depth);
        let mut redirects = 0;
        let mut tail = false;
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let mut hook_caller_base = None;
        let mut name = None;
        loop {
            if let ByteExit::TailCall(Value::Native(_), args) = &action {
                self.check_native_stack(args.len())
                    .map_err(|error| match stack.last() {
                        Some(Activation::Lua(caller)) if is_stack_overflow(&error) => {
                            self.instruction_error(caller, error)
                        }
                        _ => error,
                    })?;
            }
            let tail_results = match action {
                ByteExit::TailCall(Value::Native("dofile"), mut args) => {
                    if self.trace_heap_entry(stack, traced) {
                        self.debug_state.push(Value::Native("dofile"));
                        self.transfer_hook("call", &mut args)?;
                    }
                    let target = self.dofile_chunk(args)?;
                    push_frame(stack, Activation::Forward);
                    action = ByteExit::TailCall(target, vec![]);
                    continue;
                }
                ByteExit::TailCall(target @ Value::Native("pairs"), mut args)
                    if !args.is_empty() =>
                {
                    let visible = self.trace_heap_entry(stack, traced);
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
                    if charged
                        && let Some(error) =
                            super::native_call_full(self.native_depth, self.sync_dispatches)
                    {
                        return Err(error.into());
                    }
                    enter_pairs(
                        stack,
                        &mut self.native_depth,
                        PairsSlots(bindings, charged, None),
                    );
                    action = if let Some(method) = method {
                        ByteExit::TailCall(method, vec![value])
                    } else {
                        ByteExit::Return(vec![Value::Native("next"), value, Value::Nil, Value::Nil])
                    };
                    continue;
                }
                ByteExit::TailCall(Value::Native("coroutine.yield"), mut args)
                    if self.threads.yield_depth == Some(self.depth + 1) =>
                {
                    self.roots.values(&args);
                    self.debug_state.push(Value::Native("coroutine.yield"));
                    self.transfer_hook("call", &mut args)?;
                    return Ok(Stop::Yield(args));
                }
                ByteExit::TailCall(Value::Native(name @ ("pcall" | "xpcall")), mut args)
                    if Self::valid_protection(name, &args) =>
                {
                    if self.trace_heap_entry(stack, traced) {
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
                            false,
                            handler.is_some(),
                            self.threads.yield_depth == Some(self.depth + 1),
                        )
                    {
                        push_frame(stack, Activation::Forward);
                        action = ByteExit::Return(vec![Value::Bool(false), bytes(error)]);
                        continue;
                    }
                    if let Some(f) = &handler {
                        self.roots.value(f);
                    }
                    // pcall inserts a success slot; xpcall also retains the
                    // original function and handler below the duplicated call.
                    self.debug_state.stack_func += if handler.is_some() { 4 } else { 2 };
                    enter_protected(
                        stack,
                        &mut self.native_depth,
                        handler.map(ProtectedHandler::Value),
                    );
                    self.debug_state.add_guards(1);
                    if let Some(error) = overflow {
                        // Recovery runs the installed handler. When the
                        // call is yieldable it also restores the resumer's
                        // depth before continuing the coroutine.
                        return Err(error.into());
                    }
                    action = ByteExit::TailCall(target, args.collect());
                    continue;
                }
                ByteExit::TailCall(target @ Value::Native("ipairsaux"), mut args)
                    if synchronous_library && self.standalone_library_callbacks() =>
                {
                    let mark = self.roots.mark();
                    self.roots.values(&args);
                    self.trace_heap_entry(stack, traced);
                    self.debug_state.push(target.clone());
                    self.debug_state.set_call_name(name.take());
                    self.debug_state.locals.last_mut().unwrap().redirects = redirects;
                    self.entry_hook(&target, &mut args)?;
                    if !tail
                        && redirects == 0
                        && let Some(Activation::Lua(caller)) = stack.last()
                    {
                        caller.release_arguments(self, &target, &args);
                    }
                    let index = match crate::stdlib::integer(&super::at(&args, 1)) {
                        Ok(number) => Value::Int(number.wrapping_add(1)),
                        Err(reason) => {
                            return self
                                .base_integer_error("ipairsaux", args, 2, &reason)
                                .map(Stop::Return);
                        }
                    };
                    match self.lookup_op(super::at(&args, 0), index.clone()) {
                        Ok(super::meta::Operation::Ready(value)) => {
                            let mut values = self.iterator_result(index, value);
                            self.transfer_hook("return", &mut values)?;
                            self.debug_state.pop();
                            traced.pop();
                            self.roots.restore(mark);
                            self.roots.values(&values);
                            action = ByteExit::Return(values);
                        }
                        Ok(super::meta::Operation::Call(method, arguments, _)) => {
                            args.push(index);
                            let base = self.debug_state.locals.last().unwrap().bindings.len();
                            let mut slots = super::meta::NativeCallbackSlots::new(Some(mark));
                            slots.expose(self, &args);
                            if let Some(error) =
                                super::native_call_full(self.native_depth, self.sync_dispatches)
                            {
                                if error == "C stack overflow" {
                                    let site = self.error_location(0);
                                    return Err(self.operand_error(site, error.into(), None));
                                }
                                return Err(error.into());
                            }
                            let bindings = self.debug_state.locals.last().unwrap().bindings.clone();
                            enter_pairs(
                                stack,
                                &mut self.native_depth,
                                PairsSlots(
                                    bindings,
                                    true,
                                    Some(LibraryCallback {
                                        mark,
                                        continuation: LibraryContinuation::Iterator {
                                            prefix: base,
                                        },
                                    }),
                                ),
                            );
                            redirects = 0;
                            action = ByteExit::TailCall(method, arguments);
                        }
                        Err(message) => {
                            args.push(index);
                            return self.primitive_failure(args, message).map(Stop::Return);
                        }
                    }
                    continue;
                }
                ByteExit::TailCall(
                    target @ Value::Native(name_ @ ("math.min" | "math.max")),
                    mut args,
                ) if synchronous_library && self.standalone_library_callbacks() => {
                    let mark = self.roots.mark();
                    self.roots.values(&args);
                    self.trace_heap_entry(stack, traced);
                    self.debug_state.push(target.clone());
                    self.debug_state.set_call_name(name.take());
                    self.debug_state.locals.last_mut().unwrap().redirects = redirects;
                    self.entry_hook(&target, &mut args)?;
                    if !tail
                        && redirects == 0
                        && let Some(Activation::Lua(caller)) = stack.last()
                    {
                        caller.release_arguments(self, &target, &args);
                    }
                    if args.is_empty() {
                        return self.base_argument(name_, args, 1, None).map(Stop::Return);
                    }
                    let mut scan = ExtremeScan::new(name_ == "math.max");
                    action = match self.scan_extreme(&mut scan, args.len(), |i| args[i].clone()) {
                        Ok(ExtremeStep::Winner(value)) => {
                            let mut values = vec![value];
                            self.transfer_hook("return", &mut values)?;
                            self.debug_state.pop();
                            traced.pop();
                            self.roots.restore(mark);
                            self.roots.values(&values);
                            ByteExit::Return(values)
                        }
                        Ok(ExtremeStep::Compare(method, operands)) => {
                            let mut slots = super::meta::NativeCallbackSlots::new(Some(mark));
                            slots.expose(self, &args);
                            let bindings = self.debug_state.locals.last().unwrap().bindings.clone();
                            let mut row = PairsSlots(
                                bindings,
                                false,
                                Some(LibraryCallback {
                                    mark,
                                    continuation: LibraryContinuation::Extreme(scan),
                                }),
                            );
                            let refusal = admit_library_callback(
                                &mut self.native_depth,
                                self.sync_dispatches,
                                &mut row.1,
                            );
                            push_frame(stack, Activation::Pairs(row));
                            if let Some(error) = refusal {
                                return Err(error.into());
                            }
                            ByteExit::TailCall(method, operands)
                        }
                        Err(message) => {
                            return self.primitive_failure(args, message).map(Stop::Return);
                        }
                    };
                    redirects = 0;
                    tail = false;
                    continue;
                }
                ByteExit::TailCall(target @ Value::Native("string.gsub"), mut args)
                    if synchronous_library =>
                {
                    let mark = self.roots.mark();
                    self.roots.values(&args);
                    self.trace_heap_entry(stack, traced);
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
                        push_frame(
                            stack,
                            Activation::Substitution(self.substitution_frame(args, Some(mark))?),
                        );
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
                                    || (matches!(resolved, Value::Native("ipairsaux" | "math.min" | "math.max"))
                                        && self.standalone_library_callbacks())
                            })
                            || !self.forwarded_native(&target, true)) =>
                {
                    let method = self.call_redirect(&target, &mut redirects);
                    #[cfg(feature = "c-host")]
                    if let Err(message) = &method
                        && stack.is_empty()
                        && self.debug_state.stack.is_empty()
                        && self.peer.is_some()
                        && self.debug_state.guards.is_some()
                    {
                        // No call frame was entered. Keep the entire base,
                        // including receivers inserted by earlier redirects.
                        let id = self.threads.current;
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
                        self.byte_functions.get(&id).cloned()
                    } else {
                        None
                    };
                    if let Some(f) = f {
                        let slots = self.check_call_stack(&f, args.len()).map_err(|error| {
                            match stack.last() {
                                Some(Activation::Lua(caller)) if is_stack_overflow(&error) => {
                                    self.instruction_error(caller, error)
                                }
                                _ => error,
                            }
                        })?;
                        if self.trace_heap_entry(stack, traced) {
                            if let Err(error) = self.enter_function(target.clone()) {
                                if traced.last() == Some(&stack.len()) {
                                    traced.pop();
                                }
                                return Err(error);
                            }
                            self.debug_state.set_call_name(name.take());
                            if let Some(locals) = self.debug_state.locals.last_mut() {
                                locals.redirects = redirects;
                                locals.tail_call = tail;
                                #[cfg(all(feature = "c-host", target_os = "linux"))]
                                {
                                    locals.hook_caller_base = hook_caller_base.take();
                                }
                            }
                            self.transfer_hook(if tail { "tail call" } else { "call" }, &mut args)?;
                        } else if tail && let Some(row) = self.debug_state.stack.last_mut() {
                            // The first slot now belongs to the new callee.
                            *row = target.clone();
                            if let Some(locals) = self.debug_state.locals.last_mut() {
                                locals.redirects = redirects;
                                locals.tail_call = true;
                                #[cfg(all(feature = "c-host", target_os = "linux"))]
                                {
                                    locals.hook_caller_base = hook_caller_base.take();
                                }
                            }
                        }
                        // The entry hook is finished. Transfer ownership
                        // before suspension can publish a stale argument.
                        if !tail
                            && redirects == 0
                            && let Some(Activation::Lua(caller)) = stack.last()
                        {
                            caller.release_arguments(self, &target, &args);
                        }
                        let mut frame = Frame::new_at(f, args, slots)?;
                        if let Value::Function(id) = target {
                            frame.owner = Some(id);
                        }
                        #[cfg(all(feature = "c-host", target_os = "linux"))]
                        {
                            frame.inactive = self.enter_call_window(frame.owner);
                        }
                        push_frame(stack, Activation::Lua(Box::new(frame)));
                    } else {
                        if redirects == 0
                            && let Some(thread) = self.flat_resume(&target, &args)
                        {
                            let transfer = !tail && name.is_none();
                            let label = name.take().map(|(n, k)| (n.as_bytes(), k));
                            // The library call runs one Rust level up, as on
                            // the recursive path.
                            self.depth += 1;
                            let started = self
                                .start_resume_call(stack, target, thread, args, transfer, label);
                            self.depth -= 1;
                            match started {
                                Ok(request) => return Ok(Stop::Resume(request)),
                                Err((call, result)) => {
                                    let result = self.finish_resume_call(&call, result);
                                    action = native_reply(result)?;
                                }
                            }
                            continue;
                        }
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
                        let active = if reader || library {
                            protected_dispatch_floor(stack, self.sync_dispatches).and_then(
                                |(index, floor)| {
                                    let Activation::Protected(handler, base) = &stack[index] else {
                                        return None;
                                    };
                                    let lua = base.is_none()
                                        && (synchronous_library
                                            || self.threads.yield_depth == Some(self.depth + 1));
                                    let active = handler.as_ref().map(|handler| {
                                        let (value, slot) = handler.resolve();
                                        let mut active = self.active_handler(value, lua);
                                        // Recovery of a yieldable protection runs on the
                                        // resume loop after the native callback has unwound.
                                        active.defer_closers = library
                                            && !synchronous_library
                                            && self.standalone_library_callbacks()
                                            && self.threads.yield_depth == Some(self.depth + 1)
                                            && base.is_none();
                                        if slot.is_some() {
                                            active.slot = slot;
                                        }
                                        active
                                    });
                                    Some((active, floor))
                                },
                            )
                        } else {
                            None
                        };
                        let trace_library = library
                            && active
                                .as_ref()
                                .is_some_and(|(handler, _)| handler.is_some())
                            && self.debug_state.failed.is_none();
                        let rows = self.debug_state.stack.len();
                        let (result, installed) = scoped(self, active, |vm: &mut Self| {
                            if trace_library {
                                vm.debug_state.failed = Some(Vec::new());
                            }
                            // Every frame has a debug slot. Count the storage of the activations.
                            let previous_usage = if let Some(memory) = &mut vm.test_heap
                                && vm.threads.yield_depth != Some(vm.depth + 1)
                            {
                                let active = memory.frames.active;
                                memory.frames.active += stack.capacity();
                                Some(active)
                            } else {
                                None
                            };
                            let outcome = if !tail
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
                                            | "table.concat"
                                    ) | Value::Function(_)
                                )
                                && let Some(Activation::Lua(caller)) = stack.last()
                                && caller.release_arguments(vm, &target, &args)
                            {
                                vm.invoke_transferred(target.clone(), args)
                            } else {
                                let label = name
                                    .take()
                                    .map(|(n, k): (&str, &'static str)| (n.as_bytes(), k));
                                // A protected activation has no caller argument registers
                                // to move. concat replaces these roots with its editable row.
                                vm.invoke_scoped_with_transfer(
                                    target.clone(),
                                    args,
                                    label,
                                    false,
                                    target == Value::Native("table.concat"),
                                )
                            };
                            if let Ok(values) = &outcome {
                                vm.roots.values(values);
                            }
                            if let Some(usage) = previous_usage {
                                vm.test_heap_mut().frames.active = usage;
                            }
                            if trace_library {
                                vm.debug_state.failed = None;
                            }
                            outcome
                        });
                        if let Some((handler, _)) = installed {
                            if library && result.is_err() {
                                *resumed_error = handler.as_ref().is_some_and(|h| h.transformed);
                            }
                            let defer = handler.is_some_and(|h| h.defer_closers);
                            if defer
                                && result.is_err()
                                && !self.threads.closing_self()
                                && !self.threads.unwound.is_empty()
                            {
                                let mut frames = std::mem::take(&mut self.threads.unwound);
                                self.activate_stack(&mut frames);
                                rejoin_unwound(stack, frames);
                            }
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
                        // Unhandled coroutine errors retain the failing native
                        // frame until coroutine.close releases the stack.
                        if result.is_err()
                            && self.threads.yield_depth == Some(self.depth + 1)
                            && self.debug_state.stack.len() == rows
                        {
                            self.debug_state.push(target);
                        }
                        action = native_reply(result)?;
                        continue;
                    }
                    None
                }
                ByteExit::Return(mut values) => match return_to(kind(stack.last())) {
                    ReturnTo::Accept => {
                        let Some(Activation::Lua(frame)) = stack.last_mut() else {
                            return Err("missing coroutine frame".into());
                        };
                        repay_call(
                            &mut self.native_depth,
                            native_floor,
                            &mut frame.native_dispatch,
                        );
                        self.collector.charge_result(&values);
                        crate::kernels::continuation::accept_call(frame, values)?
                    }
                    ReturnTo::Substitute => {
                        let Some(Activation::Substitution(frame)) = stack.last_mut() else {
                            return Err("missing substitution frame".into());
                        };
                        if repay_substitution(&mut self.sync_dispatches, &mut frame.charged) {
                            frame.accept(self, super::at(&values, 0))?;
                        }
                        action = match frame.advance(self)? {
                            SubstitutionStep::Call(target, args, event) => {
                                if let Some(error) = admit_substitution(
                                    self.native_depth,
                                    &mut self.sync_dispatches,
                                    &mut frame.charged,
                                ) {
                                    return Err(error.into());
                                }
                                name = event.map(|event| (event, "metamethod"));
                                redirects = 0;
                                tail = false;
                                ByteExit::TailCall(target, args)
                            }
                            SubstitutionStep::Return(mut values) => {
                                let mark = frame.mark();
                                if traced_at(traced, stack.len() - 1) {
                                    self.transfer_hook("return", &mut values)?;
                                    pop_traced_row(traced, &mut self.debug_state, true);
                                }
                                pop_frame(stack);
                                self.roots.restore(mark);
                                self.roots.values(&values);
                                ByteExit::Return(values)
                            }
                        };
                        continue;
                    }
                    ReturnTo::Api => {
                        let Some(Activation::Api(continuation)) = pop_frame(stack) else {
                            return Err("missing API frame".into());
                        };
                        let out = self.guarded(|vm| {
                            continuation.prepare_resume(&mut vm.roots, &values);
                            continuation.resume(vm, values)
                        });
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
                    ReturnTo::HostCall => {
                        leave_frame(stack, &mut self.native_depth, native_floor);
                        return_success(&mut values);
                        action = ByteExit::Return(values);
                        continue;
                    }
                    ReturnTo::Leave => {
                        if let Some(Activation::Pairs(row)) = stack.last_mut()
                            && let Some(LibraryCallback {
                                continuation: LibraryContinuation::Extreme(scan),
                                ..
                            }) = &mut row.2
                        {
                            repay_call(&mut self.native_depth, native_floor, &mut row.1);
                            scan.accept(values.first().is_some_and(truth));
                            match self
                                .scan_extreme(scan, row.0.len(), |i| row.0[i].1.borrow().clone())?
                            {
                                ExtremeStep::Compare(method, operands) => {
                                    if let Some(error) = admit_library_callback(
                                        &mut self.native_depth,
                                        self.sync_dispatches,
                                        &mut row.1,
                                    ) {
                                        return Err(error.into());
                                    }
                                    redirects = 0;
                                    tail = false;
                                    action = ByteExit::TailCall(method, operands);
                                    continue;
                                }
                                ExtremeStep::Winner(value) => values = vec![value],
                            }
                        }
                        let _pairs = match leave_frame(stack, &mut self.native_depth, native_floor)
                        {
                            Some(Activation::Pairs(row)) => {
                                if let Some(callback) = &row.2 {
                                    if let LibraryContinuation::Iterator { prefix } =
                                        callback.continuation
                                    {
                                        let index = row.0.last().unwrap().1.borrow().clone();
                                        let prefix = iterator_prefix(
                                            row.0.len(),
                                            self.debug_state.return_slots(),
                                        )
                                        .unwrap_or(prefix);
                                        let frame = self.debug_state.locals.last_mut().unwrap();
                                        Rc::make_mut(&mut frame.bindings).truncate(prefix);
                                        values = self.iterator_result(index, super::at(&values, 0));
                                    }
                                    self.roots.restore(callback.mark);
                                } else {
                                    pairs_results(&mut values);
                                }
                                Some(row)
                            }
                            Some(Activation::Protected(_, base)) => {
                                self.debug_state.drop_guard();
                                return_success(&mut values);
                                if base.is_some() {
                                    action = ByteExit::Return(values);
                                    continue;
                                }
                                None
                            }
                            _ => None,
                        };
                        let traced_return = traced_at(traced, stack.len());
                        if self.threads.yield_depth == Some(self.depth + 1) || traced_return {
                            self.transfer_hook("return", &mut values)?;
                            pop_traced_row(traced, &mut self.debug_state, traced_return);
                        }
                        action = ByteExit::Return(values);
                        continue;
                    }
                    ReturnTo::RaiseMissing => return Err("missing coroutine frame".into()),
                    ReturnTo::RaiseClose => {
                        let message = resume_closer(stack, &mut self.pending_error, resumed_error)
                            .ok_or("missing close continuation")?;
                        return Err(message);
                    }
                    ReturnTo::Done => return Ok(Stop::Return(values)),
                },
            };
            redirects = 0;
            tail = false;
            let Some(Activation::Lua(frame)) = stack.last_mut() else {
                return Err("missing coroutine frame".into());
            };
            let rows = self.debug_state.stack.len();
            let step = match tail_results {
                Some(values) => Ok(super::bytevm::Step::End(ByteExit::Return(values))),
                None => self.step_frame(frame),
            };
            if step.is_err() && self.unrecoverable() && self.debug_state.stack.len() == rows {
                self.debug_state.publish_frame(rows - 1, frame);
            }
            action = match follow(
                step,
                &mut self.native_depth,
                self.sync_dispatches,
                &mut frame.native_dispatch,
            ) {
                Follow::Park(values) => return Ok(Stop::Yield(values)),
                Follow::Raise(error) => return Err(error),
                Follow::InvalidCharge => return Err("native charge already held".into()),
                Follow::Overflow(error, nargs) => {
                    // luaD_call checks its argument top before checking C depth.
                    let top = frame.call_slot().saturating_add(nargs).saturating_add(1);
                    if top > self.lua_stack_limit() {
                        let error = self.stack_limit_error(top);
                        return Err(if is_stack_overflow(&error) {
                            self.instruction_error(frame, error)
                        } else {
                            error
                        });
                    }
                    if error != "C stack overflow" {
                        return Err(error.into());
                    }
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
                    return Err(self.operand_error(site, error.into(), None));
                }
                Follow::Enter(action, call_name) => {
                    self.debug_state.stack_func = frame.call_slot();
                    name = call_name;
                    action
                }
                Follow::Leave(mut exit) => {
                    let Some(Activation::Lua(mut frame)) = pop_frame(stack) else {
                        return Err("missing coroutine frame".into());
                    };
                    tail = matches!(exit, ByteExit::TailCall(Value::Function(_), _));
                    if let ByteExit::TailCall(target, _) = &exit {
                        self.debug_state.stack_func = frame.tail_slot(target);
                    }
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    {
                        // A tail call keeps the frame's position relative
                        // to its original caller.
                        hook_caller_base = if tail && self.peer.is_some() {
                            self.debug_state
                                .locals
                                .last()
                                .and_then(|locals| locals.hook_caller_base)
                        } else {
                            None
                        };
                    }
                    if self.threads.yield_depth == Some(self.depth + 1) {
                        if let ByteExit::Return(values) = &mut exit {
                            self.transfer_hook("return", values)?;
                        }
                        self.debug_state.pop();
                    }
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    if matches!(exit, ByteExit::Return(_)) && self.shares_call_window() {
                        frame.save_return_window(self);
                    }
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    if matches!(exit, ByteExit::Return(_))
                        && self.shares_call_window()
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
                    if traced_at(traced, stack.len()) {
                        if let ByteExit::Return(values) = &mut exit {
                            self.transfer_hook("return", values)?;
                        }
                        pop_traced_row(traced, &mut self.debug_state, true);
                    }
                    frame.close(self, Ok(exit))?
                }
            };
        }
    }

    // Preserve traced callers across inner pcall recovery. Unwind only
    // the slots owned by this synchronous dispatch at exit.
    fn run_protected_stack(&mut self, stack: &mut Stack, action: ByteExit) -> Result<Stop> {
        // A fresh synchronous entry includes the host protection record.
        // Only this native invocation pays for it.
        let stack_func = self.debug_state.stack_func;
        let run = enter_protected_run(&mut self.native_depth, &mut self.debug_state.guards, stack);
        let mut traced = Vec::new();
        let result = self.resume_traced(stack, action, run.floor, false, &mut traced, false);
        exchange(&mut self.debug_state.stack_func, stack_func);
        leave_protected_run(&mut self.native_depth, &mut self.debug_state.guards, run);
        if result.is_ok() || !self.unrecoverable() {
            pop_heap_rows(&mut self.debug_state, traced.len());
        }
        result
    }

    // Whether the run loop can perform this call itself. Everything else,
    // including every refusal, takes the library path.
    #[inline(always)]
    fn flat_resume(&self, target: &Value, args: &[Value]) -> Option<usize> {
        let thread = match target {
            Value::Native("coroutine.resume") => match args.first() {
                Some(&Value::Thread(id)) => id,
                _ => return None,
            },
            Value::Function(id) => self.threads.wrapper(*id)?,
            _ => return None,
        };
        #[cfg(feature = "c-host")]
        if self.peer.is_some() {
            return None;
        }
        // The test API yields from hooks and counts the frame buffers.
        // A thread that cannot run is refused when it is entered.
        let admitted = self.test_dispatch.is_none() && self.test_heap.is_none() && self.depth < 64;
        admitted.then_some(thread)
    }

    // The first half of the library call: its debug row, call hook and
    // argument roots, as invoke_transferred or invoke_scoped and
    // debug_call make them. Err is the result of a call that ended here.
    #[inline(always)]
    fn start_resume_call(
        &mut self,
        stack: &Stack,
        target: Value,
        thread: usize,
        mut args: Values,
        transfer: bool,
        name: Option<(&[u8], &'static str)>,
    ) -> std::result::Result<ResumeRequest, (ResumeCall, Result<Values>)> {
        let wrapper = matches!(target, Value::Function(_));
        let transfer = transfer
            && matches!(stack.last(), Some(Activation::Lua(caller))
                if caller.release_arguments(self, &target, &args));
        let call = ResumeCall {
            target: target.clone(),
            wrapper,
            rows: self.debug_state.stack.len(),
            mark: self.roots.mark(),
        };
        if let Err(message) = self.check_exit() {
            return Err((call, Err(message)));
        }
        self.roots.value(&target);
        self.roots.values(&args);
        let retained = if transfer {
            call.mark
        } else {
            self.roots.mark()
        };
        if let Err(message) = self.enter_function(target.clone()) {
            return Err((call, Err(message)));
        }
        self.debug_state.set_lexical_name(name);
        if self.debug_state.hook_enabled {
            let exposed = match self.entry_hook(&target, &mut args) {
                Ok(exposed) => exposed,
                Err(message) => {
                    let result = self.leave_debug_call(Err(message), false);
                    return Err((call, result));
                }
            };
            // The hook may have replaced the thread.
            if self.flat_resume(&target, &args).is_none() {
                let entry = self.dispatch(target, args, !exposed, 0, retained);
                let entry = self.return_hook(entry);
                let result = self.leave_debug_call(entry, false);
                return Err((call, result));
            }
            if !exposed {
                self.roots.value(&target);
                self.roots.values(&args);
            }
        }
        let thread = match args.first() {
            _ if wrapper => thread,
            // The hook may have chosen another thread.
            Some(&Value::Thread(id)) => {
                args.remove(0);
                id
            }
            _ => thread,
        };
        self.transfer_resume(thread, retained);
        Ok(ResumeRequest { thread, args, call })
    }

    // The rest of the library call, once it has its result.
    #[inline(always)]
    fn finish_resume_call(&mut self, call: &ResumeCall, result: Result<Values>) -> Result<Values> {
        self.roots.restore(call.mark);
        let result = self.check_exit().and(result);
        match &result {
            Ok(values) => self.roots.values(values),
            // Unhandled coroutine errors retain the failing native frame.
            Err(_)
                if self.threads.yield_depth == Some(self.depth + 1)
                    && self.debug_state.stack.len() == call.rows =>
            {
                self.debug_state.push(call.target.clone());
            }
            Err(_) => {}
        }
        result
    }

    #[cfg_attr(not(debug_assertions), inline(always))]
    fn enter_child(
        &mut self,
        request: ResumeRequest,
        children: &mut Vec<Child>,
    ) -> Result<ByteExit> {
        let ResumeRequest { thread, args, call } = request;
        let dispatch_depth = enter_dispatch_depth(
            &mut self.native_depth,
            &mut self.sync_dispatches,
            &mut self.close_dispatch_floor,
        );
        // The library call would have entered one Rust level.
        match self.enter_resume(thread, args, false, self.depth + 1) {
            Ok((stack, action, start, _, entry)) => park_child(
                children,
                Child {
                    stack,
                    entry,
                    call,
                    dispatch_depth,
                },
                start.map(|()| action),
            ),
            Err(error) => {
                leave_dispatch_depth(
                    &mut self.native_depth,
                    &mut self.sync_dispatches,
                    &mut self.close_dispatch_floor,
                    dispatch_depth,
                );
                let result = self.resumed(thread, &call, Err(error));
                result.map(ByteExit::Return)
            }
        }
    }

    #[cfg_attr(not(debug_assertions), inline(always))]
    fn leave_child(&mut self, child: Child, stop: Result<Stop>) -> Result<ByteExit> {
        let thread = child.entry.id;
        let result = self.leave_resume(child.stack, stop, child.entry);
        leave_dispatch_depth(
            &mut self.native_depth,
            &mut self.sync_dispatches,
            &mut self.close_dispatch_floor,
            child.dispatch_depth,
        );
        self.resumed(thread, &child.call, result)
            .map(ByteExit::Return)
    }

    // What coroutine.resume or the wrapper makes of the thread's result.
    #[inline(always)]
    fn resumed(
        &mut self,
        thread: usize,
        call: &ResumeCall,
        result: std::result::Result<Values, Value>,
    ) -> Result<Values> {
        // A failed wrapper resets its thread from inside the library call.
        let depth = enter_resume_level(&mut self.depth);
        let result = if call.wrapper {
            match result {
                Ok(values) => Ok(values),
                Err(error) => self.wrapper_failure(thread, error, None),
            }
        } else {
            Ok(resume_reply(result))
        };
        let result = self.return_hook(result);
        let result = self.leave_debug_call(result, false);
        exchange(&mut self.depth, depth);
        self.finish_resume_call(call, result)
    }

    // Run a thread, and the threads it resumes, until it stops. The waiting
    // resumers are on the heap, so their number adds no Rust frames.
    fn resume_traced(
        &mut self,
        stack: &mut Stack,
        action: ByteExit,
        native_floor: usize,
        coroutine_resume: bool,
        traced: &mut Vec<usize>,
        synchronous_library: bool,
    ) -> Result<Stop> {
        let mut driver = ResumeDriver {
            vm: self,
            root: stack,
            floor: native_floor,
            coroutine: coroutine_resume,
            traced,
            synchronous: synchronous_library,
        };
        drive_children(&mut driver, Ok(action))
    }

    // Start is the next action, or an error raised in the thread.
    #[inline(always)]
    fn run_thread(
        &mut self,
        stack: &mut Stack,
        start: Result<ByteExit>,
        native_floor: usize,
        coroutine_resume: bool,
        traced: &mut Vec<usize>,
        synchronous_library: bool,
    ) -> Result<Stop> {
        debug_assert!(native_floor <= self.native_depth);
        // A close method that recovery may not call fails in its place.
        let (mut action, mut refused) = match start {
            Ok(action) => (action, None),
            Err(message) => (ByteExit::Return(Vec::new()), Some(message)),
        };
        loop {
            let mut resumed_error = false;
            let message = match refused.take() {
                Some(message) => message,
                None => match self.run_stack(
                    stack,
                    action,
                    &mut resumed_error,
                    native_floor,
                    traced,
                    synchronous_library,
                ) {
                    Ok(stop) => return Ok(stop),
                    Err(msg) => msg,
                },
            };
            (action, refused) = self.recover_thread(
                stack,
                message,
                resumed_error,
                native_floor,
                coroutine_resume,
                traced,
                synchronous_library,
            )?;
        }
    }

    // Transfer to the protected call that catches the message, or return
    // it. Its locals must not occupy the frame that nested runs recurse on.
    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn recover_thread(
        &mut self,
        stack: &mut Stack,
        message: String,
        resumed_error: bool,
        native_floor: usize,
        coroutine_resume: bool,
        traced: &mut Vec<usize>,
        synchronous_library: bool,
    ) -> Result<(ByteExit, Option<String>)> {
        // Closing the running thread bypasses pcall recovery points.
        let closing = self.threads.closing_self();
        let Some((index, base)) = catching_boundary(stack, closing) else {
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if self.unrecoverable() {
                for entry in &mut *stack {
                    if let Activation::Lua(frame) = entry {
                        frame.reveal_inactive();
                    }
                }
            }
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
            if self.threads.closing_self() {
                return Err(message);
            }
        }
        // lua_resume catches the throw outside the native calls. The
        // message handler saw the failing depth, while recovery runs
        // from the resumer's saved level, even without an earlier yield.
        if coroutine_resume {
            rebase_pairs(stack, &mut self.native_depth, native_floor);
            // The throw also unwound the pending native calls below the
            // catcher. They finish through their continuations, not their
            // original synchronous TAILCALL instruction.
            for entry in &mut stack[..index] {
                if let Activation::Lua(frame) = entry {
                    crate::kernels::continuation::resume_native_tail(&mut frame.suspension.waiting);
                }
            }
        } else {
            repay_region(
                stack,
                index + 1,
                &mut self.native_depth,
                native_floor,
                &mut self.sync_dispatches,
            );
        }
        // Keep the register frames for pending closers, but remove
        // failed activations from the debugger before entering __close.
        trim_traced_rows(traced, &mut self.debug_state, index);
        if let Some(depth) = base {
            while self.debug_state.stack.len() > depth {
                self.debug_state.pop()
            }
        } else if self.threads.yield_depth == Some(self.depth + 1) {
            drop(self.debug_state.suspend_failed());
        }
        self.detach_failed_region(stack, index + 1);
        let mut recovery = Recovering {
            vm: self,
            coroutine: coroutine_resume,
        };
        let message = match recover_frames(stack, &mut recovery, index + 1, message) {
            Ok(message) => message,
            Err(next) => {
                let (next, refusal) = next?;
                if refusal.is_some() {
                    self.pending_error = None;
                }
                return Ok((next, refusal.map(Into::into)));
            }
        };
        let error = self.take_protected_error(&message);
        // The protected region has ended, but pcall's return hook is
        // still observable. An error there belongs to the outer caller.
        leave_boundary(stack, base);
        self.debug_state.drop_guard();
        repay_boundary(&mut self.native_depth, native_floor, index, base);
        Ok((ByteExit::Return(vec![Value::Bool(false), error]), None))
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

    // Depth is the Rust level of the library call that resumes.
    #[cfg_attr(not(debug_assertions), inline(always))]
    #[allow(clippy::type_complexity)]
    fn enter_resume(
        &mut self,
        id: usize,
        args: Values,
        remote_main: bool,
        call_depth: usize,
    ) -> std::result::Result<(Stack, ByteExit, Result<()>, usize, Entry), Value> {
        // lua_resume refuses a resumer at the limit and leaves the thread.
        #[cfg(feature = "c-host")]
        let counted = self.peer.is_none();
        #[cfg(not(feature = "c-host"))]
        let counted = true;
        let (mut stack, mut action) = resume_thread_state(
            &mut self.threads.states,
            args,
            id,
            self.threads.current,
            remote_main,
            counted,
            self.native_depth,
        )
        .map_err(bytes)?;
        // Only a new thread starts with a call.
        let new = matches!(action, ByteExit::TailCall(..));
        let caller = self.threads.enter(id, call_depth, &mut self.debug_state);
        let mark = self.roots.mark();
        self.roots.value(&Value::Thread(id));
        self.activate_frames::<true>(&mut stack);
        let depth = exchange(&mut self.threads.yield_depth, Some(self.depth + 1));
        // Hook yields have no native activation to return from. Resume the
        // interrupted instruction without consuming any values as results.
        let hook = matches!(stack.last(), Some(Activation::Lua(frame)) if frame.paused_hook())
            || matches!(stack.last(),Some(Activation::Api(frame)) if frame.direct);
        let guards = enter_resume_guards(&mut self.debug_state.guards, &stack);
        let start = if let ByteExit::Return(values) = &mut action
            && !hook
        {
            let result = self.transfer_hook("return", values);
            if result.is_ok() || !self.unrecoverable() {
                self.debug_state.pop();
            }
            result
        } else {
            Ok(())
        };
        // lua_resume enters one native level even on the remote main state.
        let outer_depth = enter_resume_level(&mut self.native_depth);
        #[cfg(feature = "c-host")]
        let parent = (
            std::mem::take(&mut self.threads.peer_recovered),
            std::mem::replace(&mut self.threads.peer_resume_depth, self.native_depth),
        );
        // A yield has unwound the native calls of all parked handlers.
        // They still catch errors, but only new calls above this floor
        // can add or remove a native level during this resume.
        let native_floor = self.native_depth;
        // The body of a new coroutine is one more call.
        let start = start.and_then(|()| match resume_body_error(counted, new, native_floor) {
            Some(error) => Err(error.into()),
            None => Ok(()),
        });
        let entry = Entry {
            id,
            caller,
            mark,
            yield_depth: depth,
            guards,
            outer_depth,
            native_floor,
            #[cfg(feature = "c-host")]
            parent,
        };
        Ok((stack, action, start, native_floor, entry))
    }

    fn resume_with_depth(
        &mut self,
        id: usize,
        args: Values,
        remote_main: bool,
    ) -> std::result::Result<Values, Value> {
        let (mut stack, action, start, native_floor, entry) =
            self.enter_resume(id, args, remote_main, self.depth)?;
        let outcome = start.and_then(|()| {
            let traced = &mut Vec::new();
            self.resume_traced(&mut stack, action, native_floor, true, traced, false)
        });
        self.leave_resume(stack, outcome, entry)
    }

    #[cfg_attr(not(debug_assertions), inline(always))]
    fn leave_resume(
        &mut self,
        mut stack: Stack,
        mut outcome: Result<Stop>,
        entry: Entry,
    ) -> std::result::Result<Values, Value> {
        let Entry {
            id,
            caller,
            mark,
            yield_depth: depth,
            guards,
            outer_depth,
            native_floor: _,
            #[cfg(feature = "c-host")]
            parent,
        } = entry;
        exchange(&mut self.debug_state.guards, guards);
        #[cfg(feature = "c-host")]
        {
            (self.threads.peer_recovered, self.threads.peer_resume_depth) = parent;
        }
        rebase_pairs(&mut stack, &mut self.native_depth, outer_depth);
        if !self.threads.unwound.is_empty() {
            // The reset closes them from the top of the restored stack.
            let mut frames = std::mem::take(&mut self.threads.unwound);
            self.activate_stack(&mut frames);
            rejoin_unwound(&mut stack, frames);
        }
        #[cfg(feature = "c-host")]
        if self.peer.is_some()
            && let Err(message) = &mut outcome
        {
            self.expose_failed_row(id, &mut stack, message);
        }
        let closing_self = self.threads.closing_self();
        if closing_self {
            self.pending_error = None;
            self.threads.yield_depth = None;
            // The close call that got here had no error to interrupt.
            // The self-close left every native level of the thread. Its close
            // methods still run from the one that asked for the reset.
            outcome = self
                .with_dispatch_depth(|vm| {
                    vm.native_depth = vm.threads.self_close_depth + 1;
                    vm.finish_close(std::mem::take(&mut stack), Ok(()), Some(false))
                })
                .and_then(|(outcome, _)| outcome)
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
        exchange(&mut self.threads.yield_depth, depth);
        self.roots.restore(mark);
        self.threads.leave(caller, &mut self.debug_state);
        let outcome = match outcome {
            Ok(Stop::Yield(values)) => {
                // Ordinary coroutine yields need no continuation scan.
                if self.test_heap.is_some() {
                    for activation in &mut stack {
                        if let Activation::Api(frame) = activation {
                            frame.suspended = true;
                        }
                    }
                }
                Ok((values, true))
            }
            Ok(Stop::Return(values)) => Ok((values, false)),
            // The run loop performs every resume before it returns.
            Ok(Stop::Resume(_)) => Err((bytes("missing coroutine frame"), Failure::Runtime)),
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
                Err((error, kind))
            }
        };
        let (state, result) = publish(stack, outcome);
        store_state(&mut self.threads.states, id, state);
        result
    }

    // A close method can close its own thread again. Lua then starts over
    // without an error, and the interrupted close still reports whether it
    // had one. Return that as the flag, since the object itself is gone.
    fn finish_close(
        &mut self,
        mut stack: Stack,
        outcome: Result<()>,
        interrupted: Option<bool>,
    ) -> Result<(Result<()>, bool)> {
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
        let rows = self.debug_state.stack.len();
        pop_heap_rows(&mut self.debug_state, rows);
        #[cfg(feature = "c-host")]
        if !base.is_empty() {
            let slots = base.into_iter().map(|value| Slot::new(value.into()));
            stack.insert(0, Activation::Closers(slots.collect(), false));
        }
        let outer = self.threads.resetting.replace(self.threads.current);
        let closed = reset_frames(&mut stack, self, outcome, interrupted);
        self.threads.resetting = outer;
        Ok(closed)
    }

    // A self-close leaves every remaining close method to the reset that
    // follows. Outside one, nobody would collect them.
    pub(super) fn leaves_closers(&self) -> bool {
        self.threads.closing_self()
            && (self.debug_state.guards.is_some()
                || self.threads.resetting == Some(self.threads.current))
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
            self.threads.self_close_depth = self.native_depth + self.sync_dispatches;
            return Err("coroutine closed itself".into());
        }
        if !remote_main && id == 0 {
            return Err("cannot close a normal coroutine".into());
        }
        let Some((mut stack, error)) = begin_thread_close(&mut self.threads.states, id, shutdown)
        else {
            return Err(format!(
                "cannot close a {} coroutine",
                self.threads.status(id)
            ));
        };
        let outcome = if error.is_some() {
            self.pending_error = error;
            Err("coroutine failed".to_owned())
        } else {
            Ok(())
        };
        let caller = self.threads.enter(id, self.depth, &mut self.debug_state);
        let mark = self.roots.mark();
        self.roots.value(&Value::Thread(id));
        detach_recovery_slots(&mut stack);
        self.activate_stack(&mut stack);
        let depth = self.threads.yield_depth.take();
        // Lua calls the close methods one native level above lua_closethread.
        let closed = self.with_dispatch_depth(|vm| {
            enter_run(&mut vm.native_depth, 1);
            vm.finish_close(stack, outcome, None)
        });
        self.threads.yield_depth = depth;
        self.roots.restore(mark);
        self.threads.leave(caller, &mut self.debug_state);
        store_state(&mut self.threads.states, id, State::Dead);
        #[cfg(feature = "c-host")]
        if self.threads.peer_prefix.remove(&id).is_some() {
            self.threads.test_slots.remove(&id);
        }
        let (outcome, interrupted) = match closed {
            Ok(closed) => closed,
            Err(message) => (Err(message), false),
        };
        let error = outcome.err().map(|msg| self.take_protected_error(&msg));
        Ok(error.or(interrupted.then_some(Value::Nil)))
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
            Some(State::New(Value::Function(f))) => self.byte_functions.contains_key(f),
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
                self.wrapper_failure(id, error, wrapper)
            }
        }
    }

    fn wrapper_failure(
        &mut self,
        id: usize,
        error: Value,
        wrapper: Option<&[super::Slot]>,
    ) -> Result<Values> {
        // Lua never prefixes an allocator failure with a location.
        // Keep the identity so a closer can still replace the error.
        let memory_error = match self.threads.states.get(&id) {
            Some(State::Failed(_, Value::Bytes(bytes), Failure::Memory)) => Some(bytes.clone()),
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
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                self.host_error_frame(|| args.iter().cloned().chain([error.clone()]).collect())?;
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
                    Value::Function(self.guest_function()?)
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
                store_state(&mut self.threads.states, id, State::New(target));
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
    fn mixed_activation_registers_editable_roots_in_stack_order() {
        let mut lua = Lua::new();
        let caller = Value::Int(17);
        let pairs_slot = Slot::new(Value::Nil.into());
        let close_slot = Slot::new(Value::Nil.into());
        lua.roots.slot(&Slot::new(caller.clone().into()));
        let base = lua.roots.mark();
        let mut stack = vec![
            Activation::Pairs(PairsSlots(
                Rc::new(vec![(Rc::from("(C temporary)"), pairs_slot.clone())]),
                false,
                None,
            )),
            Activation::Forward,
            Activation::Closers(vec![close_slot.clone()], false),
        ];

        lua.activate_stack(&mut stack);
        pairs_slot.replace(Value::Int(45));
        close_slot.replace(Value::Int(56));
        let mut values = Vec::new();
        lua.roots.visit_values(|value| values.push(value.clone()));
        assert_eq!(values, [caller.clone(), Value::Int(45), Value::Int(56)]);

        lua.roots.restore(base);
        values.clear();
        lua.roots.visit_values(|value| values.push(value.clone()));
        assert_eq!(values, [caller]);
    }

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
    fn overflow_reentry_restores_the_ordinary_spare_stack() -> Result<()> {
        let mut vm = Lua::new();
        vm.native_depth = 3;
        vm.debug_state.guards = Some(1);
        vm.test_heap_mut().frames.spare = new_spare_stack(ERROR_RESERVE * 2);
        let ordinary_capacity = vm.test_heap_mut().frames.spare.buffer().capacity();
        let failing = vec![Activation::Protected(None, None)];

        vm.with_overflow_stack(&failing, |vm| -> Result<()> {
            let reserve_capacity = vm.test_heap_mut().frames.spare.buffer().capacity();
            assert_eq!(reserve_capacity, ERROR_RESERVE);
            for _ in 0..2 {
                assert_eq!(
                    vm.run_deep_call(Value::Native("type"), vec![Value::Nil])?,
                    [bytes("nil")]
                );
                assert_eq!(vm.native_depth, 3);
                assert_eq!(vm.debug_state.guards, Some(1));
                assert_eq!(
                    vm.test_heap_mut().frames.spare.buffer().capacity(),
                    reserve_capacity
                );
            }
            Ok(())
        })?;

        assert!(matches!(
            failing.as_slice(),
            [Activation::Protected(None, None)]
        ));
        assert_eq!(vm.test_heap_mut().frames.capacity(), ordinary_capacity);
        let reused = vm.test_heap_mut().frames.spare.take();
        assert!(reused.is_empty());
        assert_eq!(reused.capacity(), ordinary_capacity);
        Ok(())
    }

    #[test]
    fn a_failed_thread_keeps_synchronous_frames_until_reset() -> Result<()> {
        // Every value was taken from Lua 5.5.1. Run the caller itself in
        // both execution modes as well.
        let source = include_bytes!("../tests/lua/failed-thread-frames.lua");
        for script in [
            b"assert(load(..., '=frames'))()".as_slice(),
            b"assert(load(string.dump(assert(load(..., '=frames')))))()",
        ] {
            Lua::new().run_script(script, &[source.to_vec()])?;
        }
        Ok(())
    }

    // The three replies match the reference build of ltests.c.
    #[test]
    fn a_failed_main_thread_stays_failed_when_resumed_again() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        let out = vm.run(
            br#"
            local state=T.newstate()
            T.loadlib(state,1|2,0)
            T.doremote(state,"F=function() error('boom',0) end")
            local first=T.testC(state,"rawgeti R !M; getglobal F; resume 1 0; return 1")
            local again="settop 0; rawgeti R !M; resume 1 0; return 1"
            local second,third=T.testC(state,again),T.testC(state,again)
            T.closestate(state)
            return first,second,third
        "#,
        )?;
        let dead = bytes("cannot resume dead coroutine");
        assert_eq!(out, [bytes("boom"), dead.clone(), dead]);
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
        local handled = 0
        local function descend(n)
            if n > 0 then return 1 + descend(n - 1) end
            return 0
        end
        local function handler(message)
            assert(message:find("stack overflow") and descend(12) == 12)
            handled = handled + 1
            return true
        end
        local function recurse()
            local a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t
            recurse()
        end
        local before, initial = T.stacklevel()
        for i = 1, 2 do
            local ok, caught = xpcall(recurse, handler)
            assert(not ok and caught == true)
            local after, restored = T.stacklevel()
            assert(after == before and restored < 2 * initial)
        end
        assert(handled == 2 and descend(20) == 20)
        "#,
    )?;
    Ok(())
}

#[cfg(feature = "c-host")]
impl Lua {
    // A failed call from C leaves its frames readable. The callee then
    // shows the same overlapping stack window as in Lua.
    #[cfg(target_os = "linux")]
    pub(super) fn shares_call_window(&self) -> bool {
        self.peer.is_some()
            && self.unrecoverable()
            && self.threads.yield_depth != Some(self.depth + 1)
    }

    // Keep the C stack of a failed native at its place among the frames.
    pub(super) fn retain_row(
        &mut self,
        slots: super::test_stack::ApiStack,
        closing: Vec<usize>,
        index: usize,
    ) {
        let mut row = super::test_api::ApiContinuation::peer(slots, closing, None);
        row.debug_index = Some(index);
        self.threads.unwound.push(Activation::Api(Box::new(row)));
    }

    // The nearest C function whose stack has not been retained yet.
    pub(super) fn failed_callback_index(&self) -> Option<usize> {
        let rows = &self.debug_state.stack;
        let top = self
            .threads
            .unwound
            .iter()
            .rev()
            .find_map(|entry| match entry {
                Activation::Api(row) => row.debug_index,
                _ => None,
            })
            .unwrap_or(rows.len());
        rows[..top].iter().rposition(|f| {
            matches!(f, Value::Function(id)
                if matches!(self.callbacks.get(id), Some(super::Callback::Peer(h)) if *h > 0))
        })
    }

    // Only the innermost frame exposes its stack. Self-close has reset
    // the thread to its base instead.
    fn expose_failed_row(&mut self, id: usize, stack: &mut Stack, message: &mut String) {
        let mut slots = if stack.is_empty() {
            self.threads.test_slots.remove(&id).unwrap_or_default()
        } else {
            Vec::new()
        };
        if !self.threads.closing_self() {
            let top = self.debug_state.stack.len().checked_sub(1);
            let owned = matches!(stack.last(), Some(Activation::Api(row))
                if row.debug_index.is_some() && row.debug_index == top);
            if !owned
                && let Some(index) = top
                && self.native_target(&self.debug_state.stack[index])
                && stack
                    .iter()
                    .any(|entry| matches!(entry, Activation::Api(row) if row.debug_index.is_some()))
                && let Ok(empty) = super::test_stack::ApiStack::new(&[], vec![])
            {
                // A failed builtin can leave no operands of its own.
                // Never show the stack of its C caller at this level.
                let mut row = super::test_api::ApiContinuation::peer(empty, vec![], None);
                row.debug_index = top;
                stack.push(Activation::Api(Box::new(row)));
            }
            match stack.last_mut() {
                Some(Activation::Api(inner)) if inner.debug_index.is_some() => {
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
                }
                Some(Activation::Lua(inner)) => {
                    // A C caller has already turned the diagnostic into
                    // the error object that it forwards.
                    let pending = self.pending_error.take();
                    let mut text = match &pending {
                        Some(Value::Bytes(text)) => String::from_utf8_lossy(text).into_owned(),
                        Some(_) => String::new(),
                        None => std::mem::take(message),
                    };
                    let registers = inner.host_error_slots(&mut self.debug_state, &mut text);
                    if pending.is_none() {
                        *message = text;
                    }
                    if let Some((registers, label)) = registers {
                        slots = registers;
                        let error = pending.unwrap_or_else(|| self.generated_diagnostic(message));
                        let diagnostic =
                            (!self.host_allocation_error(&error)).then(|| error.clone());
                        crate::kernels::handler_frames::finish_diagnostic_row(
                            &mut slots, label, diagnostic,
                        );
                        self.pending_error = Some(error);
                    } else {
                        self.pending_error = pending;
                    }
                }
                _ => {}
            }
        }
        self.threads.test_slots.insert(id, slots);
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

    // A C callback keeps its own stack in the client.
    #[cfg(target_os = "linux")]
    fn builtin_target(&self, target: &Value) -> bool {
        match target {
            Value::Function(id) => {
                matches!(self.callbacks.get(id), Some(super::Callback::Peer(h)) if *h < 0)
                    || self.threads.wrapper(*id).is_some()
            }
            _ => matches!(target, Value::Native(_)),
        }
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
        if self.unrecoverable()
            && self.threads.unwound.is_empty()
            && let Some(index) = self.debug_state.stack.len().checked_sub(1)
            && self.builtin_target(&self.debug_state.stack[index])
        {
            let slots = super::test_stack::ApiStack::new(&[], prefix())?;
            self.retain_row(slots, marker.into_iter().collect(), index);
            return Ok(true);
        }
        Ok(false)
    }

    // Conversion diagnostics already copied the visible stack. Mark
    // the registered format slot only when this activation owns it.
    #[cfg(target_os = "linux")]
    pub(super) fn host_format_marker(&mut self, top: usize, boxed: &Value) -> bool {
        if self.unrecoverable()
            && let Some(Activation::Api(frame)) = self.threads.unwound.first_mut()
            && frame.debug_index == self.debug_state.stack.len().checked_sub(1)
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
        if let Some(error) = super::native_call_full(self.native_depth, self.sync_dispatches) {
            return Ok((false, vec![Value::Bool(false), bytes(error)]));
        }
        let original = self.debug_state.stack.len();
        let handler = match handler_slot {
            Some(cell) => Some(ProtectedHandler::Slot(cell)),
            None => handler.map(ProtectedHandler::Value),
        };
        // Without a recovery point lua_callk has no boundary to return to.
        // Its callee stays on the failed thread.
        let open = !protected && self.unrecoverable();
        let mut frames = host_entry(open, handler, original);
        let depth = self.threads.yield_depth.replace(self.depth + 1);
        self.native_depth += usize::from(open);
        let action = ByteExit::TailCall(target, args);
        let result = self.run_protected_stack(&mut frames, action);
        self.native_depth -= usize::from(open);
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
            Ok(Stop::Resume(_)) => Err("missing coroutine frame".into()),
            Err(e) if self.unrecoverable() => {
                let callee = frames.drain(1..).rev();
                self.threads.unwound.extend(callee);
                let error = self.take_protected_error(&e);
                Ok((false, vec![Value::Bool(false), error]))
            }
            Err(e) => {
                let mut outcome = Err(e);
                if self.threads.closing_self() {
                    // A self-close bypasses the continuation. Transfer the
                    // interrupted callee's closers before dropping its stack.
                    for activation in frames.into_iter().rev() {
                        outcome = match activation {
                            Activation::Lua(mut frame) => frame.close(self, outcome),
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
        let guards = self.debug_state.guards.take();
        let result = run(self);
        self.debug_state.guards = guards;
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
            #[cfg(target_os = "linux")]
            if let Value::Function(owner) = body
                && self.byte_functions.contains_key(&owner)
            {
                let frame = self.debug_state.stack.len();
                self.peer
                    .as_mut()
                    .unwrap()
                    .windows
                    .enter_api(id, frame, owner, i);
            }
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
        if id == 0 && self.threads.current == id && self.debug_state.guards.is_some() {
            self.threads.self_close = Some(id);
            self.threads.self_close_depth = self.native_depth + self.sync_dispatches;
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
