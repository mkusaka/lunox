//! Explicitly enabled interpreter for the stack programs in Lua's ltests.c.
//! Pointer tokens identify guest objects and never expose host addresses.
use super::{Key, Lua, Result, Value, Values, at, bytes, render, table_id, test_stack::ApiStack};
use crate::stdlib::{as_float, integer};
use Value::*;
use std::{cell::RefCell, rc::Rc};

// Resuming a plain yield returns the resume arguments. A callk that
// completed synchronously continues in the original program. An error
// caught by pcallk takes precedence over any preceding suspension.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ResumeTarget {
    Return,
    Continue,
    Yielded(i64),
    Failed(i64),
}

fn resume_target(context: Option<i64>, suspended: bool, failed: bool) -> ResumeTarget {
    match context {
        None => ResumeTarget::Return,
        Some(i) if failed => ResumeTarget::Failed(i),
        Some(i) if suspended => ResumeTarget::Yielded(i),
        Some(_) => ResumeTarget::Continue,
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum FailureStatus {
    Handler,
    Runtime,
    Memory,
}

// A handler may return the VM's own diagnostic text as an ordinary
// result. Plain pcall also ignores handlers run by nested protected calls.
fn failure_status(has_handler: bool, outcome: Option<bool>, memory: bool) -> FailureStatus {
    match (has_handler, outcome) {
        (true, Some(true)) => FailureStatus::Handler,
        (true, Some(false)) => FailureStatus::Runtime,
        _ if memory => FailureStatus::Memory,
        _ => FailureStatus::Runtime,
    }
}

#[cfg(kani)]
#[kani::proof]
fn api_failure_status_depends_on_own_handler() {
    let installed = kani::any::<bool>();
    let outcome = kani::any::<Option<bool>>();
    let memory = kani::any::<bool>();
    let status = failure_status(installed, outcome, memory);
    assert_eq!(
        status == FailureStatus::Handler,
        installed && outcome == Some(true)
    );
    assert_eq!(
        status == FailureStatus::Memory,
        memory && (!installed || outcome.is_none())
    );
    assert_eq!(
        status == FailureStatus::Runtime,
        if installed && outcome.is_some() {
            outcome == Some(false)
        } else {
            !memory
        }
    );
}

// An error object must not be discarded or padded to the requested
// arity, even when the callee was called for zero results.
fn result_count(base: usize, received: usize, requested: i64, failed: bool) -> Option<usize> {
    let n = if failed || requested == -1 {
        received
    } else {
        usize::try_from(requested).ok()?
    };
    (base.checked_add(n)? <= 68_000).then_some(n)
}

#[cfg(kani)]
#[kani::proof]
fn only_errors_or_suspensions_select_the_continuation() {
    let index = kani::any::<i64>();
    let context = kani::any::<bool>().then_some(index);
    let suspended = kani::any::<bool>();
    let failed = kani::any::<bool>();
    let target = resume_target(context, suspended, failed);
    assert_eq!(matches!(target, ResumeTarget::Return), context.is_none());
    assert_eq!(
        matches!(target, ResumeTarget::Continue),
        context.is_some() && !failed && !suspended
    );
    assert_eq!(
        matches!(target, ResumeTarget::Yielded(i) if i == index),
        context.is_some() && suspended && !failed
    );
    assert_eq!(
        matches!(target, ResumeTarget::Failed(i) if i == index),
        context.is_some() && failed
    );
}

#[cfg(kani)]
#[kani::proof]
fn result_adjustment_preserves_errors_and_never_overfills_the_stack() {
    let base = kani::any::<usize>();
    let received = kani::any::<usize>();
    let requested = kani::any::<i64>();
    let failed = kani::any::<bool>();
    // A wider mathematical sum provides an independent overflow oracle.
    let preserve = failed || requested == -1;
    let n = if preserve {
        received as i128
    } else {
        i128::from(requested)
    };
    let count = result_count(base, received, requested, failed);
    assert_eq!(count.is_some(), n >= 0 && base as i128 + n <= 68_000);
    if let Some(len) = count {
        assert!(base + len <= 68_000);
        assert_eq!(len as i128, n);
        if failed && received == 1 {
            assert_eq!(len, 1);
        }
    }
}

#[test]
fn continuation_priorities_and_stack_boundaries() {
    assert_eq!(resume_target(None, true, false), ResumeTarget::Return);
    assert_eq!(resume_target(Some(2), false, false), ResumeTarget::Continue);
    assert_eq!(
        resume_target(Some(-3), true, false),
        ResumeTarget::Yielded(-3)
    );
    assert_eq!(
        resume_target(Some(-3), true, true),
        ResumeTarget::Failed(-3)
    );
    assert_eq!(result_count(67_999, 1, 0, true), Some(1));
    assert_eq!(result_count(68_000, 1, 0, true), None);
    assert_eq!(result_count(68_000, 1, 0, false), Some(0));
    assert_eq!(result_count(67_999, 2, -1, false), None);
    assert_eq!(result_count(67_999, 0, 1, false), Some(1));
    assert_eq!(result_count(0, 1, -2, false), None);
    assert_eq!(result_count(usize::MAX, 1, -1, false), None);
    assert_eq!(result_count(1, usize::MAX, -1, false), None);
}

// Register the diagnostic interpreter at its opt-in entry points. A
// standalone interpreter should not need its instruction loop, fault
// injection commands or test-state operations in the linked executable.
type ClosureHandler = fn(&mut Lua, usize, bool, Values) -> Result<Values>;

pub(super) struct Dispatch {
    pub(super) native: fn(&mut Lua, &str, Values) -> Result<Values>,
    pub(super) closure: Option<ClosureHandler>,
}

static DISPATCH: Dispatch = Dispatch {
    native: Lua::test_api,
    closure: Some(Lua::invoke_api),
};

#[cfg(feature = "c-host")]
struct ParkedPeerPrefix {
    index: usize,
    cells: super::locals::Bindings,
    // How many of the lowest slots the debug frame showed before parking.
    shown: usize,
}

pub(crate) struct ApiContinuation {
    resume_with: fn(Self, &mut Lua, Values) -> Result<Values>,
    #[cfg(feature = "c-host")]
    peer: Option<i64>,
    #[cfg(feature = "c-host")]
    held: bool,
    #[cfg(feature = "c-host")]
    prefix: Option<ParkedPeerPrefix>,
    slots: ApiStack,
    close: Vec<(i64, Value)>,
    // Preserve the original return values across every implicit closer.
    returning: Option<Values>,
    context: Option<i64>,
    protected: bool,
    count: i64,
    pub(super) suspended: bool,
    pub(super) direct: bool,
    // The debug slot of a frame that failed with its whole thread.
    #[cfg(feature = "c-host")]
    pub(super) debug_index: Option<usize>,
}

impl ApiContinuation {
    #[cfg(feature = "c-host")]
    pub(super) fn visit_peer_values(&self, mut visit: impl FnMut(&Value)) -> usize {
        if let Some(prefix) = &self.prefix {
            let ParkedPeerPrefix {
                index: _,
                cells,
                shown: _,
            } = prefix;
            for (_, cell) in cells.iter() {
                visit(&cell.borrow());
            }
            cells.len()
        } else {
            self.slots.values.iter().for_each(visit);
            self.slots.values.len()
        }
    }

    #[cfg(feature = "c-host")]
    pub(super) fn shares_peer_prefix(&self) -> bool {
        self.prefix.is_some()
    }

    #[cfg(feature = "c-host")]
    pub(super) fn peer_values(&mut self) -> &mut Values {
        &mut self.slots.values
    }

    #[cfg(feature = "c-host")]
    pub(super) fn take_peer_closing(&mut self) -> Vec<usize> {
        self.close
            .drain(..)
            .map(|(slot, _)| slot as usize)
            .collect()
    }

    #[cfg(feature = "c-host")]
    pub(super) fn restore_peer_closing(&mut self, indices: Vec<usize>) {
        self.close
            .extend(indices.into_iter().map(|slot| (slot as i64, Nil)));
    }

    #[cfg(feature = "c-host")]
    pub(super) fn swap_peer_slots(&mut self, slots: &mut Values) {
        std::mem::swap(&mut self.slots.values, slots);
    }

    #[cfg(feature = "c-host")]
    pub(super) fn peer(slots: ApiStack, closing: Vec<usize>, peer: Option<i64>) -> Self {
        // The caller can edit these slots while the coroutine is
        // suspended or failed. Keep indices without stale value roots.
        let close = closing.into_iter().map(|i| (i as i64, Nil)).collect();
        Self {
            resume_with: Self::resume_inner,
            slots,
            close,
            peer,
            held: false,
            prefix: None,
            returning: None,
            context: None,
            protected: false,
            count: -1,
            suspended: false,
            direct: true,
            debug_index: None,
        }
    }

    #[cfg(feature = "c-host")]
    pub(super) fn bare_yield(slots: ApiStack, closing: Vec<usize>) -> Self {
        Self {
            resume_with: Self::return_held,
            held: true,
            ..Self::peer(slots, closing, None)
        }
    }

    #[cfg(feature = "c-host")]
    fn return_held(self, lua: &mut Lua, values: Values) -> Result<Values> {
        let result = self.resume_inner(lua, values);
        Self::finish_held(lua)?;
        result
    }

    #[cfg(feature = "c-host")]
    pub(super) fn finish_held(lua: &mut Lua) -> Result<()> {
        // An implicit closer can suspend this return again. Keep its
        // owner live across the entire sequence of closing calls.
        if let Some((Some(_), next)) = &mut lua.threads.api_request
            && next.returning.is_some()
        {
            next.resume_with = Self::return_held;
            next.held = true;
            // A C return parks the whole frame until the last closer.
            // Keep only the result count outside the shared cells.
            if let Some(index) = lua.debug_state.locals.len().checked_sub(1)
                && lua
                    .debug_state
                    .stack
                    .get(index)
                    .is_some_and(|f| matches!(f, Function(id) if lua.callbacks.contains_key(id)))
            {
                let name: Rc<str> = Rc::from("(C temporary)");
                let cells: super::locals::Bindings = Rc::new(
                    next.slots
                        .values
                        .iter_mut()
                        .map(|value| {
                            let value = std::mem::replace(value, Nil);
                            (name.clone(), Rc::new(RefCell::new(value)))
                        })
                        .collect(),
                );
                let frame = &mut lua.debug_state.locals[index];
                let shown = frame.bindings.len();
                frame.bindings = cells.clone();
                next.prefix = Some(ParkedPeerPrefix {
                    index,
                    cells,
                    shown,
                });
                if let Some(results) = &mut next.returning {
                    results.fill(Nil);
                }
                for (_, value) in &mut next.close {
                    *value = Nil;
                }
            }
        } else {
            lua.host_release_frame()?;
        }
        Ok(())
    }

    #[cfg(feature = "c-host")]
    pub(super) fn peer_call(
        lua: &mut Lua,
        mut slots: ApiStack,
        prefix: Option<(usize, super::locals::Bindings)>,
        closing: Vec<usize>,
        handle: i64,
        count: i64,
        protected: bool,
    ) -> Self {
        let prefix = prefix.and_then(|(index, cells)| {
            let frame = lua.debug_state.locals.get_mut(index)?;
            let shown = frame.bindings.len();
            frame.bindings = cells.clone();
            // The cells own the values while parked. Retain only the
            // slot positions needed to rebuild the continuation stack.
            slots.values.fill(Nil);
            Some(ParkedPeerPrefix {
                index,
                cells,
                shown,
            })
        });
        Self {
            direct: false,
            protected,
            count,
            prefix,
            ..Self::peer(slots, closing, Some(handle))
        }
    }

    // A new field must be classified before this pattern compiles again.
    pub(super) fn trace(&self, mut visit: impl FnMut(&Value)) {
        let Self {
            resume_with: _,
            #[cfg(feature = "c-host")]
                peer: _,
            #[cfg(feature = "c-host")]
                held: _,
            // visit_peer_values classifies the fields of the parked prefix.
            #[cfg(feature = "c-host")]
                prefix: _,
            // slots, close and returning are read below.
            slots: _,
            close: _,
            returning: _,
            context: _,
            protected: _,
            count: _,
            suspended: _,
            direct: _,
            #[cfg(feature = "c-host")]
                debug_index: _,
        } = self;
        #[cfg(feature = "c-host")]
        self.visit_peer_values(&mut visit);
        #[cfg(not(feature = "c-host"))]
        self.slots.values.iter().for_each(&mut visit);
        self.trace_contents(visit);
    }

    pub(super) fn activate(&self, roots: &mut super::gc::Roots) {
        #[cfg(feature = "c-host")]
        if let Some(prefix) = &self.prefix {
            for (_, cell) in prefix.cells.iter() {
                roots.slot(cell);
            }
        } else if self.peer.is_some() {
            roots.host_stack(&self.slots);
        } else {
            roots.values(&self.slots.values);
        }
        #[cfg(not(feature = "c-host"))]
        roots.values(&self.slots.values);
        self.trace_contents(|value| roots.value(value));
    }

    // A resumed C continuation now owns both rows on its editable API
    // stack. The suspended row must stop rooting the old values.
    pub(super) fn prepare_resume(&self, roots: &mut super::gc::Roots, values: &[Value]) {
        #[cfg(feature = "c-host")]
        if self.peer.is_some() {
            roots.clear_host_stack(&self.slots);
            return;
        }
        roots.values(values);
    }

    fn trace_contents(&self, mut visit: impl FnMut(&Value)) {
        for slot in &self.slots.upvalues {
            visit(&slot.borrow());
        }
        if let Some(values) = &self.returning {
            values.iter().for_each(&mut visit);
        }
        self.close.iter().for_each(|(_, v)| visit(v));
    }

    fn finish(self, lua: &mut Lua, result: Result<Values>) -> Result<Values> {
        let closing = self.close.into_iter().map(|(_, v)| v).collect();
        lua.close_scope(closing, result)
    }

    fn into_active(self, _lua: &mut Lua) -> Self {
        #[cfg(feature = "c-host")]
        if _lua.peer.is_some() {
            let mut frame = self;
            if let Some(prefix) = frame.prefix.take() {
                for (value, (_, cell)) in frame.slots.values.iter_mut().zip(prefix.cells.iter()) {
                    *value = std::mem::replace(&mut *cell.borrow_mut(), Nil);
                }
                if let Some(results) = &mut frame.returning {
                    let start = frame.slots.values.len() - results.len();
                    results.clone_from_slice(&frame.slots.values[start..]);
                }
                if let Some(debug) = _lua.debug_state.locals.get_mut(prefix.index)
                    && Rc::ptr_eq(&debug.bindings, &prefix.cells)
                {
                    // The frame shows its current stack, not the values
                    // from before the suspension. The collector no longer
                    // saw those, and a setlocal may have replaced them.
                    debug.bindings = Rc::new(
                        prefix
                            .cells
                            .iter()
                            .zip(&frame.slots.values)
                            .take(prefix.shown)
                            .map(|((name, _), value)| {
                                (name.clone(), Rc::new(RefCell::new(value.clone())))
                            })
                            .collect(),
                    );
                }
            }
            for (index, value) in &mut frame.close {
                *value = frame.slots.get(*index);
            }
            return frame;
        }
        self
    }

    pub(super) fn close(self, lua: &mut Lua, result: Result<()>) -> Result<()> {
        self.into_active(lua)
            .finish(lua, result.map(|()| vec![]))
            .map(|_| ())
    }

    // A protected caller can recover from a failing implicit closer.
    // A reset instead clears interrupted records before any closer runs.
    pub(super) fn unwind(self, lua: &mut Lua, cause: Result<()>) -> Result<()> {
        #[cfg(feature = "c-host")]
        if !self.direct
            && !self.protected
            && let Some(handle) = self.peer
        {
            lua.host_cancel_frame(handle)?;
        }
        #[cfg(feature = "c-host")]
        let held = self.held;
        let result = self.close(lua, cause);
        #[cfg(feature = "c-host")]
        if held {
            lua.host_release_frame()?;
        }
        result
    }

    pub(super) fn resume(self, lua: &mut Lua, values: Values) -> Result<Values> {
        let frame = self.into_active(lua);
        (frame.resume_with)(frame, lua, values)
    }

    fn resume_inner(mut self, lua: &mut Lua, mut values: Values) -> Result<Values> {
        #[cfg(feature = "c-host")]
        if let Some(handle) = self.peer {
            let mut dispatch = super::host_api::Reply::ResumeYield;
            if !self.direct {
                let failed = values.is_empty() || values.remove(0) != Bool(true);
                if failed {
                    if !self.protected {
                        let error = lua.raise(at(&values, 0));
                        return self.finish(lua, error);
                    }
                    let exhausted = std::mem::take(&mut lua.handler_exhausted);
                    let status = lua.host_error_status(&at(&values, 0), exhausted);
                    dispatch = Lua::host_error_dispatch(status);
                } else if self.count >= 0 {
                    values.resize(self.count as usize, Nil)
                }
            }
            let closing = self.close.into_iter().map(|(i, _)| i as usize).collect();
            return lua.host_continue(&mut self.slots, closing, handle, dispatch, values);
        }
        if let Some(returning) = self.returning.take() {
            // A closer's own return list is discarded, even after a yield.
            return lua.finish_api(&mut self.slots, self.close, Ok(returning));
        }
        let failed = self.protected && !values.is_empty() && values.remove(0) != Bool(true);
        let target = resume_target(self.context, self.suspended, failed);
        if target == ResumeTarget::Return {
            // A bare lua_yield returns the next resume arguments. They
            // follow the saved prefix while implicit closers inspect it.
            #[cfg(feature = "c-host")]
            if self.held && !self.close.is_empty() {
                self.slots.values.extend_from_slice(&values);
            }
            return lua.finish_api(&mut self.slots, self.close, Ok(values));
        }
        let Some(count) = result_count(self.slots.values.len(), values.len(), self.count, failed)
        else {
            return self.finish(lua, Err("stack overflow".into()));
        };
        values.resize(count, Nil);
        self.slots.values.extend(values);
        if let ResumeTarget::Yielded(ctx) | ResumeTarget::Failed(ctx) = target {
            let Bytes(script) = self.slots.get(ctx) else {
                return self.finish(lua, Err("invalid continuation".into()));
            };
            let status = if matches!(target, ResumeTarget::Failed(_)) {
                "ERRRUN"
            } else {
                "YIELD"
            };
            lua.set(0, Key::bytes(b"status".to_vec()), bytes(status));
            lua.set(0, Key::bytes(b"ctx".to_vec()), Int(ctx));
            let mut next = ApiStack::new(&script, self.slots.values)?;
            next.upvalues = self.slots.upvalues;
            self.slots = next;
        }
        lua.continue_api(&mut self.slots, self.close)
    }
}

fn take(s: &mut ApiStack, n: i64) -> Result<Values> {
    let start = s
        .values
        .len()
        .checked_sub(usize::try_from(n).map_err(|_| "negative count")?)
        .ok_or("stack underflow")?;
    Ok(s.values.split_off(start))
}
fn operand(s: &mut ApiStack) -> Result<Value> {
    let i = s.index()?;
    Ok(s.get(i))
}
fn transferred(values: Values) -> Values {
    values
        .into_iter()
        .map(|v| match v {
            Bool(_) | Bytes(_) => v,
            Int(_) | Float(_) => Value::bytes(render(&v)),
            _ => Nil,
        })
        .collect()
}

#[derive(Default)]
pub(super) struct Identities {
    keys: std::collections::HashMap<Key, u64>,
    strings: Vec<(std::rc::Weak<Vec<u8>>, u64)>,
    next: u64,
}
impl Identities {
    fn token(&mut self, v: Value) -> u64 {
        match v {
            Nil | Bool(_) | Int(_) | Float(_) => 0,
            UpvalueId(id) => id,
            Bytes(data) if data.len() > 40 => {
                let weak = Rc::downgrade(&data);
                self.strings.retain(|(w, _)| w.strong_count() > 0);
                if let Some((_, id)) = self.strings.iter().find(|(w, _)| w.ptr_eq(&weak)) {
                    return *id;
                }
                self.next += 1;
                self.strings.push((weak, self.next));
                self.next
            }
            value => {
                let Some(k) = Key::new(value) else { return 0 };
                *self.keys.entry(k).or_insert_with(|| {
                    self.next += 1;
                    self.next
                })
            }
        }
    }
}
impl Lua {
    /// Enable internal diagnostics and allocation fault injection for trusted tests.
    pub fn enable_test_api(&mut self) -> Result<()> {
        self.enable_test_inspection()?;
        self.test_dispatch = Some(&DISPATCH);
        // ltests.h enables LUA_COMPAT_MATHLIB for the test interpreter.
        if let Table(math) = self.get(0, bytes("math")) {
            for name in [
                "math.sinh",
                "math.cosh",
                "math.tanh",
                "math.pow",
                "math.log10",
            ] {
                self.set(
                    math,
                    Key::bytes(name.as_bytes()[5..].to_vec()),
                    Native(name),
                );
            }
            self.set(math, Key::bytes(b"atan2".to_vec()), Native("math.atan"));
        }
        self.collector.observe();
        self.set(0, Key::bytes(b"_WARN".to_vec()), Bool(false));
        self.test_heap_mut();
        let t = table_id(self.get(0, bytes("T")))?;
        for name in [
            "T.gcage",
            "T.hash",
            "T.querytab",
            "T.codeparam",
            "T.applyparam",
            "T.testC",
            "T.makeCfunc",
            "T.d2s",
            "T.s2d",
            "T.pushuserdata",
            "T.alloccount",
            "T.allocfailnext",
            "T.checkmemory",
            "T.checkpanic",
            "T.closestate",
            "T.doonnewstack",
            "T.doremote",
            "T.externstr",
            "T.externKstr",
            "T.gccolor",
            "T.gcstate",
            "T.getref",
            "T.loadlib",
            "T.newstate",
            "T.newuserdata",
            "T.querystr",
            "T.reallocstack",
            "T.ref",
            "T.resetCI",
            "T.sethook",
            "T.resume",
            "T.stacklevel",
            "T.totalmem",
            "T.trick",
            "T.udataval",
            "T.unref",
            "T.upvalue",
        ] {
            self.set(t, Key::bytes(name.as_bytes()[2..].to_vec()), Native(name));
        }
        Ok(())
    }
    pub(super) fn test_api(&mut self, name: &str, args: Values) -> Result<Values> {
        let first = at(&args, 0);
        Ok(vec![match name {
            "T.listcode" | "T.listk" | "T.limits" => self.inspect_prototype(name, first)?,
            "T.d2s" => Value::bytes(as_float(&first)?.to_ne_bytes().to_vec()),
            "T.s2d" => {
                let Bytes(b) = first else {
                    return Err("bytes expected".into());
                };
                Float(f64::from_ne_bytes(
                    b.as_slice().try_into().map_err(|_| "double expected")?,
                ))
            }
            "T.pushuserdata" => UpvalueId(integer(&first)? as u64),
            "T.makeCfunc" => self.api_closure(args, true)?,
            "T.querystr" | "T.stacklevel" => return self.test_stats(name),
            "T.hash" => super::test_hash::hash(&args)?,
            "T.codeparam" => Int(i64::from(super::gc::encode(integer(&first)? as u32))),
            "T.applyparam" => Int(super::gc::apply(
                integer(&first)? as u8,
                integer(&at(&args, 1))?,
            )),
            "T.gcage" | "T.gcstate" | "T.gccolor" | "T.checkmemory" => {
                return self.test_gc(name, first);
            }
            "T.sethook" => return self.set_test_hook(&args),
            "T.resume" => return self.test_resume(args),
            "T.ref" | "T.getref" | "T.unref" | "T.upvalue" => return self.test_ref(name, args),
            "T.testC" => {
                if matches!(first, Thread(_) | Userdata(_)) {
                    let Bytes(p) = at(&args, 1) else {
                        return Err("program expected".into());
                    };
                    if let Userdata(id) = first {
                        let mut other = self.take_test_state(id)?;
                        let r = other.run_api(&p, vec![], vec![]);
                        self.put_test_state(id, other);
                        return r.map(transferred);
                    }
                    return self.run_api(&p, vec![], vec![]).map(transferred);
                }
                let Bytes(p) = first else {
                    return Err("program expected".into());
                };
                return self.run_api(&p, args, vec![]);
            }
            _ => return self.test_memory(name, args),
        }])
    }
    pub(super) fn api_closure(&mut self, upvalues: Values, fixed: bool) -> Result<Value> {
        if upvalues.len() > 255 {
            return Err("too many upvalues".into());
        }
        let id = self.guest_function()?;
        self.callback_slots.insert(
            id,
            upvalues
                .into_iter()
                .map(|v| Rc::new(RefCell::new(v)))
                .collect(),
        );
        self.test_dispatch = Some(&DISPATCH);
        self.api_closures.insert(id, fixed);
        Ok(Function(id))
    }
    pub(super) fn invoke_api(&mut self, id: usize, fixed: bool, args: Values) -> Result<Values> {
        let slots = self
            .callback_slots
            .get(&id)
            .ok_or("missing closure")?
            .clone();
        let program = if fixed {
            slots.first().map(|v| v.borrow().clone()).unwrap_or(Nil)
        } else {
            at(&args, 0)
        };
        let Bytes(p) = program else {
            return Err("program expected".into());
        };
        let mut s = ApiStack::new(&p, args)?;
        s.upvalues = slots;
        self.execute_api(&mut s)
    }
    pub(super) fn run_api(
        &mut self,
        program: &[u8],
        values: Values,
        upvalues: Values,
    ) -> Result<Values> {
        let mut s = ApiStack::new(program, values)?;
        s.upvalues = upvalues
            .into_iter()
            .map(|v| Rc::new(RefCell::new(v)))
            .collect();
        self.execute_api(&mut s)
    }
    fn execute_api(&mut self, s: &mut ApiStack) -> Result<Values> {
        self.continue_api(s, vec![])
    }
    fn continue_api(&mut self, s: &mut ApiStack, mut close: Vec<(i64, Value)>) -> Result<Values> {
        s.registry = Table(self.registry);
        let mark = self.roots.mark();
        self.roots.values(&s.values);
        for slot in &s.upvalues {
            self.roots.slot(slot);
        }
        let result = self.api_loop(s, &mut close);
        let result = self.finish_api(s, close, result);
        self.roots.restore(mark);
        result
    }
    pub(super) fn finish_api(
        &mut self,
        s: &mut ApiStack,
        mut close: Vec<(i64, Value)>,
        mut result: Result<Values>,
    ) -> Result<Values> {
        // Only a normal native return can suspend in __close. Explicit
        // closeslot, error unwinding and host boundaries remain synchronous.
        if self.threads.yield_depth == Some(self.depth)
            && !self.debug_state.busy
            && result.is_ok()
            && let Some((_, value)) = close.pop()
        {
            if let Some(method) = self.close_metamethod(&value) {
                let slots = std::mem::replace(s, ApiStack::new(b"", vec![])?);
                let next = ApiContinuation {
                    resume_with: ApiContinuation::resume_inner,
                    #[cfg(feature = "c-host")]
                    peer: None,
                    #[cfg(feature = "c-host")]
                    held: false,
                    #[cfg(feature = "c-host")]
                    prefix: None,
                    slots,
                    close,
                    returning: Some(result?),
                    context: None,
                    protected: false,
                    count: 0,
                    suspended: false,
                    direct: false,
                    #[cfg(feature = "c-host")]
                    debug_index: None,
                };
                self.threads.api_request = Some((Some(method), Box::new(next)));
                self.debug_state.native_yield = true;
                return Ok(vec![value]);
            }
            result = Err("attempt to call a nil value (metamethod 'close')".into());
        }
        let closing = close.into_iter().map(|(_, v)| v).collect();
        self.close_scope(closing, result)
    }
    pub(super) fn is_host_callable(&self, value: &Value) -> bool {
        match value {
            Native(_) => true,
            Function(id) => self.callbacks.contains_key(id) || self.api_closures.contains_key(id),
            _ => false,
        }
    }
    fn api_call(&mut self, s: &mut ApiStack, protected: bool) -> Result<()> {
        let nargs = s.number()?;
        let nres = s.number()?;
        if !(-1..=68000).contains(&nres) {
            return Err("stack overflow".into());
        }
        let handler = if protected { s.index()? } else { 0 };
        let err = s.get(handler);
        let mut args = take(s, nargs)?;
        let f = s.pop()?;
        let mut out = if protected {
            let func = if handler == 0 {
                "pcall"
            } else {
                args.insert(0, err);
                "xpcall"
            };
            args.insert(0, f);
            let outer = self.test_heap_mut().handler_outcome.take();
            let result = self.call(Native(func), args);
            let outcome = std::mem::replace(&mut self.test_heap_mut().handler_outcome, outer);
            let mut r = result?;
            if r.first() != Some(&Bool(true)) {
                let e = at(&r, 1);
                let memory = matches!(&e, Bytes(s) if s.as_slice() == b"not enough memory");
                s.status = match failure_status(handler != 0, outcome, memory) {
                    FailureStatus::Handler => "ERRERR",
                    FailureStatus::Memory => "not enough memory",
                    FailureStatus::Runtime => "ERRRUN",
                }
                .into();
                s.values.push(e);
                return Ok(());
            }
            s.status = "OK".into();
            r.remove(0);
            r
        } else {
            self.call(f, args)?
        };
        if nres >= 0 {
            out.resize(nres as usize, Nil)
        }
        s.values.extend(out);
        Ok(())
    }
    fn api_loop(&mut self, s: &mut ApiStack, close: &mut Vec<(i64, Value)>) -> Result<Values> {
        let mut warnings = vec![];
        while let Some(cmd) = s.next()? {
            self.tick()?;
            if s.top() > 68000 {
                return Err("stack overflow".into());
            }
            if cmd == "iscfunction" {
                let obj = operand(s)?;
                s.values.push(Bool(self.is_host_callable(&obj)));
                continue;
            }
            if cmd == "rawcheckstack" {
                let n = s.number()?;
                let fits = (0..=68000 - s.top()).contains(&n);
                s.values.push(Bool(
                    fits && (n <= 20 || self.test_alloc(n as usize * size_of::<Value>()).is_ok()),
                ));
                continue;
            }
            if s.basic(&cmd)? {
                // A callback can replace a cell with a new object. Once copied onto
                // the stack that object must survive subsequent writes to the cell.
                if !s.upvalues.is_empty() {
                    if cmd == "pushvalue"
                        && let Some(v) = s.values.last()
                    {
                        self.roots.value(v);
                    }
                    if cmd == "copy" {
                        for slot in &s.upvalues {
                            self.roots.value(&slot.borrow());
                        }
                    }
                }
                while close.last().is_some_and(|(n, _)| *n > s.top()) {
                    let (_, v) = close.pop().ok_or("no closing slot")?;
                    self.close_scope(vec![v], Ok(vec![]))?;
                }
                continue;
            }
            let value = match cmd.as_str() {
                "return" => {
                    let n = s.number()?;
                    return take(s, n);
                }
                "newthread" | "isyieldable" | "resume" | "xmove" => {
                    self.api_thread(s, &cmd)?;
                    continue;
                }
                "yield" | "yieldk" | "callk" | "pcallk" => {
                    let n = s.number()?;
                    let direct = cmd.starts_with("yield");
                    let protected = cmd == "pcallk";
                    let count = if direct { -1 } else { s.number()? };
                    if !(-1..=68000).contains(&count) {
                        return Err("stack overflow".into());
                    }
                    let context = if cmd == "yield" {
                        None
                    } else {
                        Some(s.index()?)
                    };
                    let mut values = take(s, n)?;
                    let target = if direct {
                        values = self.test_yield(values, &s.values)?;
                        if self.debug_state.busy {
                            return Ok(values);
                        }
                        None
                    } else {
                        let f = s.pop()?;
                        if self.threads.yield_depth != Some(self.depth) || self.debug_state.busy {
                            let mut out = if protected {
                                values.insert(0, f);
                                let mut out = self.call(Native("pcall"), values)?;
                                if out.remove(0) != Bool(true) {
                                    s.status = "ERRRUN".into();
                                    s.values.extend(out);
                                    continue;
                                }
                                out
                            } else {
                                self.call(f, values)?
                            };
                            if count >= 0 {
                                out.resize(count as usize, Nil)
                            }
                            s.values.extend(out);
                            continue;
                        }
                        self.debug_state.native_yield = true;
                        if protected {
                            values.insert(0, f);
                            Some(Native("pcall"))
                        } else {
                            Some(f)
                        }
                    };
                    let slots = std::mem::replace(s, ApiStack::new(b"", vec![])?);
                    self.threads.api_request = Some((
                        target,
                        Box::new(ApiContinuation {
                            resume_with: ApiContinuation::resume_inner,
                            #[cfg(feature = "c-host")]
                            peer: None,
                            #[cfg(feature = "c-host")]
                            held: false,
                            #[cfg(feature = "c-host")]
                            prefix: None,
                            slots,
                            close: std::mem::take(close),
                            returning: None,
                            context,
                            protected,
                            count,
                            suspended: false,
                            direct,
                            #[cfg(feature = "c-host")]
                            debug_index: None,
                        }),
                    ));
                    return Ok(values);
                }
                "error" => return self.raise(s.pop()?),
                "topointer" | "touserdata" | "func2num" | "tocfunction" => {
                    let obj = operand(s)?;
                    let is_c = self.is_host_callable(&obj);
                    match cmd.as_str() {
                        "tocfunction" => {
                            if is_c {
                                obj
                            } else {
                                Nil
                            }
                        }
                        "func2num" if !is_c => Int(0),
                        "touserdata" if !matches!(obj, Userdata(_) | UpvalueId(_)) => UpvalueId(0),
                        _ => {
                            let id = self.api_ids.get_or_insert_with(Default::default).token(obj);
                            if cmd == "func2num" {
                                Int(id as i64)
                            } else {
                                UpvalueId(id)
                            }
                        }
                    }
                }
                "newmetatable" => {
                    let name = Value::bytes(s.token_bytes()?);
                    let mut mt = self.get(self.registry, name.clone());
                    let new = mt == Nil;
                    if new {
                        let id = self.guest_table()?;
                        mt = Table(id);
                        self.set(id, Key::bytes(b"__name".to_vec()), name.clone());
                        self.set(
                            self.registry,
                            Key::new(name).ok_or("invalid name")?,
                            mt.clone(),
                        );
                    }
                    self.roots.value(&mt);
                    s.values.push(mt);
                    Bool(new)
                }
                "testudata" => {
                    let obj = operand(s)?;
                    let mt = self.get(self.registry, Value::bytes(s.token_bytes()?));
                    Bool(
                        matches!(obj, Userdata(_))
                            && mt != Nil
                            && self.raw_metatable(&obj).map(Table) == Some(mt),
                    )
                }
                "traceback" => self
                    .debug_library(
                        "debug.traceback",
                        &[Value::bytes(s.token_bytes()?), Int(s.number()?)],
                    )?
                    .into_iter()
                    .next()
                    .ok_or("missing traceback")?,
                "argerror" => {
                    let n = usize::try_from(s.number()?).map_err(|_| "invalid argument number")?;
                    let text = s.token_bytes()?;
                    return Err(self.argument_error("?", n, &String::from_utf8_lossy(&text)));
                }
                "threadstatus" => bytes(self.test_thread_status()),
                "sethook" => {
                    self.install_test_hook(s.number()?, s.number()?, s.token_bytes()?)?;
                    continue;
                }
                "append" => {
                    let t = table_id(operand(s)?)?;
                    self.checked_set(t, Key::Int(self.len(t) + 1), s.pop()?)?;
                    continue;
                }
                "alloccount" => {
                    self.test_memory("alloccount", vec![Int(s.number()?)])?;
                    continue;
                }
                "newuserdata" => self.test_userdata(
                    usize::try_from(s.number()?).map_err(|_| "block too big")?,
                    1,
                )?,
                "warning" | "warningC" => {
                    warnings.push(Value::bytes(s.token_bytes()?));
                    if cmd == "warning" {
                        self.warn(&warnings)?;
                        warnings.clear()
                    }
                    continue;
                }
                "call" | "pcall" => {
                    self.api_call(s, cmd == "pcall")?;
                    continue;
                }
                "pushcclosure" => {
                    let n = s.number()?;
                    self.api_closure(take(s, n)?, false)?
                }
                "newtable" => Table(self.guest_table()?),
                "getglobal" => self.lookup(Table(0), Value::bytes(s.token_bytes()?))?,
                "setglobal" => {
                    self.assign_value(Table(0), Key::bytes(s.token_bytes()?), s.pop()?)?;
                    continue;
                }
                "getmetatable" => self.raw_metatable(&operand(s)?).map_or(Nil, Table),
                "setmetatable" => {
                    let obj = operand(s)?;
                    let mt = match s.pop()? {
                        Nil => None,
                        Table(t) => Some(t),
                        _ => return Err("table expected".into()),
                    };
                    self.set_raw_metatable(&obj, mt);
                    continue;
                }
                "toclose" => {
                    let n = s.index()?;
                    let mut list = vec![];
                    self.register_close(&mut list, "(C temporary)", s.get(n))?;
                    close.extend(list.into_iter().map(|v| (n, v)));
                    continue;
                }
                "closeslot" => {
                    let n = s.index()?;
                    let (k, v) = close.pop().ok_or("no closing slot")?;
                    if k != n {
                        return Err("invalid closing slot".into());
                    }
                    self.close_scope(vec![v], Ok(vec![]))?;
                    s.put(n, Nil)?;
                    continue;
                }
                "loadstring" | "loadfile" => {
                    let i = s.index()?;
                    if !s.valid(i) {
                        return Err(format!("bad argument #{i} (string expected, got no value)"));
                    }
                    let r = if cmd == "loadstring" {
                        let name = Value::bytes(s.token_bytes()?);
                        let mode = s.token_bytes()?;
                        let fixed = crate::stdlib::option_name(&mode).contains(&b'B');
                        let args = [s.get(i), name, Value::bytes(mode)];
                        if fixed {
                            if !matches!(args[0], Bytes(_) | Int(_) | Float(_)) {
                                return Err(format!("bad argument #{i} (string expected)"));
                            }
                            self.load_input(&args, true)?
                        } else {
                            self.call(Native("load"), args.into())?
                        }
                    } else {
                        let name = s.get(i);
                        let mut out =
                            self.call(Native("loadfile"), vec![name.clone(), bytes("t")])?;
                        if let [Nil, Bytes(err)] = out.as_slice() {
                            let mut msg = b"cannot open ".to_vec();
                            msg.extend(render(&name));
                            msg.extend(b": ");
                            msg.extend_from_slice(err);
                            out[1] = Value::bytes(msg);
                        }
                        out
                    };
                    if at(&r, 0) == Nil {
                        s.status = "ERRSYNTAX".into();
                        at(&r, 1)
                    } else {
                        s.status = "OK".into();
                        at(&r, 0)
                    }
                }
                "arith" => {
                    let op = s.token_bytes()?;
                    let b = s.pop()?;
                    match op.as_slice() {
                        b"_" => self.unary_op("-", b)?,
                        b"!" => self.unary_op("~", b)?,
                        _ => self.binary_op(
                            match op.as_slice() {
                                b"\\" => "//",
                                b"<" => "<<",
                                b">" => ">>",
                                _ => std::str::from_utf8(&op).map_err(|_| "invalid operator")?,
                            },
                            s.pop()?,
                            b,
                        )?,
                    }
                }
                "compare" => {
                    let op = match s.token_bytes()?.as_slice() {
                        b"LT" => "<",
                        b"LE" => "<=",
                        b"EQ" => "==",
                        _ => return Err("invalid comparison".into()),
                    };
                    let a = s.index()?;
                    let b = s.index()?;
                    if s.valid(a) && s.valid(b) {
                        self.binary_op(op, s.get(a), s.get(b))?
                    } else {
                        Bool(false)
                    }
                }
                "concat" => {
                    let n = s.number()?;
                    let mut args = take(s, n)?;
                    let mut b = args.pop().unwrap_or_else(|| bytes(""));
                    while let Some(a) = args.pop() {
                        b = self.binary_op("..", a, b)?
                    }
                    b
                }
                "len" | "Llen" => {
                    let v = self.unary_op("#", operand(s)?)?;
                    if cmd == "len" { v } else { Int(integer(&v)?) }
                }
                "Ltolstring" => Value::bytes(self.stringify(&operand(s)?)?),
                "objsize" => Int(match operand(s)? {
                    Table(t) => self.len(t),
                    Bytes(b) => b.len() as i64,
                    Userdata(t) => self.test_userdata_len(t).unwrap_or_default() as i64,
                    _ => 0,
                }),
                "next" => {
                    let key = s.pop()?;
                    let r = self.call(Native("next"), vec![s.get(-1), key])?;
                    if r.first() != Some(&Nil) {
                        s.values.extend(r)
                    }
                    continue;
                }
                "gettable" | "getfield" | "geti" | "rawget" | "rawgeti" | "rawgetp"
                | "settable" | "setfield" | "seti" | "rawset" | "rawseti" | "rawsetp" => {
                    let base = operand(s)?;
                    let set = cmd.contains("set");
                    let v = if set { s.pop()? } else { Nil };
                    let key = if cmd.ends_with("field") {
                        Value::bytes(s.token_bytes()?)
                    } else if cmd.ends_with('i') {
                        Int(s.number()?)
                    } else if cmd.ends_with('p') {
                        UpvalueId(s.number()? as u64)
                    } else {
                        s.pop()?
                    };
                    let raw = cmd.starts_with("raw");
                    if set {
                        if raw {
                            self.raw_set(table_id(base)?, Key::writable(key)?, v, cmd == "rawseti")?
                        } else {
                            self.assign_op(base, key, v)?.finish(self)?;
                        }
                        continue;
                    }
                    if raw {
                        self.get(table_id(base)?, key)
                    } else {
                        self.lookup(base, key)?
                    }
                }
                _ => return Err(format!("unknown instruction {cmd}")),
            };
            self.roots.value(&value);
            s.values.push(value);
        }
        Ok(vec![])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dispatch_is_local_and_survives_replacing_the_visible_table() -> Result<()> {
        let mut vm = Lua::new();
        assert!(vm.test_dispatch.is_none());
        vm.enable_test_inspection()?;
        assert!(vm.test_dispatch.is_some_and(|d| d.closure.is_none()));
        let program = Value::bytes(b"return 0".to_vec());
        assert!(vm.native("T.testC", vec![program]).is_err());
        vm.run(b"assert(T.testC == nil and type(T.limits()) == 'table')")?;
        vm.enable_test_api()?;
        vm.run(b"saved = T; f = T.makeCfunc('pushint 7; return 1')")?;
        vm.enable_test_inspection()?;
        vm.run(
            br#"
            collectgarbage()
            assert(T.testC == nil and saved.testC("pushint 9; return 1") == 9)
            assert(f() == 7 and T.limits().NUM_OPCODES == saved.limits().NUM_OPCODES)
            "#,
        )?;
        assert!(Lua::new().test_dispatch.is_none());
        Ok(())
    }

    #[test]
    fn compatibility_math_is_opt_in() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(b"assert(not (math.atan2 or math.pow or math.cosh or math.log10 or math.sinh or math.tanh))")?;
        vm.enable_test_api()?;
        vm.run(
            br#"
            assert(math.atan == math.atan2)
            assert(math.sinh(0)==0 and math.cosh(0)==1 and math.tanh(0)==0)
            assert(math.pow(2,3)==8 and math.type(math.pow(2,3))=="float")
            assert(math.log10(10,2)==1 and not pcall(math.pow,2))
        "#,
        )?;
        Ok(())
    }
    #[test]
    fn diagnostic_states_reserve_global_across_source_and_load() -> Result<()> {
        let mut vm = Lua::new();
        let ordinary = b"local global = 7; return global";
        assert_eq!(vm.run(ordinary)?, [Int(7)]);
        vm.enable_test_api()?;
        assert!(vm.run(ordinary).is_err());
        vm.run(
            br#"
            global <const> *
            assert(not load("global = 1; return global"))
            assert(not load("return {global=1}"))
            assert(load("global thing; thing=9; return thing")()==9)
            assert(load("return 'global'")()=="global")
            local child = T.newstate()
            local ok,_,code = T.doremote(child,"local global = 1; return global")
            T.closestate(child)
            assert(ok==nil and code==3)
        "#,
        )?;
        assert_eq!(Lua::new().run(ordinary)?, [Int(7)]);
        Ok(())
    }

    #[test]
    fn native_return_can_suspend_while_explicit_closeslot_cannot() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local closed={}
            local function obj(tag)
                return setmetatable({}, {__close=function()
                    closed[#closed+1]=tag
                    local arg=coroutine.yield(tag)
                    assert(arg==tag*10)
                    return "unused"
                end})
            end
            local f=T.makeCfunc("toclose 1; toclose 2; return .")
            local wrap=coroutine.wrap(f)
            assert(wrap(obj(1),obj(2),{k=7},9,2)==2)
            collectgarbage()
            assert(wrap(20)==1)
            local a,b,c=wrap(10)
            assert(a.k==7 and b==9 and c==nil)
            assert(closed[1]==2 and closed[2]==1)
            local g=T.makeCfunc("toclose 1; closeslot 1")
            local ok,err=coroutine.resume(coroutine.create(g),obj(3))
            assert(not ok and err:find("attempt to yield across"))
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn return_hooks_distinguish_native_and_lua_closers() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local log={}
            local function hook() log[#log+1]=debug.getinfo(2,"n").name or "?" end
            local obj=setmetatable({}, {__close=function() log[#log+1]="done" end})
            local function f(g)
                local x <close> = g
                return 9
            end
            debug.sethook(hook,"r")
            local a=T.testC("toclose 2; pushint 7; return 1",obj)
            local b=f(obj)
            debug.sethook()
            assert(a==7 and b==9)
            local trace=table.concat(log,"|")
            assert(trace=="sethook|done|?|testC|done|close|f",trace)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn api_fixed_binary_counts_only_guest_owned_storage() -> Result<()> {
        let source = br#"
            local dump = string.dump(assert(load('local n=0;'
                .. string.rep('n=n+1;', 256)
                .. 'return n,"' .. string.rep('x', 1024) .. '"')), true)
            local function memory()
                collectgarbage(); collectgarbage()
                return collectgarbage('count') * 1024
            end
            local before = memory()
            local code = T.testC('loadstring 2 name B; return 1', dump)
            local growth = memory() - before
            assert(growth > 0 and growth < 400, growth)
            local n, literal = code()
            assert(n == 256 and #literal == 1024)
            code = nil
            local header = memory() - before
            assert(header == 32, header)
            assert(literal:sub(-1) == 'x')
            literal = nil
            assert(memory() == before)
        "#;
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(source)?;
        let proto = crate::codegen::compile_chunk(source, b"=fixed-binary")?;
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run_bytecode(&crate::chunk::dump(&proto, true)?)?;
        Ok(())
    }

    #[test]
    fn api_metatable_survives_registry_removal() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local m=T.testC([[
                newmetatable keep; pop 1
                pushnil; setfield R keep
                pushvalue 2; call 0 0; return 1
            ]], collectgarbage)
            assert(m.__name=="keep" and debug.getregistry().keep==nil)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn api_closures_share_upvalues_with_reentrant_calls_and_continuations() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local f=T.makeCfunc("pushvalue 1; call 0 0; pushvalue U2; return 1",1)
            local got=f(function() debug.setupvalue(f,2,{v=7}); collectgarbage() end)
            assert(got.v==7 and select(2,debug.getupvalue(f,2))==got)
            local g=T.makeCfunc("pushint 7; replace U2; yieldk 0 U3",1,"pushvalue U2; return 1")
            local c=coroutine.create(g)
            assert(coroutine.resume(c))
            assert(select(2,debug.getupvalue(g,2))==7)
            debug.setupvalue(g,2,{v=8})
            collectgarbage()
            local ok,result=coroutine.resume(c)
            assert(ok and result.v==8)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn api_stack_roots_and_callbacks_survive_nested_collection() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(b"assert(T == nil)")?;
        vm.enable_test_api()?;
        vm.run(
            br#"
            local call=T.testC("pushint 17; pushcclosure 1; return 1")
            assert(T.testC("iscfunction 2; return 1",call))
            call("replace U1", {answer=42})
            collectgarbage()
            assert(call("pushvalue U1; return 1").answer==42)
            local f=T.makeCfunc("newtable; pushvalue 1; call 0 0; return 1")
            assert(type(f(collectgarbage))=="table")
            assert(T.testC("rawgeti R !M; return 1")==coroutine.running())
            local msg,status=T.testC("pcall 1 1 2; pushstatus; return 2",string.upper,error,"test")
            assert(msg=="TEST" and status=="ERRRUN")
            T.checkmemory()
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn api_status_separates_diagnostic_text_from_handler_failure() -> Result<()> {
        let source = br#"
            local text="error in error handling"
            local memory="not enough memory"
            local function fail() error(text,0) end
            local function bomb() error(42,0) end
            local function check(handler, target, expected, status)
                local value,code=T.testC("pcall 0 1 2; pushstatus; return 2",handler,target)
                assert(value==expected and code==status,code)
            end
            check(bomb, fail, text, "ERRERR")
            check(function() return memory end, fail, memory, "ERRRUN")
            check(function() return text end, function()
                check(bomb, fail, text, "ERRERR")
                fail()
            end, text, "ERRRUN")
            check(bomb, function() error(memory,0) end, memory, memory)
            local v,k=T.testC("pcall 0 1 0; pushstatus; return 2",function()
                local ok, err=xpcall(fail,bomb)
                error(err,0)
            end)
            assert(v==text and k=="ERRRUN")
            local function grow()
                local a={}
                for i=1,10 do a[i]=i; a[i.."a"]={} end
                return a[10]==10 and type(a["10a"])=="table"
            end
            for n=0,100 do
                T.alloccount(n)
                local value,code=T.testC("pcall 0 1 0; pushstatus; return 2",grow)
                T.alloccount()
                if code=="OK" then assert(value); return end
                assert(value==memory and code==memory,code)
            end
            error("allocation budget never sufficed")
        "#;
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run_script_named(source, &[], b"@status.lua")?;
        let proto = crate::codegen::compile_chunk(source, b"=status")?;
        vm.run_bytecode(&crate::chunk::dump(&proto, true)?)?;
        Ok(())
    }

    #[test]
    fn api_close_errors_and_arity() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local events={}
            local mt={__close=function(v,e) events[#events+1]=v[1]..e end}
            local ok,msg=pcall(T.testC,"toclose 2; toclose 3; pushstring e; error",
                setmetatable({"a"},mt),setmetatable({"b"},mt))
            assert(not ok and msg=="e" and table.concat(events)=="beae")
            assert(not pcall(T.testC,"return 9"))
            assert(not pcall(T.testC,"call 0 999999"))
            assert(not pcall(T.testC,"pop 2"))
            local x=table.pack(T.testC("call 0 3; return 3",function() return 1,nil end))
            assert(x.n==3 and x[1]==1 and x[3]==nil)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn reset_releases_consumed_native_closer_before_the_next_call() -> Result<()> {
        let source = br#"
            local weak = setmetatable({}, {__mode = "v"})
            local err = {}
            local seen = 0
            local function target(name)
                local value = setmetatable({}, {__close = function(self, e)
                    assert(e == err and weak[name] == self)
                    collectgarbage()
                    if name == "outer" then
                        assert(weak.inner == nil)
                    end
                    seen = seen + 1
                end})
                weak[name] = value
                return value
            end
            local co = coroutine.create(T.makeCfunc("toclose 1; toclose 2; pushvalue 3; error"))
            local function resume()
                return coroutine.resume(co, target("outer"), target("inner"), err)
            end
            local ok, e = resume()
            assert(not ok and e == err and seen == 0)
            collectgarbage()
            assert(weak.outer and weak.inner)
            ok, e = coroutine.close(co)
            assert(not ok and e == err and seen == 2)
        "#;
        for binary in [false, true] {
            let mut vm = Lua::new();
            vm.enable_test_api()?;
            if binary {
                let proto = crate::codegen::compile_chunk(source, b"=reset-close-gc")?;
                vm.run_bytecode(&crate::chunk::dump(&proto, false)?)?;
            } else {
                vm.run(source)?;
            }
        }
        Ok(())
    }

    #[test]
    fn equality_uses_userdata_fallback_and_distinguishes_light_handles() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local a,b=T.newuserdata(4),T.newuserdata(8)
            local mt={__eq=function()return true end}
            debug.setmetatable(b,mt)
            assert(a==b and not rawequal(a,b) and a~=T.pushuserdata(1))
            assert(T.testC("compare EQ 2 3; return 1",a,b))
            assert(T.testC("topointer 2; return 1",a)~=T.testC("topointer 2; return 1",b))
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn reloaded_arithmetic_reports_own_source_position() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            local chunk=assert(load("local x = {}\nreturn 1 + x","=calculation"))
            local ok,msg=pcall(assert(load(string.dump(chunk))))
            assert(not ok and msg:find("calculation:2:",1,true),msg)
        "#,
        )?;
        Ok(())
    }
}
