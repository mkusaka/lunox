//! The client keeps lua_Debug records. A frame token is its one-based
//! position in the VM stack, never a pointer into either process.
use super::*;
use crate::kernels::frame_lookup::{exposed_local, frame_level};

fn named(values: Values, s: &mut ApiStack, push: bool) -> Result<(i64, Vec<u8>)> {
    let mut values = values.into_iter();
    let Some(Bytes(name)) = values.next() else {
        return Ok((0, vec![]));
    };
    if push && let Some(value) = values.next() {
        s.values.push(value);
    }
    Ok((1, Rc::unwrap_or_clone(name)))
}

// A hook can write a register either through a stack index or through
// lua_setlocal, including from a nested callback. Compare representation
// rather than Lua equality so signed zero and external owners survive.
pub(in super::super) fn unchanged(left: &Value, right: &Value) -> bool {
    match (left, right) {
        (Float(a), Float(b)) => a.to_bits() == b.to_bits(),
        (Bytes(a), Bytes(b)) => Rc::ptr_eq(a, b),
        _ => left == right,
    }
}

pub(super) struct HookSlots(Vec<(super::super::Slot, Value)>);

impl HookSlots {
    pub(super) fn capture(vm: &Lua, stack: &ApiStack) -> Option<Self> {
        // Call and return hooks can edit transfers through the API
        // stack too. Only the separate yield operation needs permission.
        if stack.status != "HOOK" {
            return None;
        }
        let frame = vm.debug_state.locals.last()?;
        let slots = frame
            .bindings
            .iter()
            .map(|(_, slot)| (slot.clone(), slot.borrow().clone()));
        Some(Self(slots.collect()))
    }

    pub(super) fn sync(&mut self, stack: &mut ApiStack) {
        for ((slot, before), value) in self.0.iter_mut().zip(&mut stack.values) {
            if !unchanged(before, value) {
                slot.replace(value.clone());
                *before = value.clone();
            } else if !unchanged(before, &slot.borrow()) {
                *value = slot.borrow().clone();
                *before = value.clone();
            }
        }
    }
}

// Indexed by the LUA_HOOK* constants.
const HOOK_EVENTS: [&str; 5] = ["call", "return", "line", "count", "tail call"];

fn depth(vm: &Lua, thread: usize) -> usize {
    if thread == vm.threads.current {
        vm.debug_state.stack.len()
    } else {
        vm.threads
            .saved_debug(thread)
            .map_or(0, |state| state.stack.len())
    }
}

fn level(vm: &Lua, thread: usize, token: i64) -> Result<i64> {
    let id = count(token)?;
    if id == 0 {
        return Err("invalid frame token".into());
    }
    let level = frame_level(depth(vm, thread), id).ok_or("inactive frame")?;
    Ok(level as i64)
}

impl Lua {
    pub(super) fn host_hook_yieldable(&self) -> bool {
        // A C hook runs directly on the interrupted Lua frame. There is
        // no extra call-depth increment for a native callback.
        self.debug_state.busy
            && self.debug_state.yieldable_hook
            && self.threads.yield_depth == Some(self.depth + 1)
    }

    // A direct Lua CALL contributes the caller's function slot and the
    // registers below the callee. The API base already includes the first
    // Lua function, so stop at the first non-Lua or non-CALL boundary.
    #[cfg(target_os = "linux")]
    fn hook_call_prefix(&mut self) -> usize {
        let mut frames = self
            .debug_state
            .stack
            .iter()
            .zip(&self.debug_state.locals)
            .rev();
        let Some((Function(owner), locals)) = frames.next() else {
            return 0;
        };
        if !self.byte_functions.contains_key(owner) {
            return 0;
        }
        let mut owner = *owner;
        let mut prefix = locals.hidden_call_slots();
        let mut caller_base = locals.hook_caller_base;
        let mut entry_base = None;
        for (index, (caller, locals)) in frames.enumerate() {
            let Function(caller) = caller else { break };
            if !self.byte_functions.contains_key(caller) {
                break;
            }
            let Some(base) = caller_base.or_else(|| locals.registered_call_base(owner)) else {
                break;
            };
            if index == 0 {
                entry_base = Some(base);
            }
            prefix += base + locals.hidden_call_slots();
            caller_base = locals.hook_caller_base;
            owner = *caller;
        }
        if let Some(locals) = self.debug_state.locals.last_mut() {
            locals.hook_caller_base = entry_base;
        }
        prefix
    }

    #[cfg(target_os = "linux")]
    fn hook_hidden_space(&mut self, thread: usize, prefix: usize) -> Result<bool> {
        let [.., Function(owner)] = self.debug_state.stack.as_slice() else {
            return Ok(true);
        };
        let Some(function) = self.byte_functions.get(owner) else {
            return Ok(true);
        };
        let hidden = self
            .debug_state
            .locals
            .last()
            .map_or(0, |frame| frame.hidden_call_slots());
        if hidden == 0 {
            return Ok(true);
        }
        let bytes = self
            .peer
            .as_ref()
            .unwrap()
            .stack_bytes
            .get(&thread)
            .map_or(720, |sizes| sizes.0);
        let capacity = (bytes / 16).checked_sub(5).ok_or("invalid stack size")?;
        // VARARGPREP reserves the registers plus the copied function
        // above the original arguments, before reserving the hook room.
        let registers = usize::from(function.proto.max_stack);
        let target = frame_target(prefix, 0, registers, capacity).ok_or("stack overflow")?;
        if target == capacity {
            return Ok(true);
        }
        self.grow_host_stack(thread, target)
    }

    // A native hook runs in the interrupted frame, with no call/return
    // events or debug-visible trampoline between it and the interrupted code.
    pub(in super::super) fn host_hook(
        &mut self,
        handle: i64,
        event: &str,
        line: Value,
    ) -> Result<Values> {
        #[cfg(target_os = "linux")]
        self.host_enter_frames()?;
        // The hook sees the interrupted frame rather than an extra
        // two-argument C call. The client consumes the event suffix.
        let mut values = vec![];
        if let Some(frame) = self.debug_state.locals.last_mut() {
            frame.materialize();
            values.extend(frame.bindings.iter().map(|(_, slot)| slot.borrow().clone()));
        }
        // Lua protects the interrupted registers and reserves LUA_MINSTACK
        // on top before running the hook. Refusing that growth raises in
        // the interrupted call, without invoking the client callback.
        #[cfg(target_os = "linux")]
        {
            let thread = self.threads.current;
            let base = thread_prefix(&self.peer.as_ref().unwrap().call_bases, thread);
            let prefix = if base == 0 {
                self.threads.resumed_prefix(thread)
            } else {
                base
            };
            let nested = if matches!(event, "call" | "tail call") {
                self.hook_call_prefix()
            } else {
                0
            };
            if matches!(event, "call" | "tail call")
                && !self.hook_hidden_space(thread, prefix + nested)?
            {
                self.host_quota_error()?;
            }
            if !self.callback_space(thread, prefix + nested, values.len())? {
                self.host_quota_error()?;
            }
        }
        // A C hook receives a number. The event name is a Lua string only
        // for hooks installed by debug.sethook.
        let event = HOOK_EVENTS
            .iter()
            .position(|name| *name == event)
            .ok_or("invalid hook event")?;
        values.extend([Int(event as i64), line]);
        let mut s = ApiStack::new(&[], values)?;
        s.status = "HOOK".into();
        s.registry = Table(self.registry);
        send(
            Reply::Hook,
            handle,
            &(self.threads.current as i64).to_le_bytes(),
        )?;
        self.host_session(&mut s)
    }

    pub(super) fn host_hook_op(
        &mut self,
        id: usize,
        op: &str,
        a: i64,
        b: i64,
        data: Vec<u8>,
    ) -> Result<(i64, Vec<u8>)> {
        let state = self.threads.debug_for(id, &mut self.debug_state);
        let n = match op {
            "dbhook" => {
                let token = i64::from_le_bytes(data.try_into().map_err(|_| "invalid hook handle")?);
                state.set_host_hook(token, a as u8, b as i32);
                0
            }
            "dbgethook" => state.hook_token,
            "dbmask" => i64::from(state.hook_mask),
            "dbcount" => i64::from(state.hook_count),
            _ => return Err("invalid hook operation".into()),
        };
        Ok((n, vec![]))
    }
}

pub(super) fn step(
    vm: &mut Lua,
    thread: usize,
    s: &mut ApiStack,
    op: &str,
    a: i64,
    b: i64,
    data: Vec<u8>,
) -> Result<(i64, Vec<u8>)> {
    let out = vec![];
    let n = match op {
        "dbinvokehook" => {
            let event = HOOK_EVENTS.get(a as usize).ok_or("invalid hook event")?;
            if let hook @ (Function(_) | Native(_)) = vm.hook_function(vm.threads.current) {
                vm.call(hook, vec![bytes(event), if b < 0 { Nil } else { Int(b) }])?;
            }
            0
        }
        // lua_getinfo hands pointers to the caller after the temporary
        // info table has gone away. Use the client's debug-name storage.
        "dbtext" => {
            if let Bytes(bytes) = s.get(a) {
                if b != 0
                    && let Some(peer) = &vm.peer
                    && let Some(id) = peer.copies.published(&bytes)
                {
                    return Ok((id, vec![]));
                }
                return Ok((1, Rc::unwrap_or_clone(bytes)));
            }
            0
        }
        "dbstack" => {
            let Some(index) = super::super::debug::frame_index(depth(vm, thread), a) else {
                return Ok((0, out));
            };
            (index + 1) as i64
        }
        "dbinfo" => {
            let target = if a == 0 {
                s.pop()?
            } else {
                Int(level(vm, thread, a)?)
            };
            let opts = data.strip_prefix(b">").unwrap_or(&data);
            let flags: Vec<u8> = b"flnSLrtu"
                .iter()
                .copied()
                .filter(|k| opts.contains(k))
                .collect();
            let values = vm.debug_query(
                "debug.getinfo",
                &[Thread(thread), target, Value::bytes(flags)],
                false,
            )?;
            if let Some(v @ Table(_)) = values.into_iter().next() {
                s.values.push(v);
                1
            } else {
                0
            }
        }
        "dbgetlocal" | "dbsetlocal" => {
            let write = op == "dbsetlocal";
            let target = if a == 0 {
                s.get(-1)
            } else {
                Int(level(vm, thread, a)?)
            };
            if a == 0 && !matches!(target, Function(_)) {
                return Ok((0, out));
            }
            let failed = if target == Int(0) && b > 0 {
                vm.threads
                    .failed_lua(thread)
                    .map(|frame| frame.host_local((b - 1) as usize).0)
            } else {
                None
            };
            if (thread == vm.threads.current
                || vm.threads.visible_yield_slots(thread)
                || failed.is_some())
                && target == Int(0)
                && s.status != "HOOK"
            {
                // Exposed top frames read and write the actual API stack.
                let Some(index) = exposed_local(s.values.len(), b) else {
                    return Ok((0, out));
                };
                if write {
                    let replacement = s.pop()?;
                    if index < s.values.len() {
                        s.values[index] = replacement;
                    }
                } else {
                    s.values.push(s.values[index].clone());
                }
                return Ok((1, failed.unwrap_or_else(|| b"(C temporary)".to_vec())));
            }
            let args = [
                Thread(thread),
                target,
                Int(b),
                if write { s.get(-1) } else { Nil },
            ];
            let result = vm.debug_local(write, &args, false)?;
            if write && matches!(result.first(), Some(Bytes(_))) {
                s.pop()?;
            }
            return named(result, s, !write && a != 0);
        }
        "dbgetup" | "dbsetup" => {
            if !matches!(s.get(a), Function(_)) {
                return Ok((0, out));
            }
            let write = op == "dbsetup";
            let args = [s.get(a), Int(b), if write { s.get(-1) } else { Nil }];
            let result = vm.debug_query(
                if write {
                    "debug.setupvalue"
                } else {
                    "debug.getupvalue"
                },
                &args,
                false,
            )?;
            if write && matches!(result.first(), Some(Bytes(_))) {
                s.pop()?;
            }
            return named(result, s, !write);
        }
        "dbjoin" => {
            let pair: [u8; 8] = data.try_into().map_err(|_| "invalid upvalue pair")?;
            let idx = |i: usize| {
                Int(i64::from(i32::from_le_bytes([
                    pair[i],
                    pair[i + 1],
                    pair[i + 2],
                    pair[i + 3],
                ])))
            };
            vm.debug_library("debug.upvaluejoin", &[s.get(a), idx(0), s.get(b), idx(4)])?;
            0
        }
        "dbid" => {
            let result = vm.debug_library("debug.upvalueid", &[s.get(a), Int(b)])?;
            if let Some(UpvalueId(id)) = result.first() {
                *id as i64
            } else {
                0
            }
        }
        "dbptr" => {
            let value = s.get(a);
            if let Function(id) = &value
                && matches!(vm.callbacks.get(id), Some(Callback::Peer(_)))
                && vm.callback_slots.get(id).is_some_and(Vec::is_empty)
            {
                return Ok((2, vec![]));
            }
            let object = match value {
                Table(id) => super::super::gc::Object::Table(id),
                Function(id) => super::super::gc::Object::Function(id),
                Native(_) => return Ok((2, vec![])),
                _ => return Ok((0, vec![])),
            };
            vm.peer.as_mut().ok_or("no host")?.identity(object)?
        }
        "dbyield" if s.status == "HOOK" => i64::from(vm.host_hook_yieldable()),
        "dbyield" => i64::from(truth(&at(
            &vm.coroutine("coroutine.isyieldable", vec![])?,
            0,
        ))),
        _ => return Err("unknown host operation".into()),
    };
    Ok((n, out))
}
