//! C collector controls and warning events. Pointers stay in the client.
use super::{ApiStack, Lua, Reply, Result, Value, Values, bytes, send};
use Value::{Bool, Bytes, Float, Int};

impl Lua {
    // Lua acquires one CallInfo per nested activation, before anything the
    // callee allocates. The worker enters Lua and library functions alone,
    // so catch up before the next request the client allocator can observe.
    #[cfg(target_os = "linux")]
    pub(in crate::vm) fn host_reserve_frames(&mut self) -> Result<bool> {
        let id = self.threads.current;
        let [_, peak] = self.host_call_levels();
        let Some(peer) = &mut self.peer else {
            return Ok(true);
        };
        let sizes = peer.stack_bytes.entry(id).or_insert((720, 0));
        if peak * 64 <= sizes.1 {
            return Ok(true);
        }
        let tid = i64::try_from(id).map_err(|_| "invalid call thread")?;
        // Retry once, like the other reservations made by the worker.
        for _ in 0..2 {
            send(Reply::ReserveFrames, peak as i64, &tid.to_le_bytes())?;
            let (op, total, _, data) = super::receive().map_err(|e| e.to_string())?;
            if op != "framecount" || !data.is_empty() || total < -1 {
                return Err("invalid call record reply".into());
            }
            let Ok(total) = usize::try_from(total) else {
                return Ok(true);
            };
            sizes.1 = total * 64;
            if total >= peak {
                return Ok(true);
            }
        }
        self.host_forget_frames();
        Ok(false)
    }

    // A refused entry leaves its activation without a record. Do not
    // request one after the error has already unwound it.
    #[cfg(target_os = "linux")]
    pub(super) fn host_forget_frames(&mut self) {
        let frames = self.host_frames(self.threads.current);
        let state = &mut self.debug_state;
        state.call_peak = state.call_peak.min(state.call_base + frames);
    }

    fn host_frames(&self, id: usize) -> usize {
        self.peer
            .as_ref()
            .and_then(|peer| peer.stack_bytes.get(&id))
            .map_or(0, |sizes| sizes.1 / 64)
    }

    // Records for Lua and library calls are not requested from the default
    // allocator. A client that replaces it must not be asked for them late.
    pub(super) fn host_replace_allocator(&mut self, custom: bool) {
        let peer = self.peer.as_mut().unwrap();
        if !std::mem::replace(&mut peer.custom_allocator, custom) && custom {
            let threads: Vec<usize> = peer.thread_handles.iter().copied().chain([0]).collect();
            for id in threads {
                let frames = self.host_frames(id);
                let state = self.threads.debug_for(id, &mut self.debug_state);
                state.call_base = state.call_peak.saturating_sub(frames);
            }
        }
    }

    #[cfg(target_os = "linux")]
    pub(in crate::vm) fn host_enter_frames(&mut self) -> Result<()> {
        if self.host_reserve_frames()? {
            Ok(())
        } else {
            self.host_quota_error()?;
            Err("not enough memory".into())
        }
    }

    // The active and the highest activation count for a client callback,
    // whose own record is acquired on entry.
    pub(super) fn host_call_levels(&mut self) -> [usize; 2] {
        if !self.peer.as_ref().is_some_and(|peer| peer.custom_allocator) {
            return [0, 0];
        }
        let state = &mut self.debug_state;
        let levels = state.stack.len();
        let peak = std::mem::replace(&mut state.call_peak, levels);
        [levels, peak].map(|count| count.saturating_sub(state.call_base))
    }

    // No recursive API request while the client holds a partial reservation.
    // A failed second allocation still leaves the first spare available.
    pub(in crate::vm) fn reserve_host_finalizers(&mut self) -> Result<bool> {
        if self.peer.as_ref().is_none_or(|peer| peer.gc_top.is_none()) {
            return Ok(true);
        }
        #[cfg(target_os = "linux")]
        self.host_reserve_frames()?;
        let [levels, _] = self.host_call_levels();
        let Some(peer) = &mut self.peer else {
            return Ok(true);
        };
        let Some((top, c_collection)) = peer.gc_top else {
            return Ok(true);
        };
        if top > 1_000_000 {
            return Ok(false);
        }
        let top = top as i64;
        send(
            Reply::ReserveFinalizers,
            if c_collection { top } else { -top },
            &(levels as i64).to_le_bytes(),
        )?;
        let (op, stack, frames, data) = super::receive().map_err(|e| e.to_string())?;
        if !matches!(op.as_str(), "reserved" | "deferred")
            || !data.is_empty()
            || !(720..=16_000_080).contains(&stack)
            || stack % 16 != 0
            || frames < 0
            || frames % 64 != 0
        {
            return Err("invalid finalizer reservation".into());
        }
        peer.stack_bytes
            .insert(self.threads.current, (stack as usize, frames as usize));
        Ok(op == "reserved")
    }

    pub(in crate::vm) fn control_guest_gc(&mut self, args: &[Value]) -> Result<Value> {
        let thread = self.threads.current;
        let Some(peer) = self
            .peer
            .as_ref()
            .filter(|peer| peer.call_bases.last().is_some_and(|(id, _)| *id == thread))
        else {
            return self.control_gc(args);
        };
        // The waiting API exchange belongs to this thread. Include the
        // parked C prefix and the live Lua activations before reserving
        // finalizer call records and stack space on the client.
        let prefix = peer.gc_prefix(thread, self.debug_state.stack.len());
        let top = prefix + self.vararg_top(args.len());
        let previous = self.peer.as_mut().unwrap().gc_top.replace((top, false));
        let result = self.control_gc(args);
        self.peer.as_mut().unwrap().gc_top = previous;
        result
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_allocation_due(&mut self, bytes: usize) -> bool {
        if self.gc_paused
            || self.finalizing()
            || !super::CHANNEL.with(|channel| channel.get().is_some())
        {
            return false;
        }
        self.collector.charge(bytes);
        self.collector.due()
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_string_allocation_bytes(&self, text: &std::rc::Rc<Vec<u8>>) -> usize {
        let fresh = text.as_slice() != b"not enough memory"
            && self.peer.as_ref().unwrap().copies.published(text).is_none();
        usize::try_from(crate::vm::gc::string_bytes(text.len(), fresh)).unwrap_or(usize::MAX)
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_string_allocation_due(&mut self, text: &std::rc::Rc<Vec<u8>>) -> bool {
        self.host_allocation_due(self.host_string_allocation_bytes(text))
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_allocation_step(&mut self, caller: &mut ApiStack) -> Result<()> {
        let stack = &caller.values;
        let thread = self.threads.current;
        let peer = self.peer.as_mut().unwrap();
        let prefix = super::thread_prefix(&peer.call_bases, thread);
        let previous = peer.gc_top.replace((prefix + 1 + stack.len(), false));
        let mark = self.roots.mark();
        self.roots.host_stack(caller);
        self.plan_host_step(stack);
        // The finalizer can inspect and replace temporaries in the
        // allocating C frame, including the newly published result.
        let result = self.with_host_caller_slots(caller, |vm| {
            vm.host_gc_step(0);
            Ok(())
        });
        self.roots.restore(mark);
        self.peer.as_mut().unwrap().gc_top = previous;
        result
    }

    // Each part is a synchronous callback. Keep the argument slots across
    // parts so the callback can inspect the stack and call Lua recursively.
    pub(in crate::vm) fn host_warning(&mut self, parts: Values) -> Result<()> {
        let mut stack = ApiStack::new(&[], parts)?;
        stack.registry = Value::Table(self.registry);
        let count = stack.values.len();
        for i in 0..count {
            // A preceding callback can replace this slot with a number.
            // luaB_warn calls lua_tostring again immediately before delivery.
            let Some(part) = self.argument_string(&mut stack.values, i)? else {
                return Err("invalid warning argument".into());
            };
            let message = part.split(|&b| b == 0).next().unwrap_or_default();
            send(Reply::Warning, i64::from(i + 1 < count), message)?;
            // The client catches an error in its warning function.
            self.debug_state.add_guards(1);
            let result = self.host_session(&mut stack);
            self.debug_state.drop_guard();
            result?;
        }
        Ok(())
    }

    pub(super) fn host_control(&mut self, op: &str, a: i64, b: i64, _data: Vec<u8>) -> Result<i64> {
        if op == "setwarn" {
            self.warnings.forward = a != 0;
            return Ok(0);
        }
        if self.finalizing() {
            return Ok(-1);
        }
        let value = if op == "gcparam" {
            let Some(name) = crate::vm::GC_PARAMETERS.get(a as usize) else {
                return Ok(-1);
            };
            self.control_gc(&[bytes("param"), bytes(name), Int(b)])?
        } else {
            let actions = [
                "stop",
                "restart",
                "collect",
                "count",
                "count",
                "step",
                "isrunning",
                "generational",
                "incremental",
            ];
            let Some(name) = actions.get(a as usize) else {
                return Ok(-1);
            };
            self.control_gc(&[bytes(name), Int(b)])?
        };
        Ok(match value {
            Bool(v) => i64::from(v),
            Float(v) => super::super::gc::count_result(v, a == 4),
            Int(v) => v,
            Bytes(v) if v.as_slice() == b"generational" => 7,
            Bytes(v) if v.as_slice() == b"incremental" => 8,
            _ => -1,
        })
    }
}
