//! C collector controls and warning events. Pointers stay in the client.
use super::{ApiStack, Lua, Reply, Result, Value, Values, bytes, send};
use Value::{Bool, Bytes, Float, Int};

impl Lua {
    // No recursive API request while the client holds a partial reservation.
    // A failed second allocation still leaves the first spare available.
    pub(in crate::vm) fn reserve_host_finalizers(&mut self) -> Result<bool> {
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
            &[],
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
