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
        let Some(top) = peer.gc_top else {
            return Ok(true);
        };
        if top > 1_000_000 {
            return Ok(false);
        }
        send(Reply::ReserveFinalizers, top as i64, &[])?;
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
            self.host_session(&mut stack)?;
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
            let params = [
                "minormul",
                "majorminor",
                "minormajor",
                "pause",
                "stepmul",
                "stepsize",
            ];
            let Some(name) = params.get(a as usize) else {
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
