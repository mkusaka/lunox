//! C collector controls and warning events. Pointers stay in the client.
use super::{BYTES, Lua, Result, Value, bytes, send};
use Value::{Bool, Bytes, Float, Int};

fn warning_event(part: &[u8], more: bool) {
    let mut tail = part;
    while tail.len() > BYTES {
        let (block, rest) = tail.split_at(BYTES);
        if send(103, 1, block).is_err() {
            return;
        }
        tail = rest;
    }
    let _ = send(103, i64::from(more), tail);
}

impl Lua {
    pub(super) fn host_control(&mut self, op: &str, a: i64, b: i64, _data: Vec<u8>) -> Result<i64> {
        if op == "setwarn" {
            self.warnings.parts = if a == 0 { None } else { Some(warning_event) };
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
            Float(v) if a == 4 => (v.fract() * 1024.0) as i64,
            Float(v) => v as i64,
            Int(v) => v,
            Bytes(v) if v.as_slice() == b"generational" => 7,
            Bytes(v) if v.as_slice() == b"incremental" => 8,
            _ => -1,
        })
    }
}
