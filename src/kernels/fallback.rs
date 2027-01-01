//! Kernels proved by verification/fragments/fallback.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::opcode::Instruction;
#[cfg(not(verus_keep_ghost))]
use crate::opcode::Opcode;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Value;
#[cfg(not(verus_keep_ghost))]
use crate::vm::bytevm::Frame;
#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, String>;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == if 6 <= c <= 17 { Some((c - 6) as usize) } else { None },
))]
pub(crate) fn arithmetic_event_index(c: usize) -> Option<usize> {
    let i = c.checked_sub(6)?;
    if i < 12 { Some(i) } else { None }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires fallback_operands_ok(helper),
    ensures fallback_operands_post(*r, helper, out),
))]
pub(crate) fn arithmetic_operands(r: &Frame, helper: Instruction) -> Result<(Value, Value)> {
    let x = r.read(helper.a())?;
    let opcode = helper.opcode()?;
    let y = match opcode {
        Opcode::Mmbini => Value::Int(helper.sb()),
        Opcode::Mmbink => r.constant(helper.b())?,
        _ => r.read(helper.b())?,
    };
    if helper.k() && opcode != Opcode::Mmbin {
        Ok((y, x))
    } else {
        Ok((x, y))
    }
}
