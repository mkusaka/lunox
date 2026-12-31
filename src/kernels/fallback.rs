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
    requires 46 <= tag(helper.0) <= 48, 6 <= c_of(helper.0) <= 17,
    ensures plan(helper.0,r.regs@,r.constants@) == match out {
        Ok((x,y)) => Ok(((c_of(helper.0)-6) as usize,x,y)),
        Err(_) => Err(()),
    },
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
