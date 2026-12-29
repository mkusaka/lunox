//! Operand reconstruction at the arithmetic-helper boundary. The frame
//! supplied here is the current one, including any intervening hook writes.
use super::{Frame,Instruction,Value,Result,a_of,b_of,c_of,tag};
use vstd::prelude::*;

verus! {
type Plan = (usize,Value,Value);

// Position in the runtime's ordered binary-event list, plus operands.
spec fn plan(w:u32, regs:Seq<Value>, constants:Seq<Value>) -> Result<Plan> {
    let a = a_of(w);
    let b = b_of(w);
    let c = c_of(w);
    if !(6 <= c <= 17) || a >= regs.len()
        || (tag(w) == 46 && b >= regs.len())
        || (tag(w) == 48 && b >= constants.len()) {
        Err(())
    } else {
        let x = regs[a];
        let y = match tag(w) {
            46 => regs[b],
            47 => Value::Int((b-127) as i64),
            _ => constants[b],
        };
        let event = (c-6) as usize;
        if tag(w) == 46 || (w & (1u32 << 15)) == 0 {
            Ok((event,x,y))
        } else {
            Ok((event,y,x))
        }
    }
}

fn prepare(r:&Frame, helper:Instruction) -> (out:Result<Plan>)
    requires 46 <= tag(helper.0) <= 48,
    ensures out == plan(helper.0,r.regs@,r.constants@),
{
    let event = helper.c().checked_sub(6).ok_or(())?;
    if event >= 12 { return Err(()); }
    let x = r.read(helper.a())?;
    let y = match helper.0 & 127 {
        47 => Value::Int(helper.sb()),
        48 => r.constant(helper.b())?,
        _ => r.read(helper.b())?,
    };
    if helper.0 & 127 != 46 && helper.k() { Ok((event,y,x)) } else { Ok((event,x,y)) }
}

// The two-register helper always uses A then B, for either K bit.
proof fn register_order(w:u32,regs:Seq<Value>,constants:Seq<Value>)
    requires
        tag(w)==46, 6 <= c_of(w) <= 17,
        a_of(w)<regs.len(), b_of(w)<regs.len(),
    ensures
        plan(w,regs,constants)==Ok(((c_of(w)-6) as usize,regs[a_of(w)],regs[b_of(w)])),
{
}

// ADDI can encode subtraction, and SHRI can encode a left shift. In
// either case the paired MMBINI carries the negated signed immediate.
// The helper restores that original operand independently of the frame.
proof fn restore_immediate(primary:u32, helper:u32, regs:Seq<Value>, constants:Seq<Value>)
    requires
        tag(helper) == 47,
        (tag(primary) == 21 && c_of(helper) == 7) ||
            (tag(primary) == 33 && c_of(helper) == 16),
        a_of(helper) == b_of(primary) < regs.len(),
        b_of(helper)-127 == -(c_of(primary)-127),
    ensures ({
        let x = regs[b_of(primary)];
        let y = Value::Int((127-c_of(primary)) as i64);
        let event = if tag(primary) == 21 { 1usize } else { 10usize };
        plan(helper,regs,constants) == if (helper & (1u32 << 15)) == 0 {
            Ok((event,x,y))
        } else {
            Ok((event,y,x))
        }
    }),
{
}
}
