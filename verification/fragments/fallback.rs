//! Operand reconstruction at the arithmetic-helper boundary. The frame
//! supplied here is the current one, including any intervening hook writes.
use super::{Address, Entry, last_write, lookup, raw};
use crate::{Frame,Instruction,Opcode,Value,Result,a_of,b_of,c_of,tag};
use vstd::prelude::*;

#[path = "../../src/kernels/fallback.rs"]
mod kernels;
pub(crate) use kernels::*;

verus! {
pub(super) type Plan = (usize,Value,Value);

// Position in the runtime's ordered binary-event list, plus operands.
pub(crate) open spec fn plan(w:u32, regs:Seq<Value>, constants:Seq<Value>) -> Result<Plan> {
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

pub(crate) open spec fn fallback_operands_ok(h:Instruction) -> bool {
    46 <= tag(h.0) <= 48 && 6 <= c_of(h.0) <= 17
}

pub(crate) open spec fn fallback_operands_post(r:Frame, h:Instruction, out:Result<(Value,Value)>) -> bool {
    plan(h.0,r.regs@,r.constants@) == match out {
        Ok((x,y)) => Ok(((c_of(h.0)-6) as usize,x,y)),
        Err(_) => Err(()),
    }
}

fn prepare(r:&Frame, helper:Instruction) -> (out:Result<Plan>)
    requires 46 <= tag(helper.0) <= 48,
    ensures out == plan(helper.0,r.regs@,r.constants@),
{
    let event = arithmetic_event_index(helper.c()).ok_or(())?;
    let (x,y) = arithmetic_operands(r,helper)?;
    Ok((event,x,y))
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

// Primitive slots are shared by kind. The caller maps Opaque to
// functions only. Missing table slots mean no installed metatable.
pub(super) struct Metatables {
    objects:Vec<Option<usize>>,
    nil:Option<usize>,
    boolean:Option<usize>,
    number:Option<usize>,
    string:Option<usize>,
    function:Option<usize>,
    thread:Option<usize>,
    light_userdata:Option<usize>,
    events:Vec<Value>,
}

spec fn owner(m:&Metatables, v:Value) -> Option<usize> {
    match v {
        Value::Table(t) | Value::Userdata(t) => if t<m.objects.len() { m.objects@[t as int] } else { None },
        Value::Nil => m.nil,
        Value::Bool(_) => m.boolean,
        Value::Int(_) | Value::FloatImmediate(_) | Value::FloatBits(_) => m.number,
        Value::Text(_,_) => m.string,
        Value::Opaque(_) | Value::Closure(_,_) => m.function,
        Value::Thread(_) => m.thread,
        Value::UpvalueId(_) => m.light_userdata,
    }
}

spec fn field(log:Seq<Entry>, mt:Option<usize>, key:Value) -> Value {
    match mt {
        None => Value::Nil,
        Some(t) => raw(log,Address{table:t,key}),
    }
}

fn method(m:&Metatables, log:&Vec<Entry>, v:Value, key:Value) -> (out:Value)
    ensures out == field(log@,owner(m,v),key),
{
    let mt=match v {
        Value::Table(t) | Value::Userdata(t) => if t<m.objects.len() { m.objects[t] } else { None },
        Value::Nil => m.nil,
        Value::Bool(_) => m.boolean,
        Value::Text(_,_) => m.string,
        Value::Int(_) | Value::FloatImmediate(_) | Value::FloatBits(_) => m.number,
        Value::Opaque(_) | Value::Closure(_,_) => m.function,
        Value::Thread(_) => m.thread,
        Value::UpvalueId(_) => m.light_userdata,
    };
    match mt {
        None => Value::Nil,
        Some(t) => lookup(log,Address{table:t,key}),
    }
}

spec fn choose_method(log:Seq<Entry>, left:Option<usize>, right:Option<usize>, key:Value) -> Value {
    let first=field(log,left,key);
    if first == Value::Nil { field(log,right,key) } else { first }
}

// The first non-nil field wins, even when it is false or not callable.
// Err denotes malformed operands. Ok(None) denotes two absent fields.
pub(super) type Selection = Result<Option<(Value,Plan)>>;
spec fn selected(m:&Metatables, log:Seq<Entry>, p:Result<Plan>) -> Selection {
    match p {
        Err(_) => Err(()),
        Ok((event,x,y)) => {
            if event >= m.events.len() { Err(()) }
            else {
                let f=choose_method(log,owner(m,x),owner(m,y),m.events@[event as int]);
                if f == Value::Nil { Ok(None) }
                else { Ok(Some((f,(event,x,y)))) }
            }
        }
    }
}

pub(super) closed spec fn selected_at(m:&Metatables, log:Seq<Entry>, word:u32,
                                    regs:Seq<Value>, constants:Seq<Value>) -> Selection {
    selected(m,log,plan(word,regs,constants))
}

pub(super) fn select_method(r:&Frame, helper:Instruction, m:&Metatables, log:&Vec<Entry>) -> (out:Selection)
    requires 46 <= tag(helper.0) <= 48,
    ensures out == selected_at(m,log@,helper.0,r.regs@,r.constants@),
{
    let (event,x,y)=prepare(r,helper)?;
    if event >= m.events.len() { return Err(()); }
    let key=m.events[event];
    let left=method(m,log,x,key);
    if left != Value::Nil { return Ok(Some((left,(event,x,y)))); }
    let right=method(m,log,y,key);
    if right == Value::Nil { Ok(None) } else { Ok(Some((right,(event,x,y)))) }
}

// A hook writing the left event can redirect lookup to the right by
// deleting it. With a shared metatable the deletion clears both choices.
proof fn after_write(log:Seq<Entry>, left:usize, right:usize, key:Value, v:Value)
    requires super::table_key(key).is_some(),
    ensures ({
        let entry=Entry::Write {at:Address{table:left,key},value:v};
        choose_method(log.push(entry),Some(left),Some(right),key)
            == if v != Value::Nil || left == right { v }
               else { raw(log,Address{table:right,key}) }
    }),
{
    let at=Address{table:left,key};
    let entry=Entry::Write {at,value:v};
    last_write(log,entry,at);
    last_write(log,entry,Address{table:right,key});
}
}

#[path = "issued.rs"]
mod issued;
