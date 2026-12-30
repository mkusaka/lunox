//! Compose the verified code generator with fallback dispatch. The
//! frame and metatables can already reflect intervening hook mutations.
use super::*;
use crate::lowering;

verus! {
fn register_fallback(r:&Frame,m:&Metatables,log:&Vec<Entry>,
                     event:usize,dest:u8,left:u8,right:u8) -> (out:Selection)
    requires
        6 <= event <= 17,
        left < r.regs.len(), right < r.regs.len(),
    ensures
        out == selected(m,log@,Ok(((event-6) as usize,
            r.regs@[left as int],r.regs@[right as int]))),
{
    let mut words = Vec::new();
    if !lowering::emit_register(&mut words,event,dest,left,right) { return Err(()); }
    proof {
        lowering::fields(46,left,right,event as u8);
        register_order(words@[1],r.regs@,r.constants@);
    }
    select_method(r,Instruction(words[1]),m,log)
}

fn literal_fallback(r:&Frame,m:&Metatables,log:&Vec<Entry>,
                    event:usize,flip:bool,v:i64,dest:u8,reg:u8) -> (out:Selection)
    requires
        lowering::encodable(event,flip,v), reg < r.regs.len(),
    ensures ({
        let x = r.regs@[reg as int];
        let y = Value::Int(v);
        let slot = (event-6) as usize;
        out == selected(m,log@,Ok(if flip { (slot,y,x) } else { (slot,x,y) }))
    }),
{
    let i = lowering::immediate(event,flip,v).unwrap();
    let mut words = Vec::new();
    lowering::emit_immediate(&mut words,i,dest,reg);
    proof {
        lowering::immediate_fields(i,event,flip,v,dest,reg);
        assert(6 <= event <= 17);
        assert(0 <= b_of(words@[1]) <= 255);
    }
    select_method(r,Instruction(words[1]),m,log)
}
}

verus! {
fn indexed_fallback(r:&Frame,m:&Metatables,log:&Vec<Entry>,
                    event:usize,flip:bool,integer:bool,dest:u8,reg:u8,index:u8) -> (out:Selection)
    requires
        lowering::allowed(event,flip,integer), reg < r.regs.len(), index < r.constants.len(),
    ensures ({
        let x = r.regs@[reg as int];
        let y = r.constants@[index as int];
        let slot = (event-6) as usize;
        out == selected(m,log@,Ok(if flip { (slot,y,x) } else { (slot,x,y) }))
    }),
{
    let e = lowering::indexed_event(event,flip,integer).unwrap();
    let (_,helper) = lowering::indexed_pair(e,flip,dest,reg,index);
    select_method(r,Instruction(helper),m,log)
}
}
