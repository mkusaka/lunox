//! SETUPVAL, GETUPVAL and RETURN1 on a one-parameter closure.
use super::*;
use crate::{tag,a_of,b_of,Instruction};

verus! {
pub(crate) fn invoke(mut cells:Vec<Value>,up:Vec<usize>,arg:Value,write:u32,read:u32,ret:u32)
    -> (out:(Vec<Value>,Value))
    requires
        cells.len()+2<=usize::MAX,
        tag(write)==10, tag(read)==9, tag(ret)==72,
        a_of(write)==0, a_of(read)==1, a_of(ret)==1,
        0<=b_of(write)<up.len(), 0<=b_of(read)<up.len(),
        up@[b_of(write)]<cells.len(), up@[b_of(read)]<cells.len(),
    ensures
        out.0@==cells@.update(up@[b_of(write)] as int,arg),
        out.1==out.0@[up@[b_of(read)] as int],
{
    let mut regs = Vec::new();
    regs.push(cells.len());
    cells.push(arg);
    regs.push(cells.len());
    cells.push(Value::Nil);
    let l = Layout {
        strings:Vec::new(),descriptors:Vec::new(),bodies:Vec::new(),arity:Vec::new(),
        budget:Vec::new(),hidden:false,fixed:1,args:Vec::new(),spill:0,n_token:0,regs,up,
        constants:Vec::new(),
    };
    let mut s = State {next:0,cells,log:Vec::new()};
    let ghost initial = s.cells@;
    step(&l,&mut s,write);
    let ghost changed = s.cells@;
    step(&l,&mut s,read);
    let slot = l.regs[Instruction(ret).a()];
    let result = s.cells[slot];
    s.cells.pop();
    s.cells.pop();
    assert(s.cells@ =~= initial.drop_last().drop_last().update(l.up@[b_of(write)] as int,arg));
    assert(s.cells@[l.up@[b_of(read)] as int]==changed[l.up@[b_of(read)] as int]);
    (s.cells,result)
}

// The CALL window lies above all captured parent registers. The call
// target is copied from the just-installed closure, never supplied as
// a second unrelated function. Resolve this one-entry identity mapping.
pub(crate) fn dispatch(cells:Vec<Value>,up:Vec<usize>,arg:Value,slot:usize,id:usize,proto:usize,
                       call:u32,write:u32,read:u32,ret:u32) -> (out:Option<(Vec<Value>,Value)>)
    requires
        cells.len()+2<=usize::MAX, slot<cells.len(), cells@[slot as int]==Value::Closure(id,proto),
        tag(call)==68, 0<=a_of(call)<=253, b_of(call)==2, crate::c_of(call)==2,
        tag(write)==10, tag(read)==9, tag(ret)==72,
        a_of(write)==0, a_of(read)==1, a_of(ret)==1,
        0<=b_of(write)<up.len(), 0<=b_of(read)<up.len(),
        up@[b_of(write)]<cells.len(), up@[b_of(read)]<cells.len(),
    ensures
        out.is_some(),
        out.unwrap().0@==cells@.update(up@[b_of(write)] as int,arg),
        out.unwrap().1==out.unwrap().0@[up@[b_of(read)] as int],
{
    let mut regs = Vec::new();
    let a = Instruction(call).a();
    while regs.len()<a
        invariant regs.len()<=a, a<=253,
        decreases a-regs.len(),
    {
        regs.push(Value::Nil);
    }
    regs.push(cells[slot]);
    regs.push(arg);
    let mut code = Vec::new();
    code.push(call);
    let mut caller = crate::Frame{regs,constants:Vec::new(),code,pc:0};
    let ins = caller.fetch().ok()?;
    let Value::Closure(token,child) = caller.read(ins.a()).ok()? else { return None; };
    if token!=id || child!=proto { return None; }
    let mut top = None;
    let end = crate::result_end(&mut top,ins.a()+1,ins.b())?;
    let input = caller.read(end-1).ok()?;
    let (heap,result) = invoke(cells,up,input,write,read,ret);
    let mut regs = Vec::new();
    regs.push(input);
    regs.push(result);
    let mut code = Vec::new();
    code.push(write);
    code.push(read);
    code.push(ret);
    let body = crate::Frame{regs,constants:Vec::new(),code,pc:2};
    crate::return_to(&mut caller,ins,&body,Instruction(ret)).ok()?;
    assert(caller.regs@[a as int]==result);
    Some((heap,caller.read(a).ok()?))
}
}
