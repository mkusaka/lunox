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
        budget:Vec::new(),hidden:false,fixed:1,args:Vec::new(),n_token:0,regs,up,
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
}
