//! Main's _ENV descriptor and the hidden-frame instruction at PC zero.
use super::*;
use crate::lowering::fixed::sequence::Upvalue;
use super::super::function_body::{main_seed, seeded_main};
use super::super::statement::{begins, block_meaning, ended, ended_at, runs, unbroken_runs};

#[path = "../../src/kernels/main_lowering.rs"]
pub(super) mod kernels;

verus! {

pub(crate) const PF_VAHID:u8=1;

// The hidden-extra-argument layout is already installed by the caller
// and the identity reserved by entry are installed before VARARGPREP.
// The instruction only advances to the body at PC one.
proof fn main_entry(a:Gen,b:Gen,l:&Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize)
    requires emits_vararg_prep(a,b), a.code.len()==0, l.fixed==0,
        l.hidden, 0<l.regs.len()<=cells.len(), l.args.len()<=i64::MAX, id<usize::MAX,
    ensures vm::trace(l,cells,log,(id+1) as usize,0,b.code,1)==Some(vm::reserve_vararg_identity((cells,log,id,1))),
{
    vm::hidden_vararg_entry(l,(cells,log,id,0),b.code);
}

// Composition before return specialization and jump threading. The
// caller installs one external _ENV cell and the hidden argument list.
proof fn main_fallthrough(a:Gen,entry:Gen,body:Gen,terminal:Gen,source:Block,x:Ctx,
    c:Snapshot,env:Value,args:Seq<Value>) -> (end:Snapshot)
    requires
        a.code.len()==0, a.top==0, entry.top==0, body.exits==entry.exits,
        emits_vararg_prep(a,entry), implicit_return(body,terminal,1),
        runs(entry,Gen { top:0,..body },block_meaning(source,entry.scope)),
        x.l.fixed==0, x.l.hidden, x.l.args@==args, args.len()<=i64::MAX,
        0<x.l.regs.len()<c.0.len(), x.l.up@==seq![x.l.regs.len()], x.l.descriptors.len()==0,
        c.0[x.l.regs.len() as int]==env, c.3==0, c.2<usize::MAX,
        begins(1,Gen { top:0,..body },x,terminal.code,vm::reserve_vararg_identity((c.0,c.1,c.2,1))),
        prefix(entry.code,body.code),
        block_meaning(source,entry.scope)(x,store(entry,x,vm::reserve_vararg_identity(c))).is_some(),
        block_meaning(source,entry.scope)(x,store(entry,x,vm::reserve_vararg_identity(c))).unwrap().0 is Normal,
    ensures
        reaches(x.l,terminal.code,vm::reserve_vararg_identity(c),end), 0<=end.3==body.code.len()<terminal.code.len(),
        store(Gen { top:0,..body },x,end)==block_meaning(source,entry.scope)(x,store(entry,x,vm::reserve_vararg_identity(c))).unwrap().1,
        forall |i:int| i>=0 ==> #[trigger] crate::result_at(end.0,terminal.code[end.3],i)==Value::Nil,
{
    let code=terminal.code;
    let d=vm::reserve_vararg_identity((c.0,c.1,c.2,1));
    let scoped=Gen { top:0,..body };
    assert(entry.code.len()==1 && tag(code[0])==83);
    let entry_frame=vm::reserve_vararg_identity(c);
    vm::hidden_vararg_entry(&x.l,c,code);
    once(x.l,code,entry_frame);
    super::super::super::super::capture::detached_without_children(&x.l,0);
    let m=block_meaning(source,entry.scope);
    unbroken_runs(entry,scoped,m,x,code,d);
    assert(store(entry,x,d)==store(entry,x,vm::reserve_vararg_identity(c)));
    let t=m(x,store(entry,x,d)).unwrap().1;
    let end=choose |s:Snapshot| ended(scoped,x,code,d,s,t);
    ended_at(scoped,x,code,d,end,t);
    join(x.l,code,entry_frame,d,end);
    nothing_returned(body,terminal,1,end.0,0);
    assert(code[end.3]==terminal.code.last());
    end
}

} // verus!
