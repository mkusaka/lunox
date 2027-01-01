//! The cell selection part of CLOSURE. Capturing copies addresses,
//! so later writes are visible through every alias to the same slot.
use super::{Layout,Value};
use vstd::prelude::*;

verus! {
#[derive(Clone,Copy)]
pub(super) struct Descriptor { pub(super) in_stack:bool, pub(super) index:usize }

spec fn address(l:&Layout,d:Descriptor) -> usize {
    if d.in_stack { l.regs@[d.index as int] } else { l.up@[d.index as int] }
}

spec fn valid(l:&Layout,d:Descriptor,n:usize) -> bool {
    &&& d.index < (if d.in_stack { l.regs.len() } else { l.up.len() })
    &&& address(l,d) < n
}

pub(super) closed spec fn captured(l:&Layout,desc:Seq<Descriptor>) -> Seq<usize> {
    Seq::new(desc.len(),|i:int| address(l,desc[i]))
}

pub(super) proof fn captured_at(l:&Layout,desc:Seq<Descriptor>,i:int)
    requires 0<=i<desc.len(),
    ensures captured(l,desc)[i]==if desc[i].in_stack {l.regs@[desc[i].index as int]} else {l.up@[desc[i].index as int]},
{ reveal(captured); }

fn capture(l:&Layout, desc:&Vec<Descriptor>, n:usize) -> (out:Vec<usize>)
    requires forall |i:int| 0 <= i < desc.len() ==> valid(l,#[trigger] desc@[i],n),
    ensures out@ == captured(l,desc@),
{
    let mut refs = Vec::new();
    while refs.len() < desc.len()
        invariant
            refs.len() <= desc.len(),
            forall |i:int| 0 <= i < desc.len() ==> valid(l,#[trigger] desc@[i],n),
            forall |i:int| 0 <= i < refs.len() ==> #[trigger] refs@[i] == address(l,desc@[i]),
        decreases desc.len()-refs.len(),
    {
        let item = desc[refs.len()];
        let index = item.index;
        refs.push(if item.in_stack { l.regs[index] } else { l.up[index] });
    }
    assert(refs@ =~= captured(l,desc@));
    refs
}

proof fn observe_write(l:&Layout,desc:Seq<Descriptor>,cells:Seq<Value>,i:int,slot:int,v:Value)
    requires
        cells.len() <= usize::MAX,
        0 <= i < desc.len(), valid(l,desc[i],cells.len() as usize),
        0 <= slot < cells.len(),
    ensures ({
        let target = captured(l,desc)[i] as int;
        target < cells.len() && cells.update(slot,v)[target]
            == if slot == address(l,desc[i]) { v } else { cells[target] }
    }),
{
}

// The layout is immutable along a trace. The pair (fresh id, prototype)
// identifies a closure. Its captured addresses can be projected from
// the prototype's descriptor list while the layout stays unchanged.
spec fn prior(values:Seq<Value>,id:usize) -> bool {
    forall |i:int| 0<=i<values.len() && #[trigger] values[i] is Closure
        ==> values[i]->Closure_0<id
}

spec fn fresh(l:&Layout,cells:Seq<Value>,log:Seq<super::Entry>,id:usize) -> bool {
    &&& id<usize::MAX
    &&& prior(cells,id) && prior(l.constants@,id) && prior(l.args@,id)
    &&& forall |i:int| 0<=i<log.len() ==> match #[trigger] log[i] {
        super::Entry::Write { at, value } => (value is Closure ==> value->Closure_0<id)
            && (at.key is Closure ==> at.key->Closure_0<id),
        super::Entry::CloseError(v) => v is Closure ==> v->Closure_0<id,
        super::Entry::Closers(_) => true,
    }
    &&& forall |i:int| 0<=i<l.bodies.len() ==> prior(#[trigger] l.bodies@[i].constants@,id)
}

// No suffix containing an address used by a closure may change identity.
pub(super) closed spec fn detached(l:&Layout,base:int) -> bool {
    forall |p:int,i:int| 0<=p<l.descriptors.len() && 0<=i<l.descriptors@[p].len()
        ==> !(base<=#[trigger] address(l,l.descriptors@[p]@[i])<l.regs.len())
}

pub(super) proof fn detached_without_children(l:&Layout,base:int)
    requires l.descriptors.len()==0,
    ensures detached(l,base),
{
}

pub(super) proof fn detached_above(l:&Layout,base:int,from:int)
    requires detached(l,base), base<=from,
    ensures detached(l,from),
{
    assert forall |p:int,i:int| 0<=p<l.descriptors.len() && 0<=i<l.descriptors@[p].len()
        implies !(from<=#[trigger] address(l,l.descriptors@[p]@[i])<l.regs.len()) by {
        assert(!(base<=address(l,l.descriptors@[p]@[i])<l.regs.len()));
    }
}

pub(super) closed spec fn admitted(l:&Layout,cells:Seq<Value>,log:Seq<super::Entry>,id:usize,w:u32) -> bool {
    let p=crate::bx_of(w);
    &&& crate::tag(w)==79 && crate::a_of(w)<l.regs.len()<=cells.len()<=usize::MAX
    &&& p<l.bodies.len() && p<l.descriptors.len()
    &&& fresh(l,cells,log,id)
    &&& forall |i:int| 0<=i<l.descriptors@[p].len()
        ==> valid(l,#[trigger] l.descriptors@[p]@[i],cells.len() as usize)
}

pub(super) closed spec fn writes(cells:Seq<Value>,id:usize,w:u32) -> Seq<Value> {
    cells.update(crate::a_of(w),Value::Closure(id,crate::bx_of(w) as usize))
}

pub(super) proof fn closure_write(cells:Seq<Value>,id:usize,w:u32)
    ensures writes(cells,id,w)==cells.update(crate::a_of(w),Value::Closure(id,crate::bx_of(w) as usize)),
{
}

pub(super) fn create(l:&Layout,s:&mut super::State,w:u32) -> (refs:Vec<usize>)
    requires admitted(l,old(s).cells@,old(s).log@,old(s).next,w),
    ensures
        final(s).cells.len()==old(s).cells.len(),
        final(s).cells@==writes(old(s).cells@,old(s).next,w),
        final(s).next==old(s).next+1,
        final(s).log@==old(s).log@,
        refs@==captured(l,l.descriptors@[crate::bx_of(w)]@),
        forall |i:int| 0<=i<refs.len() ==> #[trigger] refs@[i]<final(s).cells.len()
            && final(s).cells@[refs@[i] as int] ==
                if refs@[i]==crate::a_of(w) {
                    Value::Closure(old(s).next,crate::bx_of(w) as usize)
                } else { old(s).cells@[refs@[i] as int] },
{
    let p=crate::Instruction(w).bx();
    let a=crate::Instruction(w).a();
    let desc=&l.descriptors[p];
    let refs=capture(l,desc,s.cells.len());
    let id=s.next;
    s.next+=1;
    s.cells.set(a,Value::Closure(id,p));
    assert forall |i:int| 0<=i<refs.len() implies #[trigger] refs@[i]<s.cells.len()
        && s.cells@[refs@[i] as int] ==
            if refs@[i]==a { Value::Closure(id,p) } else { old(s).cells@[refs@[i] as int] } by {
        assert(valid(l,desc@[i],old(s).cells.len()));
        assert(refs@[i]==address(l,desc@[i]));
        observe_write(l,desc@,old(s).cells@,i,a as int,Value::Closure(id,p));
    }
    refs
}
}
