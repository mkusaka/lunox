//! The cell selection part of CLOSURE. Capturing copies addresses,
//! so later writes are visible through every alias to the same slot.
use super::{Layout,Value};
use vstd::prelude::*;

verus! {
#[derive(Clone,Copy)]
struct Descriptor { in_stack:bool, index:usize }

spec fn address(l:&Layout,d:Descriptor) -> usize {
    if d.in_stack { l.regs@[d.index as int] } else { l.up@[d.index as int] }
}

spec fn valid(l:&Layout,d:Descriptor,n:usize) -> bool {
    &&& d.index < (if d.in_stack { l.regs.len() } else { l.up.len() })
    &&& address(l,d) < n
}

spec fn captured(l:&Layout,desc:Seq<Descriptor>) -> Seq<usize> {
    Seq::new(desc.len(),|i:int| address(l,desc[i]))
}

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
}
