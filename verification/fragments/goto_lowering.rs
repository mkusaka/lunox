//! One label's patched sites, and goto's scope-exit instruction order.
use super::*;

#[path = "../../src/kernels/goto_lowering.rs"]
mod kernels;

verus! {

pub(crate) closed spec fn patched_label(a:Seq<u32>,b:Seq<u32>,jumps:Seq<usize>,target:int) -> bool {
    &&& a.len()==b.len()<=usize::MAX
    &&& forall |p:int| 0<=p<a.len() ==> {
        let w=#[trigger] b[p];
        if jumps.contains(p as usize) { tag(w)==56 && p+1+delta(w)==target }
        else { w==a[p] }
    }
}

pub(super) proof fn patch_next(a:Seq<u32>,mid:Seq<u32>,b:Seq<u32>,jumps:Seq<usize>,i:int,target:int)
    requires 0<=i<jumps.len(), jumps[i]<a.len()==b.len(), patched_label(a,mid,jumps.take(i),target),
        b==mid.update(jumps[i] as int,b[jumps[i] as int]),
        tag(b[jumps[i] as int])==56, jumps[i]+1+delta(b[jumps[i] as int])==target,
    ensures patched_label(a,b,jumps.take(i+1),target),
{
    assert(jumps.take(i+1) =~= jumps.take(i).push(jumps[i]));
    assert forall |p:int| 0<=p<a.len() implies {
        let w=#[trigger] b[p];
        if jumps.take(i+1).contains(p as usize) { tag(w)==56 && p+1+delta(w)==target }
        else { w==a[p] }
    } by {
        let before=jumps.take(i);
        let after=jumps.take(i+1);
        let site=p as usize;
        if after.contains(site) {
            let k=choose |k:int| 0<=k<after.len() && after[k]==site;
            if k<i { assert(before[k]==site); } else { assert(site==jumps[i]); }
        }
        if before.contains(site) {
            let k=choose |k:int| 0<=k<before.len() && before[k]==site;
            assert(after[k]==site);
        }
        if p==jumps[i] { assert(after[i]==site); }
        else { assert(b[p]==mid[p]); }
    }
}

pub(crate) closed spec fn goto_words(a:Gen,b:Gen,level:int,pc:int) -> bool {
    &&& grows(a,b) && 0<=level<=a.top
    &&& tag(b.code[pc])==56
    &&& if level<a.top {
        pc==a.code.len()+1 && b.code.len()==pc+1 && word(b.code[pc-1],54,level,0,0,false)
    } else {
        pc==a.code.len() && b.code.len()==pc+2 && word(b.code[pc+1],54,0,1,0,false)
    }
}

pub(super) proof fn emitted_goto(a:Gen,mid:Gen,j:Gen,b:Gen,level:int,pc:int)
    requires 0<=level<=a.top,
        if level<a.top { emitted(a,mid,54,level,0,0,false) } else { mid==a && grows(a,a) },
        pc==mid.code.len(), pushed(mid,j,j.code.last()), tag(j.code.last())==56,
        if level==a.top { emitted(j,b,54,0,1,0,false) } else { b==j },
    ensures goto_words(a,b,level,pc),
{
    grown(a,mid,j);
    if level==a.top { grown(a,j,b); }
    assert(b.code[pc]==j.code.last());
}

// At a patched site the scalar VM really transfers to the label, with
// a non-observable CLOSE placeholder after a same-level branch.
proof fn patched_jump_transfer(a:Seq<u32>,b:Seq<u32>,jumps:Seq<usize>,target:int,pc:int,
                               r:Seq<Value>,k:Seq<Value>)
    requires patched_label(a,b,jumps,target), 0<=pc<b.len(), 0<=target<b.len(), jumps.contains(pc as usize),
    ensures crate::trace(b,k,r,pc,1)==Some((r,target)),
{
    reveal_with_fuel(crate::trace,2);
}

} // verus!
