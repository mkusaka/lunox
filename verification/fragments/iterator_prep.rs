//! The active TFORPREP edge admits A+3 as a closer at A+2 before swapping it with the control value.
use super::*;

verus! {
pub(super) open spec fn iterator_swap(regs: Seq<Value>, base: int) -> Seq<Value> {
    regs.update(base+3,regs[base+2]).update(base+2,regs[base+3])
}

#[verifier::opaque]
pub(super) open spec fn iterator_prep_answer(l: Layout,a: Snapshot,code: Seq<u32>) -> Option<Snapshot> {
    let w = code[a.3];
    let base = a_of(w);
    let hi = l.regs.len() as int;
    let to = a.3+1+bx_of(w);
    if 0 <= a.3 < code.len() && tag(w) == 75 && 0 <= to < code.len() && tag(code[to]) == 76
        && base+3 < hi <= a.0.len() && live(a.0[base+3]) {
        let regs = a.0.take(hi);
        let swapped = iterator_swap(regs,base);
        match admit_closer((base+2) as usize,swapped,heap(l,a)) {
            Some((error,h)) => Some(((if error.is_none() { swapped } else { regs })+h.outside,h.log,h.id,
                if error.is_none() { to } else { -1int })),
            None => None,
        }
    } else { None }
}

pub(super) proof fn unanswered_iterator_prep(l: Layout,a: Snapshot,code: Seq<u32>)
    requires forall |r: Request, operands: Seq<Value>, h: Heap| (#[trigger] world(r,operands,h)).is_none(),
    ensures iterator_prep_answer(l,a,code).is_none(),
{
    reveal(iterator_prep_answer);
    let base = a_of(code[a.3]);
    let regs = a.0.take(l.regs.len() as int);
    if iterator_prep_answer(l,a,code).is_some() {
        assert(iterator_swap(regs,base)[base+2] == a.0[base+3]);
        assert(check_closer((base+2) as usize,a.0[base+3],heap(l,a)).is_none());
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn iterator_prep_step(l: Layout,code: Seq<u32>,a: Snapshot) -> (d: Snapshot)
    requires iterator_prep_answer(l,a,code).is_some(),
    ensures d == iterator_prep_answer(l,a,code).unwrap(), reaches(l,code,a,d),
{
    reveal(iterator_prep_answer);
    let d = iterator_prep_answer(l,a,code).unwrap();
    assert(!valid(&l,a.0,a.1,a.2,a.3,code));
    assert(indexed_answer(l,a,code).is_none() && numeric_answer(l,a,code).is_none());
    assert(world_step(l,a,code) == d);
    assert(world_trace(l,d,code,0) == Some(d));
    assert(world_trace(l,a,code,1) == Some(d));
    d
}
}
