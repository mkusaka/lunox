//! The logical result sequence across the shared return specializer.
use super::*;
use crate::lowering::fixed::sequence::{eligible, rewritten, specialize_code, Proto};

verus! {
proof fn rewritten_exit(l: Layout, d: Snapshot, old: Seq<u32>, new: Seq<u32>, top: Option<OpenTop>)
    requires old.len() == new.len(), 0 <= d.3 < old.len(), rewritten(old[d.3], new[d.3]),
        return_at(l, d, old, top).is_some(),
    ensures return_at(l, d, new, top) == return_at(l, d, old, top),
{
    let (w, v) = (old[d.3], new[d.3]);
    let a = a_of(w);
    if tag(w) == 69 {
        assert(call_args(l, d, old, top) == call_args(l, d, new, top));
    } else if tag(w) == 70 && c_of(w) == 0 && 1 <= b_of(w) <= 2 {
        assert(top.is_none());
        if b_of(w) == 1 {
            assert(d.0.subrange(a, a) =~= Seq::<Value>::empty());
        } else {
            assert(d.0.subrange(a, a+1) =~= seq![d.0[a]]);
        }
    }
}

closed spec fn same_program(old: Seq<u32>, new: Seq<u32>) -> bool {
    old.len() == new.len() && forall |i: int| 0 <= i < old.len() ==> rewritten(old[i], #[trigger] new[i])
}

spec fn exit_word(w: u32) -> bool { 69 <= tag(w) <= 72 }

proof fn unchanged(old: Seq<u32>, new: Seq<u32>, at: int)
    requires same_program(old, new), 0 <= at < old.len(),
    ensures old[at] == new[at] || exit_word(old[at]) && exit_word(new[at]),
{
    assert(rewritten(old[at], new[at]));
}

proof fn still_open(l: Layout, d: Snapshot, old: Seq<u32>, new: Seq<u32>, top: Option<OpenTop>)
    requires same_program(old, new),
    ensures open_step(l, d, old, top) == open_step(l, d, new, top),
        top.is_some() ==> close_open(l, d, old, top.unwrap()) == close_open(l, d, new, top.unwrap()),
{
    if 0 <= d.3 < old.len() {
        unchanged(old, new, d.3);
        unchanged(old, new, 0);
        if old[d.3] == new[d.3] {
            assert(call_args(l, d, old, top) == call_args(l, d, new, top));
        }
        if let Some(hi)=top {
            if d.3+1<old.len() { unchanged(old,new,d.3+1); }
            table_lowering::same_settle_list(l,d,old,new,hi);
            if tag(old[d.3])==78 || tag(new[d.3])==78 {
                assert(old[d.3]==new[d.3]);
            }
            assert(close_open(l,d,old,hi)==close_open(l,d,new,hi));
        }
    }
}

proof fn rewritten_open(l: Layout, d: Snapshot, old: Seq<u32>, new: Seq<u32>, top: Option<OpenTop>, n: nat)
    requires same_program(old, new),
    ensures open_run(l, d, new, top, n) == open_run(l, d, old, top, n),
    decreases n,
{
    if n > 0 {
        still_open(l, d, old, new, top);
        if let Some((e, hi)) = open_step(l, d, old, top) {
            rewritten_open(l, e, old, new, Some(hi), (n-1) as nat);
        }
    }
}

proof fn still_drains(l: Layout, d: Snapshot, old: Seq<u32>, new: Seq<u32>, top: Option<OpenTop>, n: nat)
    requires same_program(old, new),
    ensures drain_calls(l, d, old, top, n) == drain_calls(l, d, new, top, n),
    decreases n,
{
    if n > 0 {
        still_open(l, d, old, new, top);
        if let Some((e, hi)) = open_step(l, d, old, top) {
            still_drains(l, e, old, new, Some(hi), (n-1) as nat);
        }
    }
}

proof fn still_valid(l: Layout, d: Snapshot, old: Seq<u32>, new: Seq<u32>)
    requires same_program(old, new), 0 <= d.3 < old.len(),
    ensures valid(&l, d.0, d.1, d.2, d.3, old) == valid(&l, d.0, d.1, d.2, d.3, new),
        valid(&l, d.0, d.1, d.2, d.3, old) ==> transition(&l, d.0, d.1, d.2, d.3, old) == transition(&l, d.0, d.1, d.2, d.3, new),
{
    let pc = d.3;
    let w = old[pc];
    unchanged(old, new, pc);
    unchanged(old, new, 0);
    if pc + 1 < old.len() { unchanged(old, new, pc + 1); }
    if tag(w) == 75 && pc + 1 + bx_of(w) < old.len() { unchanged(old, new, pc + 1 + bx_of(w)); }
    if old[pc] != new[pc] {
        assert(!super::super::super::numeric::supported(w) && !super::super::super::numeric::supported(new[pc])) by {
            reveal(super::super::super::numeric::supported);
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn rewritten_prefix(l: Layout, d: Snapshot, old: Seq<u32>, new: Seq<u32>, n: nat)
    requires same_program(old, new), world_trace(l, d, old, n).is_some(),
    ensures world_trace(l, d, new, n) == world_trace(l, d, old, n),
    decreases n,
{
    if n > 0 {
        let pc = d.3;
        let w = old[pc];
        assert(0 <= pc < old.len());
        unchanged(old, new, pc);
        still_valid(l, d, old, new);
        if pc + 1 < old.len() { unchanged(old, new, pc + 1); }
        still_drains(l, d, old, new, None, (old.len() - pc) as nat);
        assert(drained(l, d, old) == drained(l, d, new));
        if exit_word(w) {
            assert(!super::super::super::numeric::supported(w)) by { reveal(super::super::super::numeric::supported); }
            assert(!valid(&l, d.0, d.1, d.2, pc, old) && !asks(l, d, old));
            assert(arithmetic_packet(l, d, old).is_none() && !unary_tag(w));
            assert(compare_packet(l, d, w).is_none());
            assert(open_step(l, d, old, None).is_none());
            assert(drained(l, d, old).is_none());
            assert(false);
        }
        assert(old[pc] == new[pc]);
        assert(arithmetic_packet(l, d, old) == arithmetic_packet(l, d, new));
        assert(compare_answer(l, d, old) == compare_answer(l, d, new));
        if tag(w) == 75 && pc+1+bx_of(w) < old.len() { unchanged(old,new,pc+1+bx_of(w)); }
        assert(iterator_prep_answer(l,d,old) == iterator_prep_answer(l,d,new)) by { reveal(iterator_prep_answer); }
        assert(world_step(l, d, old) == world_step(l, d, new));
        rewritten_prefix(l, world_step(l, d, old), old, new, (n-1) as nat);
    }
}

// The specializer preserves the closed prefix, open suffix and terminal
// result selection, including the heap from an answered tail call.
pub(super) proof fn rewritten_return(l: Layout, c: Snapshot, first: Snapshot, d: Snapshot,
                                     old: Seq<u32>, new: Seq<u32>, n: nat, top: Option<OpenTop>)
    requires old.len() == new.len(),
        forall |i: int| 0 <= i < old.len() ==> rewritten(old[i], #[trigger] new[i]),
        reaches(l, old, c, first), open_run(l, first, old, None, n) == Some((d, top)),
        return_at(l, d, old, top).is_some(),
    ensures return_trace(l, new, c, d, return_at(l, d, old, top).unwrap().0, return_at(l, d, old, top).unwrap().1),
{
    assert(0 <= d.3 < old.len());
    assert(rewritten(old[d.3], new[d.3]));
    let prefix = choose |prefix: nat| #[trigger] world_trace(l, c, old, prefix) == Some(first);
    rewritten_prefix(l, c, old, new, prefix);
    rewritten_open(l, first, old, new, None, n);
    rewritten_exit(l, d, old, new, top);
    assert(return_at(l, d, new, top) == return_at(l, d, old, top));
}

pub(super) proof fn rewritten_reaches(l:Layout,c:Snapshot,d:Snapshot,old:Seq<u32>,new:Seq<u32>)
    requires reaches(l,old,c,d), old.len()==new.len(),
        forall |i:int| 0<=i<old.len() ==> rewritten(old[i],#[trigger] new[i]),
    ensures reaches(l,new,c,d),
{
    let n=choose |n:nat| #[trigger] world_trace(l,c,old,n)==Some(d);
    rewritten_prefix(l,c,old,new,n);
}

fn specialize_preserves(flags: u8, children: &[Proto], code: &mut Vec<u32>,
                        Ghost(frame): Ghost<(Layout, Snapshot, Snapshot, Seq<Value>, Heap)>) -> (ok: bool)
    requires return_trace(frame.0, old(code)@, frame.1, frame.2, frame.3, frame.4),
    ensures ok ==> return_trace(frame.0, final(code)@, frame.1, frame.2, frame.3, frame.4),
{
    let ghost before = code@;
    let ok = specialize_code(flags, children, code);
    proof {
        if ok && eligible(flags, children@, before) {
            let (l, c, d, vs, h) = frame;
            let (first, top, n) = choose |first: Snapshot, top: Option<OpenTop>, n: nat|
                #![trigger open_run(l, first, before, None, n), return_at(l, d, before, top)]
                reaches(l, before, c, first) && open_run(l, first, before, None, n) == Some((d, top))
                    && return_at(l, d, before, top) == Some((vs, h));
            rewritten_return(l, c, first, d, before, code@, n, top);
        }
    }
    ok
}
}
