//! The selected primitive's inputs and successor do not depend on field A.
use super::*;

verus! {

spec fn primitive_result(w:u32) -> bool {
    match tag(w) {
        0 | 1 | 2 | 3 | 4 | 5 | 7 | 49 | 50 | 51 | 52 => true,
        21 | 22 | 23 | 24 | 25 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37
        | 40 | 41 | 42 | 43 | 44 | 45 => true,
        _ => false,
    }
}

proof fn selected_word(a:Gen, b:Gen, start:int, pc:int, from:int, to:int)
    requires 0<=start, retargeted(a,b,start,from,to), pending_at(a,start,from,pc),
    ensures
        0<=pc<a.code.len()==b.code.len(), 0<=to<=255,
        b.code == a.code.update(pc,b.code[pc]),
        tag(b.code[pc])==tag(a.code[pc]), a_of(b.code[pc])==to, b_of(b.code[pc])==b_of(a.code[pc]),
        c_of(b.code[pc])==c_of(a.code[pc]), bx_of(b.code[pc])==bx_of(a.code[pc]),
{
    let i = choose |i:int| {
        &&& #[trigger] pending_at(a,start,from,i)
        &&& b == (Gen { code: a.code.update(i,b.code[i]), ..a })
        &&& tag(b.code[i])==tag(a.code[i]) && a_of(b.code[i])==to && b_of(b.code[i])==b_of(a.code[i])
        &&& c_of(b.code[i])==c_of(a.code[i]) && bx_of(b.code[i])==bx_of(a.code[i])
    };
    assert(i==pc) by {
        if i<pc { assert(fallback_word(a.code[pc])); }
        if pc<i { assert(fallback_word(a.code[i])); }
    }
}

// Instantiates the shared Generator::retarget postcondition. The state is
// the same just before the selected word, even when A aliases an operand.
proof fn retarget_preserves_primitive_result(a:Gen, b:Gen, start:int, pc:int,
    from:int, to:int, r:Seq<Value>, k:Seq<Value>)
    requires
        0<=start, retargeted(a,b,start,from,to), pending_at(a,start,from,pc),
        primitive_result(a.code[pc]), crate::valid(a.code[pc],r,k,pc,a.code),
        0<=to<r.len(),
    ensures ({
        let old = crate::trace(a.code,k,r,pc,1);
        let new = crate::trace(b.code,k,r,pc,1);
        old.is_some() && new == Some((r.update(to,old.unwrap().0[from]),old.unwrap().1))
    }),
{
    reveal_with_fuel(crate::trace, 2);
    selected_word(a,b,start,pc,from,to);
    let w = a.code[pc];
    let moved = b.code[pc];
    if pc+1<a.code.len() { assert(b.code[pc+1]==a.code[pc+1]); }
    assert(crate::valid(moved,r,k,pc,b.code));
    assert(crate::next_pc(w,pc,r,k,a.code)==crate::next_pc(moved,pc,r,k,b.code));
    let result = crate::update(w,r,k,a.code,pc)[from];
    assert(crate::update(moved,r,k,b.code,pc)==r.update(to,result));
}

use crate::bindings as bind;
use crate::bindings::interleave as vm;

// No admitted predecessor can interpret the selected result word as
// an EXTRAARG or as the JMP consumed by a preceding test.
proof fn preceding_step(a:Gen,b:Gen,start:int,at:int,from:int,to:int,l:&Layout,s:vm::Snapshot)
    requires 0<=start, retargeted(a,b,start,from,to), pending_at(a,start,from,at),
        tag(a.code[at])!=56 && tag(a.code[at])!=84, 0<=s.3<at,
    ensures vm::valid(l,s.0,s.1,s.2,s.3,a.code)==vm::valid(l,s.0,s.1,s.2,s.3,b.code),
        vm::valid(l,s.0,s.1,s.2,s.3,a.code) ==>
            vm::transition(l,s.0,s.1,s.2,s.3,a.code)==vm::transition(l,s.0,s.1,s.2,s.3,b.code),
{
    selected_word(a,b,start,at,from,to);
    let p=s.3;
    let w=a.code[p];
    assert(a.code[p]==b.code[p] && a.code[0]==b.code[0]);
    if p+1!=at { assert(a.code[p+1]==b.code[p+1]); }
    else { assert(tag(a.code[p+1])==tag(b.code[p+1])); }
    if tag(w)==75 && 0<=p+1+bx_of(w)<a.code.len() {
        let q=p+1+bx_of(w);
        if q==at { assert(tag(a.code[q])==tag(b.code[q])); }
        else { assert(a.code[q]==b.code[q]); }
    }
}

// The prefix stops on its first visit to the edited instruction. It
// rejects exits that skip past it rather than assuming it is reached.
closed spec fn prefix_to(l:&Layout,code:Seq<u32>,s:vm::Snapshot,at:int,n:nat) -> Option<vm::Snapshot>
    decreases n,
{
    if s.3==at { Some(s) }
    else if n==0 || !(0<=s.3<at) || !vm::valid(l,s.0,s.1,s.2,s.3,code) { None }
    else { prefix_to(l,code,vm::transition(l,s.0,s.1,s.2,s.3,code),at,(n-1) as nat) }
}

proof fn retarget_preserves_predecessors(a:Gen,b:Gen,start:int,at:int,from:int,to:int,l:&Layout,s:vm::Snapshot,n:nat)
    requires 0<=start, retargeted(a,b,start,from,to), pending_at(a,start,from,at),
        tag(a.code[at])!=56 && tag(a.code[at])!=84,
    ensures prefix_to(l,a.code,s,at,n)==prefix_to(l,b.code,s,at,n),
    decreases n,
{
    if n>0 && 0<=s.3<at {
        preceding_step(a,b,start,at,from,to,l,s);
        if vm::valid(l,s.0,s.1,s.2,s.3,a.code) {
            retarget_preserves_predecessors(a,b,start,at,from,to,l,vm::transition(l,s.0,s.1,s.2,s.3,a.code),(n-1) as nat);
        }
    }
}

proof fn retarget_preserves_binding_result(a:Gen, b:Gen, start:int, pc:int,
    from:int, to:int, l:&Layout, cells:Seq<Value>, log:Seq<Entry>, id:usize)
    requires
        0<=start, retargeted(a,b,start,from,to), pending_at(a,start,from,pc),
        tag(a.code[pc])==9 || 11<=tag(a.code[pc])<=14,
        vm::valid(l,cells,log,id,pc,a.code), bind::readable(l,cells,bind::Source::Reg(to as usize)),
    ensures ({
        let old = vm::trace(l,cells,log,id,pc,a.code,1);
        let new = vm::trace(l,cells,log,id,pc,b.code,1);
        old.is_some() && new == Some((cells.update(l.regs@[to] as int,old.unwrap().0[l.regs@[from] as int]),log,id,pc+1))
    }),
{
    reveal_with_fuel(vm::trace, 2);
    selected_word(a,b,start,pc,from,to);
    assert(vm::valid(l,cells,log,id,pc,b.code));
    let read = vm::transition(l,cells,log,id,pc,a.code).0[l.regs@[from] as int];
    assert(vm::transition(l,cells,log,id,pc,b.code) == (cells.update(l.regs@[to] as int,read),log,id,pc+1));
}

// GETVARG and exact-integer floating arithmetic have their own mixed
// dispatch cases, so neither can be discharged by the scalar lemma.
proof fn retargets_mixed_result(a:Gen,b:Gen,start:int,at:int,from:int,to:int,l:&Layout,s:vm::Snapshot)
    requires 0<=start, retargeted(a,b,start,from,to), pending_at(a,start,from,at),
        tag(a.code[at])==81 || bind::numeric::supported(a.code[at]),
        s.3==at, vm::valid(l,s.0,s.1,s.2,at,a.code), 0<=to<l.regs.len(),
    ensures vm::valid(l,s.0,s.1,s.2,at,b.code),
        vm::transition(l,s.0,s.1,s.2,at,b.code)==({
            let old=vm::transition(l,s.0,s.1,s.2,at,a.code);
            (s.0.update(to,old.0[from]),s.1,s.2,old.3)
        }),
{
    selected_word(a,b,start,at,from,to);
    let w=a.code[at];
    let v=b.code[at];
    if tag(w)==81 {
        assert(at>0);
        assert(a.code[0]==b.code[0]);
        bind::variadic::retargets_index(l,s.0,w,v);
    } else {
        assert(a.code[at+1]==b.code[at+1]);
        bind::numeric::retargets(l,s.0,w,v);
    }
}

} // verus!
