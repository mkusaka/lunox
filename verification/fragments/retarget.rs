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

} // verus!
