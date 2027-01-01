//! The selected primitive's inputs and successor do not depend on field A.
use super::*;

verus! {

pub(crate) open spec fn primitive_result(w:u32) -> bool {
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
        b.code[pc] & 32768u32 == a.code[pc] & 32768u32,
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
    let old=a.code[pc];
    let new=b.code[pc];
    assert(old&32768u32==new&32768u32) by(bit_vector)
        requires (old>>15)&131071u32==(new>>15)&131071u32;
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

// This is the ending word of an ordinary single-result expression, not
// an instruction that consumes an open result or belongs to another word.
pub(crate) open spec fn result_word(w:u32) -> bool {
    primitive_result(w) || 21<=tag(w)<=45 || tag(w)==9 || 11<=tag(w)<=14
        || tag(w)==81 || tag(w)==80 && c_of(w)>0
}

proof fn same_open_before(l:Layout,a:Seq<u32>,b:Seq<u32>,s:Snapshot,at:int,top:Option<OpenTop>,n:nat)
    requires 0<=s.3<=at<a.len()==b.len(), result_word(a[at]), result_word(b[at]),
        forall |p:int| 0<=p<at ==> #[trigger] a[p]==b[p],
    ensures drain_calls(l,s,a,top,n)==drain_calls(l,s,b,top,n),
    decreases n,
{
    if n>0 {
        assert(tag(a[0])==83 <==> tag(b[0])==83);
        if s.3==at {
            assert(open_step(l,s,a,top).is_none() && open_step(l,s,b,top).is_none());
            if let Some(t)=top {
                assert(close_open(l,s,a,t).is_none() && close_open(l,s,b,t).is_none());
            }
        } else if 0<=s.3<a.len() {
            assert(a[s.3]==b[s.3]);
            assert(call_args(l,s,a,top)==call_args(l,s,b,top));
            assert(open_step(l,s,a,top)==open_step(l,s,b,top));
            if let Some((d,t))=open_step(l,s,a,top) {
                assert(d.3==s.3+1);
                same_open_before(l,a,b,d,at,Some(t),(n-1) as nat);
            } else if let Some(t)=top {
                table_lowering::same_settle_list(l,s,a,b,t);
                assert(call_args(l,s,a,Some(t))==call_args(l,s,b,Some(t)));
                assert(close_open(l,s,a,t)==close_open(l,s,b,t));
            }
        }
    }
}

proof fn replied_preceding_step(a:Gen,b:Gen,start:int,at:int,from:int,to:int,l:Layout,s:Snapshot)
    requires 0<=start, retargeted(a,b,start,from,to), pending_at(a,start,from,at), result_word(a.code[at]),
        0<=s.3<at,
    ensures world_enabled(l,s,a.code)==world_enabled(l,s,b.code),
        world_enabled(l,s,a.code) ==> world_step(l,s,a.code)==world_step(l,s,b.code),
{
    selected_word(a,b,start,at,from,to);
    assert(result_word(b.code[at]));
    assert forall |p:int| 0<=p<a.code.len() && p!=at implies #[trigger] a.code[p]==b.code[p] by {};
    let pc=s.3;
    assert(a.code[pc]==b.code[pc]);
    preceding_step(a,b,start,at,from,to,&l,s);
    same_open_before(l,a.code,b.code,s,at,None,(a.code.len()-pc) as nat);
    assert(drained(l,s,a.code)==drained(l,s,b.code));
    if pc+1==at {
        assert(!(46<=tag(a.code[at])<=48) && tag(a.code[at])!=56);
    } else { assert(a.code[pc+1]==b.code[pc+1]); }
    assert(arithmetic_packet(l,s,a.code)==arithmetic_packet(l,s,b.code));
    assert(numeric_answer(l,s,a.code)==numeric_answer(l,s,b.code));
    assert(compare_answer(l,s,a.code)==compare_answer(l,s,b.code));
}

// Probe a proper prefix against the real boundary word. A self jump
// after that word prevents later code from entering the prefix again.
spec fn sentinel() -> u32 { 56u32 | (16777214u32 << 7) }

pub(crate) closed spec fn tail_probe(code:Seq<u32>,at:int) -> Seq<u32> {
    Seq::new(code.len(),|i:int| if i<=at {code[i]} else {sentinel()})
}

pub(crate) proof fn probe_starts(start:int,b:Gen,x:Ctx,code:Seq<u32>,s:Snapshot,at:int)
    requires 0<=start, 0<=at, starts(start,b,x,code,s), b.code.len()<=at+1,
    ensures starts(start,b,x,tail_probe(code,at),s),
{
    let probe=tail_probe(code,at);
    reveal(starts);
    assert(probe.len()==code.len());
    if x.l.hidden || b.scope.flags==2 { assert(probe[0]==code[0]); }
    assert forall |i:int| start<=i<b.code.len() implies #[trigger] probe[i]==b.code[i] by {
        assert(probe[i]==code[i]);
    }
}

proof fn probe_agrees(l:Layout,code:Seq<u32>,s:Snapshot,at:int)
    requires 0<=s.3<at<code.len(), result_word(code[at]), world_enabled(l,s,tail_probe(code,at)),
    ensures world_enabled(l,s,code), world_step(l,s,tail_probe(code,at))==world_step(l,s,code),
{
    let pc=s.3;
    let probe=tail_probe(code,at);
    let w=code[pc];
    assert forall |i:int| 0<=i<=at implies #[trigger] probe[i]==code[i] by {};
    assert(probe[pc]==code[pc] && probe[pc+1]==code[pc+1] && probe[0]==code[0]);
    same_open_before(l,probe,code,s,at,None,(code.len()-pc) as nat);
    assert(drained(l,s,probe)==drained(l,s,code));
    assert(arithmetic_packet(l,s,probe)==arithmetic_packet(l,s,code));
    assert(numeric_answer(l,s,probe)==numeric_answer(l,s,code));
    assert(compare_answer(l,s,probe)==compare_answer(l,s,code));
    if tag(w)==75 {
        let q=pc+1+bx_of(w);
        if at<q<code.len() {
            assert(probe[q]==sentinel());
            assert(tag(sentinel())==56) by(bit_vector);
        }
        assert(vm::valid(&l,s.0,s.1,s.2,pc,probe));
        assert(q<=at);
        assert(probe[q]==code[q]);
    }
    assert(vm::valid(&l,s.0,s.1,s.2,pc,probe)==vm::valid(&l,s.0,s.1,s.2,pc,code));
    assert(vm::valid(&l,s.0,s.1,s.2,pc,probe) ==>
        vm::transition(&l,s.0,s.1,s.2,pc,probe)==vm::transition(&l,s.0,s.1,s.2,pc,code));
}

pub(crate) closed spec fn replied_prefix_to(l:Layout,code:Seq<u32>,s:Snapshot,at:int,n:nat) -> Option<Snapshot>
    decreases n,
{
    if s.3==at { Some(s) }
    else if n==0 || !(0<=s.3<at) || !world_enabled(l,s,code) { None }
    else { replied_prefix_to(l,code,world_step(l,s,code),at,(n-1) as nat) }
}

proof fn beyond_probe(l:Layout,code:Seq<u32>,s:Snapshot,at:int,n:nat)
    requires at<s.3, world_trace(l,s,tail_probe(code,at),n).is_some(),
    ensures world_trace(l,s,tail_probe(code,at),n)==Some(s),
    decreases n,
{
    if n>0 {
        let probe=tail_probe(code,at);
        super::super::world_threading::trace_entry_size(l,probe,s,n);
        assert(probe[s.3]==sentinel());
        assert(tag(sentinel())==56 && delta(sentinel()) == -1) by(bit_vector);
        assert(s.0.take(l.regs.len() as int)+s.0.skip(l.regs.len() as int) =~= s.0);
        assert(world_step(l,s,probe)==s);
        beyond_probe(l,code,s,at,(n-1) as nat);
    }
}

pub(crate) proof fn prefix_from_probe(l:Layout,code:Seq<u32>,s:Snapshot,at:int,n:nat,d:Snapshot)
    requires 0<=at<code.len(), result_word(code[at]), d.3==at,
        world_trace(l,s,tail_probe(code,at),n)==Some(d),
    ensures replied_prefix_to(l,code,s,at,n).is_some(),
    decreases n,
{
    if s.3!=at {
        assert(n>0);
        let probe=tail_probe(code,at);
        if s.3>at { beyond_probe(l,code,s,at,n); }
        super::super::world_threading::trace_entry_size(l,probe,s,n);
        assert(0<=s.3<at);
        probe_agrees(l,code,s,at);
        prefix_from_probe(l,code,world_step(l,s,code),at,(n-1) as nat,d);
    }
}

pub(crate) proof fn immediate_tail(a:Gen,b:Gen,m:M,dest:int)
    requires b.code.len()==a.code.len()+1, a_of(b.code.last())==dest, result_word(b.code.last()),
    ensures tail_for(a.code.len() as int,b,m,dest,a.code.len() as int),
{
    assert forall |x:Ctx,code:Seq<u32>,s:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,s)
        && m(x,store(b,x,s)).is_some() implies
        exists |n:nat| #[trigger] replied_prefix_to(x.l,code,s,a.code.len() as int,n).is_some() by {
        let at=a.code.len() as int;
        assert(replied_prefix_to(x.l,code,s,at,0nat).is_some()) by {
            reveal(starts);
            reveal(replied_prefix_to);
        }
    }
}

pub(crate) proof fn lift_probe(l:Layout,code:Seq<u32>,s:Snapshot,at:int,d:Snapshot)
    requires 0<=at<code.len(), result_word(code[at]), d.3==at, reaches(l,tail_probe(code,at),s,d),
    ensures exists |n:nat| #[trigger] replied_prefix_to(l,code,s,at,n).is_some(),
{
    let n=choose |n:nat| #[trigger] world_trace(l,s,tail_probe(code,at),n)==Some(d);
    prefix_from_probe(l,code,s,at,n,d);
}

pub(crate) closed spec fn executes_word(l:Layout,code:Seq<u32>,s:Snapshot,at:int,n:nat) -> bool
    decreases n,
{
    n>0 && world_enabled(l,s,code)
        && (s.3==at || executes_word(l,code,world_step(l,s,code),at,(n-1) as nat))
}

// A stopped prefix is enough: even in a larger program which can loop
// back into the key, no execution can reach the end ahead of this visit.
pub(crate) proof fn prefix_is_mandatory(l:Layout,code:Seq<u32>,s:Snapshot,at:int,witness:nat,n:nat,end:Snapshot)
    requires at<end.3, world_trace(l,s,code,n)==Some(end), replied_prefix_to(l,code,s,at,witness).is_some(),
    ensures executes_word(l,code,s,at,n),
    decreases n,
{
    assert(s.3<=at) by { reveal(replied_prefix_to); }
    assert(n>0);
    if s.3!=at {
        let next=world_step(l,s,code);
        assert(witness>0 && replied_prefix_to(l,code,next,at,(witness-1) as nat).is_some()) by {
            reveal(replied_prefix_to);
        }
        prefix_is_mandatory(l,code,next,at,(witness-1) as nat,(n-1) as nat,end);
    }
}

pub(crate) closed spec fn selected_on_key_paths(a:Gen,b:Gen,edit:Gen,e:Expr,from:int,to:int) -> bool {
    exists |at:int| #[trigger] pending_at(b,a.code.len() as int,from,at) && a_of(edit.code[at])==to
        && forall |x:Ctx,code:Seq<u32>,s:Snapshot,n:nat| {
            let end=#[trigger] world_trace(x.l,s,code,n);
            end.is_some() && end.unwrap().3==b.code.len()
                && starts(a.code.len() as int,b,x,code,s) && eval(e,a.scope,x,store(a,x,s)).is_some()
                    ==> executes_word(x.l,code,s,at,n)
        }
}

pub(crate) proof fn reaches_selected(a:Gen,read:Gen,b:Gen,edit:Gen,e:Expr,from:int,to:int,at:int)
    requires grows(read,b), read.code==b.code, tail_reached(a,read,e,from,at),
        retargeted(b,edit,a.code.len() as int,from,to),
    ensures selected_on_key_paths(a,b,edit,e,from,to),
{
    let start=a.code.len() as int;
    assert(pending_at(b,start,from,at));
    selected_word(b,edit,start,at,from,to);
    assert forall |x:Ctx,code:Seq<u32>,s:Snapshot,n:nat|
        (#[trigger] world_trace(x.l,s,code,n)).is_some() && world_trace(x.l,s,code,n).unwrap().3==b.code.len()
        && starts(start,b,x,code,s) && eval(e,a.scope,x,store(a,x,s)).is_some()
            implies executes_word(x.l,code,s,at,n) by {
        earlier(start,read,b,x,code,s);
        let witness=choose |w:nat| #[trigger] replied_prefix_to(x.l,code,s,at,w).is_some();
        prefix_is_mandatory(x.l,code,s,at,witness,n,world_trace(x.l,s,code,n).unwrap());
    }
}

pub(crate) proof fn replied_prefix_reaches(l:Layout,code:Seq<u32>,s:Snapshot,at:int,n:nat,d:Snapshot)
    requires replied_prefix_to(l,code,s,at,n)==Some(d),
    ensures reaches(l,code,s,d), d.3==at,
    decreases n,
{
    if s.3==at { stay(l,code,s); }
    else {
        assert(n>0 && 0<=s.3<at && world_enabled(l,s,code)) by { reveal(replied_prefix_to); }
        let next=world_step(l,s,code);
        assert(world_trace(l,s,code,1)==Some(next)) by { reveal_with_fuel(world_trace,2); }
        replied_prefix_reaches(l,code,next,at,(n-1) as nat,d);
        join(l,code,s,next,d);
    }
}

// An accepted `not (true and x)` or `not (false or x)` can have
// a syntactic JMP over its last write. The emitted literal makes it dead.
proof fn literal_test_first_visit(l:Layout,code:Seq<u32>,s:Snapshot)
    requires ({
        let p=s.3;
        &&& 0<=p && p+3<code.len()
        &&& {
            let load=code[p];
            let test=code[p+1];
            &&& a_of(load)<l.regs.len()<=s.0.len()
            &&& (tag(load)==5 || tag(load)==7) && tag(test)==66 && a_of(test)==a_of(load)
            &&& (tag(load)==7)!=(test & (1u32<<15) != 0)
            &&& tag(code[p+2])==56 && 0<=p+3+delta(code[p+2])<code.len()
        }
    }),
    ensures replied_prefix_to(l,code,s,s.3+3,2)==Some((s.0.update(a_of(code[s.3]),
        Value::Bool(tag(code[s.3])==7)),s.1,s.2,s.3+3)),
{
    let p=s.3;
    let n=l.regs.len() as int;
    let reg=a_of(code[p]);
    let v=Value::Bool(tag(code[p])==7);
    let cells=s.0.update(reg,v);
    let mid=(cells,s.1,s.2,p+1);
    let end=(cells,s.1,s.2,p+3);
    assert(s.0.take(n).update(reg,v)+s.0.skip(n) =~= cells);
    assert(cells.take(n)+cells.skip(n) =~= cells);
    assert(vm::valid(&l,s.0,s.1,s.2,p,code));
    assert(world_step(l,s,code)==mid);
    assert(cells.take(n)[reg]==v);
    assert(crate::live(v)==(tag(code[p])==7));
    assert(!crate::taken(code[p+1],cells.take(n)));
    assert(vm::valid(&l,cells,s.1,s.2,p+1,code));
    assert(world_step(l,mid,code)==end);
    reveal_with_fuel(replied_prefix_to,3);
}

pub(super) proof fn retarget_preserves_replied_prefix(a:Gen,b:Gen,start:int,at:int,from:int,to:int,l:Layout,s:Snapshot,n:nat)
    requires 0<=start, retargeted(a,b,start,from,to), pending_at(a,start,from,at), result_word(a.code[at]),
    ensures replied_prefix_to(l,a.code,s,at,n)==replied_prefix_to(l,b.code,s,at,n),
    decreases n,
{
    if n>0 && 0<=s.3<at {
        replied_preceding_step(a,b,start,at,from,to,l,s);
        if world_enabled(l,s,a.code) {
            retarget_preserves_replied_prefix(a,b,start,at,from,to,l,world_step(l,s,a.code),(n-1) as nat);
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
        tag(a.code[at])==81 || tag(a.code[at])==80 && c_of(a.code[at])==2 || bind::numeric::supported(a.code[at]),
        s.3==at, vm::valid(l,s.0,s.1,s.2,at,a.code), 0<=from<l.regs.len(), 0<=to<l.regs.len(),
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
        bind::variadic::retargets_index(l,s.0,s.1,w,v);
    } else if tag(w)==80 {
        assert(at>0 && a.code[0]==b.code[0]);
        let args=bind::variadic::bulk(l,s.0,s.1,w).unwrap();
        assert(bind::variadic::bulk(l,s.0,s.1,v)==Some(args));
        bind::variadic::one_value(l,s.0,s.1,w,args);
        bind::variadic::one_value(l,s.0,s.1,v,args);
    } else {
        assert(a.code[at+1]==b.code[at+1]);
        bind::numeric::retargets(l,s.0,w,v);
    }
}

// Reply operands and the resumed heap are unchanged by rewriting only A.
proof fn retargets_math_reply(a:Gen,b:Gen,start:int,at:int,from:int,to:int,l:Layout,s:Snapshot)
    requires 0<=start, retargeted(a,b,start,from,to), pending_at(a,start,from,at),
        s.3==at, math_answer(l,s,a.code).is_some(), 0<=to<l.regs.len(),
    ensures math_answer(l,s,a.code)==math_answer(l,s,b.code),
        math_answered(l,s,b.code)==({
            let old=math_answered(l,s,a.code);
            (s.0.take(l.regs.len() as int).update(to,old.0[from])+old.0.skip(l.regs.len() as int),old.1,old.2,old.3)
        }),
{
    selected_word(a,b,start,at,from,to);
    if at+1<a.code.len() { assert(a.code[at+1]==b.code[at+1]); }
    let n=l.regs.len() as int;
    let (vs,h)=math_answer(l,s,a.code).unwrap();
    let r=s.0.take(n).update(from,first_result(vs))+h.outside;
    assert(r[from]==first_result(vs));
    assert(r.skip(n) =~= h.outside);
}

proof fn retargets_index_reply(a:Gen,b:Gen,start:int,at:int,from:int,to:int,l:Layout,s:Snapshot)
    requires 0<=start, retargeted(a,b,start,from,to), pending_at(a,start,from,at),
        s.3==at, 11<=tag(a.code[at])<=14, indexed_answer(l,s,a.code).is_some(),
        0<=to<l.regs.len(), forall |i:int| 0<=i<l.regs.len() ==> #[trigger] l.regs@[i]==i,
    ensures indexed_answer(l,s,b.code)==Some(({
            let old=indexed_answer(l,s,a.code).unwrap();
            let n=l.regs.len() as int;
            s.0.take(n).update(to,old.0[from])+old.0.skip(n)
        },indexed_answer(l,s,a.code).unwrap().1,indexed_answer(l,s,a.code).unwrap().2,at+1)),
{
    selected_word(a,b,start,at,from,to);
    let w=a.code[at];
    let v=b.code[at];
    let act=bind::decode_spec(w);
    assert(act is Load && !act->Load_3);
    assert(bind::decode_spec(v)==bind::Action::Load(to as usize,act->Load_1,act->Load_2,false));
    let old=indexed_answer(l,s,a.code).unwrap();
    let n=l.regs.len() as int;
    assert(old.0.take(n) =~= s.0.take(n).update(from,old.0[from]));
}

proof fn retarget_replied_lookup(a:Gen,b:Gen,start:int,at:int,from:int,to:int,l:Layout,c:Snapshot,n:nat)
    requires 0<=start, retargeted(a,b,start,from,to), pending_at(a,start,from,at), 11<=tag(a.code[at])<=14,
        replied_prefix_to(l,a.code,c,at,n).is_some(),
        indexed_answer(l,replied_prefix_to(l,a.code,c,at,n).unwrap(),a.code).is_some(),
        0<=to<l.regs.len(), forall |i:int| 0<=i<l.regs.len() ==> #[trigger] l.regs@[i]==i,
    ensures ({
        let s=replied_prefix_to(l,a.code,c,at,n).unwrap();
        let old=indexed_answer(l,s,a.code).unwrap();
        let regs=l.regs.len() as int;
        reaches(l,b.code,c,(s.0.take(regs).update(to,old.0[from])+old.0.skip(regs),old.1,old.2,at+1))
    }),
{
    retarget_preserves_replied_prefix(a,b,start,at,from,to,l,c,n);
    let s=replied_prefix_to(l,a.code,c,at,n).unwrap();
    replied_prefix_reaches(l,b.code,c,at,n,s);
    retargets_index_reply(a,b,start,at,from,to,l,s);
    let d=indexed_answer(l,s,b.code).unwrap();
    selected_word(a,b,start,at,from,to);
    assert(world_enabled(l,s,b.code) && world_step(l,s,b.code)==d);
    assert(world_trace(l,s,b.code,1)==Some(d)) by { reveal_with_fuel(world_trace,2); }
    join(l,b.code,c,s,d);
}

// At a reached final lookup, the relocated result survives GETUPVAL;
// GETUPVAL reads the receiver from the heap after the key's reply.
#[verifier::spinoff_prover]
proof fn captured_after_index_reply(a: Gen, b: Gen, c: Gen, start: int, from: int, to: int, id: int,
                                    x: Ctx, s: Snapshot) -> (f: Snapshot)
    requires 0 <= start, retargeted(a, b, start, from, to), pending_at(a, start, from, s.3),
        s.3+1 == b.code.len(), 11 <= tag(a.code[s.3]) <= 14, indexed_answer(x.l, s, a.code).is_some(),
        emitted(b, c, 9, from, id, 0, false), serves(x, c),
        0 <= from < x.l.regs.len() && 0 <= to < x.l.regs.len() && from != to,
        0 <= id < x.l.up.len(), x.l.regs.len() <= x.l.up@[id] < s.0.len(),
    ensures reaches(x.l, c.code, s, f), f.3 == c.code.len(),
        f.0[to] == indexed_answer(x.l, s, a.code).unwrap().0[from],
        f.0[from] == indexed_answer(x.l, s, a.code).unwrap().0[x.l.up@[id] as int],
        heap(x.l, f) == heap(x.l, indexed_answer(x.l, s, a.code).unwrap()),
{
    let l = x.l;
    let at = s.3;
    let n = l.regs.len() as int;
    let original = indexed_answer(l, s, a.code).unwrap();
    assert forall |i: int| 0 <= i < l.regs.len() implies #[trigger] l.regs@[i] == i by {};
    retargets_index_reply(a, b, start, at, from, to, l, s);
    assert(b.code[at] == c.code[at]);
    let d = indexed_answer(l, s, b.code).unwrap();
    assert(indexed_answer(l, s, c.code) == Some(d));
    assert(world_trace(l, d, c.code, 0) == Some(d));
    assert(world_trace(l, s, c.code, 1) == Some(d));
    assert(reaches(l, c.code, s, d));
    assert(d.0.skip(n) =~= original.0.skip(n));
    let slot = l.up@[id] as int;
    assert(d.0[slot] == original.0[slot]);
    upvalue_step(c, x, c.code, d, from, id);
    let f = (d.0.update(from, d.0[slot]), d.1, d.2, d.3+1);
    assert(f.0.skip(n) =~= d.0.skip(n));
    join(l, c.code, s, d, f);
    f
}

} // verus!
