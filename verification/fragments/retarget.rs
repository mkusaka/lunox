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
        b == (Gen { code:a.code.update(pc,b.code[pc]), ..a }),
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
    primitive_result(w) && tag(w)!=4 || 21<=tag(w)<=45 || tag(w)==9 || 11<=tag(w)<=14
        || tag(w)==81 || tag(w)==80 && c_of(w)==2
}

pub(in crate::bindings::interleave::expression) proof fn retarget_keeps_operand_fields(a:Gen,b:Gen,start:int,from:int,to:int,at:int,pc:int)
    requires retargeted(a,b,start,from,to), 0<=start<=at, result_suffix(a,from,at), 0<=pc<a.code.len(),
    ensures a.constants==b.constants, a.code.len()==b.code.len(), tag(b.code[pc])==tag(a.code[pc]),
        b_of(b.code[pc])==b_of(a.code[pc]), c_of(b.code[pc])==c_of(a.code[pc]),
        bx_of(b.code[pc])==bx_of(a.code[pc]), b.code[pc]&32768u32==a.code[pc]&32768u32,
        pc!=at || tag(a.code[pc])==84 ==> b.code[pc]==a.code[pc],
{
    reveal(result_suffix);
    selected_word(a,b,start,at,from,to);
    assert(tag(a.code[at])!=84);
    if pc!=at { assert(b.code[pc]==a.code[pc]); }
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

pub(crate) closed spec fn same_except(a:Seq<u32>,b:Seq<u32>,at:int) -> bool {
    &&& 0<=at<a.len()==b.len() && tag(a[at])==tag(b[at])
    &&& result_word(a[at]) && result_word(b[at])
    &&& forall |p:int| 0<=p<a.len() && p!=at ==> #[trigger] a[p]==b[p]
}

proof fn replied_preceding_step(a:Seq<u32>,b:Seq<u32>,at:int,l:Layout,s:Snapshot)
    requires same_except(a,b,at), 0<=s.3<at,
    ensures world_enabled(l,s,a)==world_enabled(l,s,b),
        world_enabled(l,s,a) ==> world_step(l,s,a)==world_step(l,s,b),
{
    let pc=s.3;
    let w=a[pc];
    assert(a[pc]==b[pc] && a[0]==b[0]);
    same_open_before(l,a,b,s,at,None,(a.len()-pc) as nat);
    assert(drained(l,s,a)==drained(l,s,b));
    if pc+1==at {
        assert(tag(a[at])==tag(b[at]) && !(46<=tag(a[at])<=48) && tag(a[at])!=56);
    } else { assert(a[pc+1]==b[pc+1]); }
    if tag(w)==75 && 0<=pc+1+bx_of(w)<a.len() {
        let q=pc+1+bx_of(w);
        if q==at { assert(tag(a[q])==tag(b[q])); }
        else { assert(a[q]==b[q]); }
    }
    assert(vm::valid(&l,s.0,s.1,s.2,pc,a)==vm::valid(&l,s.0,s.1,s.2,pc,b));
    assert(vm::valid(&l,s.0,s.1,s.2,pc,a) ==>
        vm::transition(&l,s.0,s.1,s.2,pc,a)==vm::transition(&l,s.0,s.1,s.2,pc,b));
    assert(arithmetic_packet(l,s,a)==arithmetic_packet(l,s,b));
    assert(numeric_answer(l,s,a)==numeric_answer(l,s,b));
    assert(compare_answer(l,s,a)==compare_answer(l,s,b));
    assert(iterator_prep_answer(l,s,a)==iterator_prep_answer(l,s,b)) by {
        reveal(iterator_prep_answer);
    }
}

// Probe a proper prefix against the real boundary word. A self jump
// after that word prevents later code from entering the prefix again.
spec fn sentinel() -> u32 { 56u32 | (16777214u32 << 7) }

pub(crate) closed spec fn tail_probe(code:Seq<u32>,at:int) -> Seq<u32> {
    Seq::new(code.len(),|i:int| if i<=at {code[i]} else {sentinel()})
}

pub(crate) proof fn probe_starts(start:int,b:Gen,x:Ctx,code:Seq<u32>,s:Snapshot,at:int)
    requires 0<=start, starts(start,b,x,code,s), b.code.len()<=at+1,
        0<=at<code.len(), result_word(code[at]),
    ensures starts(start,b,x,tail_probe(code,at),s),
{
    assert(same_except(code,code,at));
    allocation_probe_schedule(x,code,code,s,at,at);
    let probe=tail_probe(code,at);
    reveal(starts);
    assert(probe.len()==code.len());
    if x.l.hidden || b.scope.flags==2 { assert(probe[0]==code[0]); }
    assert forall |i:int| start<=i<b.code.len() implies #[trigger] probe[i]==b.code[i] by {
        assert(probe[i]==code[i]);
    }
}

proof fn probe_agrees(l:Layout,code:Seq<u32>,s:Snapshot,at:int,cut:int)
    requires 0<=s.3<at<=cut<code.len(), result_word(code[at]), world_enabled(l,s,tail_probe(code,cut)),
    ensures world_enabled(l,s,code), world_step(l,s,tail_probe(code,cut))==world_step(l,s,code),
{
    let pc=s.3;
    let probe=tail_probe(code,cut);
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
        if cut<q<code.len() {
            assert(probe[q]==sentinel());
            assert(tag(sentinel())==56) by(bit_vector);
        }
        assert(vm::valid(&l,s.0,s.1,s.2,pc,probe) || iterator_prep_answer(l,s,probe).is_some()) by {
            reveal(world_enabled);
        }
        assert(0<=q<=cut) by { reveal(iterator_prep_answer); }
        assert(probe[q]==code[q]);
        assert(iterator_prep_answer(l,s,probe)==iterator_prep_answer(l,s,code)) by {
            reveal(iterator_prep_answer);
        }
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

#[verifier::spinoff_prover]
proof fn probe_stays(l:Layout,s:Snapshot,probe:Seq<u32>)
    requires 0<=s.3<probe.len(), l.regs.len()<=s.0.len(), probe[s.3]==sentinel(), world_enabled(l,s,probe),
    ensures world_step(l,s,probe)==s,
{
    assert(tag(sentinel())==56 && delta(sentinel()) == -1) by(bit_vector);
    assert(s.0.take(l.regs.len() as int)+s.0.skip(l.regs.len() as int) =~= s.0);
}

proof fn beyond_probe(l:Layout,code:Seq<u32>,s:Snapshot,at:int,n:nat)
    requires at<s.3, world_trace(l,s,tail_probe(code,at),n).is_some(),
    ensures world_trace(l,s,tail_probe(code,at),n)==Some(s),
    decreases n,
{
    if n>0 {
        let probe=tail_probe(code,at);
        super::super::world_threading::trace_entry_size(l,probe,s,n);
        probe_stays(l,s,probe);
        beyond_probe(l,code,s,at,(n-1) as nat);
    }
}

proof fn result_advances(l:Layout,s:Snapshot,code:Seq<u32>)
    requires 0<=s.3<code.len(), result_word(code[s.3]), world_enabled(l,s,code),
    ensures world_step(l,s,code).3>=s.3+1,
        21<=tag(code[s.3])<=45 ==> world_step(l,s,code).3==s.3+2,
{
    let w=code[s.3];
    assert(open_step(l,s,code,None).is_none() && drained(l,s,code).is_none());
    reveal(world_step);
    reveal(world_enabled);
    reveal(indexed_answer);
    reveal(vm::transition);
    reveal(crate::next_pc);
}

// The raising word may be the edited result word; its prefix never executes it.
pub(in crate::bindings::interleave::expression) proof fn probe_fault_trace(l:Layout,original:Seq<u32>,code:Seq<u32>,s:Snapshot,d:Snapshot,at:int,cut:int,n:nat)
    requires same_except(original,code,at), at<=cut<code.len(),
        cut!=at ==> cut==at+1 && 21<=tag(original[at])<=45 && fallback_word(original[cut]),
        d.3<=at, world_trace(l,s,tail_probe(original,cut),n)==Some(d),
    ensures world_trace(l,s,code,n)==Some(d),
    decreases n,
{
    if n>0 {
        let probe=tail_probe(original,cut);
        super::super::world_threading::trace_entry_size(l,probe,s,n);
        let next=world_step(l,s,probe);
        if s.3>cut {
            beyond_probe(l,original,s,cut,n);
            assert(false);
        } else if s.3==at {
            result_advances(l,s,probe);
            assert(next.3>cut);
            beyond_probe(l,original,next,cut,(n-1) as nat);
            assert(false);
        } else if s.3>at {
            assert(fallback_word(probe[s.3]));
            assert(!world_enabled(l,s,probe)) by { reveal(world_enabled); reveal(vm::valid); }
        } else {
            probe_agrees(l,original,s,at,cut);
            replied_preceding_step(original,code,at,l,s);
            probe_fault_trace(l,original,code,next,d,at,cut,(n-1) as nat);
        }
    }
}

pub(in crate::bindings::interleave::expression) proof fn probe_fault_open(l:Layout,original:Seq<u32>,code:Seq<u32>,s:Snapshot,d:Snapshot,
        hi:Option<OpenTop>,top:Option<OpenTop>,at:int,cut:int,n:nat)
    requires same_except(original,code,at), at<=cut<code.len(), d.3<=at,
        open_run(l,s,tail_probe(original,cut),hi,n)==Some((d,top)),
    ensures s.3<=d.3, open_run(l,s,code,hi,n)==Some((d,top)),
    decreases n,
{
    if n>0 {
        let probe=tail_probe(original,cut);
        let (next,nt)=open_step(l,s,probe,hi).unwrap();
        assert(next.3==s.3+1);
        probe_fault_open(l,original,code,next,d,Some(nt),top,at,cut,(n-1) as nat);
        assert(0<=s.3<at);
        assert(tag(code[0])==tag(probe[0]) && code[s.3]==probe[s.3]);
        assert(open_step(l,s,code,hi)==Some((next,nt)));
    }
}

pub(in crate::bindings::interleave::expression) proof fn fault_probe_entry(a:Gen,read:Gen,ready:Gen,edit:Gen,end:Gen,from:int,to:int,at:int,
        x:Ctx,code:Seq<u32>,c:Snapshot) -> (original:Seq<u32>)
    requires grows(a,read), grows(read,ready), read.code==ready.code, grows(edit,end),
        a.code.len()<=at, result_suffix(read,from,at), retargeted(ready,edit,a.code.len() as int,from,to),
        starts(a.code.len() as int,end,x,code,c),
    ensures same_except(original,code,at), 0<=at<read.code.len()<=end.code.len()<code.len(),
        original[at]==ready.code[at], code[at]==edit.code[at],
        tail_probe(original,read.code.len()-1).len()==code.len(), tail_probe(original,read.code.len()-1)[at]==original[at],
        forall |i:int| 0<=i<read.code.len() && i!=at ==> #[trigger] tail_probe(original,read.code.len()-1)[i]==code[i],
        starts(a.code.len() as int,read,x,tail_probe(original,read.code.len()-1),c),
        read.code.len()-1==at || (read.code.len()-1==at+1 && 21<=tag(original[at])<=45 && fallback_word(original[at+1])),
        tag(code[at])==tag(original[at]), b_of(code[at])==b_of(original[at]),
        c_of(code[at])==c_of(original[at]), a_of(code[at])==to,
        code[at]&32768u32==original[at]&32768u32,
{
    let start=a.code.len() as int;
    let cut=read.code.len()-1;
    assert(pending_at(ready,start,from,at));
    selected_word(ready,edit,start,at,from,to);
    earlier(start,edit,end,x,code,c);
    let original=code.update(at,ready.code[at]);
    assert(same_except(original,code,at));
    assert(cut==at || (cut==at+1 && 21<=tag(original[at])<=45 && fallback_word(original[cut]))) by {
        if cut!=at { assert(original[cut]==code[cut] && code[cut]==edit.code[cut] && edit.code[cut]==ready.code[cut]); }
    }
    allocation_probe_schedule(x,code,original,c,at,cut);
    let probe=tail_probe(original,cut);
    assert(wired(start,ready,x,probe,c)) by {
        reveal(wired);
        if x.l.hidden || read.scope.flags==2 { assert(probe[0]==code[0]); }
        assert forall |i:int| start<=i<ready.code.len() implies #[trigger] probe[i]==ready.code[i] by {
            if i!=at { assert(original[i]==code[i] && code[i]==edit.code[i] && ready.code[i]==edit.code[i]); }
        }
    }
    earlier_wired(start,read,ready,x,probe,c);
    assert forall |i:int| 0<=i<read.code.len() && i!=at implies #[trigger] probe[i]==code[i] by {};
    original
}

// In the probe, only states before the result word can allocate. Replay
// those states in the unmodified execution, not in the invented suffix.
proof fn allocation_probe_trace(x:Ctx,code:Seq<u32>,original:Seq<u32>,s:Snapshot,d:Snapshot,at:int,cut:int,n:nat)
    requires same_except(original,code,at), at<=cut<code.len(),
        cut!=at ==> cut==at+1 && 21<=tag(original[at])<=45 && fallback_word(original[cut]),
        allocation_schedule(x,code,s), world_trace(x.l,s,tail_probe(original,cut),n)==Some(d),
        x.l.regs.len()<=d.0.len(), 0<=d.3<code.len(),
    ensures allocation_word(x,tail_probe(original,cut),d),
    decreases n,
{
    let probe=tail_probe(original,cut);
    let p=s.3;
    let tag_d=tag(probe[d.3]);
    if tag_d!=19 && tag_d!=79 { reveal(allocation_word); return; }
    assert(d.3<at) by {
        if d.3>cut { assert(tag(sentinel())==56) by(bit_vector); }
    }
    if n==0 {
        assert(d==s && probe[p]==code[p]);
        stay(x.l,code,s);
        reveal(allocation_schedule);
        reveal(allocation_word);
        return;
    }
    super::super::world_threading::trace_entry_size(x.l,probe,s,n);
    if p>cut {
        beyond_probe(x.l,original,s,cut,n);
        assert(false);
    } else if p==at {
        result_advances(x.l,s,probe);
        let next=world_step(x.l,s,probe);
        assert(next.3>cut);
        beyond_probe(x.l,original,next,cut,(n-1) as nat);
        assert(false);
    } else if p>at {
        assert(fallback_word(probe[p]));
        assert(!world_enabled(x.l,s,probe)) by { reveal(world_enabled); reveal(vm::valid); }
    } else {
        probe_agrees(x.l,original,s,at,cut);
        replied_preceding_step(original,code,at,x.l,s);
        let next=world_step(x.l,s,code);
        assert(world_trace(x.l,s,code,1)==Some(next)) by { reveal_with_fuel(world_trace,2); }
        assert(reaches(x.l,code,s,next));
        allocation_schedule_reached(x,code,s,next);
        allocation_probe_trace(x,code,original,next,d,at,cut,(n-1) as nat);
    }
}

proof fn allocation_probe_schedule(x:Ctx,code:Seq<u32>,original:Seq<u32>,s:Snapshot,at:int,cut:int)
    requires same_except(original,code,at), at<=cut<code.len(),
        cut!=at ==> cut==at+1 && 21<=tag(original[at])<=45 && fallback_word(original[cut]),
        allocation_schedule(x,code,s),
    ensures allocation_schedule(x,tail_probe(original,cut),s),
{
    let probe=tail_probe(original,cut);
    assert(probe.len()==code.len());
    assert forall |d:Snapshot| #[trigger] reaches(x.l,probe,s,d) && x.l.regs.len()<=d.0.len()
        && 0<=d.3<probe.len() implies allocation_word(x,probe,d) by {
        let n=choose |n:nat| #[trigger] world_trace(x.l,s,probe,n)==Some(d);
        allocation_probe_trace(x,code,original,s,d,at,cut,n);
    }
    reveal(allocation_schedule);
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
        probe_agrees(l,code,s,at,at);
        prefix_from_probe(l,code,world_step(l,s,code),at,(n-1) as nat,d);
    }
}

pub(crate) proof fn immediate_tail(a:Gen,b:Gen,m:M,dest:int)
    requires b.code.len()==a.code.len()+1, a_of(b.code.last())==dest, result_word(b.code.last()),
        !(21<=tag(b.code.last())<=45),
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

proof fn replay_probe_prefix(l:Layout,code:Seq<u32>,s:Snapshot,at:int,cut:int,n:nat,d:Snapshot)
    requires 0<=at<=cut<code.len(), result_word(code[at]), replied_prefix_to(l,tail_probe(code,cut),s,at,n)==Some(d),
    ensures replied_prefix_to(l,code,s,at,n)==Some(d),
    decreases n,
{
    if s.3!=at {
        assert(n>0 && 0<=s.3<at && world_enabled(l,s,tail_probe(code,cut))) by { reveal(replied_prefix_to); }
        probe_agrees(l,code,s,at,cut);
        replay_probe_prefix(l,code,world_step(l,s,code),at,cut,(n-1) as nat,d);
    }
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

pub(crate) proof fn replay_prefix(a:Seq<u32>,b:Seq<u32>,at:int,l:Layout,s:Snapshot,n:nat)
    requires same_except(a,b,at),
    ensures replied_prefix_to(l,a,s,at,n)==replied_prefix_to(l,b,s,at,n),
    decreases n,
{
    if n>0 && 0<=s.3<at {
        replied_preceding_step(a,b,at,l,s);
        if world_enabled(l,s,a) { replay_prefix(a,b,at,l,world_step(l,s,a),(n-1) as nat); }
    }
}

pub(super) proof fn retarget_preserves_replied_prefix(a:Gen,b:Gen,start:int,at:int,from:int,to:int,l:Layout,s:Snapshot,n:nat)
    requires 0<=start, retargeted(a,b,start,from,to), pending_at(a,start,from,at), result_word(a.code[at]),
    ensures replied_prefix_to(l,a.code,s,at,n)==replied_prefix_to(l,b.code,s,at,n),
{
    selected_word(a,b,start,at,from,to);
    replay_prefix(a.code,b.code,at,l,s,n);
}

proof fn tail_step_restrict(l:Layout,code:Seq<u32>,end:int,s:Snapshot)
    requires 0<=s.3<end<=code.len(), result_word(code[s.3]),
        21<=tag(code[s.3])<=45 ==> s.3+1<end,
    ensures world_enabled(l,s,code)==world_enabled(l,s,code.take(end)),
        world_enabled(l,s,code) ==> world_step(l,s,code)==world_step(l,s,code.take(end)),
{
    let short=code.take(end);
    let p=s.3;
    let w=code[p];
    assert(short[p]==w && short[0]==code[0]);
    if 21<=tag(w)<=45 { assert(short[p+1]==code[p+1]); }
    assert(open_step(l,s,code,None).is_none() && open_step(l,s,short,None).is_none());
    assert(drained(l,s,code).is_none() && drained(l,s,short).is_none());
    assert(arithmetic_packet(l,s,code)==arithmetic_packet(l,s,short));
    assert(numeric_answer(l,s,code)==numeric_answer(l,s,short));
    assert(vm::valid(&l,s.0,s.1,s.2,p,code)==vm::valid(&l,s.0,s.1,s.2,p,short));
    assert(vm::valid(&l,s.0,s.1,s.2,p,code) ==>
        vm::transition(&l,s.0,s.1,s.2,p,code)==vm::transition(&l,s.0,s.1,s.2,p,short));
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

proof fn undo_retarget(a:Gen,b:Gen,start:int,at:int,from:int,to:int)
    requires 0<=start, retargeted(a,b,start,from,to), pending_at(a,start,from,at),
    ensures retargeted(b,a,start,to,from), pending_at(b,start,to,at),
{
    selected_word(a,b,start,at,from,to);
    assert(a.code =~= b.code.update(at,a.code[at]));
    assert(a == (Gen { code:b.code.update(at,a.code[at]),..b }));
    assert(pending_at(b,start,to,at));
    let w=a.code[at];
    assert(a_of(w)==from);
    assert((w >> 7) & 255u32 <= 255) by(bit_vector);
    assert(0<=from<=255);
    reveal(retargeted);
}

// Relocating the result preserves the reply's writes outside the two destinations.
closed spec fn relocated_bank(old:Snapshot,new:Snapshot,from:int,to:int) -> bool {
    &&& new.0.len()==old.0.len() && (new.1,new.2,new.3)==(old.1,old.2,old.3)
    &&& new.0[to]==old.0[from]
    &&& forall |i:int| 0<=i<old.0.len() && i!=from && i!=to ==> #[trigger] new.0[i]==old.0[i]
}

proof fn retargets_math_reply(a:Gen,b:Gen,start:int,at:int,from:int,to:int,l:Layout,s:Snapshot)
    requires 0<=start, retargeted(a,b,start,from,to), pending_at(a,start,from,at),
        s.3==at, math_answer(l,s,a.code).is_some(), 0<=from<l.regs.len()<=s.0.len(), 0<=to<l.regs.len(),
    ensures math_answer(l,s,a.code)==math_answer(l,s,b.code),
        relocated_bank(math_answered(l,s,a.code),math_answered(l,s,b.code),from,to),
{
    selected_word(a,b,start,at,from,to);
    if at+1<a.code.len() { assert(a.code[at+1]==b.code[at+1]); }
    let (vs,h)=math_answer(l,s,a.code).unwrap();
    assert(math_answer(l,s,b.code)==Some((vs,h)));
    super::super::super::capture::refresh_length(s.0.take(l.regs.len() as int),h.open);
    let old=math_answered(l,s,a.code);
    let new=math_answered(l,s,b.code);
    assert forall |i:int| 0<=i<old.0.len() && i!=from && i!=to implies #[trigger] new.0[i]==old.0[i] by {}
}

proof fn retargets_index_reply(a:Gen,b:Gen,start:int,at:int,from:int,to:int,l:Layout,s:Snapshot)
    requires 0<=start, retargeted(a,b,start,from,to), pending_at(a,start,from,at),
        s.3==at, 11<=tag(a.code[at])<=14, indexed_answer(l,s,a.code).is_some(),
        0<=to<l.regs.len(), forall |i:int| 0<=i<l.regs.len() ==> #[trigger] l.regs@[i]==i,
    ensures indexed_answer(l,s,b.code).is_some(),
        relocated_bank(indexed_answer(l,s,a.code).unwrap(),indexed_answer(l,s,b.code).unwrap(),from,to),
        indexed_answer(l,s,b.code).unwrap().3==at+1, indexed_answer(l,s,b.code).unwrap().0.len()==s.0.len(),
        super::super::super::capture::open_slots(indexed_answer(l,s,b.code).unwrap().1)
            ==super::super::super::capture::open_slots(s.1),
{
    selected_word(a,b,start,at,from,to);
    let w=a.code[at];
    let v=b.code[at];
    let act=bind::decode_spec(w);
    assert(act is Load && !act->Load_3);
    assert(bind::decode_spec(v)==bind::Action::Load(to as usize,act->Load_1,act->Load_2,false));
    let old=indexed_answer(l,s,a.code).unwrap();
    let new=indexed_answer(l,s,b.code).unwrap();
    let table=bind::read(&l,s.0,act->Load_1);
    let key=bind::read(&l,s.0,act->Load_2);
    let (vs,h)=ask(Request::Index,seq![table,key],heap(l,s)).unwrap();
    assert(reply_shape(heap(l,s),h));
    assert(indexed_answer(l,s,b.code).is_some());
    super::super::super::capture::refresh_length(s.0.take(l.regs.len() as int),h.open);
    assert forall |i:int| 0<=i<old.0.len() && i!=from && i!=to implies #[trigger] new.0[i]==old.0[i] by {}
}

#[verifier::spinoff_prover]
proof fn retarget_selected_step(a:Gen,b:Gen,start:int,from:int,to:int,l:Layout,s:Snapshot)
    requires 0<=start, retargeted(a,b,start,from,to), pending_at(a,start,from,s.3), result_word(a.code[s.3]),
        0<=from<l.regs.len()<=s.0.len(), 0<=to<l.regs.len(),
        forall |i:int| 0<=i<l.regs.len() ==> #[trigger] l.regs@[i]==i,
        world_enabled(l,s,a.code),
    ensures world_enabled(l,s,b.code), ({
        let old=world_step(l,s,a.code);
        let w=a.code[s.3];
        &&& old.3==s.3+if 21<=tag(w)<=45 {2int} else {1int}
        &&& l.regs.len()<=old.0.len()
        &&& relocated_bank(old,world_step(l,s,b.code),from,to)
    }),
{
    let at=s.3;
    let w=a.code[at];
    let v=b.code[at];
    let n=l.regs.len() as int;
    let regs=s.0.take(n);
    selected_word(a,b,start,at,from,to);
    if at+1<a.code.len() { assert(a.code[at+1]==b.code[at+1]); }
    if indexed_answer(l,s,a.code).is_some() {
        retargets_index_reply(a,b,start,at,from,to,l,s);
        assert(world_step(l,s,a.code)==indexed_answer(l,s,a.code).unwrap());
        assert(world_step(l,s,b.code)==indexed_answer(l,s,b.code).unwrap());
    } else {
        if indexed_answer(l,s,b.code).is_some() {
            undo_retarget(a,b,start,at,from,to);
            retargets_index_reply(b,a,start,at,to,from,l,s);
            assert(false);
        }
        assert(arithmetic_packet(l,s,a.code)==arithmetic_packet(l,s,b.code));
        assert(numeric_answer(l,s,a.code)==numeric_answer(l,s,b.code));
        if numeric_answer(l,s,a.code).is_some() {
            retargets_math_reply(a,b,start,at,from,to,l,s);
            assert(world_step(l,s,a.code)==math_answered(l,s,a.code));
            assert(world_step(l,s,b.code)==math_answered(l,s,b.code));
            super::super::super::capture::refresh_length(regs,math_answer(l,s,a.code).unwrap().1.open);
        } else if vm::valid(&l,s.0,s.1,s.2,at,a.code) {
            let old=vm::transition(&l,s.0,s.1,s.2,at,a.code);
            if tag(w)==9 || 11<=tag(w)<=14 {
                retarget_preserves_binding_result(a,b,start,at,from,to,&l,s.0,s.1,s.2);
                reveal_with_fuel(vm::trace,2);
            } else if tag(w)==80 || tag(w)==81 || bind::numeric::supported(w) {
                retargets_mixed_result(a,b,start,at,from,to,&l,s);
            } else {
                retarget_preserves_primitive_result(a,b,start,at,from,to,regs,l.constants@);
                reveal_with_fuel(crate::trace,2);
            }
            assert(old.0==s.0.update(from,old.0[from])) by {
                if 11<=tag(w)<=14 { assert(bind::decode_spec(w) matches bind::Action::Load(dest,_,_,false) && dest==from); }
                else if tag(w)==81 { bind::variadic::indexed_value(&l,s.0,s.1,w); }
                else if tag(w)==80 {
                    let args=bind::variadic::bulk(&l,s.0,s.1,w).unwrap();
                    bind::variadic::one_value(&l,s.0,s.1,w,args);
                } else if bind::numeric::supported(w) {
                    bind::numeric::retargets(&l,s.0,w,w);
                } else if tag(w)!=9 {
                    let res=crate::update(w,regs,l.constants@,a.code,at);
                    assert(res==regs.update(from,res[from]));
                    assert(res+s.0.skip(n) =~= s.0.update(from,res[from]));
                }
            }
            assert(s.0.update(to,old.0[from]) =~= regs.update(to,old.0[from])+s.0.skip(n));
            let new=world_step(l,s,b.code);
            assert(new.0==s.0.update(to,old.0[from]));
            assert((old.1,old.2,old.3)==(new.1,new.2,new.3));
            assert(relocated_bank(old,new,from,to)) by {
                assert forall |i:int| 0<=i<old.0.len() && i!=from && i!=to implies #[trigger] new.0[i]==old.0[i] by {}
            }
        } else {
            assert(open_step(l,s,a.code,None).is_none() && open_step(l,s,b.code,None).is_none());
            assert(drained(l,s,a.code).is_none() && drained(l,s,b.code).is_none());
            assert(math_answer(l,s,a.code).is_some());
            retargets_math_reply(a,b,start,at,from,to,l,s);
            assert(!vm::valid(&l,s.0,s.1,s.2,at,b.code)) by {
                if vm::valid(&l,s.0,s.1,s.2,at,b.code) {
                    undo_retarget(a,b,start,at,from,to);
                    if bind::numeric::supported(v) {
                        retargets_mixed_result(b,a,start,at,to,from,&l,s);
                    } else {
                        retarget_preserves_primitive_result(b,a,start,at,to,from,regs,l.constants@);
                        reveal_with_fuel(crate::trace,2);
                    }
                    assert(false);
                }
            }
            assert(world_step(l,s,a.code)==math_answered(l,s,a.code));
            assert(world_step(l,s,b.code)==math_answered(l,s,b.code));
            super::super::super::capture::refresh_length(regs,math_answer(l,s,a.code).unwrap().1.open);
        }
    }
}

proof fn dispatch_on_run(l:Layout,code:Seq<u32>,s:Snapshot,d:Snapshot,done:Snapshot,at:int,witness:nat,n:nat)
    requires replied_prefix_to(l,code,s,at,witness)==Some(d), at<done.3, world_trace(l,s,code,n)==Some(done),
    ensures world_enabled(l,d,code), reaches(l,code,world_step(l,d,code),done),
    decreases n,
{
    assert(s.3<=at) by { reveal(replied_prefix_to); }
    assert(n>0);
    let next=world_step(l,s,code);
    if s.3==at {
        assert(d==s);
        assert(world_trace(l,next,code,(n-1) as nat)==Some(done));
    } else {
        dispatch_on_run(l,code,next,d,done,at,(witness-1) as nat,(n-1) as nat);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(75)]
proof fn replay_key_prefix(a:Gen,read:Gen,b:Gen,edit:Gen,end:Gen,e:Expr,from:int,to:int,id:int,at:int,
    x:Ctx,code:Seq<u32>,c:Snapshot) -> (result:(Seq<u32>,Seq<u32>,Snapshot,Snapshot))
    requires grows(a,read), grows(read,b), b.code==read.code, expression_emitted(a,read,e,from),
        tail_reached(a,read,e,from,at), at==relocation_pc(e,read.code.len() as int),
        retargeted(b,edit,a.code.len() as int,from,to), emitted(edit,end,9,from,id,0,false),
        a.top<=from<to<end.stack, 0<=id<x.l.up.len(), starts(a.code.len() as int,end,x,code,c),
        eval(e,a.scope,x,store(a,x,c)).is_some(),
        if e is Binary || e is Chain { 21<=tag(b.code[at])<=45 } else { !(21<=tag(b.code[at])<=45) },
    ensures ({
        let (original,probe,d,done)=result;
        &&& original==code.update(at,b.code[at]) && probe==tail_probe(original,b.code.len()-1)
        &&& d.3==at && reaches(x.l,code,c,d) && world_enabled(x.l,d,probe)
        &&& reaches(x.l,probe,world_step(x.l,d,probe),done)
        &&& lands(read,x,probe,c,eval(e,a.scope,x,store(a,x,c)).unwrap(),done,from,from,false)
    }),
{
    let start=a.code.len() as int;
    let cut=b.code.len()-1;
    let l=x.l;
    assert(pending_at(b,start,from,at));
    selected_word(b,edit,start,at,from,to);
    earlier(start,edit,end,x,code,c);
    assert(code[at]==edit.code[at]);
    let original=code.update(at,b.code[at]);
    assert(same_except(original,code,at));
    let probe=tail_probe(original,cut);
    assert(cut==at || cut==at+1 && 21<=tag(original[at])<=45 && fallback_word(original[cut]));
    allocation_probe_schedule(x,code,original,c,at,cut);
    assert(wired(start,b,x,probe,c)) by {
        reveal(starts);
        reveal(wired);
        assert(probe.len()==code.len());
        if x.l.hidden || read.scope.flags==2 { assert(probe[0]==code[0]); }
        assert forall |i:int| start<=i<b.code.len() implies #[trigger] probe[i]==b.code[i] by {
            if i!=at { assert(original[i]==code[i] && b.code[i]==edit.code[i]); }
        }
    }
    earlier_wired(start,read,b,x,probe,c);
    assert(starts(start,read,x,probe,c));
    let done=run(start,read,meaning(e,a.scope),from,from,false,x,probe,c);
    let fuel=choose |m:nat| #[trigger] replied_prefix_to(l,probe,c,at,m).is_some();
    let d=replied_prefix_to(l,probe,c,at,fuel).unwrap();
    let run_fuel=choose |m:nat| #[trigger] world_trace(l,c,probe,m)==Some(done);
    dispatch_on_run(l,probe,c,d,done,at,fuel,run_fuel);
    replay_probe_prefix(l,original,c,at,cut,fuel,d);
    replay_prefix(original,code,at,l,c,fuel);
    replied_prefix_reaches(l,code,c,at,fuel,d);
    (original,probe,d,done)
}

// The real continuation's first word may access the receiver after the
// key reply. Freeze it for the original key observation, then replay only
// the stopped prefix and relocate the one reached result in the real code.
#[verifier::spinoff_prover]
#[verifier::rlimit(75)]
pub(in crate::bindings::interleave::expression) proof fn read_captured_after_key(a:Gen,read:Gen,b:Gen,edit:Gen,end:Gen,e:Expr,from:int,to:int,id:int,at:int,
                                         x:Ctx,code:Seq<u32>,c:Snapshot) -> (f:Snapshot)
    requires grows(a,read), grows(read,b), b.code==read.code, expression_emitted(a,read,e,from),
        tail_reached(a,read,e,from,at), at==relocation_pc(e,read.code.len() as int),
        retargeted(b,edit,a.code.len() as int,from,to), emitted(edit,end,9,from,id,0,false),
        a.top<=from<to<end.stack, 0<=id<x.l.up.len(), starts(a.code.len() as int,end,x,code,c),
        eval(e,a.scope,x,store(a,x,c)).is_some(),
        if e is Binary || e is Chain { 21<=tag(b.code[at])<=45 } else { !(21<=tag(b.code[at])<=45) },
    ensures ({
        let out=eval(e,a.scope,x,store(a,x,c)).unwrap();
        &&& moved(x,code,c,f,end.code.len() as int,from)
        &&& reflects(end,x,f,out.1)
        &&& f.0[to]==out.0 && f.0[from]==out.1.outside[x.l.up@[id]-x.l.regs.len()]
    }),
{
    let start=a.code.len() as int;
    let cut=b.code.len()-1;
    let l=x.l;
    let n=l.regs.len() as int;
    let out=eval(e,a.scope,x,store(a,x,c)).unwrap();
    let (original,probe,d,done)=replay_key_prefix(a,read,b,edit,end,e,from,to,id,at,x,code,c);
    assert(pending_at(b,start,from,at));
    selected_word(b,edit,start,at,from,to);
    earlier(start,edit,end,x,code,c);
    assert(code[at]==edit.code[at]);
    let before=Gen {code:probe.take(b.code.len() as int),..b};
    let after=Gen {code:code.take(edit.code.len() as int),..edit};
    assert(pending_at(before,start,from,at));
    assert(retargeted(before,after,start,from,to)) by {
        assert(after.code =~= before.code.update(at,after.code[at]));
        assert(after==(Gen {code:before.code.update(at,after.code[at]),..before}));
    }
    tail_step_restrict(l,probe,b.code.len() as int,d);
    tail_step_restrict(l,code,edit.code.len() as int,d);
    retarget_selected_step(before,after,start,from,to,l,d);
    let old=world_step(l,d,probe);
    assert(old.3==b.code.len());
    let suffix=choose |m:nat| #[trigger] world_trace(l,old,probe,m)==Some(done);
    beyond_probe(l,original,old,cut,suffix);
    assert(old==done);
    let replaced=world_step(l,d,code);
    assert(world_trace(l,d,code,1)==Some(replaced)) by { reveal_with_fuel(world_trace,2); }
    join(l,code,c,d,replaced);
    assert(replaced.0.skip(n) =~= out.1.outside);
    assert(replaced.0[to]==out.0);
    let slot=l.up@[id] as int;
    assert(replaced.0[slot]==out.1.outside[slot-n]);
    upvalue_step(end,x,code,replaced,from,id);
    let f=(replaced.0.update(from,replaced.0[slot]),replaced.1,replaced.2,replaced.3+1);
    join(l,code,c,replaced,f);
    assert(f.0.skip(n) =~= out.1.outside);
    assert forall |i:int| 0<=i<from implies #[trigger] f.0[i]==done.0[i] by {
        assert(replaced.0[i]==done.0[i]);
    }
    assert(frame(x,c,f,from,0,false));
    assert(f.0.take(end.top) =~= out.1.locals);
    f
}

proof fn retarget_replied_lookup(a:Gen,b:Gen,start:int,at:int,from:int,to:int,l:Layout,c:Snapshot,n:nat)
    requires 0<=start, retargeted(a,b,start,from,to), pending_at(a,start,from,at), 11<=tag(a.code[at])<=14,
        replied_prefix_to(l,a.code,c,at,n).is_some(),
        indexed_answer(l,replied_prefix_to(l,a.code,c,at,n).unwrap(),a.code).is_some(),
        0<=to<l.regs.len(), forall |i:int| 0<=i<l.regs.len() ==> #[trigger] l.regs@[i]==i,
    ensures ({
        let s=replied_prefix_to(l,a.code,c,at,n).unwrap();
        let old=indexed_answer(l,s,a.code).unwrap();
        let d=indexed_answer(l,s,b.code).unwrap();
        indexed_answer(l,s,b.code).is_some() && reaches(l,b.code,c,d) && relocated_bank(old,d,from,to)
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
        super::super::super::capture::open_below(s.1,from), super::super::super::capture::open_below(s.1,to),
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
    let slots=super::super::super::capture::open_slots(s.1);
    super::super::super::capture::published(slots,f.0);
    super::super::super::capture::published(slots,original.0);
    assert(heap(l,f).open =~= heap(l,original).open) by {
        assert forall |i:int| #[trigger] slots.contains(i) implies f.0[i]==original.0[i] by {
            assert(i<from && i<to && d.0[i]==original.0[i]);
        }
    }
    join(l, c.code, s, d, f);
    f
}

} // verus!
