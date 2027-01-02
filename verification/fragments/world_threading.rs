//! Jump threading preserves the replied-to lowering trace, not hook events.
use super::*;
use crate::branch::threading::{after_edge,corresponding_exit,edge,exit_in,has_exit,is_jump,same_jump_exits,threaded_successor,unchanged_non_jump};

verus! {

// A probe may stop before an unrelated registration. Mask only the two
// registering opcodes, neither of which is a suffix or open-top word.
pub(super) open spec fn without_registration(w:u32) -> u32 {
    if tag(w)==55 || tag(w)==75 {127u32} else {w}
}

pub(super) open spec fn masked_stops(a:Seq<u32>,b:Seq<u32>) -> bool {
    a.len()==b.len() && forall |i:int| 0<=i<a.len() && #[trigger] b[i]!=a[i] ==>
        b[i]==127u32 && (tag(a[i])==55 || tag(a[i])==75 || tag(a[i])==79)
}

proof fn masked_word(a:Seq<u32>,b:Seq<u32>,i:int)
    requires masked_stops(a,b), 0<=i<a.len(),
    ensures a[i]!=b[i] ==> tag(b[i])==127 && (tag(a[i])==55 || tag(a[i])==75 || tag(a[i])==79),
        tag(a[i])==83 <==> tag(b[i])==83,
{
    assert(tag(127u32)==127) by(bit_vector);
}

proof fn masked_calls(l:Layout,a:Seq<u32>,b:Seq<u32>,s:Snapshot,top:Option<OpenTop>,n:nat)
    requires masked_stops(a,b),
    ensures drain_calls(l,s,a,top,n)==drain_calls(l,s,b,top,n),
    decreases n,
{
    if n>0 && 0<=s.3<a.len() {
        masked_word(a,b,0);
        masked_word(a,b,s.3);
        assert(open_step(l,s,a,top)==open_step(l,s,b,top));
        if let Some((d,t))=open_step(l,s,a,top) {
            masked_calls(l,a,b,d,Some(t),(n-1) as nat);
        } else if let Some(t)=top {
            if tag(a[s.3])==78 {
                if s.3+1<a.len() { masked_word(a,b,s.3+1); }
                table_lowering::same_settle_list(l,s,a,b,t);
            } else if tag(a[s.3])==68 {
                assert(call_args(l,s,a,Some(t))==call_args(l,s,b,Some(t)));
            }
            assert(close_open(l,s,a,t)==close_open(l,s,b,t));
        }
    }
}

#[verifier::spinoff_prover]
proof fn masked_step(l:Layout,a:Seq<u32>,b:Seq<u32>,s:Snapshot)
    requires masked_stops(a,b), 0<=s.3<a.len(), l.regs.len()<=s.0.len(), world_enabled(l,s,b),
    ensures world_enabled(l,s,a), world_step(l,s,a)==world_step(l,s,b),
{
    let pc=s.3;
    masked_calls(l,a,b,s,None,(a.len()-pc) as nat);
    masked_word(a,b,pc);
    masked_word(a,b,0);
    if a[pc]!=b[pc] {
        assert(!world_enabled(l,s,b)) by {
            reveal(world_enabled);
            reveal(super::super::valid);
            reveal(crate::valid);
        }
    }
    assert(a[pc]==b[pc]);
    if pc+1<a.len() { masked_word(a,b,pc+1); }
    if tag(a[pc])==75 {
        let next=pc+1+bx_of(a[pc]);
        if 0<=next<a.len() { masked_word(a,b,next); }
        assert(iterator_prep_answer(l,s,a)==iterator_prep_answer(l,s,b)) by { reveal(iterator_prep_answer); }
    }
    assert(arithmetic_packet(l,s,a)==arithmetic_packet(l,s,b));
    assert(compare_answer(l,s,a)==compare_answer(l,s,b));
    assert(numeric_answer(l,s,a)==numeric_answer(l,s,b));
    assert(super::super::valid(&l,s.0,s.1,s.2,pc,a)==super::super::valid(&l,s.0,s.1,s.2,pc,b)) by {
        reveal(super::super::valid);
        reveal(crate::valid);
    }
    if super::super::valid(&l,s.0,s.1,s.2,pc,b) {
        assert(super::super::transition(&l,s.0,s.1,s.2,pc,a)==super::super::transition(&l,s.0,s.1,s.2,pc,b));
    }
    reveal(world_enabled);
    reveal(world_step);
}

proof fn masked_trace(l:Layout,a:Seq<u32>,b:Seq<u32>,s:Snapshot,d:Snapshot,n:nat)
    requires masked_stops(a,b), world_trace(l,s,b,n)==Some(d),
    ensures world_trace(l,s,a,n)==Some(d),
    decreases n,
{
    if n>0 {
        trace_entry_size(l,b,s,n);
        masked_step(l,a,b,s);
        masked_trace(l,a,b,world_step(l,s,b),d,(n-1) as nat);
    }
}

pub(super) proof fn masked_allocations(x:Ctx,a:Seq<u32>,b:Seq<u32>,s:Snapshot)
    requires masked_stops(a,b), allocation_schedule(x,a,s),
    ensures allocation_schedule(x,b,s),
{
    reveal(allocation_schedule);
    assert forall |d:Snapshot| #[trigger] reaches(x.l,b,s,d) && x.l.regs.len()<=d.0.len()
        && 0<=d.3<b.len() implies allocation_word(x,b,d) by {
        if tag(b[d.3])==19 || tag(b[d.3])==79 {
            masked_word(a,b,d.3);
            let n=choose |n:nat| #[trigger] world_trace(x.l,s,b,n)==Some(d);
            masked_trace(x.l,a,b,s,d,n);
            assert(reaches(x.l,a,s,d));
            assert(allocation_word(x,a,d));
            assert(a[d.3]==b[d.3]);
        }
        reveal(allocation_word);
    }
}

proof fn threaded_open_calls(l:Layout,a:Seq<u32>,b:Seq<u32>,x:Snapshot,top:Option<OpenTop>,n:nat)
    requires same_jump_exits(a,b),
    ensures drain_calls(l,x,a,top,n)==drain_calls(l,x,b,top,n),
    decreases n,
{
    if n>0 {
        unchanged_non_jump(a,b,x.3);
        unchanged_non_jump(a,b,0);
        assert(open_step(l,x,a,top)==open_step(l,x,b,top));
        if let Some((d,hi))=open_step(l,x,a,top) {
            threaded_open_calls(l,a,b,d,Some(hi),(n-1) as nat);
        } else if let Some(hi)=top {
            unchanged_non_jump(a,b,x.3+1);
            if 0<=x.3<a.len() && (tag(a[x.3])==68 || tag(a[x.3])==78) {
                assert(!is_jump(a,x.3));
                assert(a[x.3]==b[x.3]);
                assert(call_args(l,x,a,Some(hi))==call_args(l,x,b,Some(hi)));
                table_lowering::same_settle_list(l,x,a,b,hi);
            }
            assert(close_open(l,x,a,hi)==close_open(l,x,b,hi));
        }
    }
}

proof fn threaded_comparison(l:Layout,a:Seq<u32>,b:Seq<u32>,x:Snapshot,q:int)
    requires same_jump_exits(a,b), 0<=x.3<a.len(), !is_jump(a,x.3),
    ensures compare_answer(l,x,a).is_some()==compare_answer(l,x,b).is_some(),
        compare_answer(l,x,a).is_some() ==> ({
            let s=compare_answer(l,x,a).unwrap();
            let t=compare_answer(l,x,b).unwrap();
            (s.0,s.1,s.2)==(t.0,t.1,t.2) && has_exit(a,s.3,q)==has_exit(b,t.3,q)
        }),
{
    let p=x.3;
    unchanged_non_jump(a,b,p);
    unchanged_non_jump(a,b,p+1);
    if p+2<a.len() && is_jump(a,p+1) {
        threaded_successor(a,b,p+1,q);
        corresponding_exit(a,b,p+2,q);
    }
}

proof fn threaded_world_step(l:Layout,a:Seq<u32>,b:Seq<u32>,x:Snapshot,q:int)
    requires same_jump_exits(a,b), 0<=x.3<a.len(), !is_jump(a,x.3),
    ensures world_enabled(l,x,a)==world_enabled(l,x,b),
        world_enabled(l,x,a) && world_enabled(l,x,b) ==> ({
            let s=world_step(l,x,a);
            let t=world_step(l,x,b);
            (s.0,s.1,s.2)==(t.0,t.1,t.2) && has_exit(a,s.3,q)==has_exit(b,t.3,q)
        }),
{
    let p=x.3;
    unchanged_non_jump(a,b,p);
    unchanged_non_jump(a,b,p+1);
    super::super::threaded_step(&l,x.0,x.1,x.2,a,b,p,q);
    if tag(a[p]) == 75 {
        let target = p+1+bx_of(a[p]);
        unchanged_non_jump(a,b,target);
        assert(iterator_prep_answer(l,x,a) == iterator_prep_answer(l,x,b)) by { reveal(iterator_prep_answer); }
    }
    threaded_comparison(l,a,b,x,q);
    threaded_open_calls(l,a,b,x,None,(a.len()-p) as nat);
    assert(arithmetic_packet(l,x,a)==arithmetic_packet(l,x,b));
    assert(world_enabled(l,x,a)==world_enabled(l,x,b));
    if world_enabled(l,x,a) {
        let s=world_step(l,x,a);
        let t=world_step(l,x,b);
        if s.3==t.3 { corresponding_exit(a,b,s.3,q); }
    }
}

proof fn silent_world_prefix(l:Layout,code:Seq<u32>,s:Snapshot,at:int,n:nat)
    requires l.regs.len()<=s.0.len(), exit_in(code,s.3,at,n),
    ensures world_trace(l,s,code,n)==Some((s.0,s.1,s.2,at)),
    decreases n,
{
    if n>0 {
        let d=(s.0,s.1,s.2,s.3+1+delta(code[s.3]));
        assert(s.0.take(l.regs.len() as int)+s.0.skip(l.regs.len() as int) =~= s.0);
        assert(world_step(l,s,code)==d);
        silent_world_prefix(l,code,d,at,(n-1) as nat);
    }
}

pub(super) proof fn trace_entry_size(l:Layout,code:Seq<u32>,s:Snapshot,n:nat)
    requires n>0, world_trace(l,s,code,n).is_some(),
    ensures l.regs.len()<=s.0.len(), 0<=s.3<code.len(),
{
    if drained(l,s,code).is_some() {
        reveal_with_fuel(drain_calls,2);
        assert(open_step(l,s,code,None).is_some());
    }
}

// Replay a finite reached non-JMP state with JMP counts erased. A test
// can enter different JMP chains, so induction relates their exits.
#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
proof fn replay_to_visible(l:Layout,a:Seq<u32>,b:Seq<u32>,s:Snapshot,t:Snapshot,out:Snapshot,n:nat)
    requires same_jump_exits(a,b), world_trace(l,s,a,n)==Some(out),
        0<=out.3<a.len(), !is_jump(a,out.3), l.regs.len()<=out.0.len(),
        (s.0,s.1,s.2)==(t.0,t.1,t.2),
        forall |q:int| #[trigger] has_exit(a,s.3,q)==#[trigger] has_exit(b,t.3,q),
    ensures reaches(l,b,t,out),
    decreases n,
{
    if n>0 { trace_entry_size(l,a,s,n); }
    let p=s.3;
    if is_jump(a,p) {
        assert(n>0 && edge(a,p));
        let next=world_step(l,s,a);
        assert(s.0.take(l.regs.len() as int)+s.0.skip(l.regs.len() as int) =~= s.0);
        assert(next==(s.0,s.1,s.2,p+1+delta(a[p])));
        assert forall |q:int| #[trigger] has_exit(a,next.3,q)==#[trigger] has_exit(b,t.3,q) by {
            after_edge(a,p,q);
        }
        replay_to_visible(l,a,b,next,t,out,(n-1) as nat);
    } else {
        assert(exit_in(a,p,p,0));
        assert(has_exit(a,p,p));
        assert(has_exit(b,t.3,p));
        let k=choose |k:nat| #[trigger] exit_in(b,t.3,p,k);
        silent_world_prefix(l,b,t,p,k);
        assert(reaches(l,b,t,s));
        if n>0 {
            let x=world_step(l,s,a);
            let y=world_step(l,s,b);
            assert forall |q:int| #[trigger] has_exit(a,x.3,q)==#[trigger] has_exit(b,y.3,q) by {
                threaded_world_step(l,a,b,s,q);
            }
            threaded_world_step(l,a,b,s,out.3);
            assert(world_enabled(l,s,a) && world_enabled(l,s,b));
            assert(world_trace(l,y,b,0)==Some(y));
            assert(world_trace(l,s,b,1)==Some(y));
            replay_to_visible(l,a,b,x,y,out,(n-1) as nat);
            assert(reaches(l,b,s,y));
            join(l,b,s,y,out);
            join(l,b,t,s,out);
        }
    }
}

pub(super) proof fn threaded_reaches(l:Layout,a:Seq<u32>,b:Seq<u32>,s:Snapshot,d:Snapshot)
    requires same_jump_exits(a,b), reaches(l,a,s,d), 0<=d.3<a.len(), !is_jump(a,d.3), l.regs.len()<=d.0.len(),
    ensures reaches(l,b,s,d),
{
    assert forall |q:int| #[trigger] has_exit(a,s.3,q)==#[trigger] has_exit(b,s.3,q) by {
        corresponding_exit(a,b,s.3,q);
    }
    let steps=choose |n:nat| #[trigger] world_trace(l,s,a,n)==Some(d);
    replay_to_visible(l,a,b,s,s,d,steps);
}

proof fn threaded_open_run(l:Layout,a:Seq<u32>,b:Seq<u32>,s:Snapshot,top:Option<OpenTop>,n:nat)
    requires same_jump_exits(a,b),
    ensures open_run(l,s,a,top,n)==open_run(l,s,b,top,n),
    decreases n,
{
    reveal_with_fuel(open_run,2);
    if n>0 {
        unchanged_non_jump(a,b,s.3);
        unchanged_non_jump(a,b,0);
        assert(open_step(l,s,a,top)==open_step(l,s,b,top));
        if let Some((next,hi))=open_step(l,s,a,top) {
            threaded_open_run(l,a,b,next,Some(hi),(n-1) as nat);
        }
    }
}

pub(super) proof fn threaded_return(l:Layout,a:Seq<u32>,b:Seq<u32>,s:Snapshot,d:Snapshot,vs:Seq<Value>,h:Heap)
    requires same_jump_exits(a,b), return_trace(l,a,s,d,vs,h), l.regs.len()<=s.0.len(),
    ensures return_trace(l,b,s,d,vs,h),
{
    reveal(return_trace);
    let (first, top, n)=choose |first:Snapshot,top:Option<OpenTop>,n:nat|
        #![trigger open_run(l,first,a,None,n),return_at(l,d,a,top)]
        reaches(l,a,s,first) && open_run(l,first,a,None,n)==Some((d,top)) && return_at(l,d,a,top)==Some((vs,h));
    reveal_with_fuel(open_run,2);
    assert(0<=d.3<a.len() && !is_jump(a,d.3)) by { reveal(return_at); }
    if n==0 { assert(first==d); }
    else {
        assert(open_step(l,first,a,None).is_some());
        assert(0<=first.3<a.len() && !is_jump(a,first.3)) by { reveal(open_step); }
    }
    let k=choose |k:nat| #[trigger] world_trace(l,s,a,k)==Some(first);
    if k>0 { trace_entry_size(l,a,s,k); }
    else { assert(first==s); }
    threaded_reaches(l,a,b,s,first);
    threaded_open_run(l,a,b,first,None,n);
    unchanged_non_jump(a,b,d.3);
    assert(return_at(l,d,b,top)==Some((vs,h))) by { reveal(return_at); }
}

proof fn drain_pc(l:Layout,d:Snapshot,code:Seq<u32>,top:Option<OpenTop>,n:nat)
    requires 0<=d.3, drain_calls(l,d,code,top,n).is_some(),
    ensures 0<=drain_calls(l,d,code,top,n).unwrap().3,
    decreases n,
{
    reveal_with_fuel(drain_calls,2);
    if let Some((f,hi))=open_step(l,d,code,top) {
        assert(f.3==d.3+1) by { reveal(open_step); }
        drain_pc(l,f,code,Some(hi),(n-1) as nat);
    } else {
        reveal(close_open);
        if tag(code[d.3])==78 {
            table_lowering::settle_forward(l,d,code,top.unwrap(),drain_calls(l,d,code,top,n).unwrap());
        }
    }
}

proof fn error_dispatch(l:Layout,d:Snapshot,code:Seq<u32>)
    requires world_enabled(l,d,code), world_step(l,d,code).3==-1,
    ensures 0<=d.3<code.len(), tag(code[d.3])==54 && close_pending(d.1,a_of(code[d.3]))
        || (tag(code[d.3])==55 || tag(code[d.3])==75) && !valid(&l,d.0,d.1,d.2,d.3,code),
{
    let w=code[d.3];
    assert(world_trace(l,d,code,1)==Some(world_step(l,d,code))) by { reveal_with_fuel(world_trace,2); }
    trace_entry_size(l,code,d,1);
    reveal(world_step);
    if tag(w)==54 {
        if !close_pending(d.1,a_of(w)) {
            let level=a_of(w) as usize;
            let h=heap(l,d);
            assert(h.log==d.1) by { reveal(heap); }
            detached_heap_view(level,h);
            assert(drain_scope(level,d.0.take(l.regs.len() as int),h,None)
                ==Some((None,detached_heap(level,h)))) by { reveal(drain_scope); }
            assert(world_step(l,d,code).3==d.3+1);
        }
    } else if let Some(out)=indexed_answer(l,d,code) {
        assert(out.3==d.3+1) by { reveal(indexed_answer); }
    } else if numeric_answer(l,d,code).is_some() { reveal(math_answered); }
    else if valid(&l,d.0,d.1,d.2,d.3,code) {
        super::super::valid_pc_nonnegative(&l,d.0,d.1,d.2,d.3,code);
    } else if tag(w)==75 && iterator_prep_answer(l,d,code).is_some() {}
    else if asks(l,d,code) { reveal(answered); }
    else if tag(w)==55 {}
    else if tag(w)==76 { reveal(iterator_answer); }
    else if tag(w)==68 || tag(w)==80 {
        reveal(drained);
        drain_pc(l,d,code,None,(code.len()-d.3) as nat);
    } else if tag(w)==53 { reveal(concat_answered); }
    else if 57<=tag(w)<=65 { reveal(compare_answer); }
    else { reveal(math_answered); }
}

proof fn trace_prefix_exists(l:Layout,code:Seq<u32>,c:Snapshot,n:nat,m:nat)
    requires world_trace(l,c,code,n+m).is_some(),
    ensures world_trace(l,c,code,n).is_some(),
    decreases n,
{
    reveal_with_fuel(world_trace,2);
    if n>0 { trace_prefix_exists(l,code,world_step(l,c,code),(n-1) as nat,m); }
}

#[verifier::spinoff_prover]
proof fn same_rejected_step(l:Layout,a:Seq<u32>,b:Seq<u32>,c:Snapshot)
    requires same_jump_exits(a,b), world_enabled(l,c,a), world_step(l,c,a).3==-1,
        0<=c.3<a.len(), tag(a[c.3])==54 || (tag(a[c.3])==55 || tag(a[c.3])==75) && !valid(&l,c.0,c.1,c.2,c.3,a),
    ensures world_enabled(l,c,b), world_step(l,c,b)==world_step(l,c,a),
{
    let p=c.3;
    let w=a[p];
    assert(!is_jump(a,p));
    unchanged_non_jump(a,b,p);
    crate::branch::threading::same_jump_lengths(a,b);
    threaded_world_step(l,a,b,c,p);
    super::super::threaded_step(&l,c.0,c.1,c.2,a,b,p,p);
    reveal(world_step);
    reveal(indexed_answer);
    reveal(numeric_answer);
    reveal(asks);
    if tag(w)==75 {
        unchanged_non_jump(a,b,p+1+bx_of(w));
        assert(iterator_prep_answer(l,c,a)==iterator_prep_answer(l,c,b)) by { reveal(iterator_prep_answer); }
        // A reached TFORPREP has either a valid fast step or its admission reply.
        assert(iterator_prep_answer(l,c,a).is_some());
    }
}

pub(super) proof fn threaded_rejection(l:Layout,a:Seq<u32>,b:Seq<u32>,c:Snapshot,d:Snapshot)
    requires same_jump_exits(a,b), reaches(l,a,c,d), 0<=c.3, d.3==-1,
    ensures reaches(l,b,c,d),
{
    let n=choose |n:nat| #[trigger] world_trace(l,c,a,n)==Some(d);
    assert(n>0);
    trace_prefix_exists(l,a,c,(n-1) as nat,1);
    let prev=world_trace(l,c,a,(n-1) as nat).unwrap();
    split(l,a,c,(n-1) as nat,1);
    assert(world_trace(l,prev,a,1)==Some(d));
    reveal_with_fuel(world_trace,2);
    error_dispatch(l,prev,a);
    trace_entry_size(l,a,prev,1);
    assert(!is_jump(a,prev.3));
    threaded_reaches(l,a,b,c,prev);
    same_rejected_step(l,a,b,prev);
    assert(world_step(l,prev,b)==d);
    assert(world_trace(l,prev,b,1)==Some(d));
    join(l,b,c,prev,d);
}

// Positions and their stores are observable at non-JMP dispatches, even
// when execution stops at a terminal instruction. Count/line hooks are not.
closed spec fn observations(l:Layout,code:Seq<u32>,s:Snapshot,prefix:Seq<Snapshot>) -> bool
    decreases prefix.len(),
{
    if prefix.len()==0 { true } else {
        let p=prefix[0];
        &&& (s.0,s.1,s.2)==(p.0,p.1,p.2) && 0<=p.3<code.len() && has_exit(code,s.3,p.3)
        &&& (prefix.len()>1 ==> world_enabled(l,p,code)
            && observations(l,code,world_step(l,p,code),prefix.drop_first()))
    }
}

proof fn observations_are_reached(l:Layout,code:Seq<u32>,s:Snapshot,prefix:Seq<Snapshot>)
    requires observations(l,code,s,prefix), prefix.len()>0, l.regs.len()<=s.0.len(),
    ensures reaches(l,code,s,prefix[0]),
{
    let p=prefix[0];
    let n=choose |n:nat| #[trigger] exit_in(code,s.3,p.3,n);
    silent_world_prefix(l,code,s,p.3,n);
    assert(world_trace(l,s,code,n)==Some(p));
}

proof fn same_world_prefix(l:Layout,a:Seq<u32>,b:Seq<u32>,s:Snapshot,t:Snapshot,prefix:Seq<Snapshot>)
    requires same_jump_exits(a,b), (s.0,s.1,s.2)==(t.0,t.1,t.2),
        prefix.len()>0 ==> has_exit(a,s.3,prefix[0].3)==has_exit(b,t.3,prefix[0].3),
    ensures observations(l,a,s,prefix)==observations(l,b,t,prefix),
    decreases prefix.len(),
{
    unchanged_non_jump(a,b,0);
    if prefix.len()>1 {
        let p=prefix[0];
        if 0<=p.3<a.len() && has_exit(a,s.3,p.3) {
            corresponding_exit(a,b,s.3,p.3);
            let tail=prefix.drop_first();
            threaded_world_step(l,a,b,p,tail[0].3);
            if world_enabled(l,p,a) { same_world_prefix(l,a,b,world_step(l,p,a),world_step(l,p,b),tail); }
        }
    }
}

fn thread_replied_function(code:&mut Vec<u32>) -> (out:core::result::Result<(), &'static str>)
    ensures out.is_ok() ==> forall |l:Layout,s:Snapshot,p:Seq<Snapshot>|
        #[trigger] observations(l,old(code)@,s,p)==observations(l,final(code)@,s,p),
{
    crate::branch::thread_jumps(code)?;
    assert forall |l:Layout,s:Snapshot,p:Seq<Snapshot>|
        #[trigger] observations(l,old(code)@,s,p)==observations(l,code@,s,p) by {
        if p.len()>0 { corresponding_exit(old(code)@,code@,s.3,p[0].3); }
        same_world_prefix(l,old(code)@,code@,s,s,p);
    }
    Ok(())
}

} // verus!
