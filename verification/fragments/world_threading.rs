//! Jump threading preserves the replied-to lowering trace, not hook events.
use super::*;
use crate::branch::threading::{after_edge,corresponding_exit,edge,exit_in,has_exit,is_jump,same_jump_exits,threaded_successor,unchanged_non_jump};

verus! {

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
