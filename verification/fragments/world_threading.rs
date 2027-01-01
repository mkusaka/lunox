//! Jump threading preserves the replied-to lowering trace, not hook events.
use super::*;
use crate::branch::threading::{corresponding_exit,exit_in,has_exit,is_jump,same_jump_exits,threaded_successor,unchanged_non_jump};

verus! {

proof fn threaded_open_calls(l:Layout,a:Seq<u32>,b:Seq<u32>,x:Snapshot,top:Option<int>,n:nat)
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
