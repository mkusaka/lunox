//! Lua's register-name search ignores conditional assignments. A prior
//! jump can bypass a writer only if its target reaches the call site.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/writer.rs"]
mod kernels;
pub(crate) use kernels::*;

verus! {
    type Event=(Option<usize>,bool);

    #[derive(Clone,Copy,PartialEq,Eq,Structural)]
    enum Opcode {
        Move, Loadi, Loadf, Loadk, Loadkx, Loadfalse, Lfalseskip, Loadtrue, Loadnil,
        Getupval, Setupval, Gettabup, Gettable, Geti, Getfield, Settabup, Settable, Seti,
        Setfield, Newtable, SelfOp, Addi, Addk, Subk, Mulk, Modk, Powk, Divk, Idivk, Bandk,
        Bork, Bxork, Shli, Shri, Add, Sub, Mul, Mod, Pow, Div, Idiv, Band, Bor, Bxor, Shl,
        Shr, Mmbin, Mmbini, Mmbink, Unm, Bnot, Not, Len, Concat, Close, Tbc, Jmp, Eq, Lt, Le,
        Eqk, Eqi, Lti, Lei, Gti, Gei, Test, Testset, Call, Tailcall, Return, Return0,
        Return1, Forloop, Forprep, Tforprep, Tforcall, Tforloop, Setlist, Closure, Vararg,
        Getvarg, Errnnil, Varargprep, Extraarg
    }

    spec fn last(s:Seq<Event>,n:int) -> Option<usize>
        decreases n,
    {
        if n<=0 { None }
        else if s[n-1].0.is_none() && s[n-1].1 { Some((n-1) as usize) }
        else { last(s,n-1) }
    }

    spec fn skipped(s:Seq<Event>,n:int,pc:int) -> bool
        decreases n,
    {
        n>0 && (skipped(s,n-1,pc) || match s[n-1].0 {
            Some(t)=>pc<t<=s.len(),
            None=>false,
        })
    }

    spec fn selected(s:Seq<Event>,n:int) -> Option<usize> {
        match last(s,n) {
            Some(i) if !skipped(s,i as int,i as int)=>Some(i),
            _=>None,
        }
    }

    // Events are the decoded writes and jump targets of the prefix
    // before this use. There is no assumption of structured branches.
    fn select(events:&[Event]) -> (out:Option<usize>)
        ensures out==selected(events@,events.len() as int),
    {
        let mut pos=0usize;
        let mut state=(0usize,None);
        while pos<events.len()
            invariant
                pos<=events.len(),
                state.1==selected(events@,pos as int),
                forall|pc:int| 0<=pc ==> ((pc<state.0)==#[trigger] skipped(events@,pos as int,pc)),
            decreases events.len()-pos,
        {
            let (jump,writes)=events[pos];
            let next=writer_step(state,pos,events.len(),jump,writes);
            assert forall|pc:int| 0<=pc implies
                ((pc<next.0)==#[trigger] skipped(events@,pos+1,pc)) by {
                assert((pc<state.0)==#[trigger] skipped(events@,pos as int,pc));
            }
            assert((pos<state.0)==skipped(events@,pos as int,pos as int));
            assert(next.1==selected(events@,pos+1));
            state=next;
            pos+=1;
        }
        state.1
    }

}
