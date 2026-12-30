//! Lua's register-name search ignores conditional assignments. A prior
//! jump can bypass a writer only if its target reaches the call site.
use vstd::prelude::*;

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

    // Specify writes using Lua's positive set of A-mode instructions,
    // independently of the runtime's exclusion list. Ranges are mathematical.
    fn writes_register(op: Opcode, a: usize, b: usize, reg: usize) -> (out: bool)
        ensures
            out == match op {
                Opcode::Loadnil => a <= reg && reg <= a as int + b as int,
                Opcode::Tforcall => a as int + 2 <= reg,
                Opcode::Call | Opcode::Tailcall => a <= reg,
                Opcode::Move | Opcode::Loadi | Opcode::Loadf | Opcode::Loadk | Opcode::Loadkx |
                Opcode::Loadfalse | Opcode::Lfalseskip | Opcode::Loadtrue | Opcode::Getupval |
                Opcode::Gettabup | Opcode::Gettable | Opcode::Geti | Opcode::Getfield |
                Opcode::Newtable | Opcode::SelfOp | Opcode::Addi | Opcode::Addk | Opcode::Subk |
                Opcode::Mulk | Opcode::Modk | Opcode::Powk | Opcode::Divk | Opcode::Idivk |
                Opcode::Bandk | Opcode::Bork | Opcode::Bxork | Opcode::Shli | Opcode::Shri |
                Opcode::Add | Opcode::Sub | Opcode::Mul | Opcode::Mod | Opcode::Pow | Opcode::Div |
                Opcode::Idiv | Opcode::Band | Opcode::Bor | Opcode::Bxor | Opcode::Shl | Opcode::Shr |
                Opcode::Unm | Opcode::Bnot | Opcode::Not | Opcode::Len | Opcode::Concat |
                Opcode::Testset | Opcode::Forloop | Opcode::Forprep | Opcode::Tforloop |
                Opcode::Closure | Opcode::Vararg | Opcode::Getvarg => a == reg,
                _ => false,
            },
    {
        // START RUST
        // EXTRAARG after a table constructor often encodes a zero
        // payload. It does not write R0, nor do stores or test opcodes
        // with a coincidentally matching A field.
        if reg < a {
            return false;
        }
        match op {
            Opcode::Loadnil => reg - a <= b,
            Opcode::Tforcall => reg - a >= 2,
            Opcode::Call | Opcode::Tailcall => true,
            Opcode::Jmp
            | Opcode::Setupval
            | Opcode::Settabup
            | Opcode::Settable
            | Opcode::Seti
            | Opcode::Setfield
            | Opcode::Mmbin
            | Opcode::Mmbini
            | Opcode::Mmbink
            | Opcode::Close
            | Opcode::Tbc
            | Opcode::Eq
            | Opcode::Lt
            | Opcode::Le
            | Opcode::Eqk
            | Opcode::Eqi
            | Opcode::Lti
            | Opcode::Lei
            | Opcode::Gti
            | Opcode::Gei
            | Opcode::Test
            | Opcode::Return
            | Opcode::Return0
            | Opcode::Return1
            | Opcode::Tforprep
            | Opcode::Setlist
            | Opcode::Errnnil
            | Opcode::Varargprep
            | Opcode::Extraarg => false,
            _ => a == reg,
        }
        // END RUST
    }

    fn writer_step(
        state: (usize, Option<usize>),
        pos: usize,
        stop: usize,
        jump: Option<usize>,
        writes: bool,
    ) -> (out: (usize, Option<usize>))
        ensures
            out.0==match jump {
                Some(t) if state.0<t<=stop=>t,
                _=>state.0,
            },
            out.1==if jump.is_some() || !writes { state.1 }
                else if pos<state.0 { None } else { Some(pos) },
    {
        // START RUST
        let (mut barrier, mut writer) = state;
        if let Some(target) = jump {
            if target <= stop {
                barrier = barrier.max(target);
            }
        } else if writes {
            writer = (pos >= barrier).then_some(pos);
        }
        (barrier, writer)
        // END RUST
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

    // Spec orders the locations just as arithmetic_operands orders the
    // values, with None for detached constants and immediates.
    fn blame_register(a: usize, b: usize, registers: bool, flip: bool, second: bool) -> (out: Option<usize>)
        ensures ({
            let rhs = if registers { Some(b) } else { None };
            let pair = if flip && !registers { (rhs,Some(a)) } else { (Some(a),rhs) };
            out == if second { pair.1 } else { pair.0 }
        }),
    {
        // START RUST
        if registers {
            Some(if second { b } else { a })
        } else if flip == second {
            Some(a)
        } else {
            None
        }
        // END RUST
    }
}
