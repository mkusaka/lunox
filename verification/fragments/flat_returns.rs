//! Ordinary-to-linear coverage for bodies with no compound statement or named edge.
use super::*;

verus! {

closed spec fn flat_statement(st:Stmt) -> bool {
    !(st is Do || st is If || st is While || st is Repeat || st is For || st is ForIn || st is Goto || st is Label)
}

pub(in super::super) closed spec fn flat_body(b:Block) -> bool {
    forall |i:int| 0<=i<b.len() ==> flat_statement(#[trigger] b@[i])
}

#[verifier::spinoff_prover]
proof fn flat_direct_equal(st:Stmt,g:Scope,x:Ctx,s:Store)
    requires flat_statement(st),
    ensures step_direct(st,g,x,s,true)==step_direct(st,g,x,s,false),
{
    hide(run_block);
    hide(no_live_exit);
    reveal_with_fuel(step_direct,1);
}

proof fn flat_step(st:Stmt,g:Scope,x:Ctx,s:Store)
    requires flat_statement(st),
    ensures step_in(st,g,x,s,true)==stmt_step(st,g,x,s),
{
    hide(step_direct);
    flat_direct_equal(st,g,x,s);
    reveal_with_fuel(step_in,1);
    reveal_with_fuel(stmt_step,1);
}

#[verifier::spinoff_prover]
proof fn flat_walk(b:Block,entry:Scope,x:Ctx,initial:Store,pc:int,g:Scope,s:Store,n:nat)
    requires flat_body(b), !declares_label(b@), 0<=pc<=b.len(),
        stmt_run(b@.take(pc),entry,x,initial)==Some((g,Outcome::Normal,s)),
        label_walk(b,entry,initial.locals.len() as int,false,pc,g,x,s,n).is_some(),
    ensures stmt_run(b@,entry,x,initial)==label_walk(b,entry,initial.locals.len() as int,false,pc,g,x,s,n),
    decreases n,
{
    hide(step_in);
    let base=initial.locals.len() as int;
    if pc==b.len() {
        walk_end(b,entry,base,false,g,x,s,n);
        assert(b@.take(pc) =~= b@);
    } else {
        walk_first(b,entry,base,false,pc,g,x,s,n);
        flat_step(b@[pc],g,x,s);
        let (h,o,t)=stmt_step(b@[pc],g,x,s).unwrap();
        let prefix=b@.take(pc+1);
        assert(prefix.drop_last() =~= b@.take(pc) && prefix.last()==b@[pc]);
        assert(stmt_run(prefix,entry,x,initial)==Some((h,o,t))) by { reveal_with_fuel(stmt_run,1); }
        if o is Normal {
            walk_next(b,entry,base,false,pc,g,x,s,n,h,t);
            flat_walk(b,entry,x,initial,pc+1,h,t,(n-1) as nat);
        } else {
            if o is Goto {
                label_index_view(b@,o->Goto_0);
                assert(label_index(b@,o->Goto_0).is_none()) by { reveal(declares_label); }
            }
            walk_stops(b,entry,base,false,pc,g,x,s,n,h,o,t);
            linear_stopped(b@,entry,x,initial,pc+1);
        }
    }
}

#[verifier::spinoff_prover]
pub(in super::super) proof fn flat_ordinary_linear(b:Block,g:Scope,x:Ctx,s:Store)
    requires flat_body(b), block_run(b,g,x,s).is_some(),
    ensures linear_block_run(b,g,x,s)==block_run(b,g,x,s),
{
    hide(step_in);
    reveal(linear_block_run);
    if b.len()==0 {
        reveal(block_run);
        reveal(run_block);
    } else {
        ordinary_has_steps(b,g,x,s);
        reveal(block_steps);
        let base=s.locals.len() as int;
        let n=choose |n:nat| #[trigger] label_walk(b,g,base,false,0,g,x,s,n).is_some();
        assert(stmt_run(b@.take(0),g,x,s)==Some((g,Outcome::Normal,s))) by { reveal_with_fuel(stmt_run,1); }
        assert(!declares_label(b@)) by { reveal(declares_label); }
        flat_walk(b,g,x,s,0,g,s,n);
        let (h,o,t)=block_steps(b,g,x,s,false).unwrap();
        ordinary_exit(b,g,x,s,h,o,t);
        reveal(run_block);
    }
}

} // verus!
