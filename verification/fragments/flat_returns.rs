//! Ordinary-to-linear coverage for bodies with no compound statement or named edge.
use super::*;

verus! {

pub(super) open spec fn flat_statement(st:Stmt) -> bool {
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

#[verifier::spinoff_prover]
proof fn agree_from_direct(st:Stmt,g:Scope,x:Ctx,s:Store)
    requires step_direct(st,g,x,s,true)==step_direct(st,g,x,s,false), step_in(st,g,x,s,true).is_some(),
    ensures step_in(st,g,x,s,true)==stmt_step(st,g,x,s),
{
    hide(step_direct);
    hide(step_in);
    hide(stmt_step);
    step_mode_view(st,g,x,s);
}

pub(super) proof fn flat_step(st:Stmt,g:Scope,x:Ctx,s:Store)
    requires flat_statement(st), step_in(st,g,x,s,true).is_some(),
    ensures step_in(st,g,x,s,true)==stmt_step(st,g,x,s),
{
    flat_direct_equal(st,g,x,s);
    agree_from_direct(st,g,x,s);
}

closed spec fn aligned_steps(b:Block,x:Ctx) -> bool {
    forall |i:int,g:Scope,s:Store| 0<=i<b.len() && #[trigger] step_in(b@[i],g,x,s,true).is_some()
        ==> step_in(b@[i],g,x,s,true)==stmt_step(b@[i],g,x,s)
}

#[verifier::spinoff_prover]
proof fn aligned_walk(b:Block,entry:Scope,x:Ctx,initial:Store,pc:int,g:Scope,s:Store,n:nat)
    requires aligned_steps(b,x), !declares_label(b@), 0<=pc<=b.len(),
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
        assert(step_in(b@[pc],g,x,s,true)==stmt_step(b@[pc],g,x,s));
        let (h,o,t)=stmt_step(b@[pc],g,x,s).unwrap();
        let prefix=b@.take(pc+1);
        assert(prefix.drop_last() =~= b@.take(pc) && prefix.last()==b@[pc]);
        assert(stmt_run(prefix,entry,x,initial)==Some((h,o,t))) by { reveal_with_fuel(stmt_run,1); }
        if o is Normal {
            walk_next(b,entry,base,false,pc,g,x,s,n,h,t);
            aligned_walk(b,entry,x,initial,pc+1,h,t,(n-1) as nat);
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
proof fn aligned_ordinary_linear(b:Block,g:Scope,x:Ctx,s:Store)
    requires aligned_steps(b,x), !declares_label(b@), block_run(b,g,x,s).is_some(),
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
        aligned_walk(b,g,x,s,0,g,s,n);
        let (h,o,t)=block_steps(b,g,x,s,false).unwrap();
        ordinary_exit(b,g,x,s,h,o,t);
        reveal(run_block);
    }
}

pub(in super::super) proof fn flat_ordinary_linear(b:Block,g:Scope,x:Ctx,s:Store)
    requires flat_body(b), block_run(b,g,x,s).is_some(),
    ensures linear_block_run(b,g,x,s)==block_run(b,g,x,s),
{
    assert(!declares_label(b@)) by { reveal(declares_label); }
    assert forall |i:int,g:Scope,s:Store| 0<=i<b.len() && #[trigger] step_in(b@[i],g,x,s,true).is_some()
        implies step_in(b@[i],g,x,s,true)==stmt_step(b@[i],g,x,s) by {
        flat_step(b@[i],g,x,s);
    }
    aligned_ordinary_linear(b,g,x,s);
}

proof fn flat_equivalent(b:Block,g:Scope,x:Ctx,s:Store)
    requires flat_body(b),
    ensures linear_block_run(b,g,x,s)==block_run(b,g,x,s),
{
    if block_run(b,g,x,s).is_some() { flat_ordinary_linear(b,g,x,s); }
    else if linear_block_run(b,g,x,s).is_some() { linear_agrees(b,g,x,s); }
}

closed spec fn structured_statement(st:Stmt) -> bool {
    match st {
        Stmt::Do(b) | Stmt::While(_,b) => flat_body(b),
        Stmt::If(arms,otherwise) => flat_body(otherwise)
            && forall |i:int| 0<=i<arms@.len() ==> flat_body((#[trigger] arms@[i]).1),
        _ => flat_statement(st),
    }
}

pub(in super::super) closed spec fn structured_body(b:Block) -> bool {
    forall |i:int| 0<=i<b.len() ==> structured_statement(#[trigger] b@[i])
}

#[verifier::spinoff_prover]
proof fn round_at(b:Block,g:Scope,x:Ctx,s:Store,resolve:bool)
    ensures rounds_in(b,g,x,resolve)(s)==run_block(b,g,x,s,resolve),
{
    reveal_with_fuel(rounds_in,2);
    reveal_with_fuel(run_block,1);
}

proof fn flat_block_modes(b:Block,g:Scope,x:Ctx,s:Store)
    requires flat_body(b),
    ensures run_block(b,g,x,s,true)==run_block(b,g,x,s,false),
{
    flat_equivalent(b,g,x,s);
    reveal(linear_block_run);
    reveal(block_run);
}

#[verifier::spinoff_prover]
proof fn flat_rounds(b:Block,g:Scope,x:Ctx)
    requires flat_body(b),
    ensures rounds_in(b,g,x,true)==rounds_in(b,g,x,false),
{
    hide(run_block);
    let a=rounds_in(b,g,x,true);
    let z=rounds_in(b,g,x,false);
    assert forall |s:Store| #[trigger] a(s)==z(s) by {
        round_at(b,g,x,s,true);
        round_at(b,g,x,s,false);
        flat_block_modes(b,g,x,s);
    }
    assert(a =~= z);
}

pub(super) proof fn direct_do(b:Block,g:Scope,x:Ctx,s:Store,resolve:bool)
    ensures step_direct(Stmt::Do(b),g,x,s,resolve)==checked_step(Stmt::Do(b),s,kept(g,run_block(b,g,x,s,resolve))),
{ reveal_with_fuel(step_direct,2); }

pub(super) proof fn direct_while(test:Expr,b:Block,g:Scope,x:Ctx,s:Store,resolve:bool)
    ensures step_direct(Stmt::While(test,b),g,x,s,resolve)==checked_step(Stmt::While(test,b),s,
        kept(g,settle(test,g,rounds_in(b,g,x,resolve),x,s))),
{ reveal_with_fuel(step_direct,2); }

pub(super) proof fn direct_if(arms:Vec<(Expr,Block)>,otherwise:Block,g:Scope,x:Ctx,s:Store,resolve:bool)
    ensures step_direct(Stmt::If(arms,otherwise),g,x,s,resolve)==checked_step(Stmt::If(arms,otherwise),s,
        match first_true(arms@,g,x,s) {
            Some((i,t)) => kept(g,run_block(if 0<=i<arms@.len() {arms@[i].1} else {otherwise},g,x,t,resolve)),
            None => None,
        }),
{ reveal_with_fuel(step_direct,2); }

#[verifier::spinoff_prover]
proof fn structured_direct(st:Stmt,g:Scope,x:Ctx,s:Store)
    requires structured_statement(st),
    ensures step_direct(st,g,x,s,true)==step_direct(st,g,x,s,false),
{
    hide(no_live_exit);
    hide(step_direct);
    hide(run_block);
    match st {
        Stmt::Do(b) => {
            flat_block_modes(b,g,x,s);
            direct_do(b,g,x,s,false);
            direct_do(b,g,x,s,true);
        },
        Stmt::While(test,b) => {
            flat_rounds(b,g,x);
            direct_while(test,b,g,x,s,false);
            direct_while(test,b,g,x,s,true);
        },
        Stmt::If(arms,otherwise) => {
            if let Some((i,t))=first_true(arms@,g,x,s) {
                if 0<=i<arms@.len() { flat_block_modes(arms@[i].1,g,x,t); }
                else { flat_block_modes(otherwise,g,x,t); }
            }
            direct_if(arms,otherwise,g,x,s,false);
            direct_if(arms,otherwise,g,x,s,true);
        },
        _ => { flat_direct_equal(st,g,x,s); },
    }
}

proof fn structured_step(st:Stmt,g:Scope,x:Ctx,s:Store)
    requires structured_statement(st), step_in(st,g,x,s,true).is_some(),
    ensures step_in(st,g,x,s,true)==stmt_step(st,g,x,s),
{
    hide(structured_statement);
    structured_direct(st,g,x,s);
    agree_from_direct(st,g,x,s);
}

pub(in super::super) proof fn structured_ordinary_linear(b:Block,g:Scope,x:Ctx,s:Store)
    requires structured_body(b), block_run(b,g,x,s).is_some(),
    ensures linear_block_run(b,g,x,s)==block_run(b,g,x,s),
{
    assert(!declares_label(b@)) by { reveal(declares_label); }
    assert forall |i:int,g:Scope,s:Store| 0<=i<b.len() && #[trigger] step_in(b@[i],g,x,s,true).is_some()
        implies step_in(b@[i],g,x,s,true)==stmt_step(b@[i],g,x,s) by {
        structured_step(b@[i],g,x,s);
    }
    aligned_ordinary_linear(b,g,x,s);
}

} // verus!
