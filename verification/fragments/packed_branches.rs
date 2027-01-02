//! Branch forms composed from the laws of their selected child blocks.
use super::*;
use super::indices::evaluated;
use super::statements::related_registrations;
use super::super::super::statement::{first_true,linear_agrees};
use super::super::super::statement::packed_steps::*;

verus! {

proof fn admit_run(v:Views,g:Scope,q:Scope,s:Store,t:Store,h:Run,p:Run)
    requires related_scopes(v,g,q), related_stores(v,s,t), runs(v,h,p),
    ensures steps(v,admitted_step(g,s,h),admitted_step(q,t,p)),
{
    related_registrations(v,s,t);
    if let Some((_,b))=p { related_registrations(v,h.unwrap().1,b); }
}

#[verifier::spinoff_prover]
proof fn do_steps(v:Views,b:Block,g:Scope,q:Scope,s:Store,t:Store,resolve:bool)
    requires block_law(v,b), block_inputs(v,b,g,q,s,t),
    ensures steps(v,step_in(Stmt::Do(b),g,v.hidden,s,resolve),step_in(Stmt::Do(b),q,v.packed,t,resolve)),
{
    vararg_plan_do(b,g,v.hidden,s,resolve);
    vararg_plan_do(b,q,v.packed,t,resolve);
    admit_run(v,g,q,s,t,linear_block_run(b,g,v.hidden,s),linear_block_run(b,q,v.packed,t));
    admit_run(v,g,q,s,t,block_run(b,g,v.hidden,s),block_run(b,q,v.packed,t));
    if linear_block_run(b,g,v.hidden,s).is_some() {linear_agrees(b,g,v.hidden,s);}
}

#[verifier::spinoff_prover]
pub(super) proof fn do_form(v:Views,st:Stmt)
    requires st is Do, block_law(v,st->Do_0),
    ensures stmt_law(v,st),
{
    reveal(stmt_law);
    let b=st->Do_0;
    assert(st==Stmt::Do(b));
    assert forall |g:Scope,q:Scope,s:Store,t:Store,resolve:bool|
        #[trigger] related_scopes(v,g,q) && #[trigger] related_stores(v,s,t)
        && (!live_name(v,g) || confined_stmt(v.name,st)) implies
        #[trigger] steps(v,step_in(st,g,v.hidden,s,resolve),step_in(st,q,v.packed,t,resolve)) by {
        if live_name(v,g) { super::super::super::vararg_scan::confined_do_body(v.name,b); }
        do_steps(v,b,g,q,s,t,resolve);
    }
}

spec fn safe_tests(v:Views,g:Scope,bs:Seq<(Expr,Block)>) -> bool {
    !live_name(v,g) || forall |i:int| 0<=i<bs.len() ==> confined_expr(v.name,(#[trigger] bs[i]).0)
}

#[verifier::spinoff_prover]
proof fn paired_first_true(v:Views,bs:Seq<(Expr,Block)>,g:Scope,q:Scope,s:Store,t:Store)
    requires related_scopes(v,g,q), related_stores(v,s,t), safe_tests(v,g,bs),
        forall |i:int| 0<=i<bs.len() ==> expr_law(v,(#[trigger] bs[i]).0),
    ensures results(v,first_true(bs,g,v.hidden,s),first_true(bs,q,v.packed,t),|i:int| 0<=i<=bs.len()),
    decreases bs.len(),
{
    vararg_plan_first_true(bs,g,v.hidden,s);
    vararg_plan_first_true(bs,q,v.packed,t);
    if bs.len()>0 {
        let test=bs[0].0;
        evaluated(v,test,g,q,s,t);
        if let Some((val,b))=eval(test,q,v.packed,t) {
            let (_,a)=eval(test,g,v.hidden,s).unwrap();
            if !live(val) {
                let rest=bs.skip(1);
                assert forall |i:int| 0<=i<rest.len() implies expr_law(v,(#[trigger] rest[i]).0) by {assert(rest[i]==bs[i+1]);}
                if live_name(v,g) {
                    assert forall |i:int| 0<=i<rest.len() implies confined_expr(v.name,(#[trigger] rest[i]).0) by {assert(rest[i]==bs[i+1]);}
                }
                paired_first_true(v,rest,g,q,a,b);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn select_branch(v:Views,bs:Seq<(Expr,Block)>,other:Block,g:Scope,q:Scope,s:Store,t:Store,resolve:bool)
    requires related_scopes(v,g,q),
        results(v,first_true(bs,g,v.hidden,s),first_true(bs,q,v.packed,t),|i:int| 0<=i<=bs.len()),
        block_law(v,other), !live_name(v,g) || confined_block(v.name,other,None),
        forall |i:int| 0<=i<bs.len() ==> block_law(v,(#[trigger] bs[i]).1)
            && (!live_name(v,g) || confined_block(v.name,bs[i].1,None)),
    ensures runs(v,selected_run(bs,other,g,v.hidden,s,resolve),selected_run(bs,other,q,v.packed,t,resolve)),
{
    vararg_plan_selection(bs,other,g,v.hidden,s,resolve);
    vararg_plan_selection(bs,other,q,v.packed,t,resolve);
    if let Some((i,b))=first_true(bs,q,v.packed,t) {
        let (_,a)=first_true(bs,g,v.hidden,s).unwrap();
        let body=if 0<=i<bs.len() {bs[i].1} else {other};
        assert(block_law(v,body) && block_inputs(v,body,g,q,a,b));
    }
}

#[verifier::spinoff_prover]
proof fn if_steps(v:Views,bs:Vec<(Expr,Block)>,other:Block,g:Scope,q:Scope,s:Store,t:Store,resolve:bool)
    requires related_scopes(v,g,q), related_stores(v,s,t),
        results(v,first_true(bs@,g,v.hidden,s),first_true(bs@,q,v.packed,t),|i:int| 0<=i<=bs.len()),
        block_law(v,other), !live_name(v,g) || confined_block(v.name,other,None),
        forall |i:int| 0<=i<bs.len() ==> block_law(v,(#[trigger] bs@[i]).1)
            && (!live_name(v,g) || confined_block(v.name,bs@[i].1,None)),
    ensures steps(v,step_in(Stmt::If(bs,other),g,v.hidden,s,resolve),step_in(Stmt::If(bs,other),q,v.packed,t,resolve)),
{
    vararg_plan_if(bs,other,g,v.hidden,s,resolve);
    vararg_plan_if(bs,other,q,v.packed,t,resolve);
    select_branch(v,bs@,other,g,q,s,t,false);
    select_branch(v,bs@,other,g,q,s,t,true);
    admit_run(v,g,q,s,t,selected_run(bs@,other,g,v.hidden,s,false),selected_run(bs@,other,q,v.packed,t,false));
    admit_run(v,g,q,s,t,selected_run(bs@,other,g,v.hidden,s,true),selected_run(bs@,other,q,v.packed,t,true));
    let h=v.hidden;
    vararg_plan_selection(bs@,other,g,h,s,false);
    vararg_plan_selection(bs@,other,g,h,s,true);
    if selected_run(bs@,other,g,h,s,false).is_some() {
        let (i,a)=first_true(bs@,g,h,s).unwrap();
        let body=if 0<=i<bs.len() {bs@[i].1} else {other};
        linear_agrees(body,g,h,a);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn if_form(v:Views,st:Stmt)
    requires st is If, block_law(v,st->If_1),
        forall |i:int| 0<=i<st->If_0.len() ==> expr_law(v,(#[trigger] st->If_0@[i]).0) && block_law(v,st->If_0@[i].1),
    ensures stmt_law(v,st),
{
    reveal(stmt_law);
    let bs=st->If_0;
    let other=st->If_1;
    assert(st==Stmt::If(bs,other));
    assert forall |g:Scope,q:Scope,s:Store,t:Store,resolve:bool|
        #[trigger] related_scopes(v,g,q) && #[trigger] related_stores(v,s,t)
        && (!live_name(v,g) || confined_stmt(v.name,st)) implies
        #[trigger] steps(v,step_in(st,g,v.hidden,s,resolve),step_in(st,q,v.packed,t,resolve)) by {
        if live_name(v,g) { super::super::super::vararg_scan::confined_if_arms(v.name,bs,other); }
        paired_first_true(v,bs@,g,q,s,t);
        if_steps(v,bs,other,g,q,s,t,resolve);
    }
}

} // verus!
