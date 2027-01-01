//! Source refinement of the integer part of the shared fold walk.
use super::*;
use super::float_literals::{may_fold_float,foldable_float};

#[path = "../../src/kernels/folding.rs"]
mod kernels;

verus! {
pub(crate) open spec fn integer_event(op:Seq<char>) -> bool {
    match event(op) { Some(e) => e!=10 && e!=11, None => false }
}

pub(crate) closed spec fn integral_tree(e:Expr) -> bool
    decreases e,
{
    match e {
        Expr::Int(_) => true,
        Expr::Paren(inner) => integral_tree(*inner),
        Expr::Unary(op,inner) => (op@=="-"@ || op@=="~"@) && integral_tree(*inner),
        Expr::Binary(op,l,r,_) => integer_event(op@) && integral_tree(*l) && integral_tree(*r),
        Expr::Chain(first,steps) => integral_tree(*first) && forall |i:int| 0<=i<steps.len() ==> ({
            let step=#[trigger] steps@[i];
            decreases_to!(e => step.1) && integer_event(step.0@) && integral_tree(step.1)
        }),
        _ => false,
    }
}

pub(crate) closed spec fn integer_evaluates(e:Expr,n:i64) -> bool {
    forall |g:Scope,x:Ctx,s:Store| #[trigger] eval(e,g,x,s)==Some((Value::Int(n),s))
}

pub(crate) closed spec fn integer_chain(e:Expr,i:int,n:i64) -> bool {
    forall |g:Scope,x:Ctx,s:Store| #[trigger] chained(*e->Chain_0,e->Chain_1@.take(i),g,x,s)==Some((Value::Int(n),s))
}

pub(super) proof fn folded_integer(e:Expr,i:i64)
    requires e==Expr::Int(i),
    ensures integer_evaluates(e,i),
{
}

pub(super) proof fn folded_paren(e:Expr,v:Constant)
    requires e is Paren, integral_tree(e) ==> v is Int && integer_evaluates(*e->Paren_0,v->Int_0),
    ensures integral_tree(e) ==> v is Int && integer_evaluates(e,v->Int_0),
{
    if integral_tree(e) {
        assert forall |g:Scope,x:Ctx,s:Store| #[trigger] eval(e,g,x,s)==Some((Value::Int(v->Int_0),s)) by {
            assert(eval(e,g,x,s)==eval(*e->Paren_0,g,x,s));
        }
    }
}

pub(super) proof fn folded_unary(e:Expr,i:i64,n:i64)
    requires e is Unary, e->Unary_0@=="-"@ || e->Unary_0@=="~"@,
        n==if e->Unary_0@=="-"@ { 0i64.wrapping_sub(i) } else { !i },
        integral_tree(e) ==> integer_evaluates(*e->Unary_1,i),
    ensures integral_tree(e) ==> integer_evaluates(e,n),
{
    words();
    if integral_tree(e) {
        assert forall |g:Scope,x:Ctx,s:Store| #[trigger] eval(e,g,x,s)==Some((Value::Int(n),s)) by {
            assert(eval(*e->Unary_1,g,x,s)==Some((Value::Int(i),s)));
        }
    }
}

pub(super) proof fn folded_binary(e:Expr,a:Constant,b:Constant,r:Constant)
    requires e is Binary,
        integral_tree(e) ==> a is Int && b is Int && r is Int
            && integer_evaluates(*e->Binary_1,a->Int_0) && integer_evaluates(*e->Binary_2,b->Int_0)
            && operate(e->Binary_0@,Value::Int(a->Int_0),Value::Int(b->Int_0))==Some(Value::Int(r->Int_0)),
    ensures integral_tree(e) ==> r is Int && integer_evaluates(e,r->Int_0),
{
    words();
    if integral_tree(e) {
        let op=e->Binary_0@;
        assert(event(op).is_some() && op!=".."@ && !logical(op));
        assert forall |g:Scope,x:Ctx,s:Store| #[trigger] eval(e,g,x,s)==Some((Value::Int(r->Int_0),s)) by {
            assert(eval(*e->Binary_1,g,x,s)==Some((Value::Int(a->Int_0),s)));
            assert(eval(*e->Binary_2,g,x,s)==Some((Value::Int(b->Int_0),s)));
            assert(binary_effect(x,op,Value::Int(a->Int_0),Value::Int(b->Int_0),s)==Some((Value::Int(r->Int_0),s)));
            assert(eval(e,g,x,s)==combine(op,Value::Int(a->Int_0),*e->Binary_2,g,x,s));
        }
    }
}

pub(super) proof fn chain_subexpression(e:Expr,i:int)
    requires e is Chain, 0<=i<e->Chain_1.len(),
    ensures decreases_to!(e => e->Chain_1@[i].1), integral_tree(e) ==> integral_tree(e->Chain_1@[i].1)
        && integer_event(e->Chain_1@[i].0@),
{
    step_smaller(e,i);
}

pub(super) proof fn folded_chain_start(e:Expr,k:Constant)
    requires e is Chain, integral_tree(e) ==> k is Int && integer_evaluates(*e->Chain_0,k->Int_0),
    ensures integral_tree(e) ==> k is Int && integer_chain(e,0,k->Int_0),
{
    if integral_tree(e) {
        assert forall |g:Scope,x:Ctx,s:Store| #[trigger] chained(*e->Chain_0,e->Chain_1@.take(0),g,x,s)
            ==Some((Value::Int(k->Int_0),s)) by {
            assert(eval(*e->Chain_0,g,x,s)==Some((Value::Int(k->Int_0),s)));
        }
    }
}

pub(super) proof fn folded_chain_step(e:Expr,i:int,a:Constant,b:Constant,r:Constant)
    requires e is Chain, 0<=i<e->Chain_1.len(),
        integral_tree(e) ==> a is Int && b is Int && r is Int && integer_chain(e,i,a->Int_0)
            && integer_evaluates(e->Chain_1@[i].1,b->Int_0)
            && operate(e->Chain_1@[i].0@,Value::Int(a->Int_0),Value::Int(b->Int_0))==Some(Value::Int(r->Int_0)),
    ensures integral_tree(e) ==> r is Int && integer_chain(e,i+1,r->Int_0),
{
    words();
    if integral_tree(e) {
        let steps=e->Chain_1@;
        let first=*e->Chain_0;
        let op=steps[i].0@;
        assert(event(op).is_some() && op!=".."@ && !logical(op));
        assert(steps.take(i+1) =~= steps.take(i).push(steps[i]));
        assert(steps.take(i+1).drop_last() =~= steps.take(i));
        assert(steps.take(i+1).last()==steps[i]);
        assert forall |g:Scope,x:Ctx,s:Store| #[trigger] chained(first,steps.take(i+1),g,x,s)
            ==Some((Value::Int(r->Int_0),s)) by {
            assert(chained(first,steps.take(i),g,x,s)==Some((Value::Int(a->Int_0),s)));
            assert(eval(steps[i].1,g,x,s)==Some((Value::Int(b->Int_0),s)));
            assert(binary_effect(x,op,Value::Int(a->Int_0),Value::Int(b->Int_0),s)==Some((Value::Int(r->Int_0),s)));
            let (v,t)=eval(first,g,x,s).unwrap();
            assert(apply(steps.take(i),v,g,x,t)==Some((Value::Int(a->Int_0),s)));
            assert(apply(steps.take(i+1),v,g,x,t)==combine(op,Value::Int(a->Int_0),steps[i].1,g,x,s));
        }
    }
}

pub(super) proof fn folded_chain_end(e:Expr,k:Constant)
    requires e is Chain, integral_tree(e) ==> k is Int && integer_chain(e,e->Chain_1.len() as int,k->Int_0),
    ensures integral_tree(e) ==> k is Int && integer_evaluates(e,k->Int_0),
{
    assert(e->Chain_1@.take(e->Chain_1.len() as int) =~= e->Chain_1@);
    if integral_tree(e) {
        assert forall |g:Scope,x:Ctx,s:Store| #[trigger] eval(e,g,x,s)==Some((Value::Int(k->Int_0),s)) by {
            assert(eval(e,g,x,s)==chained(*e->Chain_0,e->Chain_1@,g,x,s));
        }
    }
}
}
