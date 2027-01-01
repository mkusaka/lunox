//! Refinement of the shared fold walk; native numeric calls are symbolic.
use super::*;
use super::float_literals::{may_fold_float,foldable_float};

#[path = "../../src/kernels/folding.rs"]
mod kernels;

verus! {
// The parser and emitter call this same fold walk, with the two native
// adapters pinned by check_proof_bodies.py. Only those leaves are abstract.
pub(super) fn folded_number(expr: &Expr) -> (out: Option<Constant>)
    ensures out.is_some() ==> folds_to(*expr,out.unwrap()) && !(bare(*expr) is Var)
        && unfolded_number(*expr)==Some(number_constant(out.unwrap())),
{
    kernels::fold_number(expr, &fold_native_unary, &fold_native_binary)
}

// Numbers premise: abstract just the native calls in src/compiler.rs.
#[verifier::external]
fn fold_native_unary(_: &'static str, _: Constant) -> Option<Constant> { unimplemented!() }

#[verifier::external]
fn fold_native_binary(_: &'static str, _: Constant, _: Constant) -> Option<Constant> { unimplemented!() }

assume_specification[fold_native_unary](op: &'static str, v: Constant) -> (out: Option<Constant>)
    ensures v is Float && out.is_some() ==> Some(number_constant(out.unwrap()))
        == numeric_unary_reply(op@, number_constant(v));

assume_specification[fold_native_binary](op: &'static str, l: Constant, r: Constant) -> (out: Option<Constant>)
    ensures (l is Int || l is Float) && (r is Int || r is Float) && out.is_some()
        ==> Some(number_constant(out.unwrap()))
            == numeric_binary_reply(event(op@).unwrap(), number_constant(l), number_constant(r));

// The numbers premise fixes these two replies for the original typed
// inputs. No identity such as commutativity of the opaque part is assumed.
pub(crate) uninterp spec fn binary64_negation(v:Value) -> Option<Value>;
pub(crate) open spec fn numeric_unary_reply(op:Seq<char>, v:Value) -> Option<Value> {
    if op=="~"@ {
        match bind::table_key(v) { Some(Value::Int(i)) => Some(Value::Int(!i)), _ => None }
    } else if op=="-"@ { binary64_negation(v) }
    else { None }
}
pub(crate) uninterp spec fn numeric_binary_reply(event:usize, l:Value, r:Value) -> Option<Value>;

pub(crate) open spec fn model_number(v:Value) -> bool { v is Int || v is FloatBits || v is FloatImmediate }

pub(crate) open spec fn number_constant(k:Constant) -> Value {
    match k {
        Constant::Int(i) => Value::Int(i),
        Constant::Float(f) => float_result(f.to_bits_spec()),
        _ => Value::Nil,
    }
}

pub(crate) open spec fn numeric_unary(op:Seq<char>, v:Value) -> Option<Value> {
    if !model_number(v) || (op!="-"@ && op!="~"@) { None }
    else if let Value::Int(i)=v {
        Some(Value::Int(if op=="-"@ { 0i64.wrapping_sub(i) } else { !i }))
    } else {
        match numeric_unary_reply(op,v) { Some(r) if model_number(r) => Some(r), _ => None }
    }
}

pub(crate) open spec fn numeric_binary(e:usize, l:Value, r:Value) -> Option<Value> {
    if !(6<=e<=17 && model_number(l) && model_number(r)) { None }
    else if l is Int && r is Int && e!=10 && e!=11 {
        if (e==9 || e==12) && r->Int_0==0 { None }
        else { Some(lowering::binary(e,l,r)) }
    } else {
        match numeric_binary_reply(e,l,r) { Some(v) if model_number(v) => Some(v), _ => None }
    }
}

pub(super) open spec fn unfolded_unary(op:Seq<char>, v:Constant) -> Option<Value> {
    numeric_unary(op,number_constant(v))
}

pub(super) open spec fn unfolded_binary(op:Seq<char>, l:Constant, r:Constant) -> Option<Value> {
    match event(op) { Some(e) => numeric_binary(e,number_constant(l),number_constant(r)), None => None }
}

pub(crate) closed spec fn unfolded_number(e:Expr) -> Option<Value>
    decreases e, 1int,
{
    match e {
        Expr::Int(i) => Some(Value::Int(i)),
        Expr::Float(f) => Some(float_result(f.to_bits_spec())),
        Expr::Paren(v) => unfolded_number(*v),
        Expr::Unary(op,v) => match unfolded_number(*v) {
            Some(v) => numeric_unary(op@,v),
            None => None,
        },
        Expr::Binary(op,l,r,_) => match (event(op@),unfolded_number(*l),unfolded_number(*r)) {
            (Some(e),Some(a),Some(b)) => numeric_binary(e,a,b),
            _ => None,
        },
        Expr::Chain(first,steps) => match unfolded_number(*first) {
            Some(k) => unfolded_chain(k,steps@),
            None => None,
        },
        _ => None,
    }
}

// A compile-time numeral is selected only if each intermediate fold
// is allowed, not merely when the final numeric value is a number.
pub(super) open spec fn fold_result(v:Value) -> Option<Value> {
    if v is Int || (v is FloatImmediate && v->FloatImmediate_0!=0)
        || (v is FloatBits && may_fold_float(v->FloatBits_0)) { Some(v) } else { None }
}

pub(super) open spec fn numeric_zero(v:Value) -> bool {
    v==Value::Int(0) || v==Value::FloatImmediate(0) || (v is FloatBits && v->FloatBits_0<<1==0)
}

pub(super) open spec fn selected_binary(op:Seq<char>,a:Value,b:Value) -> Option<Value> {
    match event(op) {
        Some(e) if !((e==9 || e==11 || e==12) && numeric_zero(b)) =>
            match numeric_binary(e,a,b) {Some(v)=>fold_result(v),None=>None},
        _ => None,
    }
}

pub(super) closed spec fn selected_number(e:Expr) -> Option<Value>
    decreases e,1int,
{
    match e {
        Expr::Int(_) | Expr::Float(_) => unfolded_number(e),
        Expr::Paren(sub) => selected_number(*sub),
        Expr::Unary(op,sub) => match selected_number(*sub) {
            Some(a) => match numeric_unary(op@,a) {Some(v)=>fold_result(v),None=>None},
            None => None,
        },
        Expr::Binary(op,left,right,_) => match (selected_number(*left),selected_number(*right)) {
            (Some(a),Some(b)) => selected_binary(op@,a,b), _ => None,
        },
        Expr::Chain(first,steps) => match selected_number(*first) {
            Some(a)=>selected_chain(a,steps@), None=>None,
        },
        _ => None,
    }
}

closed spec fn selected_chain(first:Value,steps:Seq<(&'static str,Expr)>) -> Option<Value>
    decreases steps,2int,
{
    if steps.len()==0 {Some(first)} else {
        let (op,r)=steps.last();
        match (selected_chain(first,steps.drop_last()),selected_number(r)) {
            (Some(a),Some(b)) => selected_binary(op@,a,b), _ => None,
        }
    }
}

pub(super) proof fn constructor_does_not_fold(e:Expr)
    requires bare(e) is Table,
    ensures unfolded_number(e).is_none(),
    decreases e,
{
    if let Expr::Paren(inner)=e { constructor_does_not_fold(*inner); }
}

pub(super) proof fn unfolded_atom(e:Expr)
    ensures match e {
        Expr::Int(i)=>unfolded_number(e)==Some(Value::Int(i)),
        Expr::Float(f)=>unfolded_number(e)==Some(float_result(f.to_bits_spec())),
        Expr::Paren(inner)=>unfolded_number(e)==unfolded_number(*inner),
        _=>true,
    },
{}

pub(super) closed spec fn unfolded_chain(first:Value, steps:Seq<(&'static str,Expr)>) -> Option<Value>
    decreases steps, 2int,
{
    if steps.len()==0 { Some(first) } else {
        let (op,e)=steps.last();
        match (event(op@),unfolded_chain(first,steps.drop_last()),unfolded_number(e)) {
            (Some(e),Some(a),Some(b)) => numeric_binary(e,a,b),
            _ => None,
        }
    }
}

pub(super) proof fn unfolded_chain_step(first:Value, steps:Seq<(&'static str,Expr)>, i:int, a:Constant,b:Constant,r:Constant)
    requires 0<=i<steps.len(), unfolded_chain(first,steps.take(i))==Some(number_constant(a)),
        unfolded_number(steps[i].1)==Some(number_constant(b)), unfolded_binary(steps[i].0@,a,b)==Some(number_constant(r)),
    ensures unfolded_chain(first,steps.take(i+1))==Some(number_constant(r)),
{
    assert(steps.take(i+1).drop_last() =~= steps.take(i));
    assert(steps.take(i+1).last()==steps[i]);
}

pub(super) proof fn unfolded_refines(e:Expr,k:Constant)
    requires unfolded_number(e)==Some(number_constant(k)), k is Int || k is Float,
    ensures folds_to(e,k), !(bare(e) is Var),
        forall |g:Scope,x:Ctx,s:Store| x.native_numbers ==> #[trigger] eval(e,g,x,s)==Some((number_constant(k),s)),
    decreases e,
{
    if let Expr::Paren(inner)=e {
        unfolded_refines(*inner,k);
    }
    assert forall |g:Scope,x:Ctx,s:Store| x.native_numbers || (#[trigger] eval(e,g,x,s)).is_some()
        implies eval(e,g,x,s)==Some((number_constant(k),s)) by {
        unfolded_agrees(e,g,x,s,number_constant(k));
    }
}

proof fn numeral_operand(e:Expr,g:Scope)
    requires unfolded_number(e).is_some(),
    ensures operand_slot(e,g).is_none(),
    decreases e,
{
    match e {
        Expr::Paren(inner) => { numeral_operand(*inner,g); assert(operand_slot(e,g)==operand_slot(*inner,g)); },
        Expr::Chain(first,steps) if steps@.len()>0 => {
            let (op,_)=steps@.last();
            let a=unfolded_number(*first).unwrap();
            assert(unfolded_chain(a,steps@).is_some());
            assert(op==steps@[steps@.len()-1].0);
            assert(event(op@).is_some() && !logical(op@));
            assert(!operand_prefix(e,steps@.len()));
            assert(operand_syntax(e).name.is_none());
        },
        Expr::Binary(op,_,_,_) => {
            assert(event(op@).is_some() && !logical(op@));
            assert(operand_syntax(e).name.is_none());
        },
        _ => { assert(operand_syntax(e).name.is_none()); },
    }
}

proof fn unfolded_agrees(e:Expr,g:Scope,x:Ctx,s:Store,k:Value)
    requires unfolded_number(e)==Some(k), x.native_numbers || eval(e,g,x,s).is_some(),
    ensures eval(e,g,x,s)==Some((k,s)),
    decreases e, 1int,
{
    match e {
        Expr::Paren(inner) => unfolded_agrees(*inner,g,x,s,k),
        Expr::Unary(op,inner) => {
            let a=unfolded_number(*inner).unwrap();
            unfolded_agrees(*inner,g,x,s,a);
            assert(eval(e,g,x,s)==unary_action(op@)(x,a,s)) by {};
            assert(unary_action(op@)(x,a,s)==Some((k,s)));
        },
        Expr::Binary(op,l,r,_) => {
            let a=unfolded_number(*l).unwrap();
            let b=unfolded_number(*r).unwrap();
            assert(event(op@).is_some() && !logical(op@) && op@!=".."@);
            unfolded_agrees(*l,g,x,s,a);
            numeral_operand(*l,g);
            assert(eval(e,g,x,s)==combine(op@,a,*r,g,x,s)) by { reveal(combine); };
            assert(x.native_numbers || eval(*r,g,x,s).is_some()) by { reveal(combine); };
            unfolded_agrees(*r,g,x,s,b);
            assert(combine(op@,a,*r,g,x,s)==binary_effect(x,op@,a,b,s)) by { reveal(combine); };
            arithmetic_agrees(op@,a,b,x,s,k);
        },
        Expr::Chain(first,steps) => {
            let a=unfolded_number(*first).unwrap();
            unfolded_agrees(*first,g,x,s,a);
            unfolded_steps_agree(steps@,a,g,x,s,k);
        },
        _ => {},
    }
}

proof fn arithmetic_agrees(op:Seq<char>,a:Value,b:Value,x:Ctx,s:Store,k:Value)
    requires event(op).is_some(), numeric_binary(event(op).unwrap(),a,b)==Some(k),
        x.native_numbers || binary_effect(x,op,a,b,s).is_some(),
    ensures binary_effect(x,op,a,b,s)==Some((k,s)),
{
    assert(model_number(a) && model_number(b));
}

proof fn unfolded_steps_agree(steps:Seq<(&'static str,Expr)>, a:Value,g:Scope,x:Ctx,s:Store,k:Value)
    requires unfolded_chain(a,steps)==Some(k), x.native_numbers || apply(steps,a,g,x,s).is_some(),
    ensures apply(steps,a,g,x,s)==Some((k,s)),
    decreases steps, 2int,
{
    if steps.len()!=0 {
        let op=steps.last().0@;
        let e=steps.last().1;
        let l=unfolded_chain(a,steps.drop_last()).unwrap();
        let r=unfolded_number(e).unwrap();
        unfolded_steps_agree(steps.drop_last(),a,g,x,s,l);
        assert(event(op).is_some() && !logical(op) && op!=".."@);
        assert(apply(steps,a,g,x,s)==combine(op,l,e,g,x,s)) by {};
        assert(x.native_numbers || eval(e,g,x,s).is_some()) by { reveal(combine); };
        unfolded_agrees(e,g,x,s,r);
        assert(combine(op,l,e,g,x,s)==binary_effect(x,op,l,r,s)) by { reveal(combine); };
        arithmetic_agrees(op,l,r,x,s,k);
    }
}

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
