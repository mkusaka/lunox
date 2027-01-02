//! Binary and flattened-chain forms, with framed numeric-string dispatch.
use super::*;
use super::indices::{evaluated,evaluated_operand_pair,paired_plain_request};
use super::operators::paired_concat;
use super::super::super::reply_frame::{empty_operands,framed_answer,framed_coercion,public_operands};
use crate::bindings::strings;

verus! {

proof fn numeric_output(e:usize,a:Value,b:Value)
    ensures folding::numeric_binary(e,a,b).is_some() ==> folding::model_number(folding::numeric_binary(e,a,b).unwrap()),
{
    if folding::arithmetic_inputs(e,a,b) {
        if 13<=e<=17 {
            lowering::binary_integer(e,folding::as_exact_integer(a).unwrap()->Int_0,
                folding::as_exact_integer(b).unwrap()->Int_0);
        } else if a is Int && b is Int && e!=10 && e!=11 {
            lowering::binary_integer(e,a->Int_0,b->Int_0);
        }
    }
}

#[verifier::spinoff_prover]
proof fn paired_arithmetic_request(v:Views,event:usize,args:Seq<Value>,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_stores(v,s,t), !args.contains(Value::Table(v.private)),
    ensures results(v,request_value(v.hidden,Request::Arithmetic(event),args,s),
        request_value(v.packed,Request::Arithmetic(event),args,t),|a:Value| a!=Value::Table(v.private)),
{
    let h=store_heap(t);
    let req=Request::Arithmetic(event);
    public_operands(v.private,args,h);
    assert(response(req,args,h)==response(req,args,h));
    framed_coercion(v.private,req,args,h);
    framed_answer(v.private,req,args,h);
    reply_keeps_clock(v,req,args,h);
    if let Some((vs,next))=ask(req,args,h) {
        empty_operands(v.private,vs,next);
        assert(first_result(vs)!=Value::Table(v.private)) by {
            reveal(first_result);
            if vs.len()>0 { assert(vs.contains(vs[0])); }
        }
    }
    reveal(numeric_coercion);
    if coercing_packet(req,args,h) {
        strings::same_data(&v.hidden.l,&v.packed.l,args[0]);
        strings::same_data(&v.hidden.l,&v.packed.l,args[1]);
        if let (Some(a),Some(b))=(numeric_coercion(v.packed.l,args[0]),numeric_coercion(v.packed.l,args[1])) {
            numeric_output((event+6) as usize,a,b);
            if let Some(out)=folding::numeric_binary((event+6) as usize,a,b) {
                assert(first_result(seq![out])==out) by { reveal(first_result); }
            }
        }
    }
    reveal(binary_reply);
    reveal(value_reply);
    reveal(request_value);
    if let Some((vs,next))=value_reply(v.packed.l,req,args,h) {
        let public=public_heap(v.private,next);
        value_reply_shape(v.packed.l,req,args,h,next);
        value_reply_shape(v.hidden.l,req,args,store_heap(s),public);
        related_reply(v,s,t,next);
    }
}

proof fn paired_comparison(v:Views,op:Seq<char>,a:Value,b:Value,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_stores(v,s,t), a!=Value::Table(v.private), b!=Value::Table(v.private),
    ensures results(v,comparison_effect(v.hidden,op,a,b,s),comparison_effect(v.packed,op,a,b,t),|w:Value| w!=Value::Table(v.private)),
{
    reveal(comparison_effect);
    if let Some(tag)=comparison_event(op) {
        let (l,r)=if op==">"@ || op==">="@ {(b,a)} else {(a,b)};
        comparison::same_compare(v.hidden.l,v.packed.l,tag,l,r);
        if comparison_pair(tag,l,r) { paired_plain_request(v,Request::Compare(tag),seq![l,r],s,t); }
    }
}

#[verifier::spinoff_prover]
proof fn paired_binary_effect(v:Views,op:Seq<char>,a:Value,b:Value,s:Store,t:Store,imm:Option<i64>)
    requires aligned(v), reachable_replies(v), related_stores(v,s,t), a!=Value::Table(v.private), b!=Value::Table(v.private),
    ensures results(v,source_binary_effect(v.hidden,op,a,b,s,imm),source_binary_effect(v.packed,op,a,b,t,imm),
        |w:Value| w!=Value::Table(v.private)),
{
    reveal(source_binary_effect);
    if imm.is_some() && folding::arithmetic_inputs(7,a,b) {
        if let Some(e)=event(op) { numeric_output(e,a,b); }
        numeric_output(6,a,Value::Int((-imm.unwrap()) as i64));
    } else {
        reveal(binary_effect);
        if op==".."@ { paired_concat(v,seq![a,b],s,t); }
        else if let Some(e)=event(op) {
            numeric_output(e,a,b);
            if !folding::arithmetic_inputs(e,a,b) {
                paired_arithmetic_request(v,(e-6) as usize,seq![a,b],s,t);
            }
        } else {
            assert(operate(op,a,b).is_some() ==> operate(op,a,b).unwrap() is Bool) by { reveal(operate); }
            paired_comparison(v,op,a,b,s,t);
        }
    }
}

#[verifier::spinoff_prover]
proof fn paired_combine(v:Views,op:Seq<char>,a:Value,right:Expr,g:Scope,q:Scope,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_scopes(v,g,q), related_stores(v,s,t), a!=Value::Table(v.private),
        expr_law(v,right), !live_name(v,g) || confined_expr(v.name,right),
    ensures results(v,combine(op,a,right,g,v.hidden,s),combine(op,a,right,q,v.packed,t),|w:Value| w!=Value::Table(v.private)),
{
    reveal(combine);
    if !(logical(op) && live(a)==(op=="or"@)) {
        evaluated(v,right,g,q,s,t);
        if !logical(op) {
            if let Some((b,p))=eval(right,q,v.packed,t) {
                let (_,h)=eval(right,g,v.hidden,s).unwrap();
                paired_binary_effect(v,op,a,b,h,p,source_arithmetic::subtraction_literal(op,folding::unfolded_number(right)));
            }
        }
    }
}

proof fn binary_eval_view(e:Expr,g:Scope,x:Ctx,s:Store)
    requires e is Binary,
    ensures eval(e,g,x,s)==match eval(*e->Binary_1,g,x,s) {
        Some((a,t))=>combine_operand(e->Binary_0@,*e->Binary_1,a,*e->Binary_2,g,x,t),None=>None,
    },
{ reveal(eval); }

#[verifier::spinoff_prover]
proof fn paired_binary_operands(v:Views,op:Seq<char>,left:Expr,right:Expr,g:Scope,q:Scope,s:Store,t:Store,h:Store,p:Store,a:Value)
    requires aligned(v), reachable_replies(v), related_scopes(v,g,q), related_stores(v,s,t), related_stores(v,h,p),
        eval(left,g,v.hidden,s)==Some((a,h)), eval(left,q,v.packed,t)==Some((a,p)), a!=Value::Table(v.private),
        expr_law(v,right), !live_name(v,g) || confined_expr(v.name,right),
    ensures results(v,combine_operand(op,left,a,right,g,v.hidden,h),
        combine_operand(op,left,a,right,q,v.packed,p),|w:Value| w!=Value::Table(v.private)),
{
    hide(eval);
    hide(combine);
    hide(source_binary_effect);
    hide(combine_operand);
    combine_operand_view(op,left,a,right,g,v.hidden,h);
    combine_operand_view(op,left,a,right,q,v.packed,p);
    if logical(op) || op==".."@ { paired_combine(v,op,a,right,g,q,h,p); }
    else {
        evaluated(v,right,g,q,h,p);
        if let Some((b,d))=eval(right,q,v.packed,p) {
            let (_,c)=eval(right,g,v.hidden,h).unwrap();
            evaluated_operand_pair(v,left,g,q,s,t,h,p,c,d,a);
            paired_binary_effect(v,op,operand_read(left,q,d,a),b,c,d,
                source_arithmetic::subtraction_literal(op,folding::unfolded_number(right)));
        }
    }
}

#[verifier::spinoff_prover]
proof fn paired_binary(v:Views,e:Expr,g:Scope,q:Scope,s:Store,t:Store)
    requires e is Binary, aligned(v), reachable_replies(v), related_scopes(v,g,q), related_stores(v,s,t),
        !live_name(v,g) || confined_expr(v.name,e), expr_law(v,*e->Binary_1), expr_law(v,*e->Binary_2),
    ensures results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),|a:Value| a!=Value::Table(v.private)),
{
    hide(eval);
    hide(combine_operand);
    let left=*e->Binary_1;
    binary_eval_view(e,g,v.hidden,s);
    binary_eval_view(e,q,v.packed,t);
    evaluated(v,left,g,q,s,t);
    if let Some((a,p))=eval(left,q,v.packed,t) {
        let (_,h)=eval(left,g,v.hidden,s).unwrap();
        paired_binary_operands(v,e->Binary_0@,left,*e->Binary_2,g,q,s,t,h,p,a);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn binary_form(v:Views,e:Expr)
    requires e is Binary, aligned(v), reachable_replies(v), expr_law(v,*e->Binary_1), expr_law(v,*e->Binary_2),
    ensures expr_law(v,e),
{
    reveal(expr_law);
    reveal(eval_all);
    reveal(call_window);
    reveal(place_of);
    assert forall |g:Scope,q:Scope,s:Store,t:Store|
        #[trigger] related_scopes(v,g,q) && #[trigger] related_stores(v,s,t)
        && (!live_name(v,g) || confined_expr(v.name,e)) implies
        results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),|a:Value| a!=Value::Table(v.private)) by {
        paired_binary(v,e,g,q,s,t);
    }
}

spec fn confined_steps(v:Views,g:Scope,es:Seq<(&'static str,Expr)>) -> bool {
    !live_name(v,g) || forall |i:int| 0<=i<es.len() ==> confined_expr(v.name,(#[trigger] es[i]).1)
}

proof fn apply_view(es:Seq<(&'static str,Expr)>,a:Value,g:Scope,x:Ctx,s:Store)
    ensures apply(es,a,g,x,s)==if es.len()==0 {Some((a,s))} else {
        match apply(es.drop_last(),a,g,x,s) {
            Some((b,t))=>combine(es.last().0@,b,es.last().1,g,x,t),None=>None,
        }
    },
{ reveal(apply); }

#[verifier::spinoff_prover]
proof fn paired_steps(v:Views,es:Seq<(&'static str,Expr)>,a:Value,g:Scope,q:Scope,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_scopes(v,g,q), related_stores(v,s,t), a!=Value::Table(v.private),
        confined_steps(v,g,es), forall |i:int| 0<=i<es.len() ==> expr_law(v,(#[trigger] es[i]).1),
    ensures results(v,apply(es,a,g,v.hidden,s),apply(es,a,q,v.packed,t),|w:Value| w!=Value::Table(v.private)),
    decreases es.len(),
{
    hide(eval);
    hide(combine);
    hide(apply);
    apply_view(es,a,g,v.hidden,s);
    apply_view(es,a,q,v.packed,t);
    if es.len()>0 {
        let prefix=es.drop_last();
        let last=es.last();
        assert(es[es.len()-1]==last);
        assert forall |i:int| 0<=i<prefix.len() implies expr_law(v,(#[trigger] prefix[i]).1)
            && (!live_name(v,g) || confined_expr(v.name,prefix[i].1)) by { assert(prefix[i]==es[i]); }
        paired_steps(v,prefix,a,g,q,s,t);
        if let Some((b,p))=apply(prefix,a,q,v.packed,t) {
            let (_,h)=apply(prefix,a,g,v.hidden,s).unwrap();
            paired_combine(v,last.0@,b,last.1,g,q,h,p);
        }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn chain_form(v:Views,e:Expr)
    requires e is Chain, aligned(v), reachable_replies(v), expr_law(v,*e->Chain_0),
        forall |i:int| 0<=i<e->Chain_1.len() ==> expr_law(v,(#[trigger] e->Chain_1@[i]).1),
    ensures expr_law(v,e),
{
    reveal(expr_law);
    reveal(eval_all);
    reveal(call_window);
    reveal(place_of);
    assert forall |g:Scope,q:Scope,s:Store,t:Store|
        #[trigger] related_scopes(v,g,q) && #[trigger] related_stores(v,s,t)
        && (!live_name(v,g) || confined_expr(v.name,e)) implies
        results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),|a:Value| a!=Value::Table(v.private)) by {
        let first=*e->Chain_0;
        evaluated(v,first,g,q,s,t);
        if let Some((a,p))=eval(first,q,v.packed,t) {
            let (_,h)=eval(first,g,v.hidden,s).unwrap();
            paired_steps(v,e->Chain_1@,a,g,q,h,p);
        }
        reveal(eval);
    }
}

} // verus!
