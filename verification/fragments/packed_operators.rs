//! Arithmetic-free operator forms and framed native requests.
use super::*;
use super::calls::{eval_list,public_values};
use super::indices::{evaluated,paired_plain_request};
use super::super::super::reply_frame::{empty_operands,framed_answer,framed_length_decision,framed_raw_length,public_operands};
use crate::bindings::strings;

verus! {

proof fn paired_table_length(v:Views,table:usize,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_stores(v,s,t), table!=v.private,
    ensures length_handler(table,store_heap(s))==length_handler(table,store_heap(t)),
        raw_length_answer(table,store_heap(s))==raw_length_answer(table,store_heap(t)),
        raw_length_answer(table,store_heap(t)).is_some() ==> raw_length_answer(table,store_heap(t)).unwrap() is Int,
{
    let h=store_heap(t);
    let item=Value::Table(table);
    let len=seq![item,item];
    public_operands(v.private,len,h);
    assert(response(Request::Unary(52),len,h)==response(Request::Unary(52),len,h));
    framed_length_decision(v.private,table,h);
    let raw=seq![item];
    public_operands(v.private,raw,h);
    assert(response(Request::RawLength,raw,h)==response(Request::RawLength,raw,h));
    framed_raw_length(v.private,table,h);
}

#[verifier::spinoff_prover]
proof fn paired_unary(v:Views,op:Seq<char>,item:Value,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_stores(v,s,t), item!=Value::Table(v.private),
    ensures results(v,unary_action(op)(v.hidden,item,s),unary_action(op)(v.packed,item,t),|a:Value| a!=Value::Table(v.private)),
{
    reveal(unary_action);
    if let Some(value)=unary(op,item) { assert(value!=Value::Table(v.private)) by { reveal(unary); } }
    else if op=="#"@ && item is Table {
        paired_table_length(v,item->Table_0,s,t);
        if length_handler(item->Table_0,store_heap(s)) {
            paired_plain_request(v,Request::Unary(unary_code(op)),seq![item,item],s,t);
        }
    } else if op=="-"@ || op=="~"@ || op=="#"@ {
        paired_plain_request(v,Request::Unary(unary_code(op)),seq![item,item],s,t);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn unary_form(v:Views,e:Expr)
    requires e is Unary, aligned(v), reachable_replies(v), expr_law(v,*e->Unary_1),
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
        let inner=*e->Unary_1;
        evaluated(v,inner,g,q,s,t);
        if let Some((item,b))=eval(inner,q,v.packed,t) {
            let (_,a)=eval(inner,g,v.hidden,s).unwrap();
            paired_unary(v,e->Unary_0@,item,a,b);
        }
        reveal(eval);
    }
}

spec fn heap_pair_result(v:Views,before:Heap,h:Option<(Value,Heap)>,p:Option<(Value,Heap)>) -> bool {
    match p {
        None=>true,
        Some((value,next))=>{
            &&& value!=Value::Table(v.private) && v.private<next.id
            &&& inaccessible(v.private,Seq::empty(),next)
            &&& private_log(v.private,next.log)==private_log(v.private,before.log)
            &&& h==Some((value,public_heap(v.private,next)))
            &&& reply_shape(before,next)
            &&& reply_shape(public_heap(v.private,before),public_heap(v.private,next))
        },
    }
}

#[verifier::spinoff_prover]
proof fn paired_concat_pair(v:Views,a:Value,b:Value,h:Heap)
    requires aligned(v), reachable_replies(v), inaccessible(v.private,Seq::empty(),h), v.private<h.id,
        a!=Value::Table(v.private), b!=Value::Table(v.private),
    ensures heap_pair_result(v,h,concat_pair_result(v.hidden.l,a,b,public_heap(v.private,h)),
        concat_pair_result(v.packed.l,a,b,h)),
{
    reveal(concat_pair_result);
    if (a is Text || folding::model_number(a)) && (b is Text || folding::model_number(b)) {
        strings::same_joined(&v.hidden.l,&v.packed.l,a,b);
    } else {
        let r=Request::Concat;
        let args=seq![a,b];
        public_operands(v.private,args,h);
        assert(response(r,args,h)==response(r,args,h));
        framed_answer(v.private,r,args,h);
        reply_keeps_clock(v,r,args,h);
        if let Some((vs,next))=ask(r,args,h) {
            empty_operands(v.private,vs,next);
            assert(first_result(vs)!=Value::Table(v.private)) by {
                reveal(first_result);
                if vs.len()>0 { assert(vs.contains(vs[0])); }
            }
        }
        reveal(ask);
        reveal(response);
    }
    reveal(reply_shape);
}

#[verifier::spinoff_prover]
proof fn paired_concat_reduce(v:Views,vs:Seq<Value>,h:Heap)
    requires aligned(v), reachable_replies(v), inaccessible(v.private,Seq::empty(),h), v.private<h.id,
        !vs.contains(Value::Table(v.private)),
    ensures heap_pair_result(v,h,concat_reduce(v.hidden.l,vs,public_heap(v.private,h)),concat_reduce(v.packed.l,vs,h)),
    decreases vs.len(),
{
    reveal(concat_reduce);
    reveal(reply_shape);
    if vs.len()>0 {
        assert(vs.contains(vs[0]));
        if vs.len()>1 {
            let rest=vs.skip(1);
            assert(!rest.contains(Value::Table(v.private)));
            paired_concat_reduce(v,rest,h);
            if let Some((b,p))=concat_reduce(v.packed.l,rest,h) {paired_concat_pair(v,vs[0],b,p);}
        }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn paired_concat(v:Views,vs:Seq<Value>,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_stores(v,s,t), !vs.contains(Value::Table(v.private)),
    ensures results(v,concat_result(v.hidden,vs,s),concat_result(v.packed,vs,t),|value:Value| value!=Value::Table(v.private)),
{
    strings::same_result(&v.hidden.l,&v.packed.l,vs);
    if concat_needs_service(vs) {
        let h=store_heap(t);
        paired_concat_reduce(v,vs,h);
        if let Some((_,next))=concat_reduce(v.packed.l,vs,h) { related_reply(v,s,t,next); }
    }
    reveal(concat_result);
}

#[verifier::spinoff_prover]
proof fn concat_lists(v:Views,vs:Seq<Expr>,g:Scope,q:Scope,s:Store,t:Store)
    requires aligned(v), reachable_replies(v),
        results(v,evals(vs,g,v.hidden,s),evals(vs,q,v.packed,t),public_values(v)),
    ensures results(v,concatenate(vs,g,v.hidden,s),concatenate(vs,q,v.packed,t),|a:Value| a!=Value::Table(v.private)),
{
    if let Some((values,b))=evals(vs,q,v.packed,t) {
        let (_,a)=evals(vs,g,v.hidden,s).unwrap();
        paired_concat(v,values,a,b);
    }
    reveal(concatenate);
}

proof fn eval_concat(e:Expr,g:Scope,x:Ctx,s:Store)
    requires e is Concat,
    ensures eval(e,g,x,s)==concatenate(e->Concat_0@,g,x,s),
{ reveal(eval); }

#[verifier::spinoff_prover]
pub(super) proof fn concat_form(v:Views,e:Expr)
    requires e is Concat, aligned(v), reachable_replies(v),
        forall |i:int| 0<=i<e->Concat_0.len() ==> expr_law(v,#[trigger] e->Concat_0@[i]),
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
        eval_list(v,e->Concat_0@,g,q,s,t);
        concat_lists(v,e->Concat_0@,g,q,s,t);
        eval_concat(e,g,v.hidden,s);
        eval_concat(e,q,v.packed,t);
    }
}

} // verus!
