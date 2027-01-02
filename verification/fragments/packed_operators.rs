//! Arithmetic-free operator forms and framed native requests.
use super::*;
use super::calls::{eval_list,public_values};
use super::indices::{evaluated,paired_plain_request};
use super::super::super::reply_frame::{framed_length_decision,framed_raw_length,public_operands};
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
        if let Some((item,a))=eval(inner,g,v.hidden,s) {
            let (_,b)=eval(inner,q,v.packed,t).unwrap();
            paired_unary(v,e->Unary_0@,item,a,b);
        }
        reveal(eval);
    }
}

spec fn concat_pair(x:Ctx,a:Value,b:Value,s:Store) -> Option<(Value,Store)> {
    match concat_pair_result(x.l,a,b,store_heap(s)) {
        Some((v,h))=>Some((v,Store{outside:h.outside,log:h.log,id:h.id,..s})),None=>None,
    }
}

spec fn concat_tail(x:Ctx,vs:Seq<Value>,s:Store) -> Option<(Value,Store)> {
    match concat_reduce(x.l,vs,store_heap(s)) {
        Some((v,h))=>Some((v,Store{outside:h.outside,log:h.log,id:h.id,..s})),None=>None,
    }
}

#[verifier::spinoff_prover]
proof fn paired_concat_pair(v:Views,a:Value,b:Value,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_stores(v,s,t),
        a!=Value::Table(v.private), b!=Value::Table(v.private),
    ensures results(v,concat_pair(v.hidden,a,b,s),concat_pair(v.packed,a,b,t),|value:Value| value!=Value::Table(v.private)),
{
    reveal(concat_pair_result);
    if (a is Text || folding::model_number(a)) && (b is Text || folding::model_number(b)) {
        strings::same_joined(&v.hidden.l,&v.packed.l,a,b);
    } else {
        paired_plain_request(v,Request::Concat,seq![a,b],s,t);
        reveal(request_value);
    }
    reveal(store_heap);
}

proof fn concat_unfold(x:Ctx,vs:Seq<Value>,s:Store)
    ensures concat_tail(x,vs,s)==if vs.len()==0 {None} else if vs.len()==1 {Some((vs[0],s))} else {
        match concat_tail(x,vs.skip(1),s) { Some((b,t))=>concat_pair(x,vs[0],b,t),None=>None }
    },
{ reveal(concat_reduce); reveal(store_heap); }

#[verifier::spinoff_prover]
proof fn paired_concat_reduce(v:Views,vs:Seq<Value>,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_stores(v,s,t), !vs.contains(Value::Table(v.private)),
    ensures results(v,concat_tail(v.hidden,vs,s),concat_tail(v.packed,vs,t),|value:Value| value!=Value::Table(v.private)),
    decreases vs.len(),
{
    concat_unfold(v.hidden,vs,s);
    concat_unfold(v.packed,vs,t);
    if vs.len()>0 {
        assert(vs.contains(vs[0]));
        if vs.len()>1 {
            let rest=vs.skip(1);
            assert(!rest.contains(Value::Table(v.private)));
            paired_concat_reduce(v,rest,s,t);
            if let Some((b,a))=concat_tail(v.hidden,rest,s) {
                let (_,p)=concat_tail(v.packed,rest,t).unwrap();
                paired_concat_pair(v,vs[0],b,a,p);
            }
        }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn paired_concat(v:Views,vs:Seq<Value>,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_stores(v,s,t), !vs.contains(Value::Table(v.private)),
    ensures results(v,concat_result(v.hidden,vs,s),concat_result(v.packed,vs,t),|value:Value| value!=Value::Table(v.private)),
{
    strings::same_result(&v.hidden.l,&v.packed.l,vs);
    if concat_needs_service(vs) { paired_concat_reduce(v,vs,s,t); }
    reveal(concat_result);
    reveal(store_heap);
}

#[verifier::spinoff_prover]
proof fn concat_lists(v:Views,vs:Seq<Expr>,g:Scope,q:Scope,s:Store,t:Store)
    requires aligned(v), reachable_replies(v),
        results(v,evals(vs,g,v.hidden,s),evals(vs,q,v.packed,t),public_values(v)),
    ensures results(v,concatenate(vs,g,v.hidden,s),concatenate(vs,q,v.packed,t),|a:Value| a!=Value::Table(v.private)),
{
    if let Some((values,a))=evals(vs,g,v.hidden,s) {
        let (_,b)=evals(vs,q,v.packed,t).unwrap();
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
