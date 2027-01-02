//! Framed ordinary calls with fixed and open argument windows.
use super::*;
use super::super::super::reply_frame::{empty_operands,framed_answer,public_operands};
use super::indices::{evaluated,read_public_ref};
use crate::bindings::strings;

verus! {

pub(super) open spec fn public_values(v:Views) -> spec_fn(Seq<Value>)->bool {
    |vs:Seq<Value>| !vs.contains(Value::Table(v.private))
}

pub(super) open spec fn safe_list(v:Views,g:Scope,es:Seq<Expr>) -> bool {
    !live_name(v,g) || forall |i:int| 0<=i<es.len() ==> confined_expr(v.name,#[trigger] es[i])
}

pub(super) proof fn safe_prefix(v:Views,g:Scope,es:Seq<Expr>)
    requires es.len()>0, safe_list(v,g,es),
    ensures safe_list(v,g,es.drop_last()), !live_name(v,g) || confined_expr(v.name,es.last()),
{
    if live_name(v,g) {
        let prefix=es.drop_last();
        assert forall |i:int| 0<=i<prefix.len() implies confined_expr(v.name,#[trigger] prefix[i]) by {
            assert(es[i]==prefix[i]);
        }
        assert(es[es.len()-1]==es.last());
    }
}

pub(super) proof fn eval_list(v:Views,es:Seq<Expr>,g:Scope,q:Scope,s:Store,t:Store)
    requires related_scopes(v,g,q), related_stores(v,s,t), safe_list(v,g,es),
        forall |i:int| 0<=i<es.len() ==> expr_law(v,#[trigger] es[i]),
    ensures results(v,evals(es,g,v.hidden,s),evals(es,q,v.packed,t),public_values(v)),
    decreases es.len(),
{
    reveal(evals);
    if es.len()>0 {
        let prefix=es.drop_last();
        let last=es.last();
        safe_prefix(v,g,es);
        assert(es[es.len()-1]==last);
        assert forall |i:int| 0<=i<prefix.len() implies expr_law(v,#[trigger] prefix[i]) by {assert(prefix[i]==es[i]);}
        eval_list(v,prefix,g,q,s,t);
        if let Some((vs,sp))=evals(prefix,q,v.packed,t) {
            let (_,sh)=evals(prefix,g,v.hidden,s).unwrap();
            assert(related_stores(v,sh,sp));
            assert(expr_law(v,last));
            if let Some((value,_))=eval(last,q,v.packed,sp) {
                assert(!vs.push(value).contains(Value::Table(v.private)));
            }
        }
    }
}

pub(super) proof fn arg_list(v:Views,es:Seq<Expr>,g:Scope,q:Scope,s:Store,t:Store)
    requires related_scopes(v,g,q), related_stores(v,s,t), safe_list(v,g,es),
        forall |i:int| 0<=i<es.len() ==> expr_law(v,#[trigger] es[i]),
    ensures results(v,argument_values(es,g,v.hidden,s),argument_values(es,q,v.packed,t),public_values(v)),
{
    reveal(argument_values);
    if es.len()>0 && super::super::super::statement::opens(es.last()) {
        let prefix=es.drop_last();
        let last=es.last();
        safe_prefix(v,g,es);
        assert(es[es.len()-1]==last);
        assert forall |i:int| 0<=i<prefix.len() implies expr_law(v,#[trigger] prefix[i]) by {assert(prefix[i]==es[i]);}
        eval_list(v,prefix,g,q,s,t);
        if let Some((head,sp))=evals(prefix,q,v.packed,t) {
            let (_,sh)=evals(prefix,g,v.hidden,s).unwrap();
            assert(related_stores(v,sh,sp));
            assert(expr_law(v,last));
            if let Some((tail,_))=eval_all(last,q,v.packed,sp) {
                assert(!(head+tail).contains(Value::Table(v.private)));
            }
        }
    } else { eval_list(v,es,g,q,s,t); }
}

pub(super) open spec fn call_answer(r:Request,x:Ctx,args:Seq<Value>,s:Store) -> Option<(Seq<Value>,Store)> {
    match ask(r,args,store_heap(s)) {
        Some((vs,h))=>Some((vs,reply_store(s,h))),
        None=>None,
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn paired_call_answer(v:Views,r:Request,args:Seq<Value>,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_stores(v,s,t), !args.contains(Value::Table(v.private)),
    ensures results(v,call_answer(r,v.hidden,args,s),call_answer(r,v.packed,args,t),public_values(v)),
{
    let h=store_heap(t);
    public_operands(v.private,args,h);
    assert(response(r,args,h)==response(r,args,h));
    framed_answer(v.private,r,args,h);
    reply_keeps_clock(v,r,args,h);
    if let Some((vs,next))=ask(r,args,h) {
        let public=public_heap(v.private,next);
        assert(reply_shape(h,next) && reply_shape(store_heap(s),public)) by {reveal(ask); reveal(response);}
        empty_operands(v.private,vs,next);
        related_reply(v,s,t,next);
    }
}

spec fn with_prefix(prefix:Seq<Value>,out:Option<(Seq<Value>,Store)>) -> Option<(Seq<Value>,Store)> {
    match out { Some((vs,s))=>Some((prefix+vs,s)),None=>None }
}

proof fn prepend_public(v:Views,prefix:Seq<Value>,h:Option<(Seq<Value>,Store)>,p:Option<(Seq<Value>,Store)>)
    requires !prefix.contains(Value::Table(v.private)), results(v,h,p,public_values(v)),
    ensures results(v,with_prefix(prefix,h),with_prefix(prefix,p),public_values(v)),
{
    if let Some((vs,_))=p { assert(!(prefix+vs).contains(Value::Table(v.private))); }
}

#[verifier::spinoff_prover]
proof fn call_windows(v:Views,e:Expr,g:Scope,q:Scope,s:Store,t:Store)
    requires e is Call, expr_law(v,*e->Call_0), aligned(v), related_scopes(v,g,q), related_stores(v,s,t),
        !live_name(v,g) || confined_expr(v.name,e),
        forall |i:int| 0<=i<e->Call_1.len() ==> expr_law(v,#[trigger] e->Call_1@[i]),
    ensures results(v,call_window(e,g,v.hidden,s),call_window(e,q,v.packed,t),public_values(v)),
{
    let func=*e->Call_0;
    let args=e->Call_1;
    if live_name(v,g) { super::super::super::vararg_scan::confined_call_args(v.name,e); }
    evaluated(v,func,g,q,s,t);
    if let Some((f,sp))=eval(func,q,v.packed,t) {
        let (_,sh)=eval(func,g,v.hidden,s).unwrap();
        assert(safe_list(v,g,args@));
        arg_list(v,args@,g,q,sh,sp);
        prepend_public(v,seq![f],argument_values(args@,g,v.hidden,sh),argument_values(args@,q,v.packed,sp));
    }
    reveal(call_window);
}

spec fn find_method(x:Ctx,spelling:Seq<char>,obj:Value,s:Store) -> Option<(Value,Store)> {
    match field(obj,text(x.l,vstd::utf8::encode_utf8(spelling))) {
        Some(r)=>read_ref(x,r,s),None=>None,
    }
}

#[verifier::spinoff_prover]
proof fn method_lookup(v:Views,obj:Value,name:Seq<char>,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_stores(v,s,t), obj!=Value::Table(v.private),
    ensures results(v,find_method(v.hidden,name,obj,s),find_method(v.packed,name,obj,t),|a:Value| a!=Value::Table(v.private)),
{
    let spelling=vstd::utf8::encode_utf8(name);
    let k=text(v.hidden.l,spelling);
    assert(k==text(v.packed.l,spelling) && k is Text) by {
        reveal(text);
        strings::same_name(&v.hidden.l,&v.packed.l,spelling);
    }
    reveal(field);
    if let Some(r)=field(obj,k) {
        assert(is_index(r)) by { reveal(is_index); }
        read_public_ref(v,r,s,t);
    }
}

proof fn unfold_method(v:Views,e:Expr,g:Scope,x:Ctx,s:Store)
    requires e is Method,
    ensures call_window(e,g,x,s)==match eval(*e->Method_0,g,x,s) {
        Some((obj,a))=>match find_method(x,e->Method_1@,obj,a) {
            Some((f,b))=>with_prefix(seq![f,obj],argument_values(e->Method_2@,g,x,b)),None=>None,
        },
        None=>None,
    },
{ reveal(call_window); }

#[verifier::spinoff_prover]
proof fn method_windows(v:Views,e:Expr,g:Scope,q:Scope,s:Store,t:Store)
    requires e is Method, expr_law(v,*e->Method_0), aligned(v), reachable_replies(v),
        related_scopes(v,g,q), related_stores(v,s,t), !live_name(v,g) || confined_expr(v.name,e),
        forall |i:int| 0<=i<e->Method_2.len() ==> expr_law(v,#[trigger] e->Method_2@[i]),
    ensures results(v,call_window(e,g,v.hidden,s),call_window(e,q,v.packed,t),public_values(v)),
{
    hide(eval);
    hide(call_window);
    hide(argument_values);
    let recv=*e->Method_0;
    let args=e->Method_2;
    let name=e->Method_1@;
    if live_name(v,g) { super::super::super::vararg_scan::confined_method_args(v.name,e); }
    unfold_method(v,e,g,v.hidden,s);
    unfold_method(v,e,q,v.packed,t);
    evaluated(v,recv,g,q,s,t);
    if let Some((obj,b))=eval(recv,q,v.packed,t) {
        let (_,a)=eval(recv,g,v.hidden,s).unwrap();
        method_lookup(v,obj,name,a,b);
        if let Some((f,d))=find_method(v.packed,name,obj,b) {
            let (_,c)=find_method(v.hidden,name,obj,a).unwrap();
            arg_list(v,args@,g,q,c,d);
            prepend_public(v,seq![f,obj],argument_values(args@,g,v.hidden,c),argument_values(args@,q,v.packed,d));
        }
    }
}

#[verifier::spinoff_prover]
proof fn finish_call(v:Views,e:Expr,g:Scope,q:Scope,s:Store,t:Store)
    requires e is Call || e is Method, aligned(v), reachable_replies(v),
        results(v,call_window(e,g,v.hidden,s),call_window(e,q,v.packed,t),public_values(v)),
    ensures results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),|a:Value| a!=Value::Table(v.private)),
        results(v,eval_all(e,g,v.hidden,s),eval_all(e,q,v.packed,t),public_values(v)),
{
    if let Some((args,sp))=call_window(e,q,v.packed,t) {
        let (_,sh)=call_window(e,g,v.hidden,s).unwrap();
        paired_call_answer(v,Request::Call(1),args,sh,sp);
        paired_call_answer(v,Request::CallAll,args,sh,sp);
        if let Some((vs,_))=call_answer(Request::Call(1),v.packed,args,sp) {
            if vs.len()>0 { assert(vs.contains(vs[0])); }
        }
    }
    reveal(eval);
    reveal(eval_all);
    reveal(requested);
    reveal(request_value);
    reveal(value_reply);
}

#[verifier::spinoff_prover]
pub(super) proof fn call_form(v:Views,e:Expr)
    requires e is Call, aligned(v), reachable_replies(v), expr_law(v,*e->Call_0),
        forall |i:int| 0<=i<e->Call_1.len() ==> expr_law(v,#[trigger] e->Call_1@[i]),
    ensures expr_law(v,e),
{
    reveal(expr_law);
    reveal(place_of);
    assert forall |g:Scope,q:Scope,s:Store,t:Store|
        #[trigger] related_scopes(v,g,q) && #[trigger] related_stores(v,s,t)
        && (!live_name(v,g) || confined_expr(v.name,e)) implies ({
        &&& results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),|a:Value| a!=Value::Table(v.private))
        &&& results(v,eval_all(e,g,v.hidden,s),eval_all(e,q,v.packed,t),public_values(v))
        &&& results(v,call_window(e,g,v.hidden,s),call_window(e,q,v.packed,t),public_values(v))
    }) by {
        call_windows(v,e,g,q,s,t);
        finish_call(v,e,g,q,s,t);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn method_form(v:Views,e:Expr)
    requires e is Method, aligned(v), reachable_replies(v), expr_law(v,*e->Method_0),
        forall |i:int| 0<=i<e->Method_2.len() ==> expr_law(v,#[trigger] e->Method_2@[i]),
    ensures expr_law(v,e),
{
    reveal(expr_law);
    reveal(place_of);
    assert forall |g:Scope,q:Scope,s:Store,t:Store|
        #[trigger] related_scopes(v,g,q) && #[trigger] related_stores(v,s,t)
        && (!live_name(v,g) || confined_expr(v.name,e)) implies ({
        &&& results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),|a:Value| a!=Value::Table(v.private))
        &&& results(v,eval_all(e,g,v.hidden,s),eval_all(e,q,v.packed,t),public_values(v))
        &&& results(v,call_window(e,g,v.hidden,s),call_window(e,q,v.packed,t),public_values(v))
    }) by {
        method_windows(v,e,g,q,s,t);
        finish_call(v,e,g,q,s,t);
    }
}

} // verus!
