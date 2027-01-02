//! Sequencing public values and framing an ordinary call across identities.
use super::*;
use super::super::super::super::statement::opens;

verus! {

spec fn safe_values(v:Views,g:Scope,es:Seq<Expr>) -> bool {
    !live_name(v,g) || forall |i:int| 0<=i<es.len() ==> confined_expr(v.name,#[trigger] es[i])
}

proof fn extends_twice(a:Renaming,b:Renaming,c:Renaming)
    requires extends(a,b), extends(b,c),
    ensures extends(a,c),
{
    assert forall |i:Identity| #[trigger] a.dom().contains(i) implies c.dom().contains(i) && c[i]==a[i] by {
        assert(b.dom().contains(i) && b[i]==a[i]);
    }
}

proof fn append_values(old:Renaming,next:Renaming,h:Seq<Value>,p:Seq<Value>,a:Seq<Value>,b:Seq<Value>)
    requires extends(old,next), values_graph(old,h,p), values_graph(next,a,b),
    ensures values_graph(next,h+a,p+b),
{
    stable_values(old,next,h);
    let out=h+a;
    assert forall |i:int| 0<=i<out.len() implies names(next,#[trigger] out[i]) by {
        if i<h.len() { assert(out[i]==h[i]); } else { assert(out[i]==a[i-h.len()]); }
    }
    assert(rename_values(next,h+a) =~= p+b);
}

proof fn paired_singleton(r:Renaming,a:Value,b:Value)
    requires value_graph(r,a,b),
    ensures values_graph(r,seq![a],seq![b]),
{ assert(rename_values(r,seq![a]) =~= seq![b]); }

#[verifier::spinoff_prover]
proof fn lifted_eval_list(v:Views,r:Renaming,es:Seq<Expr>,g:Scope,q:Scope,s:Store,t:Store)
    requires related_scopes(v,g,q), lifted_stores(v,r,s,t), safe_values(v,g,es),
        forall |i:int| 0<=i<es.len() ==> lifted_expr(v,#[trigger] es[i]),
    ensures lifted_values(v,r,evals(es,g,v.hidden,s),evals(es,q,v.packed,t)),
    decreases es.len(),
{
    reveal(evals);
    if es.len()==0 {
        assert(extends(r,r));
        assert(rename_values(r,Seq::<Value>::empty()) =~= Seq::<Value>::empty());
    } else {
        let prefix=es.drop_last();
        let e=es.last();
        assert(es[es.len()-1]==e);
        assert forall |i:int| 0<=i<prefix.len() implies lifted_expr(v,#[trigger] prefix[i])
            && (!live_name(v,g) || confined_expr(v.name,prefix[i])) by { assert(prefix[i]==es[i]); }
        lifted_eval_list(v,r,prefix,g,q,s,t);
        if let Some((hs,a))=evals(prefix,g,v.hidden,s) {
            let (ps,b)=evals(prefix,q,v.packed,t).unwrap();
            let m=choose |m:Renaming| extends(r,m) && #[trigger] injective(m) && lifted_stores(v,m,a,b) && values_graph(m,hs,ps);
            assert(lifted_expr(v,e));
            assert(lifted_observations(v,m,e,g,q,a,b));
            if let Some((x,c))=eval(e,g,v.hidden,a) {
                let (y,d)=eval(e,q,v.packed,b).unwrap();
                let n=choose |n:Renaming| extends(m,n) && #[trigger] injective(n) && lifted_stores(v,n,c,d) && value_graph(n,x,y);
                extends_twice(r,m,n);
                paired_singleton(n,x,y);
                append_values(m,n,hs,ps,seq![x],seq![y]);
                assert(hs.push(x) =~= hs+seq![x]);
                assert(ps.push(y) =~= ps+seq![y]);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lifted_args(v:Views,r:Renaming,es:Seq<Expr>,g:Scope,q:Scope,s:Store,t:Store)
    requires related_scopes(v,g,q), lifted_stores(v,r,s,t), safe_values(v,g,es),
        forall |i:int| 0<=i<es.len() ==> lifted_expr(v,#[trigger] es[i]),
    ensures lifted_values(v,r,argument_values(es,g,v.hidden,s),argument_values(es,q,v.packed,t)),
{
    reveal(argument_values);
    if es.len()>0 && opens(es.last()) {
        let prefix=es.drop_last();
        let e=es.last();
        assert(es[es.len()-1]==e);
        assert forall |i:int| 0<=i<prefix.len() implies lifted_expr(v,#[trigger] prefix[i])
            && (!live_name(v,g) || confined_expr(v.name,prefix[i])) by { assert(prefix[i]==es[i]); }
        lifted_eval_list(v,r,prefix,g,q,s,t);
        if let Some((hs,a))=evals(prefix,g,v.hidden,s) {
            let (ps,b)=evals(prefix,q,v.packed,t).unwrap();
            let m=choose |m:Renaming| extends(r,m) && #[trigger] injective(m) && lifted_stores(v,m,a,b) && values_graph(m,hs,ps);
            assert(lifted_expr(v,e));
            assert(lifted_observations(v,m,e,g,q,a,b));
            if let Some((tail,c))=eval_all(e,g,v.hidden,a) {
                let (other,d)=eval_all(e,q,v.packed,b).unwrap();
                let n=choose |n:Renaming| extends(m,n) && #[trigger] injective(n) && lifted_stores(v,n,c,d) && values_graph(n,tail,other);
                extends_twice(r,m,n);
                append_values(m,n,hs,ps,tail,other);
            }
        }
    } else { lifted_eval_list(v,r,es,g,q,s,t); }
}

#[verifier::spinoff_prover]
proof fn lift_window(v:Views,r:Renaming,e:Expr,g:Scope,q:Scope,s:Store,t:Store)
    requires e is Call, related_scopes(v,g,q), lifted_stores(v,r,s,t),
        !live_name(v,g) || confined_expr(v.name,e), lifted_expr(v,*e->Call_0),
        forall |i:int| 0<=i<e->Call_1.len() ==> lifted_expr(v,#[trigger] e->Call_1@[i]),
    ensures lifted_values(v,r,call_window(e,g,v.hidden,s),call_window(e,q,v.packed,t)),
        call_window(e,g,v.hidden,s).is_some() ==> call_window(e,g,v.hidden,s).unwrap().0.len()>0,
{
    let f=*e->Call_0;
    let es=e->Call_1;
    if live_name(v,g) { super::super::super::super::vararg_scan::confined_call_args(v.name,e); }
    assert(lifted_observations(v,r,f,g,q,s,t));
    if let Some((a,h))=eval(f,g,v.hidden,s) {
        let (b,p)=eval(f,q,v.packed,t).unwrap();
        let m=choose |m:Renaming| extends(r,m) && #[trigger] injective(m) && lifted_stores(v,m,h,p) && value_graph(m,a,b);
        lifted_args(v,m,es@,g,q,h,p);
        if let Some((args,c))=argument_values(es@,g,v.hidden,h) {
            let (other,d)=argument_values(es@,q,v.packed,p).unwrap();
            let n=choose |n:Renaming| extends(m,n) && #[trigger] injective(n) && lifted_stores(v,n,c,d) && values_graph(n,args,other);
            paired_singleton(m,a,b);
            extends_twice(r,m,n);
            append_values(m,n,seq![a],seq![b],args,other);
        }
    }
    reveal(call_window);
}

spec fn call_reply(r:Request,x:Ctx,args:Seq<Value>,s:Store) -> Option<(Seq<Value>,Store)> {
    if crate::bindings::calls::external(&x.l,args[0]) && crate::bindings::capture::detached(&x.l,0) {
        match ask(r,args,store_heap(s)) {
            Some((vs,h))=>Some((vs,Store{outside:h.outside,log:h.log,id:h.id,..s})),
            None=>None,
        }
    } else {None}
}

pub(super) closed spec fn aligned_calls(v:Views) -> bool {
    &&& v.hidden.l.bodies.len()==v.packed.l.bodies.len()
    &&& crate::bindings::capture::detached(&v.hidden.l,0)==crate::bindings::capture::detached(&v.packed.l,0)
}

pub(super) closed spec fn call_replies(v:Views) -> bool {
    forall |r:Renaming,req:Request,args:Seq<Value>,h:Heap,p:Heap|
        (req is Call || req is CallAll) && related_heap(r,h,p,v.private) && names_values(r,args) ==>
        #[trigger] renamed_replies(r,req,args,h,p,v.private)
}

#[verifier::spinoff_prover]
proof fn lift_reply(v:Views,r:Renaming,req:Request,args:Seq<Value>,other:Seq<Value>,s:Store,t:Store)
    requires aligned_calls(v), call_replies(v), req is Call || req is CallAll,
        lifted_stores(v,r,s,t), args.len()>0, values_graph(r,args,other),
    ensures lifted_values(v,r,call_reply(req,v.hidden,args,s),call_reply(req,v.packed,other,t)),
{
    let f=args[0];
    assert(other[0]==rename(r,f));
    preserves_external(r,v.hidden.l,v.packed.l,f);
    let h=store_heap(s);
    let p=store_heap(t);
    if crate::bindings::calls::external(&v.hidden.l,f) && crate::bindings::capture::detached(&v.hidden.l,0) {
        assert(renamed_replies(r,req,args,h,p,v.private));
        paired_answer(r,req,args,h,p,v.private);
        assert(rename_request(r,req)==req);
        if let Some((vs,a))=ask(req,args,h) {
            let (ws,b)=ask(req,other,p).unwrap();
            let n=choose |n:Renaming| extends(r,n) && names_values(n,vs) && #[trigger] related_heap(n,a,b,v.private)
                && ws==rename_values(n,vs) && private_log(v.private,p.log)==private_log(v.private,b.log);
            let s1=Store{outside:a.outside,log:a.log,id:a.id,..s};
            let t1=Store{outside:b.outside,log:b.log,id:b.id,..t};
            assert(store_heap(s1)==a && store_heap(t1)==b) by { reveal(store_heap); }
            keep_frame(v,r,n,s,t,s1,t1);
        }
    }
}

proof fn first_value(r:Renaming,a:Seq<Value>,b:Seq<Value>)
    requires values_graph(r,a,b),
    ensures value_graph(r,first_result(a),first_result(b)),
{
    reveal(first_result);
    if a.len()==0 { rename_nil(r); }
    else { assert(b[0]==rename(r,a[0])); }
}

#[verifier::spinoff_prover]
proof fn lifted_call_results(v:Views,r:Renaming,e:Expr,g:Scope,q:Scope,s:Store,t:Store)
    requires e is Call, aligned_calls(v), call_replies(v),
        lifted_values(v,r,call_window(e,g,v.hidden,s),call_window(e,q,v.packed,t)),
        call_window(e,g,v.hidden,s).is_some() ==> call_window(e,g,v.hidden,s).unwrap().0.len()>0,
    ensures lifted_value(v,r,eval(e,g,v.hidden,s),eval(e,q,v.packed,t)),
        lifted_values(v,r,eval_all(e,g,v.hidden,s),eval_all(e,q,v.packed,t)),
{
    let h=call_window(e,g,v.hidden,s);
    let p=call_window(e,q,v.packed,t);
    if let Some((args,a))=h {
        let (other,b)=p.unwrap();
        let m=choose |m:Renaming| extends(r,m) && #[trigger] injective(m) && lifted_stores(v,m,a,b) && values_graph(m,args,other);
        lift_reply(v,m,Request::Call(1),args,other,a,b);
        lift_reply(v,m,Request::CallAll,args,other,a,b);
        if let Some((vs,c))=call_reply(Request::Call(1),v.hidden,args,a) {
            let (ws,d)=call_reply(Request::Call(1),v.packed,other,b).unwrap();
            let n=choose |n:Renaming| extends(m,n) && #[trigger] injective(n) && lifted_stores(v,n,c,d) && values_graph(n,vs,ws);
            extends_twice(r,m,n);
            first_value(n,vs,ws);
        }
        if let Some((vs,c))=call_reply(Request::CallAll,v.hidden,args,a) {
            let (ws,d)=call_reply(Request::CallAll,v.packed,other,b).unwrap();
            let n=choose |n:Renaming| extends(m,n) && #[trigger] injective(n) && lifted_stores(v,n,c,d) && values_graph(n,vs,ws);
            extends_twice(r,m,n);
        }
    }
    reveal(eval);
    reveal(eval_all);
    reveal(requested);
    reveal(store_heap);
    reveal(first_result);
}

#[verifier::spinoff_prover]
pub(super) proof fn lifted_call(v:Views,e:Expr)
    requires e is Call, aligned_calls(v), call_replies(v), lifted_expr(v,*e->Call_0),
        forall |i:int| 0<=i<e->Call_1.len() ==> lifted_expr(v,#[trigger] e->Call_1@[i]),
    ensures lifted_expr(v,e),
{
    reveal(place_of);
    assert forall |r:Renaming,g:Scope,q:Scope,s:Store,t:Store|
        #[trigger] related_scopes(v,g,q) && #[trigger] lifted_stores(v,r,s,t) implies
        lifted_observations(v,r,e,g,q,s,t) by {
        if !live_name(v,g) || confined_expr(v.name,e) {
            lift_window(v,r,e,g,q,s,t);
            lifted_call_results(v,r,e,g,q,s,t);
        }
    }
}

} // verus!
