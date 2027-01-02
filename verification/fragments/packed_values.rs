//! Literal, parenthesis, closure, and positional rest forms.
use super::*;
use crate::bindings::strings;
use super::super::super::reply_frame::public_clock;

verus! {

pub(super) proof fn scalar_form(v:Views,e:Expr)
    requires aligned(v), e is Nil || e is Bool || e is Int || e is Float || e is Bytes,
    ensures expr_law(v,e),
{
    reveal(expr_law);
    reveal(eval);
    reveal(eval_all);
    reveal(call_window);
    reveal(place_of);
    assert forall |g:Scope,q:Scope,s:Store,t:Store|
        #[trigger] related_scopes(v,g,q) && #[trigger] related_stores(v,s,t) implies ({
        &&& results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),|a:Value| a!=Value::Table(v.private))
        &&& results(v,eval_all(e,g,v.hidden,s),eval_all(e,q,v.packed,t),|a:Seq<Value>| !a.contains(Value::Table(v.private)))
        &&& results(v,call_window(e,g,v.hidden,s),call_window(e,q,v.packed,t),|a:Seq<Value>| !a.contains(Value::Table(v.private)))
        &&& results(v,place_of(e,g,v.hidden,s),place_of(e,q,v.packed,t),|r:Ref| public_place(v,r))
    }) by {
        if e is Bytes {
            reveal(text);
            strings::same_name(&v.hidden.l,&v.packed.l,e->Bytes_0@);
        }
        if e is Float {
            match float_result(e->Float_0.to_bits_spec()) {
                Value::FloatImmediate(_) | Value::FloatBits(_) => {},
                _ => { assert(false); },
            }
        }
    }
}

pub(super) proof fn closure_form(v:Views,e:Expr)
    requires aligned(v), e is Function,
    ensures expr_law(v,e),
{
    reveal(expr_law);
    reveal(eval);
    reveal(eval_all);
    reveal(call_window);
    reveal(place_of);
    assert forall |g:Scope,q:Scope,s:Store,t:Store|
        #[trigger] related_scopes(v,g,q) && #[trigger] related_stores(v,s,t) implies ({
        &&& results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),|a:Value| a!=Value::Table(v.private))
        &&& results(v,eval_all(e,g,v.hidden,s),eval_all(e,q,v.packed,t),|a:Seq<Value>| !a.contains(Value::Table(v.private)))
        &&& results(v,call_window(e,g,v.hidden,s),call_window(e,q,v.packed,t),|a:Seq<Value>| !a.contains(Value::Table(v.private)))
        &&& results(v,place_of(e,g,v.hidden,s),place_of(e,q,v.packed,t),|r:Ref| public_place(v,r))
    }) by {
        reveal(store_heap);
        if t.id<usize::MAX { public_clock(v.private,store_heap(t),(t.id+1) as usize); }
        else { public_clock(v.private,store_heap(t),t.id); }
    }
}

pub(super) proof fn paren_form(v:Views,e:Expr)
    requires e is Paren, expr_law(v,*e->Paren_0),
    ensures expr_law(v,e),
{
    reveal(expr_law);
    reveal(eval);
    reveal(eval_all);
    reveal(call_window);
    reveal(place_of);
    assert forall |g:Scope,q:Scope,s:Store,t:Store|
        #[trigger] related_scopes(v,g,q) && #[trigger] related_stores(v,s,t) implies ({
        &&& (!live_name(v,g) || confined_expr(v.name,e)) ==>
            results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),|a:Value| a!=Value::Table(v.private))
        &&& results(v,eval_all(e,g,v.hidden,s),eval_all(e,q,v.packed,t),|a:Seq<Value>| !a.contains(Value::Table(v.private)))
        &&& results(v,call_window(e,g,v.hidden,s),call_window(e,q,v.packed,t),|a:Seq<Value>| !a.contains(Value::Table(v.private)))
        &&& results(v,place_of(e,g,v.hidden,s),place_of(e,q,v.packed,t),|r:Ref| public_place(v,r))
    }) by {
        if !live_name(v,g) || confined_expr(v.name,e) {
            assert(!live_name(v,g) || confined_expr(v.name,*e->Paren_0));
            assert(results(v,eval(*e->Paren_0,g,v.hidden,s),eval(*e->Paren_0,q,v.packed,t),|a:Value| a!=Value::Table(v.private)));
        }
    }
}

pub(super) proof fn rest_values(v:Views,g:Scope,q:Scope,s:Store,t:Store)
    requires aligned(v), related_scopes(v,g,q), related_stores(v,s,t),
    ensures extra_values(g,v.hidden.l,s)==Some(v.hidden.l.args@),
        extra_values(q,v.packed.l,t)==Some(v.hidden.l.args@),
        !v.hidden.l.args@.contains(Value::Table(v.private)),
{
    let h=v.hidden.l;
    let p=v.packed.l;
    let id=v.private;
    let n=Value::Text(p.n_token,1);
    bind::constructor::fresh_fields(&p,v.seed.0,v.seed.1,id);
    bind::constructor::fresh_refs(&p,v.seed.0,v.seed.1,id);
    private_packed_value(&p,v.seed.1,t.log,id,n);
    variadic::indexed_value_meaning(&p,n);
    assert forall |i:int| 0<=i<p.args.len() implies
        #[trigger] raw(t.log,Address{table:id,key:Value::Int((i+1) as i64)})==p.args@[i] by {
        let k=Value::Int((i+1) as i64);
        private_packed_value(&p,v.seed.1,t.log,id,k);
        variadic::indexed_value_meaning(&p,k);
    }
    variadic::packed_sequence(&p,t.log,id,p.args@);
    reveal(extra_values);
    reveal(hidden_args);
}

pub(super) proof fn rest_form(v:Views,e:Expr)
    requires aligned(v), e is Vararg,
    ensures expr_law(v,e),
{
    reveal(expr_law);
    reveal(eval);
    reveal(eval_all);
    reveal(call_window);
    reveal(place_of);
    assert forall |g:Scope,q:Scope,s:Store,t:Store|
        #[trigger] related_scopes(v,g,q) && #[trigger] related_stores(v,s,t) implies ({
        &&& results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),|a:Value| a!=Value::Table(v.private))
        &&& results(v,eval_all(e,g,v.hidden,s),eval_all(e,q,v.packed,t),|a:Seq<Value>| !a.contains(Value::Table(v.private)))
        &&& results(v,call_window(e,g,v.hidden,s),call_window(e,q,v.packed,t),|a:Seq<Value>| !a.contains(Value::Table(v.private)))
        &&& results(v,place_of(e,g,v.hidden,s),place_of(e,q,v.packed,t),|r:Ref| public_place(v,r))
    }) by {
        rest_values(v,g,q,s,t);
        if v.hidden.l.args.len()>0 { assert(v.hidden.l.args@.contains(v.hidden.l.args@[0])); }
    }
}

} // verus!
