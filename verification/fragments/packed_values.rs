//! Literal, parenthesis, closure, and positional rest forms.
use super::*;
use crate::bindings::strings;
use super::super::super::reply_frame::{public_clock,public_log_entry,public_open_slots,public_with_open};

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

#[verifier::spinoff_prover]
proof fn paired_opened(v:Views,s:Store,t:Store,i:int)
    requires aligned(v), related_stores(v,s,t), 0<=i<v.hidden.l.descriptors.len(),
    ensures ({let h=Store{log:crate::bindings::capture::opened_child(&v.hidden.l,s.log,i),..s};
        let p=Store{log:crate::bindings::capture::opened_child(&v.packed.l,t.log,i),..t};
        let ns=crate::bindings::capture::open_slots(h.log);
        &&& ns==crate::bindings::capture::open_slots(p.log)
        &&& crate::bindings::capture::open_below(p.log,p.locals.len() as int) ==> related_stores(v,h,p)
    }),
{
    use crate::bindings::capture;
    let x=&v.hidden.l;
    let y=&v.packed.l;
    let prior=store_heap(t);
    public_open_slots(v.private,prior);
    protected_slot_closed(v,s,t);
    let slots=capture::open_slots(t.log);
    let refs=capture::captured(x,x.descriptors@[i]@);
    capture::captured_hidden(x,y,x.descriptors@[i]@);
    let inside=refs.to_set().filter(|j:usize| j<x.regs.len());
    let added=inside.map(|j:usize| j as int);
    let open=slots.union(added);
    capture::opened_child_view(x,s.log,i);
    capture::opened_child_view(y,t.log,i);
    capture::opened_child_cells(x,s.log,i);
    capture::opened_child_cells(y,t.log,i);
    let h=Store{log:capture::opened_child(x,s.log,i),..s};
    let p=Store{log:capture::opened_child(y,t.log,i),..t};
    assert(capture::open_slots(h.log)==capture::open_slots(p.log));
    if capture::open_below(p.log,p.locals.len() as int) && !added.subset_of(slots) {
        let event=Entry::OpenCells(Ghost(open));
        public_log_entry(v.private,prior,event);
        super::super::super::reply_frame::public_outside(v.private,prior);
        public_clock(v.private,prior,t.id);
        capture::published(open,h.locals);
        capture::published(open,p.locals);
        assert(!added.contains(v.slot as int)) by {
            if added.contains(v.slot as int) {
                let j=choose |j:usize| #[trigger] inside.contains(j) && j as int==v.slot;
                assert(refs.contains(j));
            }
        }
        reveal(store_heap);
        assert forall |j:int| #[trigger] open.contains(j) implies h.locals[j]==p.locals[j] by {}
        let values=store_heap(p).open;
        assert(store_heap(h).open =~= values);
        if values.values().contains(Value::Table(v.private)) {
            let j=choose |j:int| values.dom().contains(j) && values[j]==Value::Table(v.private);
            assert(s.locals.contains(s.locals[j]));
        }
        let written=Heap{log:p.log,..prior};
        public_with_open(v.private,written,values);
        assert(store_heap(p)==(Heap{open:values,..written}));
        assert(public_heap(v.private,written)==(Heap{log:h.log,..prior}));
        assert(store_heap(h)==(Heap{open:values,log:h.log,..prior}));
        assert(store_heap(h)==public_heap(v.private,store_heap(p)));
        assert(inaccessible(v.private,Seq::empty(),store_heap(p)));
        assert(capture::open_below(h.log,h.locals.len() as int));
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn paired_closure(v:Views,s:Store,t:Store)
    requires aligned(v), related_stores(v,s,t),
    ensures results(v,child_prototype::make_source_closure(v.hidden,s),child_prototype::make_source_closure(v.packed,t),
        |value:Value| value is Closure && value!=Value::Table(v.private)),
{
    related_clock(v,s,t);
    let i=child_prototype::child_index(v.packed,t.id);
    let h=Store{log:child_prototype::source_closure_log(v.hidden,s.id,s.log),..s};
    let p=Store{log:child_prototype::source_closure_log(v.packed,t.id,t.log),..t};
    if child_prototype::make_source_closure(v.packed,t).is_some() {
        if i<v.packed.l.descriptors.len() { paired_opened(v,s,t,i as int); }
        public_clock(v.private,store_heap(p),(p.id+1) as usize);
        reveal(store_heap);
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
        paired_closure(v,s,t);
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
