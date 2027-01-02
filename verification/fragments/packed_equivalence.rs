//! Local form laws for packed/hidden varargs in aligned logical coordinates.
use super::*;
use super::super::vararg_scan::{confined_expr, confined_target};

#[path = "packed_values.rs"]
mod values;

verus! {

struct Views {
    name: Seq<char>, slot: usize, private: usize, seed: Snapshot,
    hidden: Ctx, packed: Ctx,
}

spec fn aligned(v:Views) -> bool {
    let h=v.hidden;
    let p=v.packed;
    &&& v.name.len()>0
    &&& h.l.hidden && !p.l.hidden && h.l.fixed==v.slot && p.l.fixed==v.slot
    &&& v.slot<h.l.regs.len() && v.slot<p.l.regs.len()
    &&& h.l.args@==p.l.args@ && h.l.args.len()<=1073741823
    &&& h.l.n_token==p.l.n_token && h.l.strings@==p.l.strings@
    &&& h.child_at==p.child_at
    &&& bind::constructor::fresh(&p.l,v.seed.0,v.seed.1,v.private)
}

spec fn related_scopes(v:Views,h:Scope,p:Scope) -> bool {
    &&& h.locals==p.locals && h.fixed==v.slot && p.fixed==v.slot
    &&& h.flags==1 && p.flags==2 && h.vararg==Some(v.name) && p.vararg.is_none()
}

spec fn live_name(v:Views,g:Scope) -> bool {slot(v.name,g)==Some(v.slot)}

spec fn related_locals(v:Views,h:Seq<Value>,p:Seq<Value>) -> bool {
    &&& v.slot<h.len()==p.len()
    &&& h[v.slot as int]==Value::Nil && p[v.slot as int]==Value::Table(v.private)
    &&& h==p.update(v.slot as int,Value::Nil) && !h.contains(Value::Table(v.private))
}

// Stores here use one logical identity space. This slice does not equate
// physical allocation counters at hidden and packed runtime entry.
spec fn related_stores(v:Views,h:Store,p:Store) -> bool {
    &&& related_locals(v,h.locals,p.locals)
    &&& v.private<p.id && store_heap(h)==public_heap(v.private,store_heap(p))
    &&& inaccessible(v.private,Seq::empty(),store_heap(p))
    &&& private_log(v.private,p.log)==private_log(v.private,
        packed_fields(&v.packed.l,v.seed.1,v.private,v.packed.l.args@))
}

spec fn results<A>(v:Views,h:Option<(A,Store)>,p:Option<(A,Store)>, ok:spec_fn(A)->bool) -> bool {
    match (h,p) {
        (None,None) => true,
        (Some((a,s)),Some((b,t))) => a==b && ok(a) && related_stores(v,s,t),
        _ => false,
    }
}

spec fn public_place(v:Views,r:Ref) -> bool {
    match r {
        Ref::Slot(i)=>i!=v.slot,
        Ref::Outside(_)=>true,
        Ref::Index(obj,k)=>obj!=Value::Table(v.private) && k!=Value::Table(v.private),
        Ref::Field(at)=>at.table!=v.private && at.key!=Value::Table(v.private),
    }
}

// The place component excludes a direct write to the protected rest parameter;
// its special indexed read is covered by the ordinary eval component.
spec fn expr_law(v:Views,e:Expr) -> bool {
    forall |g:Scope,q:Scope,s:Store,t:Store|
        #[trigger] related_scopes(v,g,q) && #[trigger] related_stores(v,s,t) ==> ({
        let read_safe=!live_name(v,g) || confined_expr(v.name,e);
        let place_safe=!live_name(v,g) || confined_target(v.name,e);
        let not_pack=|a:Value| a!=Value::Table(v.private);
        let public_values=|a:Seq<Value>| !a.contains(Value::Table(v.private));
        &&& read_safe ==> results(v,eval(e,g,v.hidden,s),eval(e,q,v.packed,t),not_pack)
        &&& read_safe ==> results(v,eval_all(e,g,v.hidden,s),eval_all(e,q,v.packed,t),public_values)
        &&& read_safe ==> results(v,call_window(e,g,v.hidden,s),call_window(e,q,v.packed,t),public_values)
        &&& place_safe ==> results(v,place_of(e,g,v.hidden,s),place_of(e,q,v.packed,t),|r:Ref| public_place(v,r))
    })
}

} // verus!
