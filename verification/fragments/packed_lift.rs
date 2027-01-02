//! Form laws over physical identities. Shared logical coordinates are the
//! special case where the public renaming is the identity.
use super::*;
use super::super::super::reply_frame::public_clock;
use super::super::super::vararg_identities::*;

#[path = "packed_lift_call.rs"]
mod call;

verus! {

pub(super) closed spec fn lifted_stores(v:Views,r:Renaming,s:Store,t:Store) -> bool {
    &&& related_frame(r,s,t,v.private,v.slot)
    &&& private_log(v.private,t.log)==private_log(v.private,
        packed_fields(&v.packed.l,v.seed.1,v.private,v.packed.l.args@))
}

proof fn equal_identity_special_case(v:Views,r:Renaming,s:Store,t:Store)
    requires identity_names(r), !r.dom().contains(Identity::Table(v.private)),
        names_heap(r,store_heap(s)), names_values(r,s.locals), s.id==t.id, v.private<t.id,
    ensures lifted_stores(v,r,s,t)==related_stores(v,s,t),
{
    identity_heap(r,store_heap(s),t.id);
    identity_values(r,s.locals);
    identity_excludes(r,Identity::Table(v.private));
    if s.locals.contains(Value::Table(v.private)) {
        let i=choose |i:int| 0<=i<s.locals.len() && s.locals[i]==Value::Table(v.private);
        names_no_pack(r,s.locals[i],v.private);
    }
    reveal(store_heap);
    if related_stores(v,s,t) {
        assert(t.locals =~= s.locals.update(v.slot as int,Value::Table(v.private)));
    }
    if lifted_stores(v,r,s,t) {
        assert(s.locals =~= t.locals.update(v.slot as int,Value::Nil));
        assert(t.locals[v.slot as int]==Value::Table(v.private));
    }
}

spec fn value_graph(r:Renaming,a:Value,b:Value) -> bool { names(r,a) && rename(r,a)==b }
spec fn values_graph(r:Renaming,a:Seq<Value>,b:Seq<Value>) -> bool { names_values(r,a) && rename_values(r,a)==b }

spec fn ref_graph(r:Renaming,a:Ref,b:Ref) -> bool {
    match a {
        Ref::Slot(_) | Ref::Outside(_) => a==b,
        Ref::Field(at) => names_address(r,at) && b==Ref::Field(rename_address(r,at)),
        Ref::Index(v,k) => names(r,v) && names(r,k) && b==Ref::Index(rename(r,v),rename(r,k)),
    }
}

spec fn lifted<A>(v:Views,start:Renaming,graph:spec_fn(Renaming,A,A)->bool,a:Option<(A,Store)>,b:Option<(A,Store)>) -> bool {
    match (a,b) {
        (None,None)=>true,
        (Some((i,s)),Some((j,t)))=>exists |r:Renaming| extends(start,r) && #[trigger] injective(r)
            && lifted_stores(v,r,s,t) && graph(r,i,j),
        _=>false,
    }
}

spec fn lifted_value(v:Views,r:Renaming,a:Option<(Value,Store)>,b:Option<(Value,Store)>) -> bool {
    lifted(v,r,|m:Renaming,x:Value,y:Value| value_graph(m,x,y),a,b)
}

spec fn lifted_values(v:Views,r:Renaming,a:Option<(Seq<Value>,Store)>,b:Option<(Seq<Value>,Store)>) -> bool {
    lifted(v,r,|m:Renaming,x:Seq<Value>,y:Seq<Value>| values_graph(m,x,y),a,b)
}

proof fn keep_frame(v:Views,r:Renaming,next:Renaming,s:Store,t:Store,a:Store,b:Store)
    requires lifted_stores(v,r,s,t), extends(r,next), related_heap(next,store_heap(a),store_heap(b),v.private),
        a.locals==s.locals, b.locals==t.locals, private_log(v.private,b.log)==private_log(v.private,t.log),
    ensures lifted_stores(v,next,a,b),
{ stable_values(r,next,s.locals); }

pub(super) closed spec fn lifted_observations(v:Views,r:Renaming,e:Expr,g:Scope,q:Scope,s:Store,t:Store) -> bool {
    &&& (!live_name(v,g) || confined_expr(v.name,e)) ==> ({
        &&& lifted_value(v,r,eval(e,g,v.hidden,s),eval(e,q,v.packed,t))
        &&& lifted_values(v,r,eval_all(e,g,v.hidden,s),eval_all(e,q,v.packed,t))
        &&& lifted_values(v,r,call_window(e,g,v.hidden,s),call_window(e,q,v.packed,t))
    })
    &&& (!live_name(v,g) || confined_target(v.name,e)) ==>
        lifted(v,r,|m:Renaming,x:Ref,y:Ref| ref_graph(m,x,y),place_of(e,g,v.hidden,s),place_of(e,q,v.packed,t))
}

spec fn lifted_expr(v:Views,e:Expr) -> bool {
    forall |r:Renaming,g:Scope,q:Scope,s:Store,t:Store|
        #[trigger] related_scopes(v,g,q) && #[trigger] lifted_stores(v,r,s,t) ==>
        lifted_observations(v,r,e,g,q,s,t)
}

// Resource checks govern the two fresh frontiers. The compiler establishes
// child prototype correspondence separately from object identity.
#[verifier::spinoff_prover]
pub(super) proof fn lifted_function(v:Views,r:Renaming,e:Expr,g:Scope,q:Scope,s:Store,t:Store)
    requires e is Function, related_scopes(v,g,q), lifted_stores(v,r,s,t),
        s.id<usize::MAX, t.id<usize::MAX,
        !r.dom().contains(Identity::Closure(s.id)), !in_range(r,Identity::Closure(t.id)),
        child_prototype::child_index(v.hidden,s.id)==child_prototype::child_index(v.packed,t.id),
    ensures lifted_observations(v,r,e,g,q,s,t),
{
    allocate_closure_pair(r,v.private,e,g,q,v.hidden,v.packed,s,t);
    let next=r.insert(Identity::Closure(s.id),Identity::Closure(t.id));
    let a=Store{id:(s.id+1) as usize,..s};
    let b=Store{id:(t.id+1) as usize,..t};
    keep_frame(v,r,next,s,t,a,b);
    let (i,_)=eval(e,g,v.hidden,s).unwrap();
    let (j,_)=eval(e,q,v.packed,t).unwrap();
    assert(value_graph(next,i,j));
    reveal(eval_all);
    reveal(call_window);
    reveal(place_of);
}

} // verus!
