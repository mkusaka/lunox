//! Local form laws for packed/hidden varargs in aligned logical coordinates.
use super::*;
use super::super::vararg_scan::{confined_block, confined_expr, confined_stmt, confined_target};
use super::super::statement::{Outcome,Run,Step,block_run,block_steps,linear_block_run,step_in,stmt_run};

#[path = "packed_values.rs"]
mod values;
#[path = "packed_indices.rs"]
mod indices;
#[path = "packed_calls.rs"]
mod calls;
#[path = "packed_operators.rs"]
mod operators;
#[path = "packed_binary.rs"]
mod binary;
#[path = "packed_variables.rs"]
mod variables;
#[path = "packed_statements.rs"]
mod statements;
#[path = "packed_branches.rs"]
mod branches;
#[path = "packed_writes.rs"]
mod writes;
#[path = "packed_globals.rs"]
mod globals;
#[path = "packed_tables.rs"]
mod tables;
#[path = "packed_scope.rs"]
mod scope;

verus! {

struct Views {
    name: Seq<char>, slot: usize, private: usize, seed: Snapshot,
    hidden: Ctx, packed: Ctx,
}

// Use the published hidden image in both source views. Only the
// source vararg representation changes; there is no second image.
spec fn source_views(name:Seq<char>,x:Ctx,seed:Snapshot) -> Views {
    Views {name,slot:x.l.fixed,private:seed.2,seed,hidden:x,packed:Ctx {l:Layout {hidden:false,..x.l},..x}}
}

spec fn aligned(v:Views) -> bool {
    let h=v.hidden;
    let p=v.packed;
    &&& v==source_views(v.name,h,v.seed)
    &&& v.name.len()>0
    &&& h.l.hidden && !p.l.hidden && h.l.fixed==v.slot && p.l.fixed==v.slot
    &&& v.slot<h.l.regs.len() && v.slot<p.l.regs.len()
    &&& h.l.args@==p.l.args@ && h.l.args.len()<=1073741823
    &&& h.l.n_token==p.l.n_token && h.l.strings@==p.l.strings@
    &&& h.l.bodies.len()==p.l.bodies.len()
    &&& crate::bindings::capture::detached(&h.l,0)==crate::bindings::capture::detached(&p.l,0)
    &&& h.child_at==p.child_at && h.cap==p.cap
    &&& h.l.up.len()==p.l.up.len()==h.cap.len()
    &&& forall |i:int| 0<=i<h.l.up.len() ==>
        (#[trigger] h.l.up@[i])-h.l.regs.len()==(#[trigger] p.l.up@[i])-p.l.regs.len()
    &&& v.private<usize::MAX
    &&& bind::constructor::fresh(&p.l,v.seed.0,v.seed.1,v.private)
    &&& crate::bindings::capture::open_below(v.seed.1,v.slot as int)
    &&& forall |i:int| 0<=i<h.l.descriptors.len() ==>
        !(#[trigger] crate::bindings::capture::captured(&h.l,h.l.descriptors@[i]@)).contains(v.slot)
}

// Frame the decision and reply in the shared logical space. Keep the
// reserved identity below the logical fresh frontier after any reply.
spec fn reachable_replies(v:Views) -> bool {
    forall |req:Request,args:Seq<Value>,h:Heap| inaccessible(v.private,args,h) && v.private<h.id ==> ({
        &&& framed_replies(v.private,args,h,#[trigger] response(req,args,h),response(req,args,public_heap(v.private,h)))
        &&& ask(req,args,h).is_some() ==> v.private<ask(req,args,h).unwrap().1.id
    })
}

proof fn reply_keeps_clock(v:Views,r:Request,args:Seq<Value>,h:Heap)
    requires reachable_replies(v), inaccessible(v.private,args,h), v.private<h.id,
    ensures ask(r,args,h).is_some() ==> v.private<ask(r,args,h).unwrap().1.id,
{
    assert(response(r,args,h)==response(r,args,h));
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

// Entry reserves one name in both projections; it does not equate
// physical allocation counters at hidden and packed runtime entry.
spec fn related_stores(v:Views,h:Store,p:Store) -> bool {
    &&& related_locals(v,h.locals,p.locals)
    &&& crate::bindings::capture::open_below(h.log,h.locals.len() as int)
    &&& crate::bindings::capture::open_below(p.log,p.locals.len() as int)
    &&& v.private<p.id && store_heap(h)==public_heap(v.private,store_heap(p))
    &&& inaccessible(v.private,Seq::empty(),store_heap(p))
    &&& private_log(v.private,p.log)==private_log(v.private,
        packed_fields(&v.packed.l,v.seed.1,v.private,v.packed.l.args@))
}

proof fn related_entry(v:Views,a:Gen,b:Gen,hidden:Snapshot)
    requires aligned(v), v.seed.2==v.private,
        v.slot<b.top<=v.packed.l.regs.len()<=v.seed.0.len(), v.seed.0[v.slot as int]==Value::Nil,
        store(a,v.hidden,hidden)==store(b,v.packed,vm::reserve_vararg_identity(v.seed)),
    ensures related_stores(v,store(a,v.hidden,hidden),store(b,v.packed,after_packing(&v.packed.l,v.seed,v.private))),
{
    packed_entry_common(v.packed,b,v.seed,v.private);
    let h=store(a,v.hidden,hidden);
    let p=store(b,v.packed,after_packing(&v.packed.l,v.seed,v.private));
    assert(h.locals =~= p.locals.update(v.slot as int,Value::Nil));
}

proof fn same_open_prefix(s:Store,t:Store)
    requires s.log==t.log, crate::bindings::capture::open_below(s.log,s.locals.len() as int),
        s.locals.len()<=t.locals.len(), t.locals.take(s.locals.len() as int)==s.locals,
    ensures store_heap(s).open==store_heap(t).open,
        crate::bindings::capture::open_below(t.log,t.locals.len() as int),
{
    use crate::bindings::capture;
    let open=capture::open_slots(s.log);
    capture::published(open,s.locals);
    capture::published(open,t.locals);
    reveal(store_heap);
    assert forall |i:int| #[trigger] open.contains(i) implies s.locals[i]==t.locals[i] by {}
    assert(store_heap(s).open =~= store_heap(t).open);
}

proof fn related_slot_write(v:Views,s:Store,t:Store,i:int,value:Value)
    requires related_stores(v,s,t), 0<=i<s.locals.len(), i!=v.slot, value!=Value::Table(v.private),
    ensures related_stores(v,Store{locals:s.locals.update(i,value),..s},Store{locals:t.locals.update(i,value),..t}),
{
    use crate::bindings::capture;
    let a=Store{locals:s.locals.update(i,value),..s};
    let b=Store{locals:t.locals.update(i,value),..t};
    let open=capture::open_slots(t.log);
    let h=store_heap(t);
    super::super::reply_frame::public_open_slots(v.private,h);
    protected_slot_closed(v,s,t);
    reveal(store_heap);
    capture::published(open,a.locals);
    capture::published(open,b.locals);
    assert(a.locals =~= b.locals.update(v.slot as int,Value::Nil));
    assert(store_heap(a).open =~= store_heap(b).open);
    if a.locals.contains(Value::Table(v.private)) {
        let j=choose |j:int| 0<=j<a.locals.len() && a.locals[j]==Value::Table(v.private);
        assert(s.locals.contains(s.locals[j]));
    }
    let cells=store_heap(b).open;
    if cells.values().contains(Value::Table(v.private)) {
        let j=choose |j:int| cells.dom().contains(j) && cells[j]==Value::Table(v.private);
        assert(a.locals.contains(a.locals[j]));
    }
    super::super::reply_frame::public_with_open(v.private,h,cells);
}

proof fn protected_slot_closed(v:Views,s:Store,t:Store)
    requires related_stores(v,s,t),
    ensures !store_heap(t).open.dom().contains(v.slot as int),
        !crate::bindings::capture::open_slots(t.log).contains(v.slot as int),
{
    use crate::bindings::capture;
    capture::published(capture::open_slots(t.log),t.locals);
    super::super::reply_frame::public_outside(v.private,store_heap(t));
    reveal(store_heap);
    if store_heap(t).open.dom().contains(v.slot as int) {
        assert(store_heap(t).open[v.slot as int]==Value::Table(v.private));
        assert(store_heap(t).open.values().contains(Value::Table(v.private)));
    }
}

#[verifier::spinoff_prover]
proof fn related_effect(v:Views,s:Store,t:Store,a:Store,b:Store)
    requires related_stores(v,s,t), expression_effect(s,a), expression_effect(t,b),
        v.private<b.id, store_heap(a)==public_heap(v.private,store_heap(b)),
        inaccessible(v.private,Seq::empty(),store_heap(b)),
        private_log(v.private,b.log)==private_log(v.private,t.log),
        !crate::bindings::capture::open_slots(b.log).contains(v.slot as int),
    ensures related_stores(v,a,b),
{
    use crate::bindings::capture;
    reveal(expression_effect);
    reveal(keeps_locals);
    super::super::reply_frame::public_outside(v.private,store_heap(b));
    reveal(store_heap);
    capture::published(capture::open_slots(a.log),a.locals);
    capture::published(capture::open_slots(b.log),b.locals);
    let roots=store_heap(b).open;
    assert forall |i:int| 0<=i<a.locals.len() implies
        (i!=v.slot ==> #[trigger] a.locals[i]==b.locals[i]) && a.locals[i]!=Value::Table(v.private) by {
        if roots.dom().contains(i) { assert(roots.values().contains(roots[i])); }
        else { assert(s.locals.contains(s.locals[i])); }
    }
    assert(a.locals =~= b.locals.update(v.slot as int,Value::Nil));
    if a.locals.contains(Value::Table(v.private)) {
        let i=choose |i:int| 0<=i<a.locals.len() && a.locals[i]==Value::Table(v.private);
    }
}

proof fn related_reply(v:Views,s:Store,t:Store,reply:Heap)
    requires related_stores(v,s,t), reply_shape(store_heap(t),reply),
        reply_shape(store_heap(s),public_heap(v.private,reply)), v.private<reply.id,
        inaccessible(v.private,Seq::empty(),reply), private_log(v.private,reply.log)==private_log(v.private,t.log),
    ensures related_stores(v,reply_store(s,public_heap(v.private,reply)),reply_store(t,reply)),
{
    let public=public_heap(v.private,reply);
    protected_slot_closed(v,s,t);
    reply_keeps_locals(s,public);
    reply_keeps_locals(t,reply);
    republish_reply(s,public);
    republish_reply(t,reply);
    reveal(reply_shape);
    reveal(reply_store);
    related_effect(v,s,t,reply_store(s,public),reply_store(t,reply));
}

proof fn related_clock(v:Views,h:Store,p:Store)
    requires related_stores(v,h,p),
    ensures h.id==p.id,
{
    super::super::reply_frame::public_clock(v.private,store_heap(p),p.id);
    reveal(store_heap);
}

proof fn related_log_length(v:Views,h:Store,p:Store)
    requires related_stores(v,h,p),
    ensures h.log.len()<=p.log.len(),
{
    super::super::reply_frame::public_log_length(v.private,store_heap(p));
    reveal(store_heap);
}

// A defined Lua (packed) result must be simulated by hidden lowering.
// Hidden may have a result even when the packed source exhausts a resource.
spec fn results<A>(v:Views,h:Option<(A,Store)>,p:Option<(A,Store)>, ok:spec_fn(A)->bool) -> bool {
    match (h,p) {
        (_,None) => true,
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

spec fn outcomes(v:Views,h:Outcome,p:Outcome) -> bool {
    match (h,p) {
        (Outcome::Normal,Outcome::Normal) => true,
        (Outcome::Raised(a),Outcome::Raised(b)) => a==b && a!=Value::Table(v.private),
        (Outcome::Goto(a,s),Outcome::Goto(b,t)) => a==b && related_stores(v,s,t),
        (Outcome::Broke(a),Outcome::Broke(b)) | (Outcome::LoopDone(a),Outcome::LoopDone(b)) => related_locals(v,a,b),
        (Outcome::Returned(a,s),Outcome::Returned(b,t)) => a==b && !a.contains(Value::Table(v.private)) && related_locals(v,s,t),
        _ => false,
    }
}

spec fn steps(v:Views,h:Step,p:Step) -> bool {
    match (h,p) {
        (_,None) => true,
        (Some((g,a,s)),Some((q,b,t))) => related_scopes(v,g,q) && outcomes(v,a,b) && related_stores(v,s,t),
        _ => false,
    }
}

spec fn stmt_law(v:Views,st:Stmt) -> bool {
    forall |g:Scope,q:Scope,s:Store,t:Store,resolve:bool|
        #[trigger] related_scopes(v,g,q) && #[trigger] related_stores(v,s,t)
        && (!live_name(v,g) || confined_stmt(v.name,st)) ==>
        #[trigger] steps(v,step_in(st,g,v.hidden,s,resolve),step_in(st,q,v.packed,t,resolve))
}

spec fn runs(v:Views,h:Run,p:Run) -> bool {
    match (h,p) {
        (_,None) => true,
        (Some((a,s)),Some((b,t))) => outcomes(v,a,b) && related_stores(v,s,t),
        _ => false,
    }
}

spec fn block_inputs(v:Views,b:Block,g:Scope,q:Scope,s:Store,t:Store) -> bool {
    related_scopes(v,g,q) && related_stores(v,s,t) && (!live_name(v,g) || confined_block(v.name,b,None))
}

spec fn block_law(v:Views,b:Block) -> bool {
    &&& forall |g:Scope,q:Scope,s:Store,t:Store| #[trigger] block_inputs(v,b,g,q,s,t) ==> ({
        &&& runs(v,block_run(b,g,v.hidden,s),block_run(b,q,v.packed,t))
        &&& runs(v,linear_block_run(b,g,v.hidden,s),linear_block_run(b,q,v.packed,t))
        &&& steps(v,stmt_run(b@,g,v.hidden,s),stmt_run(b@,q,v.packed,t))
    })
    &&& forall |g:Scope,q:Scope,s:Store,t:Store,repeat:bool| block_inputs(v,b,g,q,s,t) ==>
        #[trigger] steps(v,block_steps(b,g,v.hidden,s,repeat),block_steps(b,q,v.packed,t,repeat))
}

} // verus!
