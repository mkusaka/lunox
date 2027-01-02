//! Packed-to-hidden source closing with one image and live captures.
use super::*;
use super::super::super::reply_frame::{empty_operands,framed_answer,public_clock,public_close_slots,public_log_entry,public_open_slots,public_operands,public_outside,public_with_open};
use super::calls::safe_list;
use super::statements::{append_public_locals,given_pair,related_registrations};
use super::super::super::statement::{clip,given,leave_store,padded,padded_len};
use super::super::super::statement::packed_steps::{clip_view,close_init_view,close_local_step,leave_equation,vararg_plan_bound,vararg_plan_padding};
use crate::bindings::capture;

verus! {

pub(super) open spec fn registers_public(v:Views,s:Store) -> bool {
    !registrations(s).contains(v.slot)
}

#[verifier::spinoff_prover]
proof fn paired_detach(v:Views,level:usize,h:Heap)
    requires inaccessible(v.private,Seq::empty(),h),
    ensures ({let k=detached_heap(level,h);
        &&& detached_heap(level,public_heap(v.private,h))==public_heap(v.private,k)
        &&& inaccessible(v.private,Seq::empty(),k)
        &&& private_log(v.private,k.log)==private_log(v.private,h.log)
    }),
{
    public_outside(v.private,h);
    public_clock(v.private,h,h.id);
    public_open_slots(v.private,h);
    reveal(detached_heap);
    reveal(detached_cells);
    let kept=capture::open_slots(h.log).filter(|i:int| 0<=i<level);
    if kept!=capture::open_slots(h.log) {
        let cells=Map::new(h.open.dom().intersect(kept),|i:int|h.open[i]);
        let event=Entry::DetachedCells(Ghost(detached_cells(level,h)));
        let marker=Entry::OpenCells(Ghost(kept));
        public_log_entry(v.private,h,event);
        let next=Heap{log:h.log.push(event),..h};
        public_log_entry(v.private,next,marker);
        if cells.values().contains(Value::Table(v.private)) {
            let i=choose |i:int| cells.dom().contains(i) && cells[i]==Value::Table(v.private);
            assert(h.open.values().contains(h.open[i]));
        }
        public_with_open(v.private,Heap{log:next.log.push(marker),..next},cells);
    }
}

spec fn drain_result(v:Views,level:usize,before:Heap,h:Option<(Option<Value>,Heap)>,p:Option<(Option<Value>,Heap)>) -> bool {
    if let Some((error,after))=p {
        &&& h==Some((error,public_heap(v.private,after)))
        &&& error.is_some() ==> error.unwrap()!=Value::Table(v.private)
        &&& inaccessible(v.private,Seq::empty(),after)
        &&& private_log(v.private,after.log)==private_log(v.private,before.log)
        &&& v.private<after.id && after.open.dom()==capture::open_slots(after.log)
        &&& after.open.dom().subset_of(before.open.dom().filter(|i:int| 0<=i<level))
    } else {true}
}

proof fn closer_values(v:Views,s:Store,t:Store,active:Seq<usize>)
    requires related_stores(v,s,t), !active.contains(v.slot),
        forall |i:int| 0<=i<active.len() ==> (#[trigger] active[i])<t.locals.len(),
    ensures active.map_values(|i:usize| s.locals[i as int])==active.map_values(|i:usize| t.locals[i as int]),
        !closing::newest_first(active.map_values(|i:usize| t.locals[i as int])).contains(Value::Table(v.private)),
{
    let left=active.map_values(|i:usize| s.locals[i as int]);
    let right=active.map_values(|i:usize| t.locals[i as int]);
    assert forall |i:int| 0<=i<active.len() implies #[trigger] left[i]==right[i] by {
        assert(active.contains(active[i]));
    }
    assert(left =~= right);
    let args=closing::newest_first(right);
    if args.contains(Value::Table(v.private)) {
        let i=choose |i:int| 0<=i<args.len() && args[i]==Value::Table(v.private);
        let j=active.len()-1-i;
        assert(s.locals.contains(s.locals[active[j] as int]));
    }
}

#[verifier::spinoff_prover]
proof fn paired_close_reply(v:Views,level:usize,active:Seq<usize>,args:Seq<Value>,old:Heap,h:Heap,error:Option<Value>)
    requires reachable_replies(v), old.open.dom()==capture::open_slots(old.log),
        h.open.dom()==capture::open_slots(h.log), h.open.dom().subset_of(old.open.dom().filter(|i:int| 0<=i<level)),
        inaccessible(v.private,Seq::empty(),h), v.private<h.id,
        private_log(v.private,h.log)==private_log(v.private,old.log),
        !args.contains(Value::Table(v.private)), (error.is_some() ==> error.unwrap()!=Value::Table(v.private)),
    ensures ({let r=Request::Close(level,active,error);
        if let Some((vs,next))=ask(r,args,h) {
            &&& ask(r,args,public_heap(v.private,h))==Some((vs,public_heap(v.private,next)))
            &&& inaccessible(v.private,vs,next)
            &&& private_log(v.private,next.log)==private_log(v.private,old.log)
            &&& v.private<next.id && next.open.dom()==capture::open_slots(next.log)
            &&& next.open.dom().subset_of(old.open.dom().filter(|i:int| 0<=i<level))
        } else {ask(r,args,public_heap(v.private,h)).is_none()}
    }),
{
    let r=Request::Close(level,active,error);
    public_operands(v.private,args,h);
    assert(response(r,args,h)==response(r,args,h));
    framed_answer(v.private,r,args,h);
    reply_keeps_clock(v,r,args,h);
    reveal(ask);
    reveal(response);
    reveal(reply_shape);
}

#[verifier::spinoff_prover]
proof fn paired_finish(v:Views,level:usize,before:Heap,next:Heap,active:Seq<usize>,left:int,error:Option<Value>)
    requires inaccessible(v.private,Seq::empty(),next), v.private<next.id,
        private_log(v.private,next.log)==private_log(v.private,before.log),
        next.open.dom()==capture::open_slots(next.log), next.open.dom().subset_of(before.open.dom().filter(|i:int| 0<=i<level)),
        error.is_some() ==> error.unwrap()!=Value::Table(v.private),
    ensures ({let e=Entry::Closers(Ghost(active.take(left)));
        let h=Heap{log:next.log.push(e),..next};
        let p=if let Some(err)=error {Heap{log:h.log.push(Entry::CloseError(err)),..h}} else {h};
        let public=public_heap(v.private,next);
        let k=Heap{log:public.log.push(e),..public};
        let q=if let Some(err)=error {Heap{log:k.log.push(Entry::CloseError(err)),..k}} else {k};
        drain_result(v,level,before,Some((error,q)),Some((error,p)))
    }),
{
    let e=Entry::Closers(Ghost(active.take(left)));
    public_log_entry(v.private,next,e);
    public_outside(v.private,next);
    public_clock(v.private,next,next.id);
    capture::open_after(next.log,e);
    if let Some(err)=error {
        let h=Heap{log:next.log.push(e),..next};
        let entry=Entry::CloseError(err);
        public_log_entry(v.private,h,entry);
        public_outside(v.private,h);
        public_clock(v.private,h,h.id);
        capture::open_after(h.log,entry);
    }
}

#[verifier::spinoff_prover]
proof fn paired_drain(v:Views,level:usize,error:Option<Value>,s:Store,t:Store)
    requires reachable_replies(v), related_stores(v,s,t), registers_public(v,t),
        error.is_some() ==> error.unwrap()!=Value::Table(v.private),
    ensures drain_result(v,level,store_heap(t),drain_scope(level,s.locals,store_heap(s),error),
        drain_scope(level,t.locals,store_heap(t),error)),
{
    hide(ask);
    hide(response);
    let initial=store_heap(t);
    let h=detached_heap(level,initial);
    let q=detached_heap(level,store_heap(s));
    paired_detach(v,level,initial);
    let slots=capture::open_slots(t.log);
    capture::published(slots,t.locals);
    assert(initial.open.dom()==slots) by {reveal(store_heap);}
    detached_heap_view(level,initial);
    public_close_slots(v.private,h);
    let active=registrations(t);
    assert(active==bind::close_slots(h.log)) by {reveal(registrations); reveal(store_heap);}
    assert(h.open.dom().subset_of(initial.open.dom().filter(|i:int| 0<=i<level)));
    if close_pending(h.log,level as int) {
        if (forall |i:int| 0<=i<active.len() ==> (#[trigger] active[i])<t.locals.len())
            && (exists |i:int| #[trigger] closing::cut_at(active,level,i)) {
            closer_values(v,s,t,active);
            let args=closing::newest_first(active.map_values(|i:usize| t.locals[i as int]));
            let req=Request::Close(level,active,error);
            paired_close_reply(v,level,active,args,initial,h,error);
            if let Some((vs,next))=ask(req,args,h) {
                empty_operands(v.private,vs,next);
                if vs.len()<=1 && (error.is_some() ==> vs.len()==1) {
                    let err=if vs.len()==0 {None} else {Some(vs[0])};
                    if vs.len()>0 {assert(vs.contains(vs[0]));}
                    let cut=choose |i:int| #[trigger] closing::cut_at(active,level,i);
                    paired_finish(v,level,initial,next,active,if err.is_none() {cut} else {0},err);
                }
            }
        }
    } else if let Some(err)=error {
        let entry=Entry::CloseError(err);
        public_log_entry(v.private,h,entry);
        public_outside(v.private,h);
        public_clock(v.private,h,h.id);
        capture::open_after(h.log,entry);
    }
    reveal(close_pending);
    reveal(drain_scope);
}

#[verifier::spinoff_prover]
proof fn related_drained_store(v:Views,s:Store,t:Store,h:Heap)
    requires related_stores(v,s,t), inaccessible(v.private,Seq::empty(),h), v.private<h.id,
        private_log(v.private,h.log)==private_log(v.private,t.log),
        h.open.dom()==capture::open_slots(h.log), h.open.dom().subset_of(store_heap(t).open.dom()),
    ensures related_stores(v,reply_store(s,public_heap(v.private,h)),reply_store(t,h)),
        reply_store(s,public_heap(v.private,h)).locals.len()==s.locals.len(),
        reply_store(t,h).locals.len()==t.locals.len(),
{
    let public=public_heap(v.private,h);
    let a=reply_store(s,public);
    let b=reply_store(t,h);
    protected_slot_closed(v,s,t);
    public_outside(v.private,h);
    public_open_slots(v.private,h);
    let slots=capture::open_slots(t.log);
    capture::published(slots,t.locals);
    reveal(store_heap);
    reveal(reply_store);
    capture::publish_refreshed(h.open.dom(),s.locals,h.open);
    capture::publish_refreshed(h.open.dom(),t.locals,h.open);
    capture::refresh_length(s.locals,h.open);
    capture::refresh_length(t.locals,h.open);
    assert(!h.open.dom().contains(v.slot as int));
    reply_local(s,public,v.slot as int);
    reply_local(t,h,v.slot as int);
    assert(capture::open_below(a.log,a.locals.len() as int));
    assert(capture::open_below(b.log,b.locals.len() as int));
    assert forall |i:int| 0<=i<a.locals.len() implies
        (i!=v.slot ==> #[trigger] a.locals[i]==b.locals[i]) && a.locals[i]!=Value::Table(v.private) by {
        reply_local(s,public,i);
        reply_local(t,h,i);
        if h.open.dom().contains(i) {assert(h.open.values().contains(h.open[i]));}
        else {assert(s.locals.contains(s.locals[i]));}
    }
    assert(a.locals =~= b.locals.update(v.slot as int,Value::Nil));
    if a.locals.contains(Value::Table(v.private)) {
        let i=choose |i:int| 0<=i<a.locals.len() && a.locals[i]==Value::Table(v.private);
    }
}

pub(super) proof fn paired_scope_leave(v:Views,level:usize,s:Store,t:Store)
    requires reachable_replies(v), related_stores(v,s,t), registers_public(v,t), v.slot<level<=s.locals.len(),
    ensures runs(v,leave_store(level,s),leave_store(level,t)),
{
    paired_drain(v,level,None,s,t);
    leave_equation(level,s);
    leave_equation(level,t);
    if let Some((error,p))=drain_scope(level,t.locals,store_heap(t),None) {
        let h=public_heap(v.private,p);
        let a=reply_store(s,h);
        let b=reply_store(t,p);
        related_drained_store(v,s,t,p);
        detached_heap_view(level,store_heap(t));
        // Draining detaches the suffix before invoking any handler.
        let aa=clip(a,level as int);
        let bb=clip(b,level as int);
        clip_view(a,level as int);
        clip_view(b,level as int);
        assert(aa.locals =~= bb.locals.update(v.slot as int,Value::Nil));
        public_open_slots(v.private,p);
        assert(capture::open_below(bb.log,level as int));
        assert(capture::open_below(aa.log,level as int));
        same_open_prefix(aa,a);
        same_open_prefix(bb,b);
        reveal(store_heap);
    }
}

proof fn paired_closer_check(v:Views,slot:usize,value:Value,h:Heap)
    requires reachable_replies(v), inaccessible(v.private,Seq::empty(),h), v.private<h.id,
        value!=Value::Table(v.private),
    ensures check_closer(slot,value,h).is_some() ==> ({
        let a=check_closer(slot,value,h).unwrap();
        &&& check_closer(slot,value,public_heap(v.private,h))==Some(a)
        &&& a is Closed
        &&& a->Closed_0.error.is_some() ==> a->Closed_0.error.unwrap()!=Value::Table(v.private)
    }),
{
    let r=Request::CheckCloser(slot);
    let args=seq![value];
    public_operands(v.private,args,h);
    reveal(check_closer);
    if let Some((vs,next))=world(r,args,h) {
        if next==h && vs.len()<=1 {
            assert(response(r,args,h)==response(r,args,h));
            assert(ask(r,args,h)==Some((vs,h))) by {reveal(ask); reveal(response);}
            framed_answer(v.private,r,args,h);
            assert(world(r,args,public_heap(v.private,h))==Some((vs,public_heap(v.private,h)))) by {
                reveal(ask); reveal(response);
            }
            empty_operands(v.private,vs,h);
            if vs.len()==1 {assert(vs.contains(vs[0]));}
        }
    }
}

#[verifier::spinoff_prover]
proof fn paired_close_admission(v:Views,slot:usize,s:Store,t:Store)
    requires reachable_replies(v), related_stores(v,s,t), registers_public(v,t), v.slot<slot<t.locals.len(),
    ensures if let Some((e,h))=admit_closer(slot,t.locals,store_heap(t)) {
        &&& admit_closer(slot,s.locals,store_heap(s))==Some((e,public_heap(v.private,h)))
        &&& (e.is_some() ==> e.unwrap()!=Value::Table(v.private))
        &&& related_stores(v,reply_store(s,public_heap(v.private,h)),reply_store(t,h))
    } else {true},
{
    hide(drain_scope);
    hide(ask);
    hide(response);
    let h=store_heap(t);
    related_registrations(v,s,t);
    let active=registrations(t);
    let val=t.locals[slot as int];
    assert(s.locals.contains(s.locals[slot as int]));
    paired_closer_check(v,slot,val,h);
    if close_pending(h.log,slot as int) {
        public_close_slots(v.private,h);
    } else if let Some(a)=check_closer(slot,val,h) {
        let error=a->Closed_0.error;
        if let Some(err)=error {
            paired_drain(v,0,Some(err),s,t);
            if let Some((_,p))=drain_scope(0,t.locals,h,Some(err)) {
                related_drained_store(v,s,t,p);
            }
        }
    }
    let entry=Entry::Closers(Ghost(active.push(slot)));
    public_log_entry(v.private,h,entry);
    public_clock(v.private,h,h.id);
    public_outside(v.private,h);
    capture::open_after(h.log,entry);
    let open=capture::open_slots(t.log);
    capture::published(open,t.locals);
    assert(h.open.dom()==open) by {reveal(store_heap);}
    related_drained_store(v,s,t,h);
    related_drained_store(v,s,t,Heap{log:h.log.push(entry),..h});
    reveal(close_pending);
    reveal(registrations);
    reveal(register_closer);
    reveal(admit_closer);
}

#[verifier::spinoff_prover]
pub(super) proof fn close_local_steps(v:Views,st:Stmt,g:Scope,q:Scope,s:Store,t:Store,resolve:bool)
    requires st is CloseLocal, aligned(v), reachable_replies(v), related_scopes(v,g,q), related_stores(v,s,t),
        registers_public(v,t), safe_list(v,g,st->CloseLocal_1@), t.locals.len()+st->CloseLocal_0.len()<=usize::MAX,
        forall |i:int| 0<=i<st->CloseLocal_1.len() ==> expr_law(v,#[trigger] st->CloseLocal_1@[i]),
    ensures steps(v,step_in(st,g,v.hidden,s,resolve),step_in(st,q,v.packed,t,resolve)),
{
    hide(given);
    hide(eval);
    hide(admit_closer);
    let names=st->CloseLocal_0@;
    let es=st->CloseLocal_1@;
    let i=st->CloseLocal_2;
    let n=names.len() as int;
    close_local_step(st,g,v.hidden,s,resolve);
    close_local_step(st,q,v.packed,t,resolve);
    close_init_view(names,es,i,g,v.hidden,s);
    close_init_view(names,es,i,q,v.packed,t);
    given_pair(v,es,n,g,q,s,t);
    if let Some((vs,b))=given(es,n,q,v.packed,t) {
        let (_,a)=given(es,n,g,v.hidden,s).unwrap();
        let vals=padded(vs,n);
        let ah=Store{locals:a.locals+vals,..a};
        let bp=Store{locals:b.locals+vals,..b};
        vararg_plan_padding(vs,n,v.private);
        append_public_locals(v,a,b,vals);
        vararg_plan_bound(g,q,names,s.locals.len() as int);
        if i<n {
            let slot=(t.locals.len()+i) as usize;
            super::super::super::statement::given_locals(es,n,q,v.packed,t);
            reveal(expression_effect);
            reveal(keeps_locals);
            assert(b.locals.len()==t.locals.len());
            padded_len(vs,n);
            assert(bp.locals.len()==t.locals.len()+n);
            assert(registers_public(v,bp));
            paired_close_admission(v,slot,ah,bp);
        }
    }
}

} // verus!
