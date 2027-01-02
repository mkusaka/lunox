//! Source scope draining under the identity-framed closing reply.
use super::*;
use super::super::reply_frame::{public_close_entry, public_close_slots, public_outside};
use super::super::statement::packed_steps::{clip_view,leave_equation};
use super::super::statement::{Outcome,Run,emitted_scope_ending,halts,leave_store,scope_boundary,scope_fallthrough};

verus! {

proof fn renamed_slots(r:Renaming,log:Seq<Entry>)
    ensures bind::close_slots(log.map_values(|e:Entry| rename_entry(r,e)))==bind::close_slots(log),
    decreases log.len(),
{
    let mapped=log.map_values(|e:Entry| rename_entry(r,e));
    if log.len()==0 { assert(mapped =~= log); }
    else {
        let e=log.last();
        let before=log.drop_last();
        let translated=before.map_values(|e:Entry| rename_entry(r,e));
        assert(log =~= before.push(e));
        assert(mapped =~= translated.push(rename_entry(r,e)));
        renamed_slots(r,before);
        bind::close_slots_after(before,e);
        bind::close_slots_after(translated,rename_entry(r,e));
    }
}

pub(super) proof fn paired_registrations(r:Renaming,h:Heap,p:Heap,private:usize)
    requires related_heap(r,h,p,private),
    ensures bind::close_slots(h.log)==bind::close_slots(p.log),
{
    public_close_slots(private,p);
    renamed_slots(r,h.log);
}

spec fn active_slots(s:Store) -> Seq<usize> { bind::close_slots(s.log) }
spec fn targets(s:Store,regs:Seq<usize>) -> Seq<Value> { regs.map_values(|i:usize| s.locals[i as int]) }
spec fn close_args(s:Store,regs:Seq<usize>) -> Seq<Value> { closing::newest_first(targets(s,regs)) }

proof fn paired_targets(r:Renaming,s:Store,t:Store,private:usize,slot:usize,regs:Seq<usize>)
    requires related_frame(r,s,t,private,slot),
        forall |i:int| 0<=i<regs.len() ==> (#[trigger] regs[i])<s.locals.len() && regs[i]!=slot,
    ensures close_args(t,regs)==rename_values(r,close_args(s,regs)), names_values(r,close_args(s,regs)),
{
    let h=close_args(s,regs);
    let p=close_args(t,regs);
    assert forall |i:int| 0<=i<h.len() implies names(r,#[trigger] h[i]) && p[i]==rename(r,h[i]) by {
        let j=regs.len()-1-i;
        let loc=regs[j] as int;
        assert(0<=j<regs.len() && 0<=loc<s.locals.len() && loc!=slot);
        assert(h[i]==s.locals[loc] && p[i]==t.locals[loc]);
    }
    assert(p =~= rename_values(r,h));
}

proof fn append_close(r:Renaming,h:Heap,p:Heap,private:usize,e:Entry)
    requires related_heap(r,h,p,private), names_entry(r,e), e is Closers || e is CloseError,
    ensures related_heap(r,Heap{log:h.log.push(e),..h},Heap{log:p.log.push(rename_entry(r,e)),..p},private),
        private_log(private,p.log.push(rename_entry(r,e)))==private_log(private,p.log),
{
    if e is CloseError { names_no_pack(r,e->CloseError_0,private); }
    let pe=rename_entry(r,e);
    public_close_entry(private,p,pe);
    public_outside(private,p);
    reveal(names_heap);
    let log=h.log.push(e);
    let h1=Heap{log,..h};
    let p1=Heap{log:p.log.push(pe),..p};
    assert forall |i:int| 0<=i<log.len() implies names_entry(r,#[trigger] log[i]) by {
        if i<h.log.len() { assert(log[i]==h.log[i]); }
        else { assert(log[i]==e); }
    }
    assert(log.map_values(|e:Entry| rename_entry(r,e)) =~= h.log.map_values(|e:Entry| rename_entry(r,e)).push(pe));
    assert(names_heap(r,h1));
    assert(public_heap(private,p1)==rename_heap(r,h1,p1.id));
    assert(inaccessible(private,Seq::empty(),p1));
}

spec fn close_error(vs:Seq<Value>) -> Option<Value> {
    if vs.len()==0 {None} else {Some(vs[0])}
}

spec fn close_log(h:Heap,active:Seq<usize>,cut:int,vs:Seq<Value>) -> Heap {
    let reg=Entry::Closers(Ghost(active.take(if vs.len()==0 {cut} else {0})));
    let before=h.log.push(reg);
    Heap{log:if vs.len()==0 {before} else {before.push(Entry::CloseError(vs[0]))},..h}
}

#[verifier::spinoff_prover]
proof fn drained_normal_scope(s:Store,level:usize,regs:Seq<usize>,cut:int,vs:Seq<Value>,next:Heap)
    requires regs==active_slots(s), close_pending(s.log,level as int),
        super::super::super::capture::open_slots(s.log).is_empty(),
        forall |i:int| 0<=i<regs.len() ==> #[trigger] regs[i]<s.locals.len(),
        closing::cut_at(regs,level,cut), vs.len()<=1,
        ask(Request::Close(level,regs,None),close_args(s,regs),store_heap(s))==Some((vs,next)),
    ensures drain_scope(level,s.locals,store_heap(s),None)==Some((close_error(vs),close_log(next,regs,cut,vs))),
{
    reveal(store_heap);
    reveal(close_pending);
    reveal(drain_scope);
    reveal(detached_heap);
    assert(super::super::super::capture::open_slots(s.log).filter(|i:int| 0<=i<level)
        =~= super::super::super::capture::open_slots(s.log));
    let chosen=choose |n:int| #[trigger] closing::cut_at(regs,level,n);
    closing::unique_cut(regs,level,chosen,cut);
    let args=targets(s,regs);
    let left=if vs.len()==0 {cut} else {0int};
    let callbacks=closing::newest_first(args.skip(left));
    assert(callbacks.len()+left==args.len());
    assert forall |i:int| 0<=i<callbacks.len() implies #[trigger] callbacks[i]==args[args.len()-1-i] by {};
    closing::closed_request(regs,args,level,left,callbacks,close_error(vs));
}

#[verifier::spinoff_prover]
proof fn paired_close_log(r:Renaming,h:Heap,p:Heap,private:usize,regs:Seq<usize>,cut:int,vs:Seq<Value>,ws:Seq<Value>)
    requires related_heap(r,h,p,private), names_values(r,vs), ws==rename_values(r,vs),
    ensures related_heap(r,close_log(h,regs,cut,vs),close_log(p,regs,cut,ws),private),
        private_log(private,close_log(p,regs,cut,ws).log)==private_log(private,p.log),
{
    let reg=Entry::Closers(Ghost(regs.take(if vs.len()==0 {cut} else {0})));
    append_close(r,h,p,private,reg);
    if vs.len()>0 {
        append_close(r,Heap{log:h.log.push(reg),..h},Heap{log:p.log.push(reg),..p},private,Entry::CloseError(vs[0]));
    }
}

spec fn related_drain(old:Renaming,h:Option<(Option<Value>,Heap)>,p:Option<(Option<Value>,Heap)>,seed:Heap,private:usize) -> bool {
    match (h,p) {
        (None,None)=>true,
        (Some((a,s)),Some((b,t)))=>private_log(private,t.log)==private_log(private,seed.log)
            && s.open.dom().is_empty() && t.open.dom().is_empty()
            && super::super::super::capture::open_slots(s.log).is_empty()
            && super::super::super::capture::open_slots(t.log).is_empty()
            && exists |r:Renaming| #[trigger] injective(r) && extends(old,r) && related_heap(r,s,t,private)
                && match a { None=>b.is_none(),Some(v)=>names(r,v) && b==Some(rename(r,v)) },
        _=>false,
    }
}

pub(super) closed spec fn scope_reply(r:Renaming,s:Store,t:Store,private:usize,slot:usize,level:usize) -> bool {
    let regs=active_slots(s);
    let req=Request::Close(level,regs,None);
    // This renaming certificate predates live current-frame replies.
    &&& super::super::super::capture::open_slots(s.log).is_empty()
    &&& super::super::super::capture::open_slots(t.log).is_empty()
    &&& forall |i:int| 0<=i<regs.len() ==> (#[trigger] regs[i])!=slot
    &&& close_pending(s.log,level as int) && (forall |i:int| 0<=i<regs.len() ==> #[trigger] regs[i]<s.locals.len())
        && (exists |i:int| #[trigger] closing::cut_at(regs,level,i)) ==>
        renamed_replies(r,req,close_args(s,regs),store_heap(s),store_heap(t),private)
}

// Only registered values become close operands; the private rest slot is
// never registered, even when a failing closer unwinds the entire frame.
#[verifier::spinoff_prover]
proof fn paired_drain(r:Renaming,s:Store,t:Store,private:usize,slot:usize,level:usize)
    requires related_frame(r,s,t,private,slot), scope_reply(r,s,t,private,slot,level),
    ensures related_drain(r,drain_scope(level,s.locals,store_heap(s),None),
        drain_scope(level,t.locals,store_heap(t),None),store_heap(t),private),
{
    let h=store_heap(s);
    let p=store_heap(t);
    let regs=active_slots(s);
    reveal(scope_reply);
    paired_registrations(r,h,p,private);
    reveal(store_heap);
    reveal(close_pending);
    use super::super::super::capture;
    let open=capture::open_slots(s.log);
    capture::published(open,s.locals);
    capture::published(capture::open_slots(t.log),t.locals);
    assert(h.open.dom().is_empty() && p.open.dom().is_empty());
    assert(open.filter(|i:int| 0<=i<level) =~= open);
    assert(capture::open_slots(t.log).filter(|i:int| 0<=i<level) =~= capture::open_slots(t.log));
    reveal(detached_heap);
    assert(s.locals.len()==t.locals.len());
    assert(active_slots(t)==regs);
    assert(close_pending(s.log,level as int)==close_pending(t.log,level as int));
    if close_pending(s.log,level as int)
        && (forall |i:int| 0<=i<regs.len() ==> #[trigger] regs[i]<s.locals.len())
        && (exists |i:int| #[trigger] closing::cut_at(regs,level,i)) {
        let req=Request::Close(level,regs,None);
        let args=close_args(s,regs);
        let other=close_args(t,regs);
        let cut=choose |i:int| #[trigger] closing::cut_at(regs,level,i);
        paired_targets(r,s,t,private,slot,regs);
        assert(rename_request(r,req)==req);
        paired_answer(r,req,args,h,p,private);
        if let Some((vs,h1))=ask(req,args,h) {
            let (ws,p1)=ask(req,other,p).unwrap();
            let next=choose |m:Renaming| extends(r,m) && names_values(m,vs) && #[trigger] related_heap(m,h1,p1,private)
                && ws==rename_values(m,vs) && private_log(private,p.log)==private_log(private,p1.log);
            if vs.len()<=1 {
                drained_normal_scope(s,level,regs,cut,vs,h1);
                drained_normal_scope(t,level,regs,cut,ws,p1);
                paired_close_log(next,h1,p1,private,regs,cut,vs,ws);
                let a=close_log(h1,regs,cut,vs);
                let b=close_log(p1,regs,cut,ws);
                assert(reply_shape(h,h1) && reply_shape(p,p1)) by {reveal(ask); reveal(response);}
                reveal(reply_shape);
                let mark=Entry::Closers(Ghost(regs.take(if vs.len()==0 {cut} else {0})));
                capture::open_after(h1.log,mark);
                capture::open_after(p1.log,mark);
                if vs.len()>0 {
                    capture::open_after(h1.log.push(mark),Entry::CloseError(vs[0]));
                    capture::open_after(p1.log.push(mark),Entry::CloseError(ws[0]));
                }
                assert(a.open.dom().is_empty() && b.open.dom().is_empty());
                assert(capture::open_slots(a.log).is_empty() && capture::open_slots(b.log).is_empty());
                assert(extends(r,next) && related_heap(next,a,b,private));
                assert(match close_error(vs) {None=>close_error(ws).is_none(),
                    Some(e)=>names(next,e) && close_error(ws)==Some(rename(next,e))});
                assert(related_drain(r,Some((close_error(vs),a)),Some((close_error(ws),b)),p,private));
            } else { reveal(drain_scope); }
        } else { reveal(drain_scope); }
    } else {
        reveal(drain_scope);
        assert(extends(r,r));
        if !close_pending(s.log,level as int) {
            assert(drain_scope(level,s.locals,h,None)==Some((None,h)));
            assert(drain_scope(level,t.locals,p,None)==Some((None,p)));
            assert(related_drain(r,Some((None,h)),Some((None,p)),p,private));
        } else {
            assert(drain_scope(level,s.locals,h,None).is_none());
            assert(drain_scope(level,t.locals,p,None).is_none());
        }
    }
}

pub(super) closed spec fn related_leave(old:Renaming,h:Run,p:Run,seed:Store,private:usize,slot:usize) -> bool {
    match (h,p) {
        (None,None)=>true,
        (Some((a,s)),Some((b,t)))=>private_log(private,t.log)==private_log(private,seed.log)
            && exists |r:Renaming| #[trigger] injective(r) && extends(old,r) && related_frame(r,s,t,private,slot)
                && match (a,b) {
                    (Outcome::Normal,Outcome::Normal)=>true,
                    (Outcome::Raised(v),Outcome::Raised(w))=>names(r,v) && w==rename(r,v),
                    _=>false,
                },
        _=>false,
    }
}

proof fn clip_related_locals(r:Renaming,next:Renaming,s:Store,t:Store,private:usize,slot:usize,level:usize)
    requires extends(r,next), related_frame(r,s,t,private,slot), slot<level<=s.locals.len(),
    ensures ({let left=s.locals.take(level as int);
        &&& names_values(next,left) && left[slot as int]==Value::Nil
        &&& t.locals.take(level as int)==rename_values(next,left).update(slot as int,Value::Table(private))
    }),
{
    let left=s.locals.take(level as int);
    assert forall |i:int| 0<=i<left.len() implies names(r,#[trigger] left[i]) by { assert(left[i]==s.locals[i]); }
    stable_values(r,next,left);
    assert(t.locals.take(level as int) =~= rename_values(r,left).update(slot as int,Value::Table(private)));
}

// Relate the exact source exit used by the G10 production epilogue.
#[verifier::spinoff_prover]
pub(super) proof fn paired_leave(r:Renaming,s:Store,t:Store,private:usize,slot:usize,level:usize)
    requires related_frame(r,s,t,private,slot), scope_reply(r,s,t,private,slot,level), slot<level<=s.locals.len(),
    ensures related_leave(r,leave_store(level,s),leave_store(level,t),t,private,slot),
{
    paired_drain(r,s,t,private,slot,level);
    leave_equation(level,s);
    assert(level<=t.locals.len());
    leave_equation(level,t);
    if let Some((a,h))=drain_scope(level,s.locals,store_heap(s),None) {
        let (b,p)=drain_scope(level,t.locals,store_heap(t),None).unwrap();
        let next=choose |m:Renaming| #[trigger] injective(m) && extends(r,m) && related_heap(m,h,p,private)
            && match a { None=>b.is_none(),Some(v)=>names(m,v) && b==Some(rename(m,v)) };
        clip_related_locals(r,next,s,t,private,slot,level);
        assert(h.open =~= Map::<int,Value>::empty());
        assert(p.open =~= Map::<int,Value>::empty());
        super::super::super::capture::refresh_empty(s.locals,h.open);
        super::super::super::capture::refresh_empty(t.locals,p.open);
        clip_view(reply_store(s,h),level as int);
        clip_view(reply_store(t,p),level as int);
        reveal(reply_store);
        reveal(store_heap);
        let hs=leave_store(level,s).unwrap().1;
        let ps=leave_store(level,t).unwrap().1;
        super::super::super::capture::published(super::super::super::capture::open_slots(h.log),hs.locals);
        super::super::super::capture::published(super::super::super::capture::open_slots(p.log),ps.locals);
        assert(store_heap(hs).open =~= h.open);
        assert(store_heap(ps).open =~= p.open);
        assert(store_heap(hs)==h && store_heap(ps)==p);
        assert(related_frame(next,hs,ps,private,slot));
    }
}

struct Epilogue {
    start:Gen, inner:Gen, end:Gen, x:Ctx, code:Seq<u32>, origin:Snapshot, tail:Snapshot, to:int,
    first:usize, children:Seq<Proto>,
}

spec fn at_epilogue(e:Epilogue,s:Store) -> bool {
    &&& scope_boundary(e.start,e.inner,e.end,e.first,e.children)
    &&& halts(e.start,e.end,e.x,e.code,e.origin,e.to)
    &&& e.start.code.len()<=e.tail.3==e.inner.code.len()
    &&& 0<=e.start.top<=s.locals.len()<=e.x.l.regs.len()<=e.tail.0.len()
    &&& e.tail.0.take(s.locals.len() as int)==s.locals
    &&& heap(e.x.l,e.tail)==store_heap(s)
    &&& e.end.code.len()==e.tail.3 ==> !close_pending(s.log,e.start.top)
}

// Transport both ordinary fallthroughs through the production scope words.
// The incoming body edges and the lexical-close preconditions are separate.
#[verifier::spinoff_prover]
proof fn paired_scope_words(r:Renaming,h:Epilogue,p:Epilogue,s:Store,t:Store,private:usize,slot:usize)
    -> (out:(Snapshot,Snapshot))
    requires related_frame(r,s,t,private,slot), h.start.top==p.start.top, slot<h.start.top<=s.locals.len(),
        at_epilogue(h,s), at_epilogue(p,t), scope_reply(r,s,t,private,slot,h.start.top as usize),
        leave_store(h.start.top as usize,s).is_some(),
    ensures ({let level=h.start.top as usize; let (a,b)=out;
        &&& reaches(h.x.l,h.code,h.tail,a) && reaches(p.x.l,p.code,p.tail,b)
        &&& related_leave(r,leave_store(level,s),leave_store(level,t),t,private,slot)
        &&& store(h.start,h.x,a)==leave_store(level,s).unwrap().1
        &&& store(p.start,p.x,b)==leave_store(level,t).unwrap().1
        &&& a.3==if leave_store(level,s).unwrap().0 is Normal {h.end.code.len() as int} else {-1int}
        &&& b.3==if leave_store(level,t).unwrap().0 is Normal {p.end.code.len() as int} else {-1int}
    }),
{
    paired_leave(r,s,t,private,slot,h.start.top as usize);
    reveal(scope_reply);
    reveal(reflects);
    emitted_scope_ending(h.start,h.inner,h.end,h.first,h.children);
    emitted_scope_ending(p.start,p.inner,p.end,p.first,p.children);
    let a=scope_fallthrough(h.start,h.end,h.tail.3,h.x,h.code,h.origin,h.tail,s,h.to);
    let b=scope_fallthrough(p.start,p.end,p.tail.3,p.x,p.code,p.origin,p.tail,t,p.to);
    (a,b)
}

} // verus!
