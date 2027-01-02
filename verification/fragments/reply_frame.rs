//! The private-table clause of the call and metamethod reply premise.
use super::*;

verus! {

pub(super) open spec fn owns(id:usize,e:Entry) -> bool {
    e is Write && e->Write_at.table==id || e is Metatable && e->Metatable_table==id
}

pub(super) closed spec fn private_log(id:usize,log:Seq<Entry>) -> Seq<Entry> {
    log.filter(|e:Entry| owns(id,e))
}

pub(super) closed spec fn public_heap(id:usize,h:Heap) -> Heap {
    Heap { log:h.log.filter(|e:Entry| !owns(id,e)),..h }
}

pub(super) proof fn public_log_length(id:usize,h:Heap)
    ensures public_heap(id,h).log.len()<=h.log.len(),
    decreases h.log.len(),
{
    reveal(public_heap);
    reveal_with_fuel(Seq::filter,2);
    if h.log.len()>0 {
        let before=Heap{log:h.log.drop_last(),..h};
        assert(h.log =~= before.log.push(h.log.last()));
        public_log_length(id,before);
    }
}

// A fresh table cannot be reached by a path unless it has a first incoming
// reference from a public root or another object. Globals are rooted in
// outside cells and open captures, and field edges appear in the heap
// log. The model counts even older writes as possible references.
pub(super) closed spec fn inaccessible(id:usize,operands:Seq<Value>,h:Heap) -> bool {
    &&& !operands.contains(Value::Table(id))
    &&& !h.outside.contains(Value::Table(id))
    &&& !h.open.values().contains(Value::Table(id))
    &&& forall |i:int| 0<=i<h.log.len() ==> match #[trigger] h.log[i] {
        Entry::Write {at,value} if at.table!=id => at.key!=Value::Table(id) && value!=Value::Table(id),
        Entry::Metatable {table,meta} if table!=id => meta!=Some(id),
        Entry::CloseError(value) => value!=Value::Table(id),
        _ => true,
    }
}

pub(super) proof fn fresh_entry_heap(l:&Layout,c:Snapshot,id:usize,clock:usize)
    requires bind::constructor::fresh(l,c.0,c.1,id), l.regs.len()<=c.0.len(),
        super::super::super::capture::open_below(c.1,l.regs.len() as int),
    ensures inaccessible(id,Seq::empty(),Heap {id:clock,..heap(*l,c)}),
{
    bind::constructor::fresh_refs(l,c.0,c.1,id);
    let h=Heap {id:clock,..heap(*l,c)};
    reveal(heap);
    reveal(inaccessible);
    if h.outside.contains(Value::Table(id)) {
        let i=choose |i:int| 0<=i<h.outside.len() && h.outside[i]==Value::Table(id);
        assert(c.0[i+l.regs.len()]==h.outside[i]);
        assert(c.0.contains(Value::Table(id)));
    }
    if h.open.values().contains(Value::Table(id)) {
        use super::super::super::capture;
        let i=choose |i:int| h.open.dom().contains(i) && h.open[i]==Value::Table(id);
        let slots=capture::open_slots(c.1);
        capture::published(slots,c.0);
        assert(0<=i<l.regs.len());
        assert(c.0[i]==Value::Table(id));
        assert(c.0.contains(Value::Table(id)));
    }
}

pub(super) proof fn public_clock(id:usize,h:Heap,next:usize)
    ensures public_heap(id,h).id==h.id,
        public_heap(id,Heap {id:next,..h})==(Heap {id:next,..public_heap(id,h)}),
        inaccessible(id,Seq::empty(),Heap {id:next,..h})==inaccessible(id,Seq::empty(),h),
{ reveal(public_heap); reveal(inaccessible); }

pub(super) proof fn unowned_heap(id:usize,h:Heap)
    requires forall |i:int| 0<=i<h.log.len() ==> !owns(id,#[trigger] h.log[i]),
    ensures public_heap(id,h)==h,
    decreases h.log.len(),
{
    reveal(public_heap);
    reveal_with_fuel(Seq::filter,2);
    if h.log.len()>0 {
        let before=Heap{log:h.log.drop_last(),..h};
        let e=h.log.last();
        assert(h.log =~= before.log.push(e));
        assert forall |i:int| 0<=i<before.log.len() implies !owns(id,#[trigger] before.log[i]) by {
            assert(before.log[i]==h.log[i]);
        }
        unowned_heap(id,before);
    }
}

pub(super) proof fn empty_heap_frame(id:usize,clock:usize)
    ensures ({let h=Heap{outside:Seq::empty(),open:Map::empty(),log:Seq::empty(),id:clock};
        public_heap(id,h)==h && inaccessible(id,Seq::empty(),h)}),
{ reveal(public_heap); reveal(inaccessible); reveal(Seq::filter); }

pub(super) proof fn public_close_slots(id:usize,h:Heap)
    ensures bind::close_slots(public_heap(id,h).log)==bind::close_slots(h.log),
    decreases h.log.len(),
{
    reveal(public_heap);
    reveal_with_fuel(Seq::filter,2);
    if h.log.len()>0 {
        let before=Heap {log:h.log.drop_last(),..h};
        let e=h.log.last();
        assert(h.log =~= before.log.push(e));
        public_close_slots(id,before);
        bind::close_slots_after(before.log,e);
        if !owns(id,e) { bind::close_slots_after(public_heap(id,before).log,e); }
    }
}

pub(super) proof fn public_open_slots(id:usize,h:Heap)
    ensures super::super::super::capture::open_slots(public_heap(id,h).log)
        ==super::super::super::capture::open_slots(h.log),
    decreases h.log.len(),
{
    use super::super::super::capture;
    reveal(public_heap);
    reveal_with_fuel(Seq::filter,2);
    if h.log.len()>0 {
        let before=Heap{log:h.log.drop_last(),..h};
        let e=h.log.last();
        assert(h.log =~= before.log.push(e));
        public_open_slots(id,before);
        capture::open_after(before.log,e);
        if !owns(id,e) { capture::open_after(public_heap(id,before).log,e); }
    }
}

pub(super) proof fn public_with_open(id:usize,h:Heap,open:Map<int,Value>)
    ensures public_heap(id,Heap{open,..h})==(Heap{open,..public_heap(id,h)}),
        !open.values().contains(Value::Table(id)) && inaccessible(id,Seq::empty(),h)
            ==> inaccessible(id,Seq::empty(),Heap{open,..h}),
{ reveal(public_heap); reveal(inaccessible); }

pub(super) proof fn public_with_outside(id:usize,h:Heap,outside:Seq<Value>)
    ensures public_heap(id,Heap{outside,..h})==(Heap{outside,..public_heap(id,h)}),
        !outside.contains(Value::Table(id)) && inaccessible(id,Seq::empty(),h)
            ==> inaccessible(id,Seq::empty(),Heap{outside,..h}),
{ reveal(public_heap); reveal(inaccessible); }

// The original frame and a frame with its private table erased have the
// same public reply. Reserve the same identity in both frames so this
// relation does not claim allocator numbers are externally observable.
// This compares the decision as well as the result: a public lookup
// cannot dispatch in just one view of an unreachable private table.
pub(super) closed spec fn framed_replies(id:usize,operands:Seq<Value>,h:Heap,
    with_table:Reply,without_table:Reply) -> bool
{
    &&& id<h.id && inaccessible(id,operands,h)
    &&& match with_table {
        Reply::Raw => without_table is Raw,
        Reply::Call(None) => without_table==Reply::Call(None),
        Reply::Coerce(None) => without_table==Reply::Coerce(None),
        Reply::Call(Some((values,next))) | Reply::Coerce(Some((values,next))) => {
            let answer=Some((values,public_heap(id,next)));
            &&& inaccessible(id,values,next)
            &&& private_log(id,next.log)==private_log(id,h.log)
            &&& without_table==(if with_table is Coerce {Reply::Coerce(answer)} else {Reply::Call(answer)})
        },
    }
}

pub(super) proof fn private_lookup(log:Seq<Entry>,at:Address)
    ensures raw(private_log(at.table,log),at)==raw(log,at),
        bind::no_metatable(private_log(at.table,log),at.table)==bind::no_metatable(log,at.table),
    decreases log.len(),
{
    reveal(private_log);
    if log.len()==0 { reveal(raw); reveal(bind::no_metatable); }
    else {
        let before=log.drop_last();
        let e=log.last();
        assert(log =~= before.push(e));
        bind::last_write(before,e,at);
        bind::no_metatable_after(before,e,at.table);
        private_lookup(before,at);
        reveal_with_fuel(Seq::filter,2);
        if owns(at.table,e) {
            bind::last_write(private_log(at.table,before),e,at);
            bind::no_metatable_after(private_log(at.table,before),e,at.table);
        }
    }
}

pub(super) proof fn framed_ask(id:usize,request:Request,operands:Seq<Value>,h:Heap,at:Address)
    requires at.table==id, ask(request,operands,h).is_some(),
        framed_replies(id,operands,h,response(request,operands,h),response(request,operands,public_heap(id,h))),
    ensures ask(request,operands,public_heap(id,h))==Some((ask(request,operands,h).unwrap().0,
            public_heap(id,ask(request,operands,h).unwrap().1))),
        raw(ask(request,operands,h).unwrap().1.log,at)==raw(h.log,at),
        private_log(id,ask(request,operands,h).unwrap().1.log)==private_log(id,h.log),
        bind::no_metatable(ask(request,operands,h).unwrap().1.log,id)==bind::no_metatable(h.log,id),
        inaccessible(id,ask(request,operands,h).unwrap().0,ask(request,operands,h).unwrap().1),
{
    reveal(framed_replies);
    reveal(ask);
    let next=ask(request,operands,h).unwrap().1;
    private_lookup(next.log,at);
    private_lookup(h.log,at);
}

pub(super) proof fn public_lookup(id:usize,h:Heap,at:Address)
    requires at.table!=id,
    ensures raw(public_heap(id,h).log,at)==raw(h.log,at),
    decreases h.log.len(),
{
    reveal(public_heap);
    if h.log.len()==0 { reveal(raw); reveal(Seq::filter); }
    else {
        let e=h.log.last();
        let prior=Heap {log:h.log.drop_last(),..h};
        assert(h.log =~= prior.log.push(e));
        bind::last_write(prior.log,e,at);
        public_lookup(id,prior,at);
        reveal_with_fuel(Seq::filter,2);
        if !owns(id,e) { bind::last_write(public_heap(id,prior).log,e,at); }
    }
}

pub(super) proof fn framed_answer(id:usize,r:Request,operands:Seq<Value>,h:Heap)
    requires framed_replies(id,operands,h,response(r,operands,h),response(r,operands,public_heap(id,h))),
    ensures match ask(r,operands,h) {
        None => ask(r,operands,public_heap(id,h)).is_none(),
        Some((vs,next)) => ask(r,operands,public_heap(id,h))==Some((vs,public_heap(id,next)))
            && inaccessible(id,vs,next) && private_log(id,next.log)==private_log(id,h.log),
    },
{ reveal(framed_replies); reveal(ask); }

pub(super) proof fn framed_coercion(id:usize,req:Request,args:Seq<Value>,h:Heap)
    requires framed_replies(id,args,h,response(req,args,h),response(req,args,public_heap(id,h))),
    ensures coercing_packet(req,args,h)==coercing_packet(req,args,public_heap(id,h)),
{
    reveal(framed_replies);
    reveal(response);
}

pub(super) proof fn empty_operands(id:usize,values:Seq<Value>,h:Heap)
    requires inaccessible(id,values,h),
    ensures inaccessible(id,Seq::empty(),h), !values.contains(Value::Table(id)),
{ reveal(inaccessible); }

pub(super) proof fn public_operands(id:usize,values:Seq<Value>,h:Heap)
    requires inaccessible(id,Seq::empty(),h), !values.contains(Value::Table(id)),
    ensures inaccessible(id,values,h),
{ reveal(inaccessible); }

pub(super) proof fn public_outside(id:usize,h:Heap)
    requires inaccessible(id,Seq::empty(),h),
    ensures public_heap(id,h).outside==h.outside, !h.outside.contains(Value::Table(id)),
        public_heap(id,h).open==h.open, !h.open.values().contains(Value::Table(id)),
{ reveal(public_heap); reveal(inaccessible); }

pub(super) proof fn framed_length_decision(id:usize,table:usize,h:Heap)
    requires ({let v=Value::Table(table); let args=seq![v,v]; let req=Request::Unary(52);
        framed_replies(id,args,h,response(req,args,h),response(req,args,public_heap(id,h)))}),
    ensures length_handler(table,h)==length_handler(table,public_heap(id,h)),
{
    reveal(length_handler);
    reveal(response);
    reveal(framed_replies);
}

#[verifier::spinoff_prover]
pub(super) proof fn framed_raw_length(id:usize,table:usize,h:Heap)
    requires table!=id,
        ({let args=seq![Value::Table(table)]; let req=Request::RawLength;
            framed_replies(id,args,h,response(req,args,h),response(req,args,public_heap(id,h)))}),
    ensures raw_length_answer(table,h)==raw_length_answer(table,public_heap(id,h)),
        raw_length_answer(table,h).is_some() ==> raw_length_answer(table,h).unwrap() is Int,
{
    let args=seq![Value::Table(table)];
    let req=Request::RawLength;
    let p=public_heap(id,h);
    framed_answer(id,req,args,h);
    reveal(raw_length_answer);
    reveal(ask);
    reveal(response);
    if let Some((vs,next))=ask(req,args,h) {
        assert(next==h);
        assert(ask(req,args,p)==Some((vs,p)));
        if vs.len()==1 && vs[0] is Int {
            let n=vs[0]->Int_0;
            public_lookup(id,h,Address{table,key:Value::Int(n)});
            if n<i64::MAX { public_lookup(id,h,Address{table,key:Value::Int((n+1) as i64)}); }
            reveal(table_border);
        }
    }
}

pub(super) proof fn public_raw_is_public(id:usize,at:Address,h:Heap)
    requires at.table!=id, inaccessible(id,Seq::empty(),h),
    ensures raw(h.log,at)!=Value::Table(id),
    decreases h.log.len(),
{
    reveal(inaccessible);
    if h.log.len()==0 { reveal(raw); }
    else {
        let i=h.log.len()-1;
        let before=Heap {log:h.log.drop_last(),..h};
        let e=h.log[i];
        assert(h.log =~= before.log.push(e));
        bind::last_write(before.log,e,at);
        if e is Write && bind::same_address(e->Write_at,at) {
            assert(e->Write_at.table==at.table);
        } else {
            assert forall |j:int| 0<=j<before.log.len() implies match #[trigger] before.log[j] {
                Entry::Write {at,value} if at.table!=id => at.key!=Value::Table(id) && value!=Value::Table(id),
                Entry::Metatable {table,meta} if table!=id => meta!=Some(id),
                Entry::CloseError(value) => value!=Value::Table(id),
                _ => true,
            } by { assert(before.log[j]==h.log[j]); }
            public_raw_is_public(id,at,before);
        }
    }
}

pub(super) proof fn framed_field_decision(id:usize,at:Address,h:Heap,value:Option<Value>)
    requires ({
        let (req,args)=match value {
            None=>(Request::Index,seq![Value::Table(at.table),at.key]),
            Some(v)=>(Request::NewIndex,seq![Value::Table(at.table),at.key,v]),
        };
        framed_replies(id,args,h,response(req,args,h),response(req,args,public_heap(id,h)))
    }),
    ensures ({let req=if value.is_some() { Request::NewIndex } else { Request::Index };
        needs_field(req,at,h)==needs_field(req,at,public_heap(id,h)) }),
{
    reveal(framed_replies);
    reveal(needs_field);
    reveal(response);
}

// Both sides execute the ordinary source field read, not a standalone
// raw-lookup model. The scope's local slots are projected separately.
#[verifier::spinoff_prover]
pub(super) proof fn framed_public_index(id:usize,at:Address,x:Ctx,y:Ctx,s:Store,t:Store)
    requires at.table!=id, store_heap(t)==public_heap(id,store_heap(s)),
        super::super::super::capture::open_below(s.log,s.locals.len() as int),
        super::super::super::capture::open_below(t.log,t.locals.len() as int),
        ({let h=store_heap(s); let args=seq![Value::Table(at.table),at.key];
          framed_replies(id,args,h,response(Request::Index,args,h),response(Request::Index,args,store_heap(t))) }),
    ensures match read_ref(x,Ref::Field(at),s) {
        None => read_ref(y,Ref::Field(at),t).is_none(),
        Some((v,next)) => match read_ref(y,Ref::Field(at),t) {
            None => false,
            Some((w,other)) => v==w && v!=Value::Table(id) && store_heap(other)==public_heap(id,store_heap(next))
                && expression_effect(s,next) && expression_effect(t,other)
                && private_log(id,next.log)==private_log(id,s.log)
                && inaccessible(id,Seq::empty(),store_heap(next))
                && (!needs_field(Request::Index,at,store_heap(s)) ==> next==s)
                && (needs_field(Request::Index,at,store_heap(s)) ==>
                    ask(Request::Index,seq![Value::Table(at.table),at.key],store_heap(s)).is_some()
                    && store_heap(next)==ask(Request::Index,seq![Value::Table(at.table),at.key],store_heap(s)).unwrap().1),
        }
    },
{
    let h=store_heap(s);
    let args=seq![Value::Table(at.table),at.key];
    framed_field_decision(id,at,h,None);
    public_lookup(id,h,at);
    if needs_field(Request::Index,at,h) {
        framed_answer(id,Request::Index,args,h);
        if let Some((values,next))=ask(Request::Index,args,h) {
            empty_operands(id,values,next);
            assert(first_result(values)!=Value::Table(id)) by {
                reveal(first_result);
                if values.len()>0 { assert(values.contains(values[0])); }
            }
        }
    } else {
        reveal(framed_replies);
        empty_operands(id,args,h);
        public_raw_is_public(id,at,h);
    }
    reveal(read_ref);
    reveal(deref);
    reveal(store_heap);
    reveal(request_value);
    reveal(value_reply);
    reveal(ask);
    reveal(framed_replies);
    let args=seq![Value::Table(at.table),at.key];
    if needs_field(Request::Index,at,h) {
        if let Some((_,next))=ask(Request::Index,args,h) {
            let other=public_heap(id,next);
            assert(ask(Request::Index,args,store_heap(t)).is_some());
            republish_reply(s,next);
            republish_reply(t,other);
            reply_keeps_locals(s,next);
            reply_keeps_locals(t,other);
        }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn framed_call_value(id:usize,args:Seq<Value>,x:Ctx,y:Ctx,s:Store,t:Store)
    requires args.len()>0, store_heap(t)==public_heap(id,store_heap(s)),
        super::super::super::capture::open_below(s.log,s.locals.len() as int),
        super::super::super::capture::open_below(t.log,t.locals.len() as int),
        super::super::super::calls::external(&x.l,args[0])==super::super::super::calls::external(&y.l,args[0]),
        framed_replies(id,args,store_heap(s),response(Request::Call(1),args,store_heap(s)),
            response(Request::Call(1),args,store_heap(t))),
    ensures match requested(args,x,s) {
        None => requested(args,y,t).is_none(),
        Some((v,next)) => match requested(args,y,t) {
            None => false,
            Some((w,other)) => v==w && store_heap(other)==public_heap(id,store_heap(next))
                && expression_effect(s,next) && expression_effect(t,other) && inaccessible(id,seq![v],store_heap(next)),
        }
    },
{
    reveal(requested);
    reveal(ask);
    reveal(framed_replies);
    reveal(inaccessible);
    if let Some((vs,next))=ask(Request::Call(1),args,store_heap(s)) {
        let other=public_heap(id,next);
        assert(ask(Request::Call(1),args,store_heap(t)).is_some());
        republish_reply(s,next);
        republish_reply(t,other);
        reply_keeps_locals(s,next);
        reply_keeps_locals(t,other);
        assert(first_result(vs) is Nil || vs.contains(first_result(vs)));
    }
}

pub(super) proof fn private_write(id:usize,operands:Seq<Value>,h:Heap,e:Entry)
    requires inaccessible(id,operands,h), owns(id,e),
    ensures inaccessible(id,operands,Heap {log:h.log.push(e),..h}),
        public_heap(id,Heap {log:h.log.push(e),..h})==public_heap(id,h),
        super::super::super::capture::open_slots(h.log.push(e))==super::super::super::capture::open_slots(h.log),
{
    reveal(inaccessible);
    let log=h.log.push(e);
    assert forall |i:int| 0<=i<log.len() implies match #[trigger] log[i] {
        Entry::Write {at,value} if at.table!=id => at.key!=Value::Table(id) && value!=Value::Table(id),
        Entry::Metatable {table,meta} if table!=id => meta!=Some(id),
        Entry::CloseError(value) => value!=Value::Table(id),
        _ => true,
    } by {
        if i<h.log.len() { assert(log[i]==h.log[i]); }
        else { assert(log[i]==e); }
    }
    reveal(public_heap);
    reveal_with_fuel(Seq::filter,2);
    assert(log.drop_last() =~= h.log);
    super::super::super::capture::open_after(h.log,e);
}

proof fn private_and_public_write(id:usize,h:Heap,next:Heap,e:Entry)
    requires !owns(id,e), next==(Heap {log:h.log.push(e),..h}),
    ensures private_log(id,next.log)==private_log(id,h.log),
        public_heap(id,next)==(Heap { log:public_heap(id,h).log.push(e),..h }),
{
    reveal(private_log);
    reveal(public_heap);
    assert(next.log.drop_last() =~= h.log);
    reveal_with_fuel(Seq::filter,2);
}

pub(super) proof fn public_log_entry(id:usize,h:Heap,e:Entry)
    requires inaccessible(id,Seq::empty(),h),
        !owns(id,e),
        match e {
            Entry::Write {at,value}=>at.key!=Value::Table(id) && value!=Value::Table(id),
            Entry::Metatable {meta,..}=>meta!=Some(id),
            Entry::CloseError(value)=>value!=Value::Table(id),
            _=>true,
        },
    ensures inaccessible(id,Seq::empty(),Heap{log:h.log.push(e),..h}),
        public_heap(id,Heap{log:h.log.push(e),..h})==(Heap{log:public_heap(id,h).log.push(e),..h}),
        private_log(id,h.log.push(e))==private_log(id,h.log),
{
    let next=Heap{log:h.log.push(e),..h};
    private_and_public_write(id,h,next,e);
    reveal(inaccessible);
    assert forall |i:int| 0<=i<next.log.len() implies match #[trigger] next.log[i] {
        Entry::Write {at,value} if at.table!=id => at.key!=Value::Table(id) && value!=Value::Table(id),
        Entry::Metatable {table,meta} if table!=id => meta!=Some(id),
        Entry::CloseError(value) => value!=Value::Table(id),
        _ => true,
    } by {
        if i<h.log.len() { assert(next.log[i]==h.log[i]); }
        else { assert(next.log[i]==e); }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn public_close_entry(id:usize,h:Heap,e:Entry)
    requires inaccessible(id,Seq::empty(),h),
        e is Closers || e is CloseError && e->CloseError_0!=Value::Table(id),
    ensures inaccessible(id,Seq::empty(),Heap{log:h.log.push(e),..h}),
        public_heap(id,Heap{log:h.log.push(e),..h})==(Heap{log:public_heap(id,h).log.push(e),..h}),
        private_log(id,h.log.push(e))==private_log(id,h.log),
{
    public_log_entry(id,h,e);
}

pub(super) proof fn framed_public_write(id:usize,at:Address,value:Value,l:Layout,other:Layout,h:Heap)
    requires at.table!=id,
        super::super::super::capture::detached(&l,0)==super::super::super::capture::detached(&other,0),
        ({let args=seq![Value::Table(at.table),at.key,value];
          framed_replies(id,args,h,response(Request::NewIndex,args,h),response(Request::NewIndex,args,public_heap(id,h))) }),
    ensures match write_index(l,Ref::Field(at),value,h) {
        None => write_index(other,Ref::Field(at),value,public_heap(id,h)).is_none(),
        Some(next) => write_index(other,Ref::Field(at),value,public_heap(id,h))==Some(public_heap(id,next))
            && private_log(id,next.log)==private_log(id,h.log) && inaccessible(id,Seq::empty(),next),
    },
{
    framed_field_decision(id,at,h,Some(value));
    reveal(framed_replies);
    reveal(inaccessible);
    reveal(ask);
    reveal(write_index); reveal(is_index); reveal(receiver); reveal(ref_key);
    if let Some(next)=write_index(l,Ref::Field(at),value,h) {
        if !needs_field(Request::NewIndex,at,h) {
            let e=Entry::Write {at,value};
            private_and_public_write(id,h,next,e);
            assert forall |i:int| 0<=i<next.log.len() implies match #[trigger] next.log[i] {
                Entry::Write {at,value} if at.table!=id => at.key!=Value::Table(id) && value!=Value::Table(id),
                Entry::Metatable {table,meta} if table!=id => meta!=Some(id),
                Entry::CloseError(v) => v!=Value::Table(id),
                _ => true,
            } by {
                if i<h.log.len() { assert(next.log[i]==h.log[i]); }
                else { assert(next.log[i]==e); }
            }
        }
    }
}

// Example: a callee writes to the table supplied as its argument. Both
// replies see that mutation, but neither can see the unrelated table.
proof fn mutating_reply_witness()
    ensures ({
        let secret=Entry::Write {at:Address {table:1,key:Value::Int(1)},value:Value::Int(7)};
        let changed=Entry::Write {at:Address {table:0,key:Value::Int(1)},value:Value::Int(19)};
        let h=Heap {outside:Seq::empty(),open:Map::empty(),log:seq![secret],id:2};
        let next=Heap {log:h.log.push(changed),..h};
        let public_next=Heap {log:seq![changed],..h};
        let again=Entry::Write {at:changed->Write_at,value:Value::Int(20)};
        let end=Heap {log:next.log.push(again),..next};
        let public_end=Heap {log:public_next.log.push(again),..public_next};
        &&& framed_replies(1,seq![Value::Table(0)],h,
            Reply::Call(Some((seq![Value::Int(1)],next))),Reply::Call(Some((seq![Value::Int(1)],public_next))))
        &&& framed_replies(1,seq![Value::Table(0)],next,
            Reply::Call(Some((seq![Value::Int(2)],end))),Reply::Call(Some((seq![Value::Int(2)],public_end))))
        &&& raw(public_end.log,changed->Write_at)==Value::Int(20)
        &&& raw(end.log,secret->Write_at)==Value::Int(7)
    }),
{
    let secret=Entry::Write {at:Address {table:1,key:Value::Int(1)},value:Value::Int(7)};
    let changed=Entry::Write {at:Address {table:0,key:Value::Int(1)},value:Value::Int(19)};
    let h=Heap {outside:Seq::empty(),open:Map::empty(),log:seq![secret],id:2};
    let next=Heap {log:h.log.push(changed),..h};
    let public_next=Heap {log:seq![changed],..h};
    reveal(framed_replies);
    reveal(inaccessible);
    reveal(public_heap);
    assert(h.open.values().is_empty());
    assert(public_heap(1,h).log =~= Seq::<Entry>::empty()) by { reveal_with_fuel(Seq::filter,2); }
    private_and_public_write(1,h,next,changed);
    assert(public_heap(1,next).log =~= public_next.log);
    let again=Entry::Write {at:changed->Write_at,value:Value::Int(20)};
    let end=Heap {log:next.log.push(again),..next};
    private_and_public_write(1,next,end,again);
    assert(public_heap(1,end).log =~= public_next.log.push(again));
    bind::last_write(public_next.log,again,changed->Write_at);
    bind::last_write(Seq::empty(),secret,secret->Write_at);
    bind::last_write(h.log,changed,secret->Write_at);
    bind::last_write(next.log,again,secret->Write_at);
}

} // verus!
