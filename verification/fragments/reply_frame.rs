//! The private-table clause of the call and metamethod reply premise.
use super::*;

verus! {

pub(super) open spec fn owns(id:usize,e:Entry) -> bool { e is Write && e->Write_at.table==id }

pub(super) closed spec fn private_log(id:usize,log:Seq<Entry>) -> Seq<Entry> {
    log.filter(|e:Entry| owns(id,e))
}

pub(super) closed spec fn public_heap(id:usize,h:Heap) -> Heap {
    Heap { log:h.log.filter(|e:Entry| !owns(id,e)),..h }
}

// A fresh table cannot be reached by a path unless it has a first incoming
// reference from a public root or another object. Globals are rooted in
// the outside cells and their field edges appear in the heap log. The
// model conservatively counts even older writes as possible references.
pub(super) closed spec fn inaccessible(id:usize,operands:Seq<Value>,h:Heap) -> bool {
    &&& !operands.contains(Value::Table(id))
    &&& !h.outside.contains(Value::Table(id))
    &&& forall |i:int| 0<=i<h.log.len() ==> match #[trigger] h.log[i] {
        Entry::Write {at,value} if at.table!=id => at.key!=Value::Table(id) && value!=Value::Table(id),
        Entry::CloseError(value) => value!=Value::Table(id),
        _ => true,
    }
}

// The original frame and a frame with its private table erased have the
// same public reply. Reserve the same identity in both frames so this
// relation does not claim allocator numbers are externally observable.
// These are conditions on the two replies, not a property of `world`.
pub(super) closed spec fn framed_replies(id:usize,operands:Seq<Value>,h:Heap,
    with_table:Option<(Seq<Value>,Heap)>,without_table:Option<(Seq<Value>,Heap)>) -> bool
{
    &&& id<h.id && inaccessible(id,operands,h)
    &&& match with_table {
        None => without_table.is_none(),
        Some((values,next)) => {
            &&& inaccessible(id,values,next)
            &&& private_log(id,next.log)==private_log(id,h.log)
            &&& without_table==Some((values,public_heap(id,next)))
        },
    }
}

pub(super) proof fn private_lookup(log:Seq<Entry>,at:Address)
    ensures raw(private_log(at.table,log),at)==raw(log,at),
    decreases log.len(),
{
    reveal(private_log);
    if log.len()==0 { reveal(raw); }
    else {
        let before=log.drop_last();
        let e=log.last();
        assert(log =~= before.push(e));
        bind::last_write(before,e,at);
        private_lookup(before,at);
        reveal_with_fuel(Seq::filter,2);
        if owns(at.table,e) {
            bind::last_write(private_log(at.table,before),e,at);
        }
    }
}

pub(super) proof fn framed_ask(id:usize,request:Request,operands:Seq<Value>,h:Heap,at:Address)
    requires at.table==id, ask(request,operands,h).is_some(),
        framed_replies(id,operands,h,ask(request,operands,h),ask(request,operands,public_heap(id,h))),
    ensures ask(request,operands,public_heap(id,h))==Some((ask(request,operands,h).unwrap().0,
            public_heap(id,ask(request,operands,h).unwrap().1))),
        raw(ask(request,operands,h).unwrap().1.log,at)==raw(h.log,at),
        private_log(id,ask(request,operands,h).unwrap().1.log)==private_log(id,h.log),
        inaccessible(id,ask(request,operands,h).unwrap().0,ask(request,operands,h).unwrap().1),
{
    reveal(framed_replies);
    let next=ask(request,operands,h).unwrap().1;
    private_lookup(next.log,at);
    private_lookup(h.log,at);
}

pub(super) proof fn private_write(id:usize,operands:Seq<Value>,h:Heap,e:Entry)
    requires inaccessible(id,operands,h), owns(id,e),
    ensures inaccessible(id,operands,Heap {log:h.log.push(e),..h}),
        public_heap(id,Heap {log:h.log.push(e),..h})==public_heap(id,h),
{
    reveal(inaccessible);
    let log=h.log.push(e);
    assert forall |i:int| 0<=i<log.len() implies match #[trigger] log[i] {
        Entry::Write {at,value} if at.table!=id => at.key!=Value::Table(id) && value!=Value::Table(id),
        Entry::CloseError(value) => value!=Value::Table(id),
        _ => true,
    } by {
        if i<h.log.len() { assert(log[i]==h.log[i]); }
        else { assert(log[i]==e); }
    }
    reveal(public_heap);
    reveal_with_fuel(Seq::filter,2);
    assert(log.drop_last() =~= h.log);
}

proof fn private_and_public_write(id:usize,h:Heap,next:Heap,e:Entry)
    requires !owns(id,e), next.log==h.log.push(e), next.id==h.id, next.outside==h.outside,
    ensures private_log(id,next.log)==private_log(id,h.log),
        public_heap(id,next)==(Heap { log:public_heap(id,h).log.push(e),..h }),
{
    reveal(private_log);
    reveal(public_heap);
    assert(next.log.drop_last() =~= h.log);
    reveal_with_fuel(Seq::filter,2);
}

// Example: a callee writes to the table supplied as its argument. Both
// replies see that mutation, but neither can see the unrelated table.
proof fn mutating_reply_witness()
    ensures ({
        let secret=Entry::Write {at:Address {table:1,key:Value::Int(1)},value:Value::Int(7)};
        let changed=Entry::Write {at:Address {table:0,key:Value::Int(1)},value:Value::Int(19)};
        let h=Heap {outside:Seq::empty(),log:seq![secret],id:2};
        let next=Heap {log:h.log.push(changed),..h};
        let public_next=Heap {log:seq![changed],..h};
        let again=Entry::Write {at:changed->Write_at,value:Value::Int(20)};
        let end=Heap {log:next.log.push(again),..next};
        let public_end=Heap {log:public_next.log.push(again),..public_next};
        &&& framed_replies(1,seq![Value::Table(0)],h,Some((seq![Value::Int(1)],next)),Some((seq![Value::Int(1)],public_next)))
        &&& framed_replies(1,seq![Value::Table(0)],next,Some((seq![Value::Int(2)],end)),Some((seq![Value::Int(2)],public_end)))
        &&& raw(public_end.log,changed->Write_at)==Value::Int(20)
        &&& raw(end.log,secret->Write_at)==Value::Int(7)
    }),
{
    let secret=Entry::Write {at:Address {table:1,key:Value::Int(1)},value:Value::Int(7)};
    let changed=Entry::Write {at:Address {table:0,key:Value::Int(1)},value:Value::Int(19)};
    let h=Heap {outside:Seq::empty(),log:seq![secret],id:2};
    let next=Heap {log:h.log.push(changed),..h};
    let public_next=Heap {log:seq![changed],..h};
    reveal(framed_replies);
    reveal(inaccessible);
    reveal(public_heap);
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
