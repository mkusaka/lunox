//! Public writes preserve the private named-rest binding.
use super::*;
use super::super::super::reply_frame::{empty_operands,framed_answer,framed_public_write,public_operands,public_outside};
use super::super::super::statement::{put_ref,put_ref_view};

verus! {

#[verifier::spinoff_prover]
pub(super) proof fn paired_index_write(v:Views,r:Ref,value:Value,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_stores(v,s,t), is_index(r),
        public_place(v,r), value!=Value::Table(v.private),
    ensures match write_index(v.packed.l,r,value,store_heap(t)) {
        Some(next)=>write_index(v.hidden.l,r,value,store_heap(s))==Some(public_heap(v.private,next))
            && related_stores(v,reply_store(s,public_heap(v.private,next)),reply_store(t,next)),
        None=>true,
    },
{
    let h=store_heap(t);
    let req=Request::NewIndex;
    let args=seq![receiver(r),ref_key(r),value];
    reveal(receiver);
    reveal(ref_key);
    reveal(is_index);
    public_operands(v.private,args,h);
    assert(response(req,args,h)==response(req,args,h));
    if let Some(next)=write_index(v.packed.l,r,value,h) {
        let public=public_heap(v.private,next);
        if r is Field {
            framed_public_write(v.private,r->Field_0,value,v.packed.l,v.hidden.l,h);
            if needs_field(req,r->Field_0,h) { reply_keeps_clock(v,req,args,h); }
            reveal(write_index);
        } else {
            reveal(write_index);
            framed_answer(v.private,req,args,h);
            empty_operands(v.private,ask(req,args,h).unwrap().0,next);
            reply_keeps_clock(v,req,args,h);
        }
        write_keeps_registrations(v.packed.l,r,value,h,next);
        write_keeps_registrations(v.hidden.l,r,value,store_heap(s),public);
        related_reply(v,s,t,next);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn paired_put(v:Views,r:Ref,value:Value,s:Store,t:Store)
    requires aligned(v), reachable_replies(v), related_stores(v,s,t), public_place(v,r),
        value!=Value::Table(v.private),
        match r { Ref::Slot(i)=>0<=i<t.locals.len(), Ref::Outside(i)=>0<=i<t.outside.len(), _=>true },
    ensures put_ref(v.packed,t,r,value).is_some() ==> put_ref(v.hidden,s,r,value).is_some()
        && related_stores(v,put_ref(v.hidden,s,r,value).unwrap(),put_ref(v.packed,t,r,value).unwrap()),
{
    put_ref_view(v.hidden,s,r,value);
    put_ref_view(v.packed,t,r,value);
    if is_index(r) { paired_index_write(v,r,value,s,t); }
    else {
        reveal(is_index);
        match r {
            Ref::Slot(i)=>related_slot_write(v,s,t,i,value),
            Ref::Outside(i)=>{
                let h=store_heap(t);
                public_outside(v.private,h);
                super::super::super::reply_frame::public_with_outside(v.private,h,t.outside.update(i,value));
                if t.outside.update(i,value).contains(Value::Table(v.private)) {
                    let j=choose |j:int| 0<=j<t.outside.len() && t.outside.update(i,value)[j]==Value::Table(v.private);
                    assert(t.outside.contains(t.outside[j]));
                }
                reveal(store_heap);
            },
            _=>{},
        }
    }
}

} // verus!
