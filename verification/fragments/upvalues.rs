//! Resolve a child's upvalue against its parent, preserving capture order.
use super::Upvalue;
use crate::lowering;
use std::collections::HashSet;
use vstd::prelude::*;
use vstd::std_specs::hash::hash_set_inv;

verus! {
spec fn absent(slots:Seq<String>,name:Seq<char>) -> bool {
    forall |j:int| 0<=j<slots.len() ==> slots[j]@!=name
}

spec fn visible(outer:&HashSet<String>,name:Seq<char>) -> bool {
    name=="_ENV"@ || (exists |s:String| #[trigger] outer@.contains(s) && s@==name)
}

spec fn interned(before:Seq<String>,after:Seq<String>,outer:&HashSet<String>,
                name:Seq<char>,slot:Option<usize>) -> bool {
    if absent(before,name) {
        if visible(outer,name) {
            after.len()==before.len()+1 && (forall |j:int| 0<=j<before.len() ==> after[j]==before[j])
                && after.last()@==name && slot==Some(before.len() as usize)
        } else { before==after && slot.is_none() }
    } else {
        before==after && slot.is_some() && slot.unwrap()<before.len()
            && before[slot.unwrap() as int]@==name
            && (forall |j:int| 0<=j<slot.unwrap() ==> before[j]@!=name)
    }
}

    fn upvalue_slot(captured: &mut Vec<String>, outer: &HashSet<String>, name: &str) -> (slot: Option<usize>)
        requires hash_set_inv(outer), old(captured).len()<usize::MAX,
        ensures interned(old(captured)@,final(captured)@,outer,name@,slot),
    {
        // START RUST
        let mut i = 0;
        while i < captured.len()
            invariant
                captured@ == old(captured)@,
                i <= captured.len(),
                forall |j:int| 0<=j<i ==> captured@[j]@!=name@,
            decreases captured.len()-i,
        {
            if captured[i].as_str() == name {
                return Some(i);
            }
            i += 1;
        }
        if name != "_ENV" && !outer.contains(name) {
            return None;
        }
        captured.push(name.to_owned());
        Some(i)
        // END RUST
    }

spec fn resolved(locals:Seq<(String,usize)>,before:Seq<String>,after:Seq<String>,
                 outer:&HashSet<String>,name:Seq<char>,out:Option<(bool,usize)>) -> bool {
    match lowering::lookup(locals,name,locals.len()) {
        Some(reg) => before==after && out==Some((true,reg)),
        None => match out {
            None => interned(before,after,outer,name,None),
            Some((stack,index)) => !stack && interned(before,after,outer,name,Some(index)),
        }
    }
}

    fn resolve_parent(
        locals: &[(String, usize)],
        captured: &mut Vec<String>,
        outer: &HashSet<String>,
        name: &str,
    ) -> (out: Option<(bool, usize)>)
        requires hash_set_inv(outer), old(captured).len()<usize::MAX,
        ensures resolved(locals@,old(captured)@,final(captured)@,outer,name@,out),
    {
        // START RUST
        if let Some(reg) = lowering::local_slot(locals, name) {
            return Some((true, reg));
        }
        Some((false, upvalue_slot(captured, outer, name)?))
        // END RUST
    }

    fn child_upvalue(in_stack: bool, index: usize) -> (out: Option<Upvalue>)
        ensures out.is_some() == (index<=255),
            out.is_some() ==> out.unwrap().in_stack==in_stack
                && out.unwrap().index==index && out.unwrap().kind==0,
    {
        // START RUST
        Some(Upvalue {
            in_stack,
            index: u8::try_from(index).ok()?,
            kind: 0,
        })
        // END RUST
    }

spec fn extends(before:Seq<String>,after:Seq<String>) -> bool {
    before.len()<=after.len() && (forall |j:int| 0<=j<before.len() ==> after[j]==before[j])
}

spec fn first(slots:Seq<String>,name:Seq<char>,index:int) -> bool {
    0<=index<slots.len() && slots[index]@==name
        && (forall |j:int| 0<=j<index ==> slots[j]@!=name)
}

spec fn selects(locals:Seq<(String,usize)>,parent:Seq<String>,name:Seq<char>,d:Upvalue) -> bool {
    d.kind==0 && match lowering::lookup(locals,name,locals.len()) {
        Some(reg) => d.in_stack && d.index==reg,
        None => !d.in_stack && first(parent,name,d.index as int),
    }
}

spec fn available(locals:Seq<(String,usize)>,before:Seq<String>,outer:&HashSet<String>,name:Seq<char>) -> bool {
    match lowering::lookup(locals,name,locals.len()) {
        Some(reg) => reg<=255,
        None => visible(outer,name) || !absent(before,name),
    }
}

proof fn stable(locals:Seq<(String,usize)>,before:Seq<String>,after:Seq<String>,name:Seq<char>,d:Upvalue)
    requires extends(before,after), selects(locals,before,name,d),
    ensures selects(locals,after,name,d),
{
    if !d.in_stack {
        assert(before[d.index as int]==after[d.index as int]);
    }
}

// Construct the descriptor vector in child first-use order. Appending
// a new parent capture cannot change the selection of any earlier entry.
fn descriptors(locals:&[(String,usize)],captured:&mut Vec<String>,outer:&HashSet<String>,
               names:&[String]) -> (out:Option<Vec<Upvalue>>)
    requires
        hash_set_inv(outer), names.len()<=255, old(captured).len()+names.len()<=256,
        forall |j:int| 0<=j<names.len() ==>
            available(locals@,old(captured)@,outer,#[trigger] names@[j]@),
    ensures out.is_some(), out.unwrap().len()==names.len(),
        extends(old(captured)@,final(captured)@),
        final(captured).len()<=old(captured).len()+names.len(),
        forall |j:int| 0<=j<names.len() ==>
            selects(locals@,final(captured)@,names@[j]@,#[trigger] out.unwrap()@[j]),
{
    let mut slots = Vec::new();
    while slots.len()<names.len()
        invariant
            hash_set_inv(outer), slots.len()<=names.len()<=255,
            old(captured).len()+names.len()<=256,
            extends(old(captured)@,captured@),
            captured.len()<=old(captured).len()+slots.len(),
            forall |j:int| 0<=j<names.len() ==>
                available(locals@,old(captured)@,outer,#[trigger] names@[j]@),
            forall |j:int| 0<=j<slots.len() ==>
                selects(locals@,captured@,names@[j]@,#[trigger] slots@[j]),
        decreases names.len()-slots.len(),
    {
        let i = slots.len();
        let name = names[i].as_str();
        let ghost before = captured@;
        assert(available(locals@,before,outer,name@));
        let (stack,index) = resolve_parent(locals,captured,outer,name)?;
        let slot = child_upvalue(stack,index)?;
        assert(extends(before,captured@));
        assert(selects(locals@,captured@,name@,slot));
        let ghost prior = slots@;
        slots.push(slot);
        assert forall |j:int| 0<=j<slots.len() implies
            selects(locals@,captured@,names@[j]@,#[trigger] slots@[j]) by {
            if j<i { stable(locals@,before,captured@,names@[j]@,prior[j]); }
        }
    }
    Some(slots)
}

// Link the generated descriptor vector to the parent return optimization.
fn child_closes(locals:&[(String,usize)],captured:&mut Vec<String>,outer:&HashSet<String>,
                names:&[String]) -> (out:Option<bool>)
    requires
        hash_set_inv(outer), names.len()<=255, old(captured).len()+names.len()<=256,
        forall |j:int| 0<=j<names.len() ==>
            available(locals@,old(captured)@,outer,#[trigger] names@[j]@),
    ensures out.is_some(),
        out.unwrap() == (exists |j:int| 0<=j<names.len() &&
            lowering::lookup(locals@,#[trigger] names@[j]@,locals@.len()).is_some()),
{
    let slots = descriptors(locals,captured,outer,names)?;
    let closes = super::captures_stack(&slots);
    assert forall |j:int| 0<=j<names.len() implies
        slots@[j].in_stack == lowering::lookup(locals@,#[trigger] names@[j]@,locals@.len()).is_some() by {
        assert(selects(locals@,captured@,names@[j]@,slots@[j]));
    }
    Some(closes)
}
}
