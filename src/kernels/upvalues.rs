//! Kernels proved by verification/fragments/upvalues.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::chunk::Upvalue;
#[cfg(not(verus_keep_ghost))]
use crate::kernels::lowering::local_slot;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Slot;
#[cfg(not(verus_keep_ghost))]
use std::collections::HashSet;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_ok() == (forall |j:int| 0<=j<items.len() ==>
            valid(#[trigger] items@[j],registers@,inherited@)),
        out.is_ok() ==> out.unwrap().len()==items.len(),
        out.is_ok() ==> forall |j:int| 0<=j<items.len() ==>
            #[trigger] out.unwrap()@[j]==bound(items@[j],registers@,inherited@),
        out.is_err() ==> exists |j:int| 0<=j<items.len()
            && !valid(#[trigger] items@[j],registers@,inherited@)
            && (forall |k:int| 0<=k<j ==> valid(#[trigger] items@[k],registers@,inherited@))
            && out.unwrap_err()@ == if items@[j].in_stack {
                "invalid register"@
            } else { "invalid upvalue"@ },
))]
pub(crate) fn bind_slots(
    items: &[Upvalue],
    registers: &[Slot],
    inherited: &[Slot],
) -> std::result::Result<Vec<Slot>, &'static str> {
    let mut slots = Vec::with_capacity(items.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            slots.len()<=items.len(),
            forall |j:int| 0<=j<slots.len() ==> valid(#[trigger] items@[j],registers@,inherited@),
            forall |j:int| 0<=j<slots.len() ==> #[trigger] slots@[j]==bound(items@[j],registers@,inherited@),
        decreases items.len()-slots.len(),
    ))]
    while slots.len() < items.len() {
        let item = &items[slots.len()];
        let i = usize::from(item.index);
        let slot = if item.in_stack {
            registers.get(i).ok_or("invalid register")?
        } else {
            inherited.get(i).ok_or("invalid upvalue")?
        };
        slots.push(slot.clone());
    }
    Ok(slots)
}

// Preserve first-use order, including transitive captures from children.
#[cfg_attr(verus_keep_ghost, verus_spec(slot =>
    requires hash_set_inv(outer), old(captured).len()<usize::MAX,
    ensures interned(old(captured)@,final(captured)@,outer,name@,slot),
))]
pub(crate) fn upvalue_slot(
    captured: &mut Vec<String>,
    outer: &HashSet<String>,
    name: &str,
) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            captured@ == old(captured)@,
            i <= captured.len(),
            forall |j:int| 0<=j<i ==> captured@[j]@!=name@,
        decreases captured.len()-i,
    ))]
    while i < captured.len() {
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
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires hash_set_inv(outer), old(captured).len()<usize::MAX,
    ensures resolved(locals@,old(captured)@,final(captured)@,outer,name@,out),
))]
pub(crate) fn resolve_parent(
    locals: &[(String, usize)],
    captured: &mut Vec<String>,
    outer: &HashSet<String>,
    name: &str,
) -> Option<(bool, usize)> {
    if let Some(reg) = local_slot(locals, name) {
        return Some((true, reg));
    }
    Some((false, upvalue_slot(captured, outer, name)?))
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_some() == (index<=255),
        out.is_some() ==> out.unwrap().in_stack==in_stack
            && out.unwrap().index==index && out.unwrap().kind==0,
))]
pub(crate) fn child_upvalue(in_stack: bool, index: usize) -> Option<Upvalue> {
    Some(Upvalue {
        in_stack,
        index: u8::try_from(index).ok()?,
        kind: 0,
    })
}
