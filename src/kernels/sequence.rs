//! Kernels proved by verification/fragments/sequence.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::chunk::Proto;
#[cfg(not(verus_keep_ghost))]
use crate::chunk::Upvalue;

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures
        final(code).len()==old(code).len(),
        !eligible(flags,children@,old(code)@) ==> ok && final(code)@==old(code)@,
        eligible(flags,children@,old(code)@) ==> (
            ok == (forall |j:int| 0<=j<old(code).len() ==> tag(#[trigger] old(code)@[j])<=84)
            && (ok ==> forall |j:int| 0<=j<old(code).len() ==>
                rewritten(old(code)@[j],#[trigger] final(code)@[j]))
        ),
))]
pub(crate) fn specialize_code(flags: u8, children: &[Proto], code: &mut [u32]) -> bool {
    if !return_rewrite_allowed(flags, children, code) {
        return true;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            eligible(flags,children@,old(code)@),
            i <= code.len() == old(code).len(),
            forall |j:int| 0<=j<i ==> tag(#[trigger] old(code)@[j])<=84,
            forall |j:int| 0<=j<i ==> rewritten(old(code)@[j],#[trigger] code@[j]),
            forall |j:int| i<=j<code.len() ==> #[trigger] code@[j]==old(code)@[j],
        decreases code.len()-i,
    ))]
    while i < code.len() {
        let Some(word) = specialize_return(code[i]) else {
            return false;
        };
        code[i] = word;
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed =>
    ensures allowed == eligible(flags,children@,code@),
))]
pub(crate) fn return_rewrite_allowed(flags: u8, children: &[Proto], code: &[u32]) -> bool {
    if flags > 2 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= children.len(),
            forall |j:int| 0<=j<i ==> uncaptured(children@[j].upvalues@),
        decreases children.len()-i,
    ))]
    while i < children.len() {
        if captures_stack(&children[i].upvalues) {
            return false;
        }
        i += 1;
    }
    !has_closer(code)
}

#[cfg_attr(verus_keep_ghost, verus_spec(found =>
    ensures found == !uncaptured(slots@),
))]
pub(crate) fn captures_stack(slots: &[Upvalue]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= slots.len(),
            forall |j:int| 0<=j<i ==> !slots@[j].in_stack,
        decreases slots.len()-i,
    ))]
    while i < slots.len() {
        if slots[i].in_stack {
            return true;
        }
        i += 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_spec(found =>
    ensures found == (exists |j:int| 0<=j<code.len() && closer(#[trigger] code@[j])),
))]
pub(crate) fn has_closer(code: &[u32]) -> bool {
    use crate::opcode::Opcode;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= code.len(),
            forall |j:int| 0<=j<i ==> !closer(#[trigger] code@[j]),
        decreases code.len()-i,
    ))]
    while i < code.len() {
        let op = code[i] & 127;
        if op == Opcode::Tbc as u32 || op == Opcode::Tforprep as u32 {
            return true;
        }
        i += 1;
    }
    false
}

// An uncaptured frame with no pending close needs no K bit. A nonzero
// C still adjusts hidden varargs and prevents a short return. Tail calls
// retain their argument count and adjustment regardless of arity.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_some() == (tag(word)<=84),
        out.is_some() ==> rewritten(word,out.unwrap()),
))]
pub(crate) fn specialize_return(word: u32) -> Option<u32> {
    #[cfg(verus_keep_ghost)]
    proof! {
        short_fields(word,71);
        short_fields(word,72);
        let v = word & 0xffff_7fffu32;
        assert((word>>24)==((word>>24)&255u32)
            && (v & 127u32)==(word & 127u32)
            && ((v>>7)&255u32)==((word>>7)&255u32)
            && ((v>>16)&255u32)==((word>>16)&255u32)
            && ((v>>24)&255u32)==((word>>24)&255u32)
            && (v&32768u32)==0u32)
            by(bit_vector) requires v==(word & 0xffff_7fffu32);
    }
    use crate::opcode::Opcode;
    let op = word & 127;
    if op > Opcode::Extraarg as u32 {
        return None;
    }
    if op != Opcode::Return as u32 && op != Opcode::Tailcall as u32 {
        return Some(word);
    }
    let long = word & 0xffff_7fff;
    if op == Opcode::Tailcall as u32 || word >> 24 != 0 {
        return Some(long);
    }
    let short = match (word >> 16) & 255 {
        1 => Opcode::Return0,
        2 => Opcode::Return1,
        _ => return Some(long),
    };
    Some((word & 0x00ff_7f80) | short as u32)
}
