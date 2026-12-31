//! Kernels proved by verification/fragments/lowering.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// Encode the arithmetic operand separately from the original argument
// and argument order for MMBINI. A right-hand subtraction or left shift
// uses the negated immediate with ADDI or SHRI.
#[derive(Clone, Copy)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Immediate {
    pub(crate) op: u32,
    pub(crate) fast: u8,
    pub(crate) original: u8,
    pub(crate) event: u8,
    pub(crate) flip: bool,
}

// Events ADD..IDIV map to numeric constants. BAND, BOR and BXOR
// require integer constants. Only commutative events permit reversal.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() == allowed(event,flip,integer),
        out.is_some() ==> out.unwrap() == event,
))]
pub(crate) fn indexed_event(event: usize, flip: bool, integer: bool) -> Option<u8> {
    match (event, flip, integer) {
        (6, _, _) | (8, _, _) | (7, false, _) | (9..=12, false, _) | (13..=15, _, true) => {
            Some(event as u8)
        }
        _ => None,
    }
}

// ADDK..BXORK (22..=31) are followed by MMBINK (48).
#[cfg_attr(verus_keep_ghost, verus_spec(pair =>
    requires 6 <= event <= 15,
    ensures
        tag(pair.0) == event+16, a_of(pair.0) == dest, b_of(pair.0) == reg,
        c_of(pair.0) == index, pair.0 & 32768u32 == 0,
        tag(pair.1) == 48, a_of(pair.1) == reg, b_of(pair.1) == index,
        c_of(pair.1) == event, (pair.1 & (1u32 << 15) != 0) == flip,
))]
pub(crate) fn indexed_pair(event: u8, flip: bool, dest: u8, reg: u8, index: u8) -> (u32, u32) {
    #[cfg(verus_keep_ghost)]
    proof! {
        fields((event+16) as u32,dest,reg,index);
        let w = packed(48,reg,index,event) | ((flip as u32) << 15);
        assert(w & 127u32 == 48u32 && (w >> 7) & 255u32 == reg as u32
            && (w >> 16) & 255u32 == index as u32 && (w >> 24) & 255u32 == event as u32
            && (w & (1u32 << 15) != 0u32) == flip) by(bit_vector)
            requires w == 48u32 | ((reg as u32) << 7) | ((index as u32) << 16)
                | ((event as u32) << 24) | ((flip as u32) << 15);
    }
    let op = 16 + event as u32;
    let word = op | ((dest as u32) << 7) | ((reg as u32) << 16) | ((index as u32) << 24);
    let helper = 48 | ((reg as u32) << 7) | ((index as u32) << 16) | ((event as u32) << 24);
    (word, helper | ((flip as u32) << 15))
}

// The arithmetic opcode may negate an immediate (SUB via ADDI, SHL via
// SHRI), but MMBINI must still carry the original signed operand.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() == (-127 <= value <= 128 && (!negate || value <= 127)),
        out.is_some() ==> out.unwrap().1 == value+127
             && out.unwrap().0 == if negate { 127-value } else { value+127 },
))]
pub(crate) fn immediate_pair(value: i64, negate: bool) -> Option<(usize, usize)> {
    let original = u8::try_from(value.checked_add(127)?).ok()?;
    let fast = if negate {
        254u8.checked_sub(original)?
    } else {
        original
    };
    Some((fast.into(), original.into()))
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_some() == encodable(event,flip,value),
        out.is_some() ==> correct(out.unwrap(),event,flip,value),
))]
pub(crate) fn immediate(event: usize, flip: bool, value: i64) -> Option<Immediate> {
    let (op, negate) = match (event, flip) {
        (6, _) => (21, false),
        (7, false) => (21, true),
        (16, true) => (32, false),
        (16, false) => (33, true),
        (17, false) => (33, false),
        _ => return None,
    };
    let (fast, original) = immediate_pair(value, negate)?;
    Some(Immediate {
        op,
        fast: fast as u8,
        original: original as u8,
        event: event as u8,
        flip,
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(code).len() <= usize::MAX-2,
    ensures final(code)@ == emitted(old(code)@,i,dest,reg),
))]
pub(crate) fn emit_immediate(code: &mut Vec<u32>, i: Immediate, dest: u8, reg: u8) {
    code.push(i.op | ((dest as u32) << 7) | ((reg as u32) << 16) | ((i.fast as u32) << 24));
    let helper = 47 | ((reg as u32) << 7) | ((i.original as u32) << 16) | ((i.event as u32) << 24);
    code.push(helper | ((i.flip as u32) << 15));
}

// Lexical bindings have strictly increasing register numbers, with
// gaps for hidden loop controls. Each descending debug slot removes
// exactly its own binding and leaves all lower ones available.
// Closing a debug slot consumes the last lexical binding only when
// both refer to that register. Hidden loop controls have no binding.
#[cfg_attr(verus_keep_ghost, verus_spec(next =>
    requires
        n <= locals.len(),
        n > 0 ==> locals@[n - 1].1 <= reg,
        forall |i:int| 0 <= i < n - 1 ==> #[trigger] locals@[i].1 < locals@[n - 1].1,
    ensures
        next <= n,
        next < n ==> next + 1 == n && locals@[next as int].1 == reg,
        forall |i:int| 0 <= i < next ==> #[trigger] locals@[i].1 < reg,
        forall |i:int| 0 <= i < n ==> (#[trigger] locals@[i].1 == reg <==> i == next),
))]
pub(crate) fn ending_binding(locals: &[(String, usize)], n: usize, reg: usize) -> usize {
    if n > 0 && locals[n - 1].1 == reg {
        n - 1
    } else {
        n
    }
}

/// Search active locals from newest to oldest to respect shadowing.
#[cfg_attr(verus_keep_ghost, verus_spec(slot =>
    ensures slot == lookup(locals@, name@, locals@.len()),
))]
pub(crate) fn local_slot(locals: &[(String, usize)], name: &str) -> Option<usize> {
    let mut n = locals.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= locals.len(),
            lookup(locals@, name@, n as nat) == lookup(locals@, name@, locals@.len()),
        decreases n,
    ))]
    while n != 0 {
        n -= 1;
        if locals[n].0.as_str() == name {
            return Some(locals[n].1);
        }
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires old(code).len() <= usize::MAX - 2,
    ensures
        ok == (6 <= event <= 17),
        !ok ==> final(code)@ == old(code)@,
        ok ==> final(code)@ == old(code)@.push(packed((event+28) as u32,dest,lhs,rhs))
                                        .push(packed(46,lhs,rhs,event as u8)),
))]
pub(crate) fn emit_register(code: &mut Vec<u32>, event: usize, dest: u8, lhs: u8, rhs: u8) -> bool {
    let op = match event {
        6..=17 => 28 + event as u32,
        _ => return false,
    };
    code.push(op | ((dest as u32) << 7) | ((lhs as u32) << 16) | ((rhs as u32) << 24));
    code.push(46 | ((lhs as u32) << 7) | ((rhs as u32) << 16) | ((event as u32) << 24));
    true
}
