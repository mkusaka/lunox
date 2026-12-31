//! Kernels proved by verification/fragments/constants.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::chunk::MAX_SHORT_STRING;
#[cfg(not(verus_keep_ghost))]
use crate::kernels::operands::short_constant;
#[cfg(not(verus_keep_ghost))]
use crate::opcode::Instruction;

// Both definitions and references charge the full decoded string length.
#[cfg_attr(verus_keep_ghost, verus_spec(left =>
    ensures left.is_some() == (len <= remaining),
        left.is_some() ==> left.unwrap() == remaining-len,
))]
pub(crate) fn string_budget(remaining: usize, len: usize) -> Option<usize> {
    remaining.checked_sub(len)
}

// Literal payloads include a terminator, and string indices are one-based.
// The input is either a budgeted length or an index into allocated storage.
#[cfg_attr(verus_keep_ghost, verus_spec(value =>
    requires n < u64::MAX,
    ensures value == n+1, value > 0,
))]
pub(crate) fn string_field(n: usize) -> u64 {
    n as u64 + 1
}

// Check both operands before emitting either word. LOADK has a 17-bit Bx.
// In the extended form only the following EXTRAARG carries the index.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() == (dest < 255 && index < 33554432),
        out.is_some() ==> ({
            let (w,extra) = out.unwrap();
            a_of(w.0) == dest &&
            if index < 131072 {
                tag(w.0) == 3 && bx_of(w.0) == index && extra.is_none()
            } else {
                tag(w.0) == 4 && bx_of(w.0) == 0 && extra.is_some()
                && tag(extra.unwrap().0) == 84 && delta(extra.unwrap().0)+16777215 == index
            }
        }),
))]
pub(crate) fn constant_words(
    dest: usize,
    index: usize,
) -> Option<(Instruction, Option<Instruction>)> {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(1usize << 25 == 33554432usize) by(bit_vector);
        assert(1usize << 17 == 131072usize) by(bit_vector);
        if dest < 255 && index < 33554432 {
            decode(dest as u32,index as u32);
        }
    }
    use crate::opcode::Opcode;
    if dest >= 255 || index >= (1 << 25) {
        return None;
    }
    let a = (dest as u32) << 7;
    let k = index as u32;
    if index < (1 << 17) {
        Some((Instruction(Opcode::Loadk as u32 | a | (k << 15)), None))
    } else {
        let load = Instruction(Opcode::Loadkx as u32 | a);
        let extra = Instruction(Opcode::Extraarg as u32 | (k << 7));
        Some((load, Some(extra)))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out == (len <= 40 && index <= 255),
        !out == (len > 40 || index > 255),
))]
pub(crate) fn can_emit_self(index: usize, len: usize) -> bool {
    len <= MAX_SHORT_STRING && short_constant(index)
}
