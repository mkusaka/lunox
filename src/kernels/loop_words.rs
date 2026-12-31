//! Kernels proved by verification/fragments/loop_words.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// Bx is an unsigned 17-bit operand above the opcode and A fields.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_some() == (op <= 127 && index <= 131071),
        out.is_some() ==> tag(out.unwrap()) == op && a_of(out.unwrap()) == base
            && bx_of(out.unwrap()) == index,
))]
pub(crate) fn bx_word(op: u32, base: u8, index: usize) -> Option<u32> {
    #[cfg(verus_keep_ghost)]
    proof! {
        if op <= 127 && index <= 131071 { decode(op,base,index as u32); }
    }
    if op > 127 || index > 131_071 {
        return None;
    }
    Some(op | ((base as u32) << 7) | ((index as u32) << 15))
}

// The generic back edge also crosses TFORCALL. End is the first
// position after the loop body, before either footer has been emitted.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() == (header < end && end-header + (generic as int) <= 131071),
        out.is_some() ==> ({
            let (prep,tail) = out.unwrap();
            tag(prep) == (if generic {75u32} else {74u32})
            && tag(tail) == (if generic {77u32} else {73u32})
            && a_of(prep)==base && a_of(tail)==base
            && header+1+bx_of(prep) == end
            && end+(generic as int)+1-bx_of(tail) == header+1
        }),
))]
pub(crate) fn loop_words(base: u8, header: usize, end: usize, generic: bool) -> Option<(u32, u32)> {
    let body = end.checked_sub(header)?.checked_sub(1)?;
    let (prep, tail, extra) = if generic { (75, 77, 2) } else { (74, 73, 1) };
    Some((
        bx_word(prep, base, body)?,
        bx_word(tail, base, body.checked_add(extra)?)?,
    ))
}
