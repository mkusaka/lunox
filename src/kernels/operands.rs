//! Kernels proved by verification/assignment.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// Unlike registers, constant operands can use every eight-bit value.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == (index <= 255),
))]
pub(crate) fn short_constant(index: usize) -> bool {
    u8::try_from(index).is_ok()
}

// A register index has eight bits but 255 is reserved. The high-water
// mark counts slots, so a frame may have size 255 and use register 254.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() == (dest < 255),
        out.is_some() ==> out.unwrap() >= current && out.unwrap() > dest,
        out.is_some() ==> out.unwrap() == current || out.unwrap() == dest+1,
))]
pub(crate) fn frame_size(current: u8, dest: usize) -> Option<u8> {
    let end = u8::try_from(dest).ok()?.checked_add(1)?;
    Some(current.max(end))
}

// Mirror the short-circuit test in validate::register_span. Subtraction
// must be safe even when a malformed instruction supplies base > top.
// Empty fixed result lists may start at the frame boundary. Neither
// arithmetic overflow nor an out-of-frame empty range should be accepted.
#[cfg_attr(verus_keep_ghost, verus_spec(fits =>
    ensures fits == (base as int + len as int <= top as int),
))]
pub(crate) fn register_span(base: usize, len: usize, top: usize) -> bool {
    base <= top && len <= top - base
}

// Fixed-result composition. The callee is already resolved and receives
// exactly its fixed parameters. It shares no mutable state with the caller.
// Fixed results encode their arity plus one. Only an open consumer
// consumes the top established by the preceding producer.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        count == 0 ==> out == *old(top) && final(top).is_none(),
        count != 0 ==> *final(top) == *old(top) && match out {
            Some(end) => end == start + count - 1,
            None => start + count - 1 > usize::MAX,
        },
))]
pub(crate) fn result_end(top: &mut Option<usize>, start: usize, count: usize) -> Option<usize> {
    if count == 0 {
        top.take()
    } else {
        start.checked_add(count - 1)
    }
}

// The top an open result list leaves.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some()==(start+results<=usize::MAX),
        out.is_some() ==> out.unwrap()==start+results,
))]
pub(crate) fn open_top(start: usize, results: usize) -> Option<usize> {
    start.checked_add(results)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.0 <= registers, out.0 + out.1 == end,
        end <= registers ==> out.1 == 0,
        end > registers ==> out.0 == registers,
))]
pub(crate) fn split_range(end: usize, registers: usize) -> (usize, usize) {
    (end.min(registers), end.saturating_sub(registers))
}

// next is the PC after fetching the branch. Use unsigned magnitude for
// backwards jumps, including the most negative representable offset.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures match out {
        Some(pc) => pc == next + offset && pc < code_len,
        None => next + offset < 0 || next + offset >= code_len,
    },
))]
pub(crate) fn branch_target(next: usize, offset: i64, code_len: usize) -> Option<usize> {
    let distance = usize::try_from(offset.abs_diff(0)).ok()?;
    let pc = if offset < 0 {
        next.checked_sub(distance)?
    } else {
        next.checked_add(distance)?
    };
    (pc < code_len).then_some(pc)
}
