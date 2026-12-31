//! Kernels proved by verification/fragments/metamethod_site.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// Reduce the rightmost remaining pair. Its left slot becomes the
// right operand on the next visit, including after a yielding __concat.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires start + 2 <= end,
    ensures out.0 + 2 == end, out.1 + 1 == end, start <= out.0,
            out.2 == (start < out.0),
))]
pub(crate) fn concat_pair(start: usize, end: usize) -> (usize, usize, bool) {
    (end - 2, end - 1, end > start + 2)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.0 == if pc == 0 { 0int } else { pc - 1 },
        out.1 <= frame,
        out.1 == match pair {
            None => frame as int,
            Some(left) => if left + 2 <= frame { left + 2 } else { frame as int },
        },
))]
pub(crate) fn metamethod_site(pc: usize, frame: usize, pair: Option<usize>) -> (usize, usize) {
    let limit = match pair {
        Some(left) => left.saturating_add(2).min(frame),
        None => frame,
    };
    (pc.saturating_sub(1), limit)
}
