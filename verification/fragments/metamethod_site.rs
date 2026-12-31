//! Pure runtime kernels for the pairwise CONCAT continuation.
use vstd::prelude::*;

verus! {
    pub(crate) fn concat_pair(start: usize, end: usize) -> (out: (usize, usize, bool))
        requires start + 2 <= end,
        ensures out.0 + 2 == end, out.1 + 1 == end, start <= out.0,
                out.2 == (start < out.0),
    {
        // START RUST
        (end - 2, end - 1, end > start + 2)
        // END RUST
    }

    pub(crate) fn metamethod_site(pc: usize, frame: usize, pair: Option<usize>) -> (out: (usize, usize))
        ensures
            out.0 == if pc == 0 { 0int } else { pc - 1 },
            out.1 <= frame,
            out.1 == match pair {
                None => frame as int,
                Some(left) => if left + 2 <= frame { left + 2 } else { frame as int },
            },
    {
        // START RUST
        let limit = match pair {
            Some(left) => left.saturating_add(2).min(frame),
            None => frame,
        };
        (pc.saturating_sub(1), limit)
        // END RUST
    }
}
