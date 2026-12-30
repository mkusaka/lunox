//! Frame arithmetic for fixed register ranges. Dynamic result lengths are
//! checked separately by the VM. Kani covers the production Rust predicates.
use vstd::prelude::*;

verus! {
    // Mirror the short-circuit test in validate::register_span. Subtraction
    // must be safe even when a malformed instruction supplies base > top.
    fn register_span(base: usize, len: usize, top: usize) -> (fits: bool)
        ensures fits == (base as int + len as int <= top as int),
    {
        // START RUST
        base <= top && len <= top - base
        // END RUST
    }

    fn range_member(base: usize, len: usize, top: usize, index: usize) -> (reg: usize)
        requires
            base as int + len as int <= top as int,
            index < len,
        ensures base <= reg < top, reg == base as int + index as int,
    {
        base + index
    }

    // A CALL with B,C nonzero reads its callee and B-1 arguments, then
    // overwrites the same base with C-1 results. C=1 writes no registers.
    proof fn fixed_call(a: int, b: int, c: int, top: int, i: int)
        requires
            0 <= a, 1 <= b, 1 <= c,
            a + b <= top, a + c - 1 <= top,
        ensures
            a < top,
            0 <= i < b - 1 ==> a < a + 1 + i < top,
            0 <= i < c - 1 ==> a <= a + i < top,
    {}

    // TFORCALL needs 3 control slots and at least one iterator result.
    // The following TFORLOOP can always access the first result.
    proof fn iterator_results(a: int, c: int, top: int, i: int)
        requires 0 <= a, c >= 1, a + 3 + c <= top,
        ensures
            a + 4 <= top,
            0 <= i < c ==> a + 3 <= a + 3 + i < top,
    {}
}
