//! Mathematical correction from truncating to Lua floor division.
//! The i64::MIN / -1 wrapping case is tested separately in the implementation.
use vstd::prelude::*;

verus! {
    spec fn needs_correction(r: int, b: int) -> bool {
        (r < 0 && b > 0) || (r > 0 && b < 0)
    }

    spec fn floor_quotient(q: int, r: int, b: int) -> int {
        if needs_correction(r, b) { q - 1 } else { q }
    }

    spec fn floor_remainder(r: int, b: int) -> int {
        if needs_correction(r, b) { r + b } else { r }
    }

    proof fn floor_laws(a: int, b: int, q: int, r: int)
        requires
            b != 0,
            a == q * b + r,
            b > 0 ==> -b < r < b,
            b < 0 ==> b < r < -b,
        ensures
            a == floor_quotient(q, r, b) * b + floor_remainder(r, b),
            b > 0 ==> 0 <= floor_remainder(r, b) < b,
            b < 0 ==> b < floor_remainder(r, b) <= 0,
    {
        if needs_correction(r, b) {
            assert((q - 1) * b + (r + b) == q * b + r) by (nonlinear_arith);
        }
    }
}
