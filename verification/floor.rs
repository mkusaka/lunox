//! Machine division, including the signed minimum and division by zero.
use vstd::prelude::*;

verus! {
    // Rust truncates division toward zero. Verus specification division
    // is Euclidean. First establish both sign cases for a magnitude.
    proof fn magnitude(x:int, b:int)
        requires 0 <= x, b != 0,
        ensures
            x == (x/b)*b + x%b,
            b > 0 ==> 0 <= x%b < b && 0 <= x/b <= x && (b > 1 && x > 0 ==> x/b < x),
            b < 0 ==> 0 <= x%b < -b && -x <= x/b <= 0 && (b < -1 && x > 0 ==> -x < x/b),
    {
        if b > 0 {
            assert(x == (x/b)*b + x%b && 0 <= x%b < b && 0 <= x/b <= x
                && (b > 1 && x > 0 ==> x/b < x))
                by(nonlinear_arith) requires b > 0, x >= 0;
        } else {
            assert(x == (x/b)*b + x%b && 0 <= x%b < -b && -x <= x/b <= 0
                && (b < -1 && x > 0 ==> -x < x/b))
                by(nonlinear_arith) requires b < 0, x >= 0;
        }
    }

    spec fn quotient(a:int, b:int) -> int
        recommends b != 0,
    {
        if a < 0 { -((-a)/b) } else { a/b }
    }

    spec fn residue(a:int, b:int) -> int
        recommends b != 0,
    {
        if a < 0 { -((-a)%b) } else { a%b }
    }

    proof fn truncation(a:int, b:int)
        requires i64::MIN <= a <= i64::MAX, i64::MIN <= b <= i64::MAX,
            b != 0, a != i64::MIN || b != -1,
        ensures
            i64::MIN <= quotient(a,b) <= i64::MAX,
            quotient(a,b) == i64::MIN ==> residue(a,b) == 0,
            a == quotient(a,b)*b + residue(a,b),
            b > 0 ==> -b < residue(a,b) < b,
            b < 0 ==> b < residue(a,b) < -b,
    {
        if a < 0 {
            magnitude(-a, b);
            assert(quotient(a,b)*b == -(((-a)/b)*b))
                by(nonlinear_arith) requires quotient(a,b) == -((-a)/b);
            if b == 1 { assert((-a)%1 == 0) by(nonlinear_arith); }
        } else {
            magnitude(a, b);
        }
    }

    proof fn correction(a:int, b:int, q:int, r:int)
        requires
            i64::MIN <= b <= i64::MAX, b != 0,
            a == q*b + r,
            b > 0 ==> -b < r < b,
            b < 0 ==> b < r < -b,
            r != 0, (r < 0) != (b < 0),
        ensures
            a == (q-1)*b + (r+b),
            b > 0 ==> 0 <= r+b < b,
            b < 0 ==> b < r+b <= 0,
    {
        assert((q-1)*b + (r+b) == q*b+r) by(nonlinear_arith);
    }

    proof fn sign(x:i64)
        ensures (x >> 63) == (if x < 0 { -1i64 } else { 0i64 }),
    {
        assert((x >> 63) == (if x < 0 { -1i64 } else { 0i64 })) by(bit_vector);
    }

    // This projection also supplies a deterministic transition for
    // the register machine. Its floor law follows from floor_pair.
    pub(crate) closed spec fn result(a:i64, b:i64) -> (i64, i64)
        recommends b != 0,
    {
        if a == i64::MIN && b == -1 {
            (i64::MIN, 0)
        } else {
            let q = quotient(a as int,b as int);
            let r = residue(a as int,b as int);
            if r != 0 && (r < 0) != (b < 0) {
                ((q-1) as i64, (r+b) as i64)
            } else {
                (q as i64, r as i64)
            }
        }
    }

    pub(crate) fn nonzero_pair(a:i64,b:i64) -> (pair:(i64,i64))
        requires b != 0,
        ensures
            pair == result(a,b),
            (a!=i64::MIN || b!= -1) ==> a==pair.0*b+pair.1,
    {
        floor_pair(a,b).unwrap()
    }

    fn floor_pair(a: i64, b: i64) -> (pair: Option<(i64, i64)>)
        ensures
            pair.is_none() <==> b == 0,
            b != 0 ==> pair == Some(result(a,b)),
            match pair {
                None => true,
                Some((q,r)) =>
                    (if a == i64::MIN && b == -1 { q == i64::MIN && r == 0 }
                     else { a == q*b+r })
                    && (b > 0 ==> 0 <= r < b)
                    && (b < 0 ==> b < r <= 0),
            },
    {
        proof {
            if b != 0 && (a != i64::MIN || b != -1) {
                truncation(a as int,b as int);
                let q = quotient(a as int,b as int);
                let r = residue(a as int,b as int);
                sign(r as i64);
                sign(b);
                if r != 0 && (r < 0) != (b < 0) {
                    correction(a as int,b as int,q,r);
                }
            }
        }
        // START RUST
        if b == 0 {
            return None;
        }
        if a == i64::MIN && b == -1 {
            return Some((i64::MIN, 0));
        }
        let q = a / b;
        let r = a % b;
        // Arithmetic right shift yields the sign mask, even for i64::MIN.
        if r != 0 && (r >> 63) != (b >> 63) {
            Some((q - 1, r + b))
        } else {
            Some((q, r))
        }
        // END RUST
    }
}
