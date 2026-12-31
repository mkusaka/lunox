//! Kernels proved by verification/hexadecimal.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// An exponent can exceed the host integer range and still describe
// a valid literal. Continue validating digits after saturation.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() == (digits.len()>0 && valid(digits@,digits@.len())),
        out.is_some() ==> out.unwrap() == (if negative {
            -clip(decimal(digits@,digits@.len()))
        } else {clip(decimal(digits@,digits@.len()))}),
))]
pub(crate) fn exponent_digits(digits: &[u8], negative: bool) -> Option<i64> {
    if digits.is_empty() {
        return None;
    }
    let mut n = 0_i64;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0<digits.len(), i<=digits.len(), valid(digits@,i as nat),
            0<=n, n==clip(decimal(digits@,i as nat)),
        decreases digits.len()-i,
    ))]
    while i < digits.len() {
        let byte = digits[i];
        if byte < b'0' {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!valid(digits@,digits@.len()));
            }
            return None;
        }
        let digit = (byte - b'0') as i64;
        if digit > 9 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!valid(digits@,digits@.len()));
            }
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(decimal(digits@,(i+1) as nat)==10*decimal(digits@,i as nat)+digit);
            assert forall |j:int| 0<=j<=i implies 48<=#[trigger] digits@[j]<=57 by {
                if j<i { assert(48<=digits@[j]<=57); }
            }
        }
        if n > i64::MAX / 10 || (n == i64::MAX / 10 && digit > i64::MAX % 10) {
            n = i64::MAX;
        } else {
            n = n * 10 + digit;
        }
        i += 1;
    }
    Some(if negative { -n } else { n })
}
