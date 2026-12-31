//! Kernels proved by verification/loops.rs.
#[cfg(verus_keep_ghost)]
use super::*;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==space(byte),
))]
pub(crate) fn number_space(byte: u8) -> bool {
    byte == b' ' || matches!(byte, 9..=13)
}

// Leave at least 54 downward steps for the last multiplication. A
// preliminary product that rounds to at most the least normal value
// then finishes at signed zero, even if it rounded upward.
#[cfg_attr(verus_keep_ghost, verus_spec(step =>
    ensures
        -1022 <= step <= 1023,
        0 < remaining ==> 0 < step <= remaining,
        remaining < 0 ==> remaining <= step < 0,
        remaining < 0 && remaining != step ==> remaining-step <= -54,
        step != remaining ==> step == -969 || step == 1023,
))]
pub(crate) fn ldexp_step(remaining: i32) -> i32 {
    if remaining < -1022 {
        -969
    } else if remaining > 1023 {
        1023
    } else {
        remaining
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.0<=out.1<=bytes.len(),
        trimmed(bytes@,out.0 as int,out.1 as int,out.2),
))]
pub(crate) fn numeric_span(bytes: &[u8]) -> (usize, usize, bool) {
    let mut lo = 0;
    let mut hi = bytes.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo<=bytes.len(),
            forall |i:int| 0<=i<lo ==> space(#[trigger] bytes@[i]),
        decreases bytes.len()-lo,
    ))]
    while lo < bytes.len() && number_space(bytes[lo]) {
        lo += 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo<=hi<=bytes.len(),
            lo<bytes.len() ==> !space(bytes@[lo as int]),
            forall |i:int| 0<=i<lo ==> space(#[trigger] bytes@[i]),
            forall |i:int| hi<=i<bytes.len() ==> space(#[trigger] bytes@[i]),
        decreases hi-lo,
    ))]
    while lo < hi && number_space(bytes[hi - 1]) {
        hi -= 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost start = lo;
    }
    let negative = lo < hi && bytes[lo] == b'-';
    if negative || (lo < hi && bytes[lo] == b'+') {
        lo += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(trimmed_at(bytes@,start as int,lo as int,hi as int,negative));
    }
    (lo, hi, negative)
}

// Accumulate toward the signed endpoint. The magnitude of i64::MIN
// cannot pass through a positive i64, even temporarily.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires if negative { value <= 0 } else { value >= 0 },
    ensures ({
        let d = byte as int - 48;
        let x = value * 10 + if negative { -d } else { d };
        &&& out.is_some() <==> (0 <= d <= 9 && i64::MIN <= x <= i64::MAX)
        &&& out.is_some() ==> out.unwrap() == x
        &&& out.is_some() ==> (if negative { out.unwrap() <= 0 } else { out.unwrap() >= 0 })
    }),
))]
pub(crate) fn signed_digit(value: i64, byte: u8, negative: bool) -> Option<i64> {
    if byte < b'0' {
        return None;
    }
    let digit = (byte - b'0') as i64;
    if digit > 9 {
        return None;
    }
    if negative {
        if value < -922337203685477580 || (value == -922337203685477580 && digit > 8) {
            return None;
        }
        Some(value * 10 - digit)
    } else {
        if value > 922337203685477580 || (value == 922337203685477580 && digit > 7) {
            return None;
        }
        Some(value * 10 + digit)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some() == (digits.len() > 0 && signed_prefix(digits@,digits@.len(),negative).is_some()),
        out.is_some() ==> out.unwrap() == signed_prefix(digits@,digits@.len(),negative).unwrap(),
))]
pub(crate) fn decimal_integer(digits: &[u8], negative: bool) -> Option<i64> {
    if digits.is_empty() {
        return None;
    }
    let mut value = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            digits.len()>0, i<=digits.len(),
            signed_prefix(digits@,i as nat,negative)==Some(value as int),
            if negative { value<=0 } else { value>=0 },
        decreases digits.len()-i,
    ))]
    while i < digits.len() {
        let parsed = signed_digit(value, digits[i], negative);
        #[cfg(verus_keep_ghost)]
        proof! {
            let n=(i+1) as nat;
            assert((n-1) as nat==i);
            assert(digits@[n-1]==digits@[i as int]);
            if parsed.is_none() {
                assert(signed_prefix(digits@,n,negative).is_none());
                invalid_stays_invalid(digits@,n,digits@.len(),negative);
            } else {
                assert(signed_prefix(digits@,n,negative)==Some(parsed.unwrap() as int));
            }
        }
        let next = parsed?;
        value = next;
        i += 1;
    }
    Some(value)
}
