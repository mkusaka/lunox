//! Integral binary64 values usable as instruction operands.
#[cfg(verus_keep_ghost)]
use super::*;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == integral_float(bits.to_bits_spec(), low as int, high as int),
        out.is_some() ==> low <= out.unwrap() <= high,
))]
#[allow(clippy::manual_range_contains)]
pub(crate) fn small_float(bits: f64, low: i32, high: i32) -> Option<i64> {
    let bits = bits.to_bits();
    let exponent = (bits >> 52) & 0x7ff;
    let fraction = bits & 0x000f_ffff_ffff_ffff;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(integral_float);
        fraction_bound(bits);
    }
    let abs = if exponent == 0 && fraction == 0 {
        0
    } else {
        // Neither a nonzero magnitude below 1 nor one above 2^32-1
        // can fit in an i32-bounded interval.
        if exponent < 1023 || exponent > 1054 {
            return None;
        }
        let shift = 1075 - exponent;
        let significand = fraction | (1 << 52);
        let abs = significand >> shift;
        if (abs << shift) != significand {
            return None;
        }
        abs
    };
    #[cfg(verus_keep_ghost)]
    proof! { magnitude_bound(exponent, fraction, abs); }
    let n = if bits >> 63 != 0 {
        -(abs as i64)
    } else {
        abs as i64
    };
    if low as i64 <= n && n <= high as i64 {
        Some(n)
    } else {
        None
    }
}

// Retain infinities, but leave zero (either sign) and NaN to the VM.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == may_fold_float(n.to_bits_spec()),
))]
pub(crate) fn foldable_float(n: f64) -> bool {
    let bits = n.to_bits();
    #[cfg(verus_keep_ghost)]
    proof! { foldable_magnitude(bits); }
    let magnitude = bits & 0x7fff_ffff_ffff_ffff;
    magnitude != 0 && magnitude <= 0x7ff0_0000_0000_0000
}
