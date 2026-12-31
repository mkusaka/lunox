//! Kernels proved by verification/varint.rs.
#[cfg(verus_keep_ghost)]
use super::*;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_none() <==> value * 128 + byte % 128 > u64::MAX,
        out.is_some() ==> out.unwrap() == value * 128 + byte % 128,
))]
pub(crate) fn extend_group(value: u64, byte: u8) -> Option<u64> {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(byte & 127u8 == byte % 128u8) by(bit_vector);
        assert(u64::MAX >> 7u64 == 144115188075855871u64) by(bit_vector);
    }
    if value > u64::MAX >> 7 {
        None
    } else {
        Some(value * 128 + (byte & 127) as u64)
    }
}

// Counts and string references commonly end at the first group. Read
// it once before entering the checked accumulation loop: extending zero
// cannot overflow. The error flag distinguishes overflow from truncation.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires start <= data.len(),
    ensures
        out == parse(data@, start as int, 0),
        out.is_ok() ==> start < out.unwrap().1 <= data.len(),
))]
pub(crate) fn read_groups(data: &[u8], start: usize) -> std::result::Result<(u64, usize), bool> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_with_fuel(parse, 2);
        assert(start < data.len() && data@[start as int] < 128
            ==> data@[start as int] % 128 == data@[start as int]);
    }
    if start >= data.len() {
        return Err(false);
    }
    let first = data[start];
    let mut pos = start + 1;
    if first < 128 {
        return Ok((first as u64, pos));
    }
    let mut value = (first % 128) as u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= pos <= data.len(),
            parse(data@, start as int, 0) == parse(data@, pos as int, value as int),
        decreases data.len() - pos,
    ))]
    while pos < data.len() {
        let byte = data[pos];
        pos += 1;
        match extend_group(value, byte) {
            Some(next) => value = next,
            None => return Err(true),
        }
        if byte < 128 {
            return Ok((value, pos));
        }
    }
    Err(false)
}

// Integer output is independent of the MSB-first bytecode format.
// Check the executable digit step and the bound on the number of
// divisions. The sign, buffer writes and sink are tested separately.
// One base-ten quotient and the corresponding ASCII digit.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        48 <= out.1 <= 57,
        magnitude == 10 * out.0 + (out.1 - 48),
        magnitude > 0 ==> out.0 < magnitude,
))]
pub(crate) fn decimal_step(magnitude: u64) -> (u64, u8) {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(magnitude == 10 * (magnitude / 10) + magnitude % 10);
    }
    (magnitude / 10, b'0' + (magnitude % 10) as u8)
}
