//! C number payloads preserve the entire binary64 representation.
//! Do not convert the signed protocol word through floating-point arithmetic.
pub(super) fn encode(value: f64) -> i64 {
    value.to_bits() as i64
}

pub(super) fn decode(word: i64) -> f64 {
    f64::from_bits(word as u64)
}

#[cfg(kani)]
#[kani::proof]
fn number_bits_round_trip() {
    let word = kani::any::<i64>();
    let value = decode(word);
    assert_eq!(value.to_bits(), word as u64);
    assert_eq!(encode(value), word);
}

#[test]
fn signed_zero_and_nan_payloads() {
    for bits in [
        0_u64,
        1 << 63,
        0x7ff0_0000_0000_0001,
        0xfff0_0000_0000_0001,
        0x7ff8_0000_0000_1234,
        0xfff8_0000_0000_1234,
    ] {
        let word = encode(f64::from_bits(bits));
        assert_eq!(word as u64, bits);
        assert_eq!(decode(word).to_bits(), bits);
    }
}
