//! MSB-first variable length input, including padded and malformed strings.
use vstd::prelude::*;

verus! {
    // Integer output is independent of the MSB-first bytecode format.
    // Check the executable digit step and the bound on the number of
    // divisions. The sign, buffer writes and sink are tested separately.
    fn decimal_step(magnitude: u64) -> (out: (u64, u8))
        ensures
            48 <= out.1 <= 57,
            magnitude == 10 * out.0 + (out.1 - 48),
            magnitude > 0 ==> out.0 < magnitude,
    {
        assert(magnitude == 10 * (magnitude / 10) + magnitude % 10);
        // START RUST
        (magnitude / 10, b'0' + (magnitude % 10) as u8)
        // END RUST
    }

    spec fn after_digits(x: int, n: nat) -> int
        decreases n,
    {
        if n == 0 { x } else { after_digits(x, (n - 1) as nat) / 10 }
    }

    proof fn decimal_magnitude_fits(x: int)
        requires 0 <= x <= 9223372036854775808,
        ensures after_digits(x, 19) == 0,
    {
        reveal_with_fuel(after_digits, 20);
    }

    fn extend_group(value: u64, byte: u8) -> (out: Option<u64>)
        ensures
            out.is_none() <==> value * 128 + byte % 128 > u64::MAX,
            out.is_some() ==> out.unwrap() == value * 128 + byte % 128,
    {
        assert(byte & 127u8 == byte % 128u8) by(bit_vector);
        assert(u64::MAX >> 7u64 == 144115188075855871u64) by(bit_vector);
        // START RUST
        if value > u64::MAX >> 7 {
            None
        } else {
            Some(value * 128 + (byte & 127) as u64)
        }
        // END RUST
    }

    spec fn parse(data: Seq<u8>, pos: int, acc: int) -> Result<(u64, usize), bool>
        decreases data.len() - pos,
    {
        if pos >= data.len() { Err(false) }
        else {
            let b = data[pos];
            let next = acc * 128 + b % 128;
            if next > u64::MAX { Err(true) }
            else if b < 128 { Ok((next as u64, (pos+1) as usize)) }
            else { parse(data, pos+1, next) }
        }
    }

    fn read_groups(data: &[u8], start: usize) -> (out: std::result::Result<(u64, usize), bool>)
        requires start <= data.len(),
        ensures
            out == parse(data@, start as int, 0),
            out.is_ok() ==> start < out.unwrap().1 <= data.len(),
    {
        reveal_with_fuel(parse, 2);
        assert(start < data.len() && data@[start as int] < 128
            ==> data@[start as int] % 128 == data@[start as int]);
        // START RUST
        if start >= data.len() {
            return Err(false);
        }
        let first = data[start];
        let mut pos = start + 1;
        if first < 128 {
            return Ok((first as u64, pos));
        }
        let mut value = (first % 128) as u64;
        while pos < data.len()
            invariant
                start <= pos <= data.len(),
                parse(data@, start as int, 0) == parse(data@, pos as int, value as int),
            decreases data.len() - pos,
        {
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
        // END RUST
    }
}
