//! MSB-first variable length input, including padded and malformed strings.
use vstd::prelude::*;

verus! {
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
        // START RUST
        let mut pos = start;
        let mut value = 0u64;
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
