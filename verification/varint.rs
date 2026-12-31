//! MSB-first variable length input, including padded and malformed strings.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/varint.rs"]
mod kernels;
use kernels::*;

verus! {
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

}
