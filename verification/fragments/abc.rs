//! ABC assembly shared by register and continuation proofs.
use vstd::prelude::*;

verus! {
    fn abc_bits(op: u8, a: u8, b: u8, c: u8, k: bool) -> (word: u32)
        requires op < 128,
        ensures
            (word&127u32)==op, ((word>>7)&255u32)==a,
            ((word>>16)&255u32)==b, ((word>>24)&255u32)==c,
            (word & 32768u32 != 0)==k,
    {
        proof {
            assert(((a as u32)<<7) <= 32640u32 && ((k as u32)<<15) <= 32768u32
                && ((b as u32)<<16) <= 16711680u32 && ((c as u32)<<24) <= 4278190080u32)
                by(bit_vector);
            let w = ((op as u32) + ((a as u32)<<7) + ((k as u32)<<15)
                + ((b as u32)<<16) + ((c as u32)<<24)) as u32;
            assert(w & 127u32 == op as u32 && (w>>7) & 255u32 == a as u32
                && (w>>16) & 255u32 == b as u32 && (w>>24) & 255u32 == c as u32
                && (w & 32768u32 != 0u32) == k) by(bit_vector)
                requires w == ((op as u32) + ((a as u32)<<7) + ((k as u32)<<15)
                    + ((b as u32)<<16) + ((c as u32)<<24)) as u32, op < 128u8;
        }
        // START RUST
        (op as u32) + ((a as u32) << 7) + ((k as u32) << 15) + ((b as u32) << 16) + ((c as u32) << 24)
        // END RUST
    }

pub(super) fn encode(op:u8,a:u8,b:u8,c:u8,k:bool) -> (word:u32)
    requires op < 128,
    ensures
        (word&127u32)==op, ((word>>7)&255u32)==a,
        ((word>>16)&255u32)==b, ((word>>24)&255u32)==c,
        (word & 32768u32 != 0)==k,
{
    abc_bits(op,a,b,c,k)
}
}
