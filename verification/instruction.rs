//! Bit layout lemmas for Lua 5.5. Run with verus --crate-type lib verification/instruction.rs.
use vstd::prelude::*;

verus! {
    pub proof fn abc_partition(word: u32)
        ensures
            word == ((word & 127u32)
                | (((word >> 7) & 255u32) << 7)
                | (((word >> 15) & 1u32) << 15)
                | (((word >> 16) & 255u32) << 16)
                | ((word >> 24) << 24)),
    {
        assert(word == ((word & 127u32)
            | (((word >> 7) & 255u32) << 7)
            | (((word >> 15) & 1u32) << 15)
            | (((word >> 16) & 255u32) << 16)
            | ((word >> 24) << 24))) by (bit_vector);
    }

    pub proof fn register_roundtrip(op: u32, reg: u32, rest: u32)
        requires op < 128, reg < 256, rest < 131072,
        ensures (((op | (reg << 7) | (rest << 15)) >> 7) & 255u32) == reg,
    {
        assert((((op | (reg << 7) | (rest << 15)) >> 7) & 255u32) == reg)
            by (bit_vector)
            requires op < 128, reg < 256, rest < 131072;
    }
}
