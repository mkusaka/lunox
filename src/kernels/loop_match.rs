//! Kernels proved by verification/flow.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::opcode::Instruction;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out==(a_of(prep.0)==a_of(tail.0)
            && bx_of(prep.0)+(if generic {2int} else {1int})==bx_of(tail.0)),
))]
pub(crate) fn loop_matches(prep: Instruction, tail: Instruction, generic: bool) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        let w=prep.0;
        assert(((w>>15)&131071u32)<=131071u32) by(bit_vector);
    }
    prep.a() == tail.a() && prep.bx() + if generic { 2 } else { 1 } == tail.bx()
}
