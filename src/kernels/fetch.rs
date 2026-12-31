//! Kernels proved by verification/flow.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::opcode::Instruction;

// These transitions are shared with the control-flow harnesses. A jump's
// offset is relative to the next word, including the JMP in a test pair.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some()==(*old(pc)<code.len()),
        out.is_some() ==> out.unwrap().0==code@[*old(pc) as int],
        *final(pc)==*old(pc)+(if *old(pc)<code.len() {1int} else {0int}),
))]
pub(crate) fn fetch_word(code: &[u32], pc: &mut usize) -> Option<Instruction> {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(code.len()<=usize::MAX);
    }
    let word = *code.get(*pc)?;
    *pc += 1;
    Some(Instruction(word))
}
