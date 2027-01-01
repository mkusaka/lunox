//! Kernels proved by verification/flow.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::opcode::Instruction;

#[path = "fetch_at.rs"]
mod exact;
use exact::fetch_at;

// These transitions are shared with the control-flow harnesses. A jump's
// offset is relative to the next word, including the JMP in a test pair.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some()==(*old(pc)<code.len()),
        out.is_some() ==> out.unwrap().0==code@[*old(pc) as int],
        *final(pc)==*old(pc)+(if *old(pc)<code.len() {1int} else {0int}),
))]
pub(crate) fn fetch_word(code: &[u32], pc: &mut usize) -> Option<Instruction> {
    Some(Instruction(fetch_at(code, pc)?))
}

// EXTRAARG is the last opcode in Lua 5.5. Missing words leave the PC
// alone. An in-bounds word is consumed even if its tag is wrong.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_ok()==(*old(pc)<code.len() && tag(code@[*old(pc) as int])==84),
        out.is_ok() ==> out.unwrap()==delta(code@[*old(pc) as int])+16777215,
        *final(pc)==*old(pc)+(if *old(pc)<code.len() {1int} else {0int}),
))]
pub(crate) fn fetch_extra_index(
    code: &[u32],
    pc: &mut usize,
) -> core::result::Result<usize, &'static str> {
    let word = fetch_word(code, pc).ok_or("missing instruction")?;
    match word.0 & 127 {
        84 => Ok(word.ax()),
        0..=83 => Err("expected EXTRAARG"),
        _ => Err("invalid opcode"),
    }
}
