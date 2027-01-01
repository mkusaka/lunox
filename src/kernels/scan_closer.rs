#[cfg(verus_keep_ghost)]
use crate::tag;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(found =>
    requires start <= code.len(),
    ensures found == (exists |i: int| start <= i < code.len()
        && (tag(#[trigger] code@[i]) == 55 || tag(code@[i]) == 75)),
))]
pub(crate) fn has_closer_since(code: &[u32], start: usize) -> bool {
    use crate::opcode::Opcode;
    let mut i = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant start <= i <= code.len(),
            forall |j: int| start <= j < i ==> tag(#[trigger] code@[j]) != 55 && tag(code@[j]) != 75,
        decreases code.len()-i,
    ))]
    while i < code.len() {
        let op = code[i] & 127;
        if op == Opcode::Tbc as u32 || op == Opcode::Tforprep as u32 {
            return true;
        }
        i += 1;
    }
    false
}
