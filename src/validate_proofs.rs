//! Kani properties for the arithmetic used by the structural validator.
//! These do not model the values stored in a register or control-flow reachability.
use super::*;

// Use widened arithmetic as the oracle, independently of the validator's
// subtraction and short-circuiting. The index represents any range member.
#[kani::proof]
fn spans_accept_exactly_in_frame_ranges() {
    let base: usize = kani::any();
    let len: usize = kani::any();
    let top: usize = kani::any();
    let index: usize = kani::any();
    let valid = register_span(base, len, top);
    assert!(valid == (base as u128 + len as u128 <= top as u128));
    if valid && index < len {
        assert!(base + index < top);
    }
}

#[kani::proof]
fn branches_accept_exactly_in_code_destinations() {
    let next: usize = kani::any();
    let offset: i64 = kani::any();
    let code_len: usize = kani::any();
    let dest = next as i128 + offset as i128;
    match branch_target(next, offset, code_len) {
        Some(pc) => {
            assert!(pc < code_len);
            assert!(pc as i128 == dest);
        }
        None => assert!(dest < 0 || dest >= code_len as i128),
    }
}

// Check the wire-format bias and the next-PC convention together. Avoid
// constructing a Proto so every instruction word and code length fit the proof.
#[kani::proof]
fn jump_from_encoded_word_uses_post_fetch_pc() {
    let word: u32 = kani::any();
    let code_len: usize = kani::any();
    let pc: usize = kani::any();
    kani::assume(pc < code_len);
    let expected = pc as i128 + 1 + i128::from(word >> 7) - 16_777_215;
    let actual = branch_target(pc + 1, Instruction(word).sj(), code_len);
    assert!(actual.is_some() == (0 <= expected && expected < code_len as i128));
    if let Some(target) = actual {
        assert!(target as i128 == expected);
    }
}
