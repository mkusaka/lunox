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

// Independent numeric wire positions are checked against lopcodes.h when
// preparing the reference interpreter. Quantify all operands and tags.
#[kani::proof]
fn open_result_flow_matches_wire_layout() {
    let word: u32 = kani::any();
    let tag = word % 128;
    let a = (word / 128 % 256) as usize;
    let b = word / 65536 % 256;
    let c = word / 16777216;
    let result = top_flow(Instruction(word));
    assert_eq!(result.is_ok(), tag < 85);
    if let Ok((input, output)) = result {
        let consumes = (matches!(tag, 68..=70) && b == 0) || (tag == 78 && b % 64 == 0);
        let produces = tag == 69 || (matches!(tag, 68 | 80) && c == 0);
        assert_eq!(input, consumes.then_some(a + usize::from(tag != 70)));
        assert_eq!(output, produces.then_some(a));
    }
}

// A target may not consume a predecessor's open list or begin inside an
// instruction suffix, a generic loop pair or the variadic prologue.
#[kani::proof]
fn every_branch_entry_checks_the_wire_obligations() {
    let word: u32 = kani::any();
    let tag = word & 127;
    let count = (word >> 16) & 255;
    let needs_top = (matches!(tag, 68..=70) && count == 0) || (tag == 78 && count & 63 == 0);
    let forbidden = matches!(tag, 46..=48 | 77 | 83 | 84);
    assert_eq!(
        check_entry(Instruction(word)).is_ok(),
        tag < 85 && !needs_top && !forbidden
    );
}

#[kani::proof]
fn open_adjacency_handles_all_pending_bases() {
    let previous = kani::any::<bool>().then_some(kani::any::<usize>());
    let word = Instruction(kani::any());
    let result = advance_top(previous, word);
    let Ok((input, output)) = top_flow(word) else {
        assert!(result.is_err());
        return;
    };
    let valid = previous.is_some() == input.is_some() && previous >= input;
    assert_eq!(result.is_ok(), valid);
    if let Ok(next) = result {
        assert_eq!(next, output);
    }
}
