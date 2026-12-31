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
    let result = crate::kernels::flow::top_flow(Instruction(word));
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
        crate::kernels::flow::check_entry(Instruction(word)).is_ok(),
        tag < 85 && !needs_top && !forbidden
    );
}

#[kani::proof]
fn open_adjacency_handles_all_pending_bases() {
    let previous = kani::any::<bool>().then_some(kani::any::<usize>());
    let word = Instruction(kani::any());
    let result = advance_top(previous, word);
    let Ok((input, output)) = crate::kernels::flow::top_flow(word) else {
        assert!(result.is_err());
        return;
    };
    let valid = previous.is_some() == input.is_some() && previous >= input;
    assert_eq!(result.is_ok(), valid);
    if let Ok(next) = result {
        assert_eq!(next, output);
    }
}

// Independent wire oracle for the fast instruction and its metamethod
// fallback. ADDI/SUB and SHRI/SHL reverse the signed immediate. In biased
// encoding this requires a sum of 254, including the unpaired +128 case.
#[kani::proof]
fn fallback_pairs_respect_wire_events() {
    let word: u32 = kani::any();
    let other: u32 = kani::any();
    let tag = word & 127;
    kani::assume((21..=45).contains(&tag));
    let event = other >> 24;
    let lhs = (word >> 16) & 255;
    let rhs = word >> 24;
    let a = (other >> 7) & 255;
    let b = (other >> 16) & 255;
    let valid = match tag {
        21 => (event == 6 && b == rhs) || (event == 7 && b + rhs == 254),
        22..=31 => event == tag - 16 && b == rhs,
        32 => event == 16 && b == rhs,
        33 => (event == 17 && b == rhs) || (event == 16 && b + rhs == 254),
        _ => event == tag - 28 && b == rhs,
    };
    let ins = Instruction(word);
    let name = ins.opcode().unwrap();
    let helper = Instruction(other);
    let ok = check_helper(name, ins, helper).is_ok();
    assert_eq!(ok, valid && lhs == a);
    let width = instruction_width(&[word, other], 0);
    let suffix = match tag {
        21 | 32 | 33 => Opcode::Mmbini,
        22..=31 => Opcode::Mmbink,
        _ => Opcode::Mmbin,
    };
    assert_eq!(width == Some(2), helper.opcode() == Ok(suffix));
    if ok && width.is_some() {
        assert!((6..=17).contains(&helper.c()));
        assert_eq!(helper.a(), ins.b());
    }
}

#[kani::proof]
fn instruction_pair_length_matches_wire_tags() {
    let word = Instruction(kani::any());
    let second = Instruction(kani::any());
    use Opcode::*;
    let required = match word.opcode() {
        Err(_) | Ok(Extraarg | Mmbin | Mmbink | Mmbini) => None,
        Ok(Loadkx | Newtable) => Some(Extraarg),
        Ok(Setlist) if word.k() => Some(Extraarg),
        Ok(Addi | Shli | Shri) => Some(Mmbini),
        Ok(Addk | Subk | Mulk | Modk | Powk | Divk | Idivk | Bandk | Bork | Bxork) => Some(Mmbink),
        Ok(Add | Sub | Mul | Mod | Pow | Div | Idiv | Band | Bor | Bxor | Shl | Shr) => Some(Mmbin),
        _ => {
            assert_eq!(instruction_width(&[word.0], 0), Some(1));
            assert_eq!(instruction_width(&[word.0, second.0], 0), Some(1));
            return;
        }
    };
    assert_eq!(instruction_width(&[word.0], 0), None);
    let expected = required.filter(|&op| second.opcode() == Ok(op)).map(|_| 2);
    assert_eq!(instruction_width(&[word.0, second.0], 0), expected);
}

#[kani::proof]
fn fallthrough_matches_decoded_control_flow() {
    let word = Instruction(kani::any());
    use Opcode::*;
    if let Ok(op) = word.opcode() {
        assert_eq!(
            needs_successor(word.0),
            !matches!(op, Jmp | Tailcall | Return | Return0 | Return1)
        );
    }
}
