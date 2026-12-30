//! Lua arithmetic events 6..=17 map in order to ADD..=SHR (34..=45).
//! Each register instruction is followed by its MMBIN (46) fallback.
//! The verifier checks the two words and the unchanged code prefix.
use super::immediate_pair;

pub(super) fn emit_register(code: &mut Vec<u32>, event: usize, dest: u8, lhs: u8, rhs: u8) -> bool {
    let op = match event {
        6..=17 => 28 + event as u32,
        _ => return false,
    };
    code.push(op | ((dest as u32) << 7) | ((lhs as u32) << 16) | ((rhs as u32) << 24));
    code.push(46 | ((lhs as u32) << 7) | ((rhs as u32) << 16) | ((event as u32) << 24));
    true
}

// Closing a debug slot consumes the last lexical binding only when
// both refer to that register. Hidden loop controls have no binding.
pub(super) fn ending_binding(locals: &[(String, usize)], n: usize, reg: usize) -> usize {
    if n > 0 && locals[n - 1].1 == reg {
        n - 1
    } else {
        n
    }
}

/// Search active locals from newest to oldest to respect shadowing.
pub(super) fn local_slot(locals: &[(String, usize)], name: &str) -> Option<usize> {
    let mut n = locals.len();
    while n != 0 {
        n -= 1;
        if locals[n].0.as_str() == name {
            return Some(locals[n].1);
        }
    }
    None
}

// Encode the arithmetic operand separately from the original argument
// and argument order for MMBINI. A right-hand subtraction or left shift
// uses the negated immediate with ADDI or SHRI.
#[derive(Clone, Copy)]
pub(super) struct Immediate {
    op: u32,
    fast: u8,
    original: u8,
    event: u8,
    flip: bool,
}

pub(super) fn immediate(event: usize, flip: bool, value: i64) -> Option<Immediate> {
    let (op, negate) = match (event, flip) {
        (6, _) => (21, false),
        (7, false) => (21, true),
        (16, true) => (32, false),
        (16, false) => (33, true),
        (17, false) => (33, false),
        _ => return None,
    };
    let (fast, original) = immediate_pair(value, negate)?;
    Some(Immediate {
        op,
        fast: fast as u8,
        original: original as u8,
        event: event as u8,
        flip,
    })
}

pub(super) fn emit_immediate(code: &mut Vec<u32>, i: Immediate, dest: u8, reg: u8) {
    code.push(i.op | ((dest as u32) << 7) | ((reg as u32) << 16) | ((i.fast as u32) << 24));
    let helper = 47 | ((reg as u32) << 7) | ((i.original as u32) << 16) | ((i.event as u32) << 24);
    code.push(helper | ((i.flip as u32) << 15));
}

// Events ADD..IDIV map to numeric constants. BAND, BOR and BXOR
// require integer constants. Only commutative events permit reversal.
pub(super) fn indexed_event(event: usize, flip: bool, integer: bool) -> Option<u8> {
    match (event, flip, integer) {
        (6, _, _) | (8, _, _) | (7, false, _) | (9..=12, false, _) | (13..=15, _, true) => {
            Some(event as u8)
        }
        _ => None,
    }
}

// ADDK..BXORK (22..=31) are followed by MMBINK (48).
pub(super) fn indexed_pair(event: u8, flip: bool, dest: u8, reg: u8, index: u8) -> (u32, u32) {
    let op = 16 + event as u32;
    let word = op | ((dest as u32) << 7) | ((reg as u32) << 16) | ((index as u32) << 24);
    let helper = 48 | ((reg as u32) << 7) | ((index as u32) << 16) | ((event as u32) << 24);
    (word, helper | ((flip as u32) << 15))
}

// Lua JMP uses an sJ displacement from the following word. Widen both
// positions before subtraction, including for values above i64::MAX.
pub(super) fn jump_word(from: usize, to: usize) -> Option<u32> {
    let biased = to as i128 - from as i128 - 1 + 16_777_215;
    match biased {
        0..=33_554_431 => Some(56 | ((biased as u32) << 7)),
        _ => None,
    }
}

pub(super) fn relation(op: &str, a: u8, b: u8, jump_on_true: bool) -> Option<u32> {
    let (tag, x, y) = if op == "==" || op == "~=" {
        (57, a, b)
    } else if op == "<" {
        (58, a, b)
    } else if op == "<=" {
        (59, a, b)
    } else if op == ">" {
        (58, b, a)
    } else if op == ">=" {
        (59, b, a)
    } else {
        return None;
    };
    let k = (op == "~=") ^ jump_on_true;
    Some(tag | ((x as u32) << 7) | ((k as u32) << 15) | ((y as u32) << 16))
}

// JMP +1 reaches LOADTRUE. On fallthrough LFALSESKIP stores false
// and skips LOADTRUE. Both paths resume after the three words.
pub(super) fn boolean_words(dest: u8) -> [u32; 3] {
    let a = (dest as u32) << 7;
    [56 | (1 << 31), 6 | a, 7 | a]
}

// The left operand of the fast comparisons must be a register.
pub(super) fn comparison_order(op: &str, swap: bool) -> &str {
    if !swap {
        op
    } else if op == "<" {
        ">"
    } else if op == "<=" {
        ">="
    } else if op == ">" {
        "<"
    } else if op == ">=" {
        "<="
    } else {
        op
    }
}

// EQI..GEI store the biased integer in B, and the numeric subtype in C.
pub(super) fn compare_small(op: &str, reg: u8, n: i64, float: bool, jump: bool) -> Option<u32> {
    let tag = if op == "==" || op == "~=" {
        61
    } else if op == "<" {
        62
    } else if op == "<=" {
        63
    } else if op == ">" {
        64
    } else if op == ">=" {
        65
    } else {
        return None;
    };
    let b = match n {
        -127..=128 => (n + 127) as u32,
        _ => return None,
    };
    let k = (op == "~=") ^ jump;
    let base = tag | ((reg as u32) << 7) | ((k as u32) << 15);
    Some(base | (b << 16) | ((float as u32) << 24))
}

pub(super) fn compare_pool(op: &str, reg: u8, index: u8, jump: bool) -> Option<u32> {
    if op != "==" && op != "~=" {
        return None;
    }
    let k = (op == "~=") ^ jump;
    Some(60 | ((reg as u32) << 7) | ((k as u32) << 15) | ((index as u32) << 16))
}

// Bx is an unsigned 17-bit operand above the opcode and A fields.
pub(super) fn bx_word(op: u32, base: u8, index: usize) -> Option<u32> {
    if op > 127 || index > 131_071 {
        return None;
    }
    Some(op | ((base as u32) << 7) | ((index as u32) << 15))
}

// The generic back edge also crosses TFORCALL. End is the first
// position after the loop body, before either footer has been emitted.
pub(super) fn loop_words(base: u8, header: usize, end: usize, generic: bool) -> Option<(u32, u32)> {
    let body = end.checked_sub(header)?.checked_sub(1)?;
    let (prep, tail, extra) = if generic { (75, 77, 2) } else { (74, 73, 1) };
    Some((
        bx_word(prep, base, body)?,
        bx_word(tail, base, body.checked_add(extra)?)?,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::opcode::Instruction;

    #[test]
    fn hidden_registers_do_not_consume_lexical_names() {
        for mask in 0..=u8::MAX {
            let locals = (0..8)
                .filter(|&slot| mask & (1 << slot) != 0)
                .map(|slot| (String::new(), slot))
                .collect::<Vec<_>>();
            let mut n = locals.len();
            for reg in (0..8).rev() {
                n = ending_binding(&locals, n, reg);
                assert_eq!(n, locals.iter().filter(|(_, slot)| *slot < reg).count());
            }
        }
    }

    #[test]
    fn lexical_shadowing() {
        let locals = [("a".into(), 2), ("b".into(), 3), ("a".into(), 4)];
        assert_eq!(local_slot(&locals, "a"), Some(4));
        assert_eq!(local_slot(&locals[..2], "a"), Some(2));
        assert_eq!(local_slot(&locals[..0], "a"), None);
        assert_eq!(local_slot(&locals, "c"), None);
    }

    #[test]
    fn immediate_fallback_preserves_operand() -> Result<(), String> {
        for (op, event, flip, negate) in [
            ("ADDI", 6, false, false),
            ("ADDI", 6, true, false),
            ("ADDI", 7, false, true),
            ("SHLI", 16, true, false),
            ("SHRI", 16, false, true),
            ("SHRI", 17, false, false),
        ] {
            for original in 0..=u8::MAX {
                let value = i64::from(original) - 127;
                let Some(i) = immediate(event, flip, value) else {
                    assert!(negate && original == 255);
                    continue;
                };
                let mut code = vec![42];
                emit_immediate(&mut code, i, 254, 127);
                let fast = if negate { 254 - original } else { original };
                assert_eq!(
                    code,
                    [
                        42,
                        Instruction::abc(op, 254, 127, fast, false)?.0,
                        Instruction::abc("MMBINI", 127, original, event as u8, flip)?.0,
                    ]
                );
            }
        }
        Ok(())
    }

    #[test]
    fn indexed_fields_match_abc() -> Result<(), String> {
        let names = [
            "ADDK", "SUBK", "MULK", "MODK", "POWK", "DIVK", "IDIVK", "BANDK", "BORK", "BXORK",
        ];
        for (i, name) in names.iter().enumerate() {
            for flip in [false, true] {
                for integer in [false, true] {
                    let event = indexed_event(i + 6, flip, integer);
                    let bits = matches!(*name, "BANDK" | "BORK" | "BXORK");
                    let commutative = bits || matches!(*name, "ADDK" | "MULK");
                    assert_eq!(
                        event.is_some(),
                        (!bits || integer) && (!flip || commutative)
                    );
                    if let Some(event) = event {
                        for index in 0..=u8::MAX {
                            let (word, helper) = indexed_pair(event, flip, 254, 19, index);
                            assert_eq!(word, Instruction::abc(name, 254, 19, index, false)?.0);
                            assert_eq!(
                                helper,
                                Instruction::abc("MMBINK", 19, index, (i + 6) as u8, flip)?.0
                            );
                        }
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn jump_boundaries_and_comparison_order() -> Result<(), String> {
        for (from, to, expected) in [
            (0, 16_777_217, Some(16_777_216)),
            (0, 16_777_218, None),
            (16_777_214, 0, Some(-16_777_215)),
            (16_777_215, 0, None),
            (usize::MAX, usize::MAX, Some(-1)),
            (0, usize::MAX, None),
            (usize::MAX, 0, None),
        ] {
            assert_eq!(jump_word(from, to).map(|w| Instruction(w).sj()), expected);
        }
        for (op, name, a, b) in [
            ("==", "EQ", 9, 23),
            ("~=", "EQ", 9, 23),
            ("<", "LT", 9, 23),
            ("<=", "LE", 9, 23),
            (">", "LT", 23, 9),
            (">=", "LE", 23, 9),
        ] {
            for jump in [true, false] {
                let expected = Instruction::abc(name, a, b, 0, jump != (op == "~="))?;
                assert_eq!(relation(op, 9, 23, jump), Some(expected.0));
            }
        }
        let [skip, no, yes] = boolean_words(254);
        assert_eq!(Some(skip), jump_word(0, 2));
        assert_eq!(no, Instruction::abc("LFALSESKIP", 254, 0, 0, false)?.0);
        assert_eq!(yes, Instruction::abc("LOADTRUE", 254, 0, 0, false)?.0);
        Ok(())
    }

    #[test]
    fn constant_comparison_fields() -> Result<(), String> {
        for (op, reversed, name) in [
            ("==", "==", "EQI"),
            ("~=", "~=", "EQI"),
            ("<", ">", "LTI"),
            (">", "<", "GTI"),
            ("<=", ">=", "LEI"),
            (">=", "<=", "GEI"),
        ] {
            assert_eq!(comparison_order(op, false), op);
            assert_eq!(comparison_order(op, true), reversed);
            for jump in [false, true] {
                let k = jump != (op == "~=");
                for b in 0..=u8::MAX {
                    let expected =
                        (name == "EQI").then_some(Instruction::abc("EQK", 15, b, 0, k)?.0);
                    assert_eq!(compare_pool(op, 15, b, jump), expected);
                    for float in [false, true] {
                        let value = i64::from(b) - 127;
                        assert_eq!(
                            compare_small(op, 15, value, float, jump),
                            Some(Instruction::abc(name, 15, b, u8::from(float), k)?.0)
                        );
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn loop_displacements_include_the_call_only_for_iterators() -> Result<(), String> {
        for (generic, header, tail, extra) in [
            (false, "FORPREP", "FORLOOP", 1),
            (true, "TFORPREP", "TFORLOOP", 2),
        ] {
            for len in [0, 1, 17, 131_071 - extra] {
                let (prep, back) = loop_words(23, 40, 41 + len, generic).ok_or("invalid loop")?;
                assert_eq!(Instruction(prep).name()?, header);
                assert_eq!(Instruction(back).name()?, tail);
                assert_eq!(Instruction(prep).bx(), len);
                assert_eq!(Instruction(back).bx(), len + extra);
            }
            assert_eq!(loop_words(23, 40, 41 + 131_072 - extra, generic), None);
            assert_eq!(loop_words(23, 40, 40, generic), None);
            assert_eq!(loop_words(23, 0, usize::MAX, generic), None);
        }
        Ok(())
    }

    #[test]
    fn pairs_match_abc() -> Result<(), String> {
        let names = [
            "ADD", "SUB", "MUL", "MOD", "POW", "DIV", "IDIV", "BAND", "BOR", "BXOR", "SHL", "SHR",
        ];
        let mut code = vec![u32::MAX];
        for event in [0, 5, 18, usize::MAX] {
            assert!(!emit_register(&mut code, event, 0, 1, 2));
        }
        assert_eq!(code, [u32::MAX]);
        for (i, name) in names.iter().enumerate() {
            for a in 0..=u8::MAX {
                let (b, c) = (!a, a.rotate_left(3));
                let at = code.len();
                assert!(emit_register(&mut code, i + 6, a, b, c));
                assert_eq!(code[at], Instruction::abc(name, a, b, c, false)?.0);
                assert_eq!(
                    code[at + 1],
                    Instruction::abc("MMBIN", b, c, (i + 6) as u8, false)?.0
                );
            }
        }
        Ok(())
    }
}
