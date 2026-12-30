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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::opcode::Instruction;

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
