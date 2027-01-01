//! Lua arithmetic events 6..=17 map in order to ADD..=SHR (34..=45).
//! Each register instruction is followed by its MMBIN (46) fallback.
//! The verifier checks the two words and the unchanged code prefix.
#[cfg(test)]
pub(super) use crate::kernels::loop_words::loop_words;
pub(super) use crate::kernels::lowering::ending_binding;
#[cfg(test)]
pub(super) use crate::kernels::{
    branch::{boolean_words, jump_word},
    lowering::{emit_immediate, emit_register, local_slot},
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernels::branch::{
        compare_pool, compare_small, comparison_order, relation, thread_jumps, thread_word,
    };
    use crate::kernels::lowering::{immediate, indexed_event, indexed_pair};
    use crate::opcode::Instruction;

    #[test]
    fn threading_stops_at_the_first_non_jump_or_the_step_limit() {
        let next = jump_word(0, 1).unwrap();
        let stop = 71; // RETURN0
        let mut code = vec![next; 101];
        code.push(stop);
        assert_eq!(thread_word(&code, 0), Ok(jump_word(0, 100).unwrap()));
        assert_eq!(thread_word(&code, 1), Ok(jump_word(1, 101).unwrap()));
        assert_eq!(thread_word(&code, 101), Ok(stop));

        let cycle = [next, jump_word(1, 0).unwrap()];
        assert_eq!(thread_word(&cycle, 0), Ok(next));
        assert_eq!(thread_word(&[next], 0), Err("jump out of range"));
        assert_eq!(thread_word(&[next, 85], 0), Err("invalid opcode"));

        assert_eq!(thread_jumps(&mut code), Ok(()));
        assert_eq!(code[0], jump_word(0, 100).unwrap());
        assert_eq!(code[1], jump_word(1, 101).unwrap());
        assert_eq!(code[101], stop);
        let mut cyclic = cycle;
        assert_eq!(thread_jumps(&mut cyclic), Ok(()));
        assert_eq!(cyclic, cycle);
    }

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
