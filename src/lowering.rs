//! Lua arithmetic events 6..=17 map in order to ADD..=SHR (34..=45).
//! Each register instruction is followed by its MMBIN (46) fallback.
//! The verifier checks the two words and the unchanged code prefix.
pub(super) fn emit_register(code: &mut Vec<u32>, event: usize, dest: u8, lhs: u8, rhs: u8) -> bool {
    let op = match event {
        6..=17 => 28 + event as u32,
        _ => return false,
    };
    code.push(op | ((dest as u32) << 7) | ((lhs as u32) << 16) | ((rhs as u32) << 24));
    code.push(46 | ((lhs as u32) << 7) | ((rhs as u32) << 16) | ((event as u32) << 24));
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::opcode::Instruction;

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
