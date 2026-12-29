//! Lua 5.5.1 instruction layouts, in the order defined by lopcodes.h.
pub const NAMES: &[&str] = &[
    "MOVE",
    "LOADI",
    "LOADF",
    "LOADK",
    "LOADKX",
    "LOADFALSE",
    "LFALSESKIP",
    "LOADTRUE",
    "LOADNIL",
    "GETUPVAL",
    "SETUPVAL",
    "GETTABUP",
    "GETTABLE",
    "GETI",
    "GETFIELD",
    "SETTABUP",
    "SETTABLE",
    "SETI",
    "SETFIELD",
    "NEWTABLE",
    "SELF",
    "ADDI",
    "ADDK",
    "SUBK",
    "MULK",
    "MODK",
    "POWK",
    "DIVK",
    "IDIVK",
    "BANDK",
    "BORK",
    "BXORK",
    "SHLI",
    "SHRI",
    "ADD",
    "SUB",
    "MUL",
    "MOD",
    "POW",
    "DIV",
    "IDIV",
    "BAND",
    "BOR",
    "BXOR",
    "SHL",
    "SHR",
    "MMBIN",
    "MMBINI",
    "MMBINK",
    "UNM",
    "BNOT",
    "NOT",
    "LEN",
    "CONCAT",
    "CLOSE",
    "TBC",
    "JMP",
    "EQ",
    "LT",
    "LE",
    "EQK",
    "EQI",
    "LTI",
    "LEI",
    "GTI",
    "GEI",
    "TEST",
    "TESTSET",
    "CALL",
    "TAILCALL",
    "RETURN",
    "RETURN0",
    "RETURN1",
    "FORLOOP",
    "FORPREP",
    "TFORPREP",
    "TFORCALL",
    "TFORLOOP",
    "SETLIST",
    "CLOSURE",
    "VARARG",
    "GETVARG",
    "ERRNNIL",
    "VARARGPREP",
    "EXTRAARG",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Instruction(pub u32);

impl Instruction {
    pub fn name(self) -> Result<&'static str, String> {
        NAMES
            .get((self.0 & 127) as usize)
            .copied()
            .ok_or_else(|| "invalid opcode".into())
    }

    pub const fn a(self) -> usize {
        ((self.0 >> 7) & 255) as usize
    }

    pub const fn b(self) -> usize {
        ((self.0 >> 16) & 255) as usize
    }

    pub const fn c(self) -> usize {
        ((self.0 >> 24) & 255) as usize
    }

    pub const fn bx(self) -> usize {
        ((self.0 >> 15) & 131071) as usize
    }

    pub const fn ax(self) -> usize {
        ((self.0 >> 7) & 33554431) as usize
    }

    pub const fn vb(self) -> usize {
        ((self.0 >> 16) & 63) as usize
    }

    pub const fn vc(self) -> usize {
        ((self.0 >> 22) & 1023) as usize
    }

    pub const fn k(self) -> bool {
        self.0 & (1 << 15) != 0
    }

    pub const fn sb(self) -> i64 {
        self.b() as i64 - 127
    }

    pub const fn sc(self) -> i64 {
        self.c() as i64 - 127
    }

    pub const fn sbx(self) -> i64 {
        self.bx() as i64 - 65535
    }

    pub const fn sj(self) -> i64 {
        self.ax() as i64 - 16777215
    }

    pub fn abc(name: &str, a: u8, b: u8, c: u8, k: bool) -> Result<Self, String> {
        let op = NAMES
            .iter()
            .position(|s| *s == name)
            .ok_or("unknown opcode")?;
        Ok(Self(
            op as u32
                | (u32::from(a) << 7)
                | (u32::from(k) << 15)
                | (u32::from(b) << 16)
                | (u32::from(c) << 24),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_opcode_round_trips() {
        for name in NAMES {
            for n in 0..=255u8 {
                let ins = Instruction::abc(name, n, !n, n, n % 2 == 1).unwrap();
                assert_eq!(ins.name().unwrap(), *name);
                assert_eq!(
                    (ins.a(), ins.b(), ins.c()),
                    (n.into(), (!n).into(), n.into())
                );
                assert_eq!(ins.k(), n % 2 == 1);
            }
        }
        assert!(Instruction(127).name().is_err());
    }
}

#[cfg(kani)]
#[kani::proof]
fn all_instruction_bits_accounted_for() {
    let word: u32 = kani::any();
    let i = Instruction(word);
    assert_eq!(
        word as usize,
        (word as usize & 127) | i.a() << 7 | usize::from(i.k()) << 15 | i.b() << 16 | i.c() << 24
    );
    assert_eq!(i.bx(), (i.vc() << 7) | (i.vb() << 1) | usize::from(i.k()));
}

#[test]
fn instruction_fields_match_independent_bit_slices() {
    for word in (0..32)
        .map(|n| 1u32 << n)
        .chain([0, u32::MAX, 0x1234_5678, 0xdead_beef])
    {
        let i = Instruction(word);
        let raw = word.to_le_bytes();
        let fields = u16::from_le_bytes([raw[2], raw[3]]);
        assert_eq!(i.vb(), usize::from(raw[2] % 64));
        assert_eq!(i.vc(), usize::from(fields / 64));
        assert_eq!(i.bx(), (word / 32768) as usize);
        assert_eq!(i.ax(), (word / 128) as usize);
        assert_eq!(i.sb(), i64::from(raw[2]) - 127);
        assert_eq!(i.sc(), i64::from(raw[3]) - 127);
        assert_eq!(i.sbx(), i64::from(word / 32768) - 65535);
        assert_eq!(i.sj(), i64::from(word / 128) - 16777215);
    }
    assert!(Instruction::abc("invalid", 0, 0, 0, false).is_err());
}
