//! Lua 5.5.1 instruction layouts, in the order defined by lopcodes.h.
// Preserve wire numbering and the public mnemonic table from one list.
// The VM dispatches on a validated discriminant instead of comparing strings.
macro_rules! opcodes {
    ($($op:ident => $name:literal),+ $(,)?) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        #[repr(u8)]
        pub(crate) enum Opcode { $($op),+ }

        const OPCODES: &[Opcode] = &[$(Opcode::$op),+];
        pub const NAMES: &[&str] = &[$($name),+];

        // NAMES is a table of pointers, which a start would have to relocate.
        // Lookups inside the crate slice one string instead.
        const TEXT: &str = concat!($($name),+);
        const ENDS: [u16; OPCODES.len()] = {
            assert!(TEXT.len() <= u16::MAX as usize);
            let lengths = [$($name.len()),+];
            let mut ends = [0; OPCODES.len()];
            let (mut i, mut end) = (0, 0);
            while i < lengths.len() {
                end += lengths[i];
                ends[i] = end as u16;
                i += 1;
            }
            ends
        };

        pub(crate) fn text(tag: usize) -> Option<&'static str> {
            let end = *ENDS.get(tag)? as usize;
            let start = match tag.checked_sub(1) {
                Some(previous) => usize::from(ENDS[previous]),
                None => 0,
            };
            TEXT.get(start..end)
        }

        // Public assembly accepts text. The compiler uses the typed
        // discriminant directly, with the same wire numbering.
        fn mnemonic(name: &str) -> Option<Opcode> {
            match name {
                $($name => Some(Opcode::$op),)+
                _ => None,
            }
        }
    };
}

opcodes! {
    Move => "MOVE",
    Loadi => "LOADI",
    Loadf => "LOADF",
    Loadk => "LOADK",
    Loadkx => "LOADKX",
    Loadfalse => "LOADFALSE",
    Lfalseskip => "LFALSESKIP",
    Loadtrue => "LOADTRUE",
    Loadnil => "LOADNIL",
    Getupval => "GETUPVAL",
    Setupval => "SETUPVAL",
    Gettabup => "GETTABUP",
    Gettable => "GETTABLE",
    Geti => "GETI",
    Getfield => "GETFIELD",
    Settabup => "SETTABUP",
    Settable => "SETTABLE",
    Seti => "SETI",
    Setfield => "SETFIELD",
    Newtable => "NEWTABLE",
    SelfOp => "SELF",
    Addi => "ADDI",
    Addk => "ADDK",
    Subk => "SUBK",
    Mulk => "MULK",
    Modk => "MODK",
    Powk => "POWK",
    Divk => "DIVK",
    Idivk => "IDIVK",
    Bandk => "BANDK",
    Bork => "BORK",
    Bxork => "BXORK",
    Shli => "SHLI",
    Shri => "SHRI",
    Add => "ADD",
    Sub => "SUB",
    Mul => "MUL",
    Mod => "MOD",
    Pow => "POW",
    Div => "DIV",
    Idiv => "IDIV",
    Band => "BAND",
    Bor => "BOR",
    Bxor => "BXOR",
    Shl => "SHL",
    Shr => "SHR",
    Mmbin => "MMBIN",
    Mmbini => "MMBINI",
    Mmbink => "MMBINK",
    Unm => "UNM",
    Bnot => "BNOT",
    Not => "NOT",
    Len => "LEN",
    Concat => "CONCAT",
    Close => "CLOSE",
    Tbc => "TBC",
    Jmp => "JMP",
    Eq => "EQ",
    Lt => "LT",
    Le => "LE",
    Eqk => "EQK",
    Eqi => "EQI",
    Lti => "LTI",
    Lei => "LEI",
    Gti => "GTI",
    Gei => "GEI",
    Test => "TEST",
    Testset => "TESTSET",
    Call => "CALL",
    Tailcall => "TAILCALL",
    Return => "RETURN",
    Return0 => "RETURN0",
    Return1 => "RETURN1",
    Forloop => "FORLOOP",
    Forprep => "FORPREP",
    Tforprep => "TFORPREP",
    Tforcall => "TFORCALL",
    Tforloop => "TFORLOOP",
    Setlist => "SETLIST",
    Closure => "CLOSURE",
    Vararg => "VARARG",
    Getvarg => "GETVARG",
    Errnnil => "ERRNNIL",
    Varargprep => "VARARGPREP",
    Extraarg => "EXTRAARG",
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Instruction(pub u32);

impl Instruction {
    pub(crate) fn opcode(self) -> Result<Opcode, String> {
        OPCODES
            .get((self.0 & 127) as usize)
            .copied()
            .ok_or_else(|| "invalid opcode".into())
    }

    pub fn name(self) -> Result<&'static str, String> {
        text((self.0 & 127) as usize).ok_or_else(|| "invalid opcode".into())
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

    // vABC has six count bits. Reject excess bits rather than letting
    // them alias the low bits of the array hint or SETLIST offset.
    pub(crate) fn table_words(
        new: bool,
        dest: u8,
        count: u8,
        offset: u32,
    ) -> Option<(Self, Option<Self>)> {
        if count >= 64 {
            return None;
        }
        let extra = offset >> 10;
        let tag = if new {
            Opcode::Newtable
        } else {
            Opcode::Setlist
        };
        // The fields occupy disjoint 7/8/1/6/10-bit intervals. Addition
        // cannot carry between them, even with the maximum legal inputs.
        let word = tag as u32
            + (u32::from(dest) << 7)
            + (u32::from(extra != 0) << 15)
            + (u32::from(count) << 16)
            + ((offset & 1023) << 22);
        let suffix = (new || extra != 0).then_some(Self(Opcode::Extraarg as u32 + (extra << 7)));
        Some((Self(word), suffix))
    }

    pub(crate) fn table_offset(self, extra: usize) -> Option<usize> {
        if self.k() {
            extra.checked_mul(1024)?.checked_add(self.vc())
        } else {
            Some(self.vc())
        }
    }

    pub(crate) fn hash_slots(self) -> Option<usize> {
        match self.vb() {
            0 => Some(0),
            bits => 1usize.checked_shl(bits as u32 - 1),
        }
    }

    pub fn abc(name: &str, a: u8, b: u8, c: u8, k: bool) -> Result<Self, String> {
        let op = mnemonic(name).ok_or("unknown opcode")?;
        Ok(Self::abc_op(op, a, b, c, k))
    }

    #[inline]
    pub(crate) fn abc_op(op: Opcode, a: u8, b: u8, c: u8, k: bool) -> Self {
        Self(abc_bits(op as u8, a, b, c, k))
    }
}

// The mnemonic table supplies a seven-bit opcode. The four operand
// fields are disjoint, with K between A and B, so no sum can overflow.
fn abc_bits(op: u8, a: u8, b: u8, c: u8, k: bool) -> u32 {
    (op as u32) + ((a as u32) << 7) + ((k as u32) << 15) + ((b as u32) << 16) + ((c as u32) << 24)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn table_fields_round_trip_with_independent_hash_sizes() {
        for new in [false, true] {
            for count in 0..=u8::MAX {
                for offset in [0, 1, 1023, 1024, 1025, u32::MAX] {
                    let words = Instruction::table_words(new, 255, count, offset);
                    assert_eq!(words.is_some(), count < 64);
                    let Some((first, suffix)) = words else {
                        continue;
                    };
                    assert_eq!(first.0 % 128, if new { 19 } else { 78 });
                    assert_eq!(first.a(), 255);
                    assert_eq!(first.vb(), usize::from(count));
                    assert_eq!(first.k(), offset >= 1024);
                    assert_eq!(suffix.is_some(), new || offset >= 1024);
                    if let Some(extra) = suffix {
                        assert_eq!(extra.0 % 128, 84);
                        assert_eq!(extra.ax(), (offset / 1024) as usize);
                    }
                    let high = suffix.map_or(0, Instruction::ax);
                    assert_eq!(first.table_offset(high), Some(offset as usize));
                    let size = if count == 0 {
                        0
                    } else {
                        2u64.pow(u32::from(count - 1))
                    };
                    assert_eq!(first.hash_slots(), usize::try_from(size).ok());
                }
            }
        }
    }

    #[test]
    fn mnemonic_lookup_is_exact_and_preserves_wire_numbers() {
        for (tag, &name) in NAMES.iter().enumerate() {
            assert_eq!(mnemonic(name).map(|op| op as usize), Some(tag));
            assert_eq!(mnemonic(&name.to_ascii_lowercase()), None);
            assert_eq!(mnemonic(&format!("{name}\0")), None);
        }
        assert_eq!(mnemonic(""), None);
    }

    #[test]
    fn typed_abc_matches_named_assembly_and_wire_bytes() {
        for (tag, &op) in OPCODES.iter().enumerate() {
            for (a, b, c) in [(0, 1, 2), (255, 254, 253), (0x81, 0x42, 0x24)] {
                for k in [false, true] {
                    let inst = Instruction::abc_op(op, a, b, c, k);
                    let low = (tag as u16) + u16::from(a) * 128 + u16::from(k) * 32768;
                    let [lo, hi] = low.to_le_bytes();
                    assert_eq!(inst.0.to_le_bytes(), [lo, hi, b, c]);
                    assert_eq!(Instruction::abc(NAMES[tag], a, b, c, k), Ok(inst));
                    assert_eq!(inst.opcode(), Ok(op));
                }
            }
        }
    }

    #[test]
    fn abc_wire_extremes() {
        assert_eq!(abc_bits(127, 255, 255, 255, true), u32::MAX);
        assert_eq!(abc_bits(0, 0, 0, 0, false), 0);
        assert_eq!(abc_bits(56, 0, 0, 0, true), 0x8038);
        assert_eq!(abc_bits(0, 255, 1, 128, false), 0x8001_7f80);
    }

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
        for bad in ["", "MOVE ", "loadi", "LOADKX\0", "Ω", "MMBINX"] {
            assert!(Instruction::abc(bad, 0, 0, 0, false).is_err());
        }
    }
}

#[cfg(kani)]
#[path = "opcode_proofs.rs"]
mod verification;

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
