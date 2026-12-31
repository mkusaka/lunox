use super::*;
#[kani::proof]
fn all_instruction_bits_accounted_for() {
    let word: u32 = kani::any();
    let i = Instruction(word);
    assert_eq!(
        word as usize,
        (word as usize & 127) | i.a() << 7 | usize::from(i.k()) << 15 | i.b() << 16 | i.c() << 24
    );
    // Reconstruction alone could miss overlapping fields. Compare each
    // accessor to the unsigned quotient and residue of the C layout.
    let raw = word as usize;
    assert_eq!(i.a(), raw / 128 % 256);
    assert_eq!(i.k(), raw / 32768 % 2 == 1);
    assert_eq!(i.b(), raw / 65536 % 256);
    assert_eq!(i.c(), raw / 16777216);
    assert_eq!(i.vb(), raw / 65536 % 64);
    assert_eq!(i.vc(), raw / 4194304);
    assert_eq!(i.ax(), raw / 128);
    assert_eq!(i.bx(), raw / 32768);
    assert_eq!(i.bx(), (i.vc() << 7) | (i.vb() << 1) | usize::from(i.k()));
}

// The 5.5.1 wire format has 85 valid tags and 43 reserved encodings.
// Quantifying the entire word also checks that operands cannot select a
// different opcode or turn a reserved tag into a valid instruction.
#[kani::proof]
fn typed_dispatch_preserves_wire_discriminants() {
    let word: u32 = kani::any();
    let tag = (word % 128) as usize;
    let instruction = Instruction(word);
    let decoded = instruction.opcode();
    assert_eq!(decoded.is_ok(), tag < 85);
    assert_eq!(instruction.name().is_ok(), decoded.is_ok());
    if let Ok(opcode) = decoded {
        assert_eq!(opcode as usize, tag);
        let rebuilt = Instruction::abc_op(
            opcode,
            instruction.a() as u8,
            instruction.b() as u8,
            instruction.c() as u8,
            instruction.k(),
        );
        assert_eq!(rebuilt.0, word);
    }
}

// Lua stores biased signed operands, not two's complement. Check the
// asymmetric endpoints and reconstruct the encoded fields independently.
#[kani::proof]
fn signed_operands_preserve_every_bit() {
    let word: u32 = kani::any();
    let i = Instruction(word);
    let bytes = word.to_le_bytes();
    assert!((-127..=128).contains(&i.sb()));
    assert!((-127..=128).contains(&i.sc()));
    assert_eq!(i.sb() + 127, i64::from(bytes[2]));
    assert_eq!(i.sc() + 127, i64::from(bytes[3]));
    assert!((-65_535..=65_536).contains(&i.sbx()));
    assert!((-16_777_215..=16_777_216).contains(&i.sj()));
    let raw = i64::from(word);
    assert_eq!((i.sbx() + 65_535) * 32_768 + raw % 32_768, raw);
    assert_eq!((i.sj() + 16_777_215) * 128 + raw % 128, raw);
}

// The independently reconstructed Lua word must agree for all 49 input
// bits. Kani also checks the additions for overflow at each intermediate.
#[kani::proof]
fn table_fields_are_disjoint_and_decode_exactly() {
    let new: bool = kani::any();
    let dest: u8 = kani::any();
    let count: u8 = kani::any();
    let offset: u32 = kani::any();
    let words = Instruction::table_words(new, dest, count, offset);
    assert_eq!(words.is_some(), count < 64);
    if let Some((ins, suffix)) = words {
        let tag = if new { 19u32 } else { 78u32 };
        let high = offset / 1024;
        let expected = tag
            | (u32::from(dest) << 7)
            | (u32::from(high != 0) << 15)
            | (u32::from(count) << 16)
            | ((offset % 1024) << 22);
        assert_eq!(ins.0, expected);
        assert_eq!(ins.a(), usize::from(dest));
        assert_eq!(ins.vb(), usize::from(count));
        assert_eq!(suffix.is_some(), new || high != 0);
        if let Some(extra) = suffix {
            assert_eq!(extra.0, 84 | (high << 7));
        }
        let decoded = ins.table_offset(suffix.map_or(0, Instruction::ax));
        assert_eq!(decoded, Some(offset as usize));
        let slots = if count == 0 {
            Some(0)
        } else {
            usize::try_from(1u64 << (count - 1)).ok()
        };
        assert_eq!(ins.hash_slots(), slots);
    }
}

#[kani::proof]
fn replacing_a_changes_only_that_field() {
    let word: u32 = kani::any();
    let a: u8 = kani::any();
    let changed = Instruction(word).with_a(a).0;
    assert_eq!((changed >> 7) & 255, u32::from(a));
    assert_eq!(changed & !(255 << 7), word & !(255 << 7));
}
