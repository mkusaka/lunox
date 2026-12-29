use super::*;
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
