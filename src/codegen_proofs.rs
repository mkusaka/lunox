//! Production encoding and frame arithmetic, independent of Vec allocation,
//! constant interning, and the semantics of the source being compiled.
use super::*;
use crate::kernels::constants::constant_words;
use crate::kernels::emitter::{literal, same_literal};
use crate::kernels::operands::frame_size;

#[kani::proof]
fn constants_use_exactly_the_available_operand_bits() {
    let dest: usize = kani::any();
    let index: usize = kani::any();
    assert!(short_constant(index) == (index <= 255));
    let encoded = constant_words(dest, index);
    assert!(encoded.is_some() == (dest < 255 && index <= 33_554_431));
    if let Some((load, extra)) = encoded {
        assert!(load.a() == dest);
        // Check wire discriminants independently of the encoder's enum.
        if let Some(extra) = extra {
            assert!(index >= 131_072);
            assert!(load.0 & 127 == 4 && load.bx() == 0);
            assert!(extra.0 & 127 == 84 && extra.ax() == index);
        } else {
            assert!(index < 131_072);
            assert!(load.0 & 127 == 3 && load.bx() == index);
        }
    }
}

#[kani::proof]
fn register_growth_is_minimal_and_never_shrinks() {
    let current: u8 = kani::any();
    let dest: usize = kani::any();
    match frame_size(current, dest) {
        Some(next) => {
            assert!(dest < usize::from(next));
            assert!(next >= current);
            assert!(next == current || usize::from(next) == dest + 1);
        }
        None => assert!(dest >= 255),
    }
}

#[kani::proof]
fn call_check_can_use_a_conservative_local_count() {
    let limit: usize = kani::any();
    let hidden: usize = kani::any();
    let slots: usize = kani::any();
    let live: usize = kani::any();
    let bound: usize = kani::any();
    kani::assume(live <= bound);
    let fits = crate::kernels::prototype::registers_fit(limit, hidden, slots, live);
    assert!(fits == (hidden as u128 + slots as u128 + live as u128 <= limit as u128));
    if crate::kernels::prototype::registers_fit(limit, hidden, slots, bound) {
        assert!(fits);
    }
}

#[kani::proof]
fn negating_fast_immediates_preserves_the_original_operand() {
    let original: i64 = kani::any();
    let negate: bool = kani::any();
    let input = i128::from(original);
    let fast = if negate { -input } else { input };
    let pair = crate::kernels::lowering::immediate_pair(original, negate);
    assert!(pair.is_some() == (-127 <= input && input <= 128 && -127 <= fast && fast <= 128));
    if let Some((c, b)) = pair {
        assert!(c <= 255 && b <= 255);
        assert!(c as i128 - 127 == fast);
        assert!(b as i128 - 127 == input);
    }
}

// The literal table must not merge signed zero, distinct NaN payloads
// or integers and floats whose mathematical values happen to agree.
#[kani::proof]
fn scalar_literal_keys_preserve_type_and_payload() {
    let bits: u64 = kani::any();
    let integer: i64 = kani::any();
    let boolean: bool = kani::any();
    let other: u64 = kani::any();
    let f = Constant::Float(f64::from_bits(bits));
    assert_eq!(
        same_literal(&f, &Constant::Float(f64::from_bits(other))),
        bits == other
    );
    assert!(!same_literal(&f, &Constant::Int(integer)));
    assert!(matches!(
        literal(&Constant::Float(f64::from_bits(bits))),
        Literal::Float(value) if value == bits
    ));
    assert!(matches!(
        literal(&Constant::Int(integer)),
        Literal::Int(value) if value == integer
    ));
    assert!(matches!(
        literal(&Constant::Bool(boolean)),
        Literal::Bool(value) if value == boolean
    ));
    assert!(matches!(literal(&Constant::Nil), Literal::Nil));
}
