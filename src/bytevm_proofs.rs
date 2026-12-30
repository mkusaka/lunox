//! Direct checks of the register VM's list, branch and integer operations.
//! No allocation or interpreter loop is required by these harnesses.
use super::{Instruction, Opcode, primitive_integer, result_end, split_range};
use crate::validate::branch_target;

#[kani::proof]
fn open_result_top_is_consumed_only_once() {
    let saved = kani::any::<bool>().then_some(kani::any::<usize>());
    let mut top = saved;
    let start = kani::any::<usize>();
    let count = kani::any::<usize>();
    let end = result_end(&mut top, start, count);
    if count == 0 {
        assert_eq!(end, saved);
        assert!(result_end(&mut top, start, 0).is_none());
    } else {
        let expected = start as u128 + count as u128 - 1;
        assert!(end.is_some() == (expected <= usize::MAX as u128));
        if let Some(value) = end {
            assert!(value as u128 == expected);
        }
        assert_eq!(result_end(&mut top, start, 0), saved);
    }
    assert!(top.is_none());
}

#[kani::proof]
fn open_ranges_preserve_every_argument_position() {
    let begin = kani::any::<usize>();
    let end = kani::any::<usize>();
    let registers = kani::any::<usize>();
    let spilled = kani::any::<usize>();
    let (fixed, tail) = split_range(end, registers);
    let fits = begin <= fixed && fixed <= registers && tail <= spilled;
    assert!(
        fits == (begin <= registers
            && begin <= end
            && end as u128 <= registers as u128 + spilled as u128)
    );
    if fits {
        let prefix = fixed - begin;
        assert_eq!(prefix + tail, end - begin);
        let i = kani::any::<usize>();
        if i < end - begin {
            if i < prefix {
                assert!(begin + i < registers);
            } else {
                assert!(i - prefix < spilled);
                assert_eq!(registers + (i - prefix), begin + i);
            }
        }
    }
}

// Lua's selector addresses positions 1..=len. Positive out-of-range
// indices produce an empty suffix. Negative out-of-range indices fail.
#[kani::proof]
fn borrowed_select_is_the_same_suffix_as_full_dispatch() {
    let n = kani::any::<usize>();
    let tail = kani::any::<usize>();
    kani::assume(tail <= n);
    let i = kani::any::<i64>();
    let first = if i < 0 {
        n as i128 + 1 + i128::from(i)
    } else {
        i128::from(i).min(n as i128 + 1)
    };
    let skipped = n - tail;
    let offset = super::super::select_offset(i, n, tail);
    assert!(offset.is_some() == (first > skipped as i128));
    if let Some(start) = offset {
        assert!(start <= tail);
        assert!((skipped + start) as i128 + 1 == first);
        assert!((tail - start) as i128 == n as i128 + 1 - first);
    }
}

// Both halves use the same checked destination as Frame::jump. The two
// encodings have independent operands, constrained as in loop_header.
#[kani::proof]
fn paired_loop_edges_use_the_pc_after_fetch() {
    let prep = Instruction(kani::any());
    let tail = Instruction(kani::any());
    let generic = kani::any::<bool>();
    let header = kani::any::<usize>();
    let len = kani::any::<usize>();
    kani::assume(tail.bx() == prep.bx() + if generic { 2 } else { 1 });
    kani::assume(header as u128 + (tail.bx() as u128) < len as u128);
    let after = header + tail.bx() + 1;
    let back = branch_target(after, -(tail.bx() as i64), len);
    assert_eq!(back, Some(header + 1));
    let forward = branch_target(header + 1, prep.bx() as i64 + i64::from(!generic), len);
    if generic {
        assert_eq!(forward, Some(after - 2));
    } else {
        assert_eq!(forward, (after < len).then_some(after));
    }
}

#[kani::proof]
fn integer_add_and_subtract_opcodes_wrap() {
    use Opcode::{Add, Addi, Addk, Sub, Subk};
    let x = kani::any::<i64>();
    let y = kani::any::<i64>();
    let a = i128::from(x);
    let b = i128::from(y);
    let (op, expected) = match kani::any::<u8>() {
        0 => (Add, a + b),
        1 => (Addk, a + b),
        2 => (Sub, a - b),
        3 => (Subk, a - b),
        _ => (Addi, a + b),
    };
    assert_eq!(primitive_integer(op, x, y), Some(expected as i64));
}

// Keep nonlinear bit-vector work bounded while exercising the full
// accumulator width and both multiplication dispatch paths.
#[kani::proof]
fn small_integer_factors_preserve_wrapped_products() {
    let op = if kani::any() {
        Opcode::Mul
    } else {
        Opcode::Mulk
    };
    let x = kani::any::<i64>();
    let y = i64::from(kani::any::<u8>());
    let expected = i128::from(x) * i128::from(y);
    assert_eq!(primitive_integer(op, x, y), Some(expected as i64));
}

// Compare mixed execution to the primitive binary64 operations. Keep
// operand order visible for subtraction and compare signed zeros by bits.
// NaN payload propagation is deliberately not part of Lua equality.
#[kani::proof]
fn mixed_subtraction_promotes_the_integer_in_place() {
    use super::Value::{Float, Int};
    let integer = kani::any::<i64>();
    let float = f64::from_bits(kani::any());
    let op = if kani::any() {
        Opcode::Sub
    } else {
        Opcode::Subk
    };
    let (result, expected) = if kani::any() {
        (
            super::primitive_math(op, &Int(integer), &Float(float)),
            integer as f64 - float,
        )
    } else {
        (
            super::primitive_math(op, &Float(float), &Int(integer)),
            float - integer as f64,
        )
    };
    let Some(Float(actual)) = result else {
        panic!("expected a float")
    };
    assert!(actual.to_bits() == expected.to_bits() || (actual.is_nan() && expected.is_nan()));
}

// A separate harness per arithmetic operation keeps the bit-vector
// solver from combining three unrelated binary64 circuits. CBMC treats
// generating a fresh NaN from non-NaN operands as an error. The runtime
// test covers all excluded opcode and operand pairs.
fn check_float_result(op: Opcode, x: f64, y: f64, expected: f64) {
    use super::Value::Float;
    let Some(Float(actual)) = super::primitive_math(op, &Float(x), &Float(y)) else {
        panic!("expected a float")
    };
    assert!(actual.to_bits() == expected.to_bits() || (actual.is_nan() && expected.is_nan()));
}

#[kani::proof]
fn float_add_preserves_binary64_results() {
    let x = f64::from_bits(kani::any());
    let y = f64::from_bits(kani::any());
    kani::assume(!(x.is_infinite() && y.is_infinite() && x != y));
    let op = match kani::any::<u8>() {
        0 => Opcode::Add,
        1 => Opcode::Addk,
        _ => Opcode::Addi,
    };
    check_float_result(op, x, y, x + y);
}

#[kani::proof]
fn float_sub_preserves_binary64_results() {
    let x = f64::from_bits(kani::any());
    let y = f64::from_bits(kani::any());
    kani::assume(!(x.is_infinite() && x == y));
    let op = if kani::any() {
        Opcode::Sub
    } else {
        Opcode::Subk
    };
    check_float_result(op, x, y, x - y);
}

#[kani::proof]
fn float_mul_preserves_operands_and_product_bits() {
    use super::Value::{Float, Int};
    let x = f64::from_bits(kani::any());
    let y = f64::from_bits(kani::any());
    let n = kani::any::<i64>();
    let (lhs, rhs, a, b) = match kani::any::<u8>() {
        0 => (Int(n), Float(y), n as f64, y),
        1 => (Float(x), Int(n), x, n as f64),
        _ => (Float(x), Float(y), x, y),
    };
    let op = if kani::any() {
        Opcode::Mul
    } else {
        Opcode::Mulk
    };
    let product = kani::any::<u64>();
    let mut called = false;
    let result = super::primitive_math_with_mul(op, &lhs, &rhs, |left, right| {
        called = true;
        assert_eq!(left.to_bits(), a.to_bits());
        assert_eq!(right.to_bits(), b.to_bits());
        f64::from_bits(product)
    });
    assert!(called);
    let Some(Float(actual)) = result else {
        panic!("expected a float")
    };
    assert_eq!(actual.to_bits(), product);
}

#[kani::proof]
fn adoption_overwrites_every_live_spill_slot() {
    let start = kani::any::<usize>();
    let count = kani::any::<usize>();
    let registers = kani::any::<usize>();
    let old = kani::any::<usize>();
    let prefix = super::adopt_prefix(start, count, registers, old);
    let top = start as u128 + count as u128;
    assert_eq!(
        prefix.is_some(),
        start <= registers && top > registers as u128 && top >= registers as u128 + old as u128
    );
    if let Some(fixed) = prefix {
        assert_eq!(start + fixed, registers);
        assert!(fixed < count);
        let i = kani::any::<usize>();
        if i < old {
            assert!(fixed + i < count);
        }
        if let Some(end) = start.checked_add(count) {
            let layout = (fixed, count - fixed);
            let len = super::return_len((start, end), registers, layout);
            assert_eq!(len, Some(count));
        }
    }
}

#[kani::proof]
fn reused_return_slots_match_the_register_and_spill_range() {
    let begin = kani::any::<usize>();
    let end = kani::any::<usize>();
    let regs = kani::any::<usize>();
    let prefix = kani::any::<usize>();
    let tail = kani::any::<usize>();
    kani::assume(prefix.checked_add(tail).is_some());
    if let Some(len) = super::return_len((begin, end), regs, (prefix, tail)) {
        assert_eq!(begin + prefix, regs);
        assert_eq!(begin + len, end);
        assert!(prefix < len && len <= prefix + tail);
        let i = kani::any::<usize>();
        if i < prefix {
            assert!(begin + i < regs);
        } else if i < len {
            assert!(i - prefix < tail);
            assert_eq!(begin + i, regs + (i - prefix));
        }
    }
}

#[kani::proof]
fn compressed_nil_prefix_preserves_every_visible_value() {
    let holes = kani::any::<usize>();
    let stored = kani::any::<usize>();
    let used = kani::any::<usize>();
    let (visible, keep) = super::split_holes(used, holes);
    assert_eq!(visible + keep, used);
    assert_eq!(
        keep <= stored,
        used as u128 <= holes as u128 + stored as u128
    );
    let i = kani::any::<usize>();
    if i < used {
        assert_eq!(i < visible, i < holes);
        if i >= visible {
            assert_eq!(i - visible, i - holes);
            assert!(i - visible < keep);
        }
    }
}
