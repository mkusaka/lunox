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
