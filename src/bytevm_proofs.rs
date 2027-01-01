//! Direct checks of the register VM's list, branch and integer operations.
//! These harnesses do not run the interpreter loop.
use super::{Instruction, Opcode, primitive_integer, result_end, split_range};
use crate::validate::branch_target;

#[kani::proof]
fn pending_concat_round_trips_exactly() {
    let start = kani::any::<usize>();
    let end = kani::any::<usize>();
    let saved = super::concat_window(start, end);
    let valid = start as u128 + 2 <= end as u128 && end <= u16::MAX as usize;
    assert_eq!(saved.is_some(), valid);
    if let Some((a, b)) = saved {
        assert_eq!(usize::from(a), start);
        assert_eq!(usize::from(b), end);
    }
}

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
    let offset = crate::kernels::selection::select_offset(i, n, tail);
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
    let matches = crate::validate::loop_matches(prep, tail, generic);
    let reg = |word: u32| (word >> 7) & 255;
    assert_eq!(
        matches,
        reg(prep.0) == reg(tail.0) && (prep.0 >> 15) + 1 + u32::from(generic) == tail.0 >> 15
    );
    if !matches {
        return;
    }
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

// bind_arguments has replaced the fixed cells with nil. Assuming the
// observed prefix is nil and Vec::drain implements stable removal, each
// position in the surviving varargs is either nil or the same suffix cell.
#[kani::proof]
fn moving_the_argument_gap_preserves_the_vararg_suffix() {
    let len = kani::any::<usize>();
    let fixed = kani::any::<usize>();
    let holes = kani::any::<usize>();
    kani::assume(fixed <= len);
    kani::assume(holes <= len - fixed);
    let gap = super::argument_gap(fixed, holes);
    assert!(gap.start <= gap.end && gap.end <= len);
    let removed = gap.end - gap.start;
    assert_eq!(removed, fixed);
    let i = kani::any::<usize>();
    kani::assume(i < len - removed);
    let source = if i < gap.start { i } else { i + removed };
    assert!(source < len && (source < gap.start || source >= gap.end));
    if i < holes {
        assert!(source < fixed + holes);
        assert!(fixed + i < fixed + holes);
    } else {
        assert_eq!(source, fixed + i);
    }
}

#[kani::proof]
fn compressed_nil_prefix_preserves_every_visible_value() {
    let holes = kani::any::<usize>();
    let stored = kani::any::<usize>();
    let used = kani::any::<usize>();
    let (visible, keep) = crate::kernels::open_results::split_holes(used, holes);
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

// [TEST or comparison, JMP, LOADKX, EXTRAARG, RETURN0]. Both the
// comparison result and branch offset vary. A JMP is itself a legal
// instruction start, but its destination must not enter the EXTRAARG.
#[kani::proof]
fn conditional_successors_never_dispatch_an_extraarg() {
    use super::{fetch_extra, fetch_word, jump_pc, paired_jump};
    let jump = (kani::any::<u32>() & !127) | 56;
    let extra = (kani::any::<u32>() & !127) | 84;
    let comparison = kani::any::<u32>();
    kani::assume((57..=67).contains(&comparison));
    let code = [comparison, jump, 4, extra, 71];
    let offset = Instruction(jump).sj();
    let Some(dest) = branch_target(2, offset, code.len()) else {
        return;
    };
    let accepted = crate::kernels::flow::check_entry(Instruction(code[dest])).is_ok();
    assert_eq!(accepted, dest != 3);
    if !accepted {
        return;
    }
    let mut pc = 0;
    assert_eq!(fetch_word(&code, &mut pc).unwrap().0, comparison);
    let take: bool = kani::any();
    if take {
        assert!(paired_jump(&code, &mut pc).is_ok());
        assert_eq!(pc as i64, 2 + i64::from(jump >> 7) - 16_777_215);
    } else {
        assert!(jump_pc(&mut pc, code.len(), 1).is_ok());
        assert_eq!(pc, 2);
    }
    assert!(matches!(pc, 0 | 1 | 2 | 4));
    if pc == 2 {
        assert_eq!(fetch_word(&code, &mut pc).unwrap().0, 4);
        assert_eq!(fetch_extra(&code, &mut pc).unwrap(), (extra >> 7) as usize);
        assert_eq!(pc, 4);
    }
    assert!(crate::kernels::flow::check_entry(Instruction(code[pc])).is_ok());
}

// A VARARG producer, a CALL consuming and producing an open list, and
// any open consumer. The fixed prefix can be nonempty at both edges.
// Count zero is a valid runtime result and not the missing-top sentinel.
#[kani::proof]
fn open_call_chain_passes_each_exact_top_once() {
    use super::fetch_word;
    use crate::kernels::operands::open_top;
    use crate::validate::advance_top;
    let a = kani::any::<u8>();
    let b = kani::any::<u8>();
    let c = kani::any::<u8>();
    let last = match kani::any::<u8>() {
        0 => 68,
        1 => 69,
        2 => 70,
        _ => 78,
    };
    let code = [
        80 | (u32::from(a) << 7),
        68 | (u32::from(b) << 7),
        last | (u32::from(c) << 7),
    ];
    let mut pc = 0;
    let producer = fetch_word(&code, &mut pc).unwrap();
    let call = fetch_word(&code, &mut pc).unwrap();
    let consumer = fetch_word(&code, &mut pc).unwrap();
    let pending = advance_top(None, producer).unwrap();
    let link = advance_top(pending, call);
    assert_eq!(link.is_ok(), a > b);
    let Ok(pending) = link else { return };
    let end = advance_top(pending, consumer);
    let start = usize::from(c) + usize::from(last != 70);
    assert_eq!(end.is_ok(), usize::from(b) >= start);
    if end.is_err() {
        return;
    }
    let first: usize = kani::any();
    let second: usize = kani::any();
    let mut top = open_top(producer.a(), first);
    let args = result_end(&mut top, call.a() + 1, call.b());
    let expected = u128::from(a) + first as u128;
    assert_eq!(args.is_some(), expected <= usize::MAX as u128);
    assert!(top.is_none());
    let Some(args) = args else { return };
    assert_eq!(args as u128, expected);
    assert_eq!(args - (call.a() + 1), first + (usize::from(a - b) - 1));

    top = open_top(call.a(), second);
    let (begin, count) = if last == 78 {
        (consumer.a() + 1, consumer.vb())
    } else {
        (consumer.a() + usize::from(last != 70), consumer.b())
    };
    let actual = result_end(&mut top, begin, count);
    let expected = u128::from(b) + second as u128;
    assert_eq!(actual.is_some(), expected <= usize::MAX as u128);
    if let Some(actual) = actual {
        assert_eq!(actual as u128, expected);
        assert_eq!(actual - begin, second + (usize::from(b) - start));
    }
    assert!(result_end(&mut top, begin, count).is_none());
}

// The hook and a possible subsequent metamethod call share the suspension
// state. Hook results must never use the eventual arithmetic destination.
#[kani::proof]
fn arithmetic_resume_consumes_the_suffix_and_destination_once() {
    use super::{Destination, Pause, Step, Suspension, fetch_arithmetic, fetch_word};
    let ins = kani::any::<u32>();
    let suffix = kani::any::<u32>();
    kani::assume((21..=45).contains(&(ins & 127)));
    kani::assume((46..=48).contains(&(suffix & 127)));
    let code = [ins, suffix, 71];
    let mut pc = 0;
    let target = fetch_word(&code, &mut pc).unwrap().a();
    let helper = fetch_arithmetic(&code, &mut pc).unwrap();
    assert_eq!(pc, 2);
    let mut state = Suspension::default();
    let step = state.pause_hook(Pause::Arithmetic(helper, target));
    assert!(matches!(step, Step::HookYield));
    assert!(matches!(state.take_destination(), Ok(Destination::Discard)));
    assert!(state.waiting.is_none());
    let Some(Pause::Arithmetic(saved, slot)) = state.paused_hook.take() else {
        panic!("lost arithmetic continuation");
    };
    assert_eq!(saved.0, suffix);
    assert_eq!(slot, ((ins >> 7) & 255) as usize);
    assert!(state.paused_hook.is_none());
    state.waiting = Some(Destination::Register(slot));
    assert!(matches!(state.take_destination(), Ok(Destination::Register(i)) if i == target));
    assert!(state.waiting.is_none());
    assert_eq!(fetch_word(&code, &mut pc).unwrap().0, 71);
    assert_eq!(pc, code.len());
}

// Failed-close recovery snapshots the live markers and keeps detached
// markers across retries. Check each pair separately so Kani does not
// have to track all possible Rc and Vec layouts in one solver query.
fn check_failed_close_detachment<const LOW: u8, const HIGH: u8>() {
    use super::{ByteFn, Frame, Proto, Rc, Value, slot};
    use crate::chunk::NameOwners;

    let proto = Proto {
        max_stack: 3,
        ..Proto::default()
    };
    let function = ByteFn::with_names(proto, Value::Nil, &NameOwners::new());
    let mut frame = Frame::new(Rc::new(function), vec![]).unwrap();
    let low = LOW;
    let high = HIGH;

    let registers = [0, 2];
    let targets = [Value::Table(1), Value::Table(2)];
    let states = [low, high];
    let mut originals = [None, None];
    for (i, reg) in registers.into_iter().enumerate() {
        frame.regs[reg].replace(targets[i].clone());
        if states[i] != 0 {
            let marker = if states[i] == 1 {
                frame.regs[reg].clone()
            } else {
                // Equal payload, different slot. Only identity ties a
                // marker to its live register.
                slot(targets[i].clone())
            };
            originals[i] = Some(marker.clone());
            frame.closers.registers.push(reg);
            frame.closers.values.push(marker);
        }
    }

    assert_eq!(frame.detach_failed_closers(), low == 1 || high == 1);
    let mut detached = [None, None];
    let mut marker_index = 0;
    for (i, reg) in registers.into_iter().enumerate() {
        assert!(*frame.regs[reg].borrow() == targets[i]);
        if let Some(original) = &originals[i] {
            let marker = &frame.closers.values[marker_index];
            assert_eq!(frame.closers.registers[marker_index], reg);
            assert!(!Rc::ptr_eq(&frame.regs[reg], marker));
            assert_eq!(Rc::ptr_eq(original, marker), states[i] == 2);
            detached[marker_index] = Some(marker.clone());
            marker_index += 1;
        }
        frame.regs[reg].replace(Value::Nil);
    }
    assert_eq!(frame.closers.registers.len(), marker_index);
    assert_eq!(frame.closers.values.len(), marker_index);

    assert!(!frame.detach_failed_closers());
    for (marker, saved) in frame.closers.values.iter().zip(detached) {
        assert!(Rc::ptr_eq(marker, &saved.unwrap()));
    }
    if high != 0 {
        assert!(matches!(frame.next_closer(), Some(Value::Table(2))));
    }
    assert!(!frame.detach_failed_closers());
    if low != 0 {
        assert!(matches!(frame.next_closer(), Some(Value::Table(1))));
    }
    assert!(frame.closers.registers.is_empty());
    assert!(frame.closers_empty());
    assert!(frame.next_closer().is_none());
    assert!(!frame.detach_failed_closers());
    assert!(frame.next_closer().is_none());
}

macro_rules! failed_close_cases {
    ($($name:ident: ($low:literal, $high:literal)),+ $(,)?) => {
        $(
            #[kani::proof]
            #[kani::unwind(6)]
            fn $name() {
                check_failed_close_detachment::<$low, $high>();
            }
        )+
    };
}

// Each register has no marker (0), a live alias (1), or a detached slot (2).
// Keep the full Cartesian product for the two nonadjacent registers.
failed_close_cases!(
    failed_close_none_none: (0, 0),
    failed_close_none_live: (0, 1),
    failed_close_none_detached: (0, 2),
    failed_close_live_none: (1, 0),
    failed_close_live_live: (1, 1),
    failed_close_live_detached: (1, 2),
    failed_close_detached_none: (2, 0),
    failed_close_detached_live: (2, 1),
    failed_close_detached_detached: (2, 2),
);
