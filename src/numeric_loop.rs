//! FORPREP stores the remaining count as an unsigned bit pattern for integer
//! loops. Floating loops instead retain the comparison bound.
use crate::Value::{self, Float, Int};

pub(crate) struct Control {
    pub counter: Value,
    pub step: Value,
    pub index: Value,
}

// These two kernels are checked against verification/loops.rs.
// numeric_for rejects a zero step before converting the limit.
fn integer_remaining(start: i64, end: i64, delta: i64) -> Option<u64> {
    if (delta > 0 && start > end) || (delta < 0 && start < end) {
        return None;
    }
    Some(start.abs_diff(end) / delta.abs_diff(0))
}

fn integer_next(count: u64, x: i64, delta: i64) -> Option<(u64, i64)> {
    if count == 0 {
        return None;
    }
    Some((count - 1, x.wrapping_add(delta)))
}

// Model luaV_forlimit after converting the operand to binary64. A
// nonrepresentable bound either excludes the entire loop or clips to
// the endpoint in the direction of travel. NaN follows the low branch.
fn float_limit(f: f64, ascending: bool) -> Option<i64> {
    if f >= -(i64::MIN as f64) {
        return ascending.then_some(i64::MAX);
    }
    if f < i64::MIN as f64 || f.is_nan() {
        return (!ascending).then_some(i64::MIN);
    }
    Some(if ascending { f.floor() } else { f.ceil() } as i64)
}

impl Control {
    // FORLOOP reads live slots. Debug callbacks may replace any of them
    // after FORPREP has checked the initial step for zero.
    pub fn from_slots([counter, step, index]: [Value; 3]) -> Self {
        Self {
            counter,
            step,
            index,
        }
    }

    pub fn prepare(
        initial: Value,
        limit: Value,
        step: Value,
    ) -> Result<Option<Self>, crate::ops::ForError> {
        let (index, limit, step) = crate::ops::numeric_for(initial, limit, step)?;
        let counter = match (&index, limit, &step) {
            (Int(start), bound, Int(delta)) => {
                let end = match bound {
                    Int(i) => i,
                    Float(f) => {
                        let Some(end) = float_limit(f, *delta > 0) else {
                            return Ok(None);
                        };
                        end
                    }
                    _ => return Err(crate::ops::ForError::Message("invalid numeric limit")),
                };
                let Some(remaining) = integer_remaining(*start, end, *delta) else {
                    return Ok(None);
                };
                Int(remaining as i64)
            }
            (Float(x), Float(end), Float(delta)) => {
                if if *delta > 0.0 { end < *x } else { *x < end } {
                    return Ok(None);
                }
                Float(end)
            }
            _ => return Err(crate::ops::ForError::Message("invalid numeric loop")),
        };
        Ok(Some(Self {
            counter,
            step,
            index,
        }))
    }

    pub fn advance(&mut self) -> Result<bool, String> {
        match (&mut self.counter, &self.step, &mut self.index) {
            (Int(count), Int(delta), Int(x)) => {
                let Some((remaining, next)) = integer_next(*count as u64, *x, *delta) else {
                    return Ok(false);
                };
                *count = remaining as i64;
                *x = next;
            }
            (Float(end), Float(delta), Float(x)) => {
                // Lua stops when the sum is unordered. Keep the original index
                // (including its NaN payload) without evaluating an invalid sum.
                if x.is_nan() || delta.is_nan() || (x.is_infinite() && *x == -*delta) {
                    return Ok(false);
                }
                let next = *x + *delta;
                let active = if *delta > 0.0 {
                    next <= *end
                } else {
                    *end <= next
                };
                if !active {
                    return Ok(false);
                }
                *x = next;
            }
            _ => return Err("invalid numeric loop state".into()),
        }
        Ok(true)
    }
}

#[test]
fn extreme_counts_and_rounding() -> Result<(), String> {
    let mut all = Control::prepare(Int(i64::MIN), Int(i64::MAX), Int(1))
        .unwrap()
        .unwrap();
    assert_eq!(all.counter, Int(-1));
    assert!(all.advance()?);
    assert_eq!(all.counter, Int(-2));
    let mut desc = Control::prepare(Int(i64::MAX), Int(i64::MIN), Int(i64::MIN))
        .unwrap()
        .unwrap();
    assert!(desc.advance()?);
    assert_eq!(desc.index, Int(-1));
    assert!(!desc.advance()?);
    for (limit, step, end) in [(2.99, 1, 2), (-2.99, -1, -2)] {
        let mut c = Control::prepare(Int(0), Float(limit), Int(step))
            .unwrap()
            .unwrap();
        while c.advance()? {}
        assert_eq!(c.index, Int(end));
    }
    Ok(())
}

// Keep the divisor constant per instantiation so symbolic verification
// covers full-width bounds without bit-blasting an unconstrained division.
#[cfg(any(test, kani))]
fn check_integer_step<const STEP: i64>(start: i64, end: i64) {
    let prepared = Control::prepare(Int(start), Int(end), Int(STEP)).unwrap();
    let distance = if STEP > 0 {
        i128::from(end) - i128::from(start)
    } else {
        i128::from(start) - i128::from(end)
    };
    if distance < 0 {
        assert!(prepared.is_none());
        return;
    }
    let mut state = prepared.unwrap();
    let remaining = distance / i128::from(STEP).abs();
    assert_eq!(state.index, Int(start));
    assert_eq!(state.step, Int(STEP));
    assert_eq!(state.counter, Int(remaining as i64));

    let next = i128::from(start) + i128::from(STEP);
    let active = if STEP > 0 {
        next <= i128::from(end)
    } else {
        next >= i128::from(end)
    };
    assert_eq!(state.advance().unwrap(), active);
    assert_eq!(state.step, Int(STEP));
    if active {
        assert_eq!(state.index, Int(i64::try_from(next).unwrap()));
        assert_eq!(state.counter, Int((remaining - 1) as i64));
    } else {
        assert_eq!(state.index, Int(start));
        assert_eq!(state.counter, Int(0));
    }
}

// Verify each constant divisor in a separate SAT instance. Keep the same
// step set in the endpoint regression and the independent Kani jobs.
#[cfg(any(test, kani))]
macro_rules! integer_steps {
    ($($name:ident => $step:expr),+ $(,)?) => {
        #[cfg(test)]
        fn check_integer_bounds(start: i64, end: i64) {
            $(check_integer_step::<{ $step }>(start, end);)+
        }

        $(
            #[cfg(kani)]
            #[kani::proof]
            fn $name() {
                check_integer_step::<{ $step }>(kani::any(), kani::any());
            }
        )+
    };
}

#[cfg(any(test, kani))]
integer_steps! {
    prepare_and_advance_unit => 1,
    prepare_and_advance_negative_unit => -1,
    prepare_and_advance_pair => 2,
    prepare_and_advance_negative_pair => -2,
    prepare_and_advance_minimum => i64::MIN,
}

#[test]
fn integer_control_matches_widened_arithmetic() {
    let limits = [
        i64::MIN,
        i64::MIN + 1,
        -2,
        -1,
        0,
        1,
        2,
        i64::MAX - 1,
        i64::MAX,
    ];
    for start in limits {
        for end in limits {
            check_integer_bounds(start, end);
            check_integer_step::<3>(start, end);
            check_integer_step::<-3>(start, end);
            check_integer_step::<{ i64::MAX }>(start, end);
        }
    }
    assert!(Control::prepare(Int(0), Int(1), Int(0)).is_err());
}

#[cfg(any(test, kani))]
fn check_limit(bits: u64, ascending: bool) {
    let f = f64::from_bits(bits);
    let limit = float_limit(f, ascending);
    let sign = bits >> 63 != 0;
    let magnitude = bits & (u64::MAX >> 1);
    if magnitude > 0x7ff0_0000_0000_0000 || (sign && magnitude > 0x43e0_0000_0000_0000) {
        assert_eq!(limit, (!ascending).then_some(i64::MIN));
    } else if !sign && magnitude >= 0x43e0_0000_0000_0000 {
        assert_eq!(limit, ascending.then_some(i64::MAX));
    } else {
        // Towards-zero conversion is exact on representable integers.
        // For fractions it differs from the required endpoint by at most one.
        let truncated = f as i64;
        let fractional = f != truncated as f64;
        let adjustment = if fractional && sign == ascending {
            if sign { -1 } else { 1 }
        } else {
            0
        };
        assert_eq!(limit, Some(truncated + adjustment));
    }
}

#[cfg(kani)]
#[kani::proof]
fn every_binary64_for_limit() {
    check_limit(kani::any(), kani::any());
}

#[cfg(kani)]
#[kani::proof]
fn counter_survives_frame_transport_and_advance() {
    let count = kani::any::<u64>();
    let delta = kani::any::<i64>();
    let index = kani::any::<i64>();
    let slots = [Int(count as i64), Int(delta), Int(index)];
    let mut control = Control::from_slots(slots);
    assert_eq!(control.advance().unwrap(), count != 0);
    assert_eq!(control.step, Int(delta));
    assert_eq!(control.counter, Int(count.saturating_sub(1) as i64));
    let expected = if count == 0 {
        index
    } else {
        index.wrapping_add(delta)
    };
    assert_eq!(control.index, Int(expected));
}

#[cfg(kani)]
#[kani::proof]
fn float_slots_after_debug_edit() {
    let limit = f64::from_bits(kani::any());
    let step = f64::from_bits(kani::any());
    let index = f64::from_bits(kani::any());
    let mut control = Control::from_slots([Float(limit), Float(step), Float(index)]);
    // Characterize undefined sums independently by the IEEE encodings.
    let magnitude = |x: f64| x.to_bits() & (u64::MAX >> 1);
    let inf = f64::INFINITY.to_bits();
    let unordered = magnitude(index) > inf
        || magnitude(step) > inf
        || (magnitude(index) == inf && (index.to_bits() ^ step.to_bits()) == 1 << 63);
    let sum = if unordered { f64::NAN } else { index + step };
    let keep = if 0.0 < step {
        sum <= limit
    } else {
        limit <= sum
    };
    assert_eq!(control.advance().unwrap(), keep);
    let Control {
        counter: Float(bound),
        step: Float(delta),
        index: Float(result),
    } = control
    else {
        panic!("float slots changed type");
    };
    assert_eq!(bound.to_bits(), limit.to_bits());
    assert_eq!(delta.to_bits(), step.to_bits());
    assert_eq!(result.to_bits(), if keep { sum } else { index }.to_bits());
}

// The C VM expects well-typed control slots. Lunox also defines rejection
// of malformed triples. Preserve the exact payload, even for signaling NaNs.
#[cfg(any(test, kani))]
fn check_rejected_slots(kinds: [u8; 3], bits: [u64; 3]) {
    fn slot(kind: u8, payload: u64) -> Value {
        match kind {
            0 => Int(payload as i64),
            1 => Float(f64::from_bits(payload)),
            _ => Value::Table(payload as usize),
        }
    }
    fn preserved(value: Value, kind: u8, payload: u64) -> bool {
        match value {
            Int(i) => kind == 0 && i as u64 == payload,
            Float(f) => kind == 1 && f.to_bits() == payload,
            Value::Table(t) => kind >= 2 && t == payload as usize,
            _ => false,
        }
    }
    if kinds == [0; 3] || kinds == [1; 3] {
        return;
    }
    let mut state = Control::from_slots([
        slot(kinds[0], bits[0]),
        slot(kinds[1], bits[1]),
        slot(kinds[2], bits[2]),
    ]);
    assert!(state.advance().is_err());
    assert!(preserved(state.counter, kinds[0], bits[0]));
    assert!(preserved(state.step, kinds[1], bits[1]));
    assert!(preserved(state.index, kinds[2], bits[2]));
}

#[cfg(kani)]
#[kani::proof]
fn malformed_slot_transition_is_atomic() {
    check_rejected_slots(kani::any(), kani::any());
}

#[test]
fn mixed_numeric_slots_reject_before_writing() {
    for a in 0..3 {
        for b in 0..3 {
            for c in 0..3 {
                check_rejected_slots([a, b, c], [0x7ff0_0000_0000_0011, u64::MAX, 1 << 63]);
            }
        }
    }
}

#[test]
fn unordered_float_advance_preserves_index_bits() {
    for bits in [0x7ff0_0000_0000_0001, 0xfff8_0000_0000_0042] {
        let nan = f64::from_bits(bits);
        for (index, step) in [
            (nan, 1.0),
            (-0.0, nan),
            (f64::INFINITY, f64::NEG_INFINITY),
            (f64::NEG_INFINITY, f64::INFINITY),
        ] {
            let mut control = Control::from_slots([Float(0.0), Float(step), Float(index)]);
            assert!(!control.advance().unwrap());
            let Float(after) = control.index else {
                panic!("index type changed")
            };
            assert_eq!(index.to_bits(), after.to_bits());
        }
    }
}

#[test]
fn limit_rounding_at_every_binary_exponent() {
    for exponent in 0..=2047_u64 {
        for mantissa in [0, 1, (1 << 51) - 1, 1 << 51, (1 << 52) - 1] {
            for sign in [0, 1 << 63] {
                let bits = sign | (exponent << 52) | mantissa;
                check_limit(bits, false);
                check_limit(bits, true);
            }
        }
    }
}

// Invalid operands keep their identity until the VM resolves __name.
// Include a failed conversion in each position and both zero signs.
#[cfg(any(test, kani))]
fn check_conversion_precedence([a, b, c]: [u8; 3]) {
    use crate::Value::Table;
    use crate::ops::ForError;
    fn input(kind: u8, id: usize) -> Value {
        match kind {
            0 => Table(id),
            1 => Int(0),
            2 => Int(1),
            3 => Float(-0.0),
            _ => Float(1.0),
        }
    }
    let result = crate::ops::numeric_for_with(input(a, 1), input(b, 2), input(c, 3), |_| {
        unreachable!("none of the five operand classes is a string")
    });
    #[cfg(test)]
    assert_eq!(
        result,
        crate::ops::numeric_for(input(a, 1), input(b, 2), input(c, 3))
    );
    let integer = (1..=2).contains(&a) && (1..=2).contains(&c);
    let expected = if integer && c == 1 {
        Some(ForError::Message("'for' step is zero"))
    } else if b == 0 {
        Some(ForError::Operand("limit", Table(2)))
    } else if c == 0 {
        Some(ForError::Operand("step", Table(3)))
    } else if a == 0 {
        Some(ForError::Operand("initial value", Table(1)))
    } else if c == 1 || c == 3 {
        Some(ForError::Message("'for' step is zero"))
    } else {
        None
    };
    assert_eq!(result.err(), expected);
}

#[cfg(kani)]
#[kani::proof]
fn for_conversion_precedence() {
    check_conversion_precedence(kani::any());
}

#[test]
fn conversion_classes_use_the_same_dispatch_as_numeric_strings() {
    for a in 0..5 {
        for b in 0..5 {
            for c in 0..5 {
                check_conversion_precedence([a, b, c]);
            }
        }
    }
    use crate::ops::{ForError, numeric_for};
    let string = |s: &[u8]| Value::bytes(s.to_vec());
    let bad = string(b"not a number");
    assert_eq!(
        numeric_for(Int(1), bad.clone(), Int(0)),
        Err(ForError::Message("'for' step is zero"))
    );
    assert_eq!(
        numeric_for(string(b"1"), bad.clone(), Int(0)),
        Err(ForError::Operand("limit", bad))
    );
    assert_eq!(
        numeric_for(Int(2), string(b"3"), Int(1)),
        Ok((Int(2), Int(3), Int(1)))
    );
    assert_eq!(
        numeric_for(Int(2), string(b"3"), string(b"-1.5")),
        Ok((Float(2.0), Float(3.0), Float(-1.5)))
    );
}

// Compare FORPREP against the IEEE encoding order independently of
// floating-point comparisons. Unlike FORLOOP, the entry test only skips
// on a strict order, so an unordered bound permits the initial body.
#[cfg(any(test, kani))]
fn check_float_entry(start: u64, end: u64, step: u64) {
    const SIGN: u64 = 1 << 63;
    const INF: u64 = f64::INFINITY.to_bits();
    fn key(bits: u64) -> u64 {
        let mag = bits & !SIGN;
        if bits & SIGN == 0 {
            SIGN + mag
        } else {
            SIGN - mag
        }
    }
    let prepared = Control::prepare(
        Float(f64::from_bits(start)),
        Float(f64::from_bits(end)),
        Float(f64::from_bits(step)),
    );
    if step & !SIGN == 0 {
        assert_eq!(
            prepared.err(),
            Some(crate::ops::ForError::Message("'for' step is zero"))
        );
        return;
    }
    let ordered = start & !SIGN <= INF && end & !SIGN <= INF;
    let skip = if step <= INF {
        key(end) < key(start)
    } else {
        key(start) < key(end)
    };
    let result = prepared.unwrap();
    if ordered && skip {
        assert!(result.is_none());
        return;
    }
    let Some(Control {
        counter: Float(bound),
        step: Float(delta),
        index: Float(index),
    }) = result
    else {
        panic!("missing floating-point control triple");
    };
    assert_eq!(
        [index.to_bits(), bound.to_bits(), delta.to_bits()],
        [start, end, step]
    );
}

#[cfg(kani)]
#[kani::proof]
fn binary64_entry_preserves_control_slots() {
    check_float_entry(kani::any(), kani::any(), kani::any());
}

#[test]
fn float_entry_boundaries() {
    let edges = [
        0,
        1,
        1 << 63,
        (1 << 63) | 1,
        f64::MIN.to_bits(),
        f64::MAX.to_bits(),
        f64::INFINITY.to_bits(),
        f64::NEG_INFINITY.to_bits(),
        f64::NAN.to_bits(),
        f64::INFINITY.to_bits() + 1,
        u64::MAX,
    ];
    for x in edges {
        for y in edges {
            for z in edges {
                check_float_entry(x, y, z);
            }
        }
    }
}
