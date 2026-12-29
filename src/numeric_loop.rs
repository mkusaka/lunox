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

impl Control {
    pub fn prepare(initial: Value, limit: Value, step: Value) -> Result<Option<Self>, String> {
        let (index, limit, step) = crate::ops::numeric_for(initial, limit, step)?;
        let counter = match (&index, limit, &step) {
            (Int(start), bound, Int(delta)) => {
                let end = match bound {
                    Int(i) => i,
                    Float(f) if f >= -(i64::MIN as f64) && *delta < 0 => return Ok(None),
                    Float(f) if (f < i64::MIN as f64 || f.is_nan()) && *delta > 0 => {
                        return Ok(None);
                    }
                    Float(f) if f.is_nan() => i64::MIN,
                    Float(f) if *delta > 0 => f.floor() as i64,
                    Float(f) => f.ceil() as i64,
                    _ => return Err("invalid numeric limit".into()),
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
            _ => return Err("invalid numeric loop".into()),
        };
        Ok(Some(Self {
            counter,
            step,
            index,
        }))
    }

    pub fn advance(&mut self) -> Result<bool, String> {
        match (&mut self.counter, &self.step, &mut self.index) {
            (Int(count), Int(delta), Int(x)) if *delta != 0 => {
                let Some((remaining, next)) = integer_next(*count as u64, *x, *delta) else {
                    return Ok(false);
                };
                *count = remaining as i64;
                *x = next;
            }
            (Float(end), Float(delta), Float(x)) if *delta != 0.0 => {
                let next = *x + delta;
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
    let mut all = Control::prepare(Int(i64::MIN), Int(i64::MAX), Int(1))?.unwrap();
    assert_eq!(all.counter, Int(-1));
    assert!(all.advance()?);
    assert_eq!(all.counter, Int(-2));
    let mut desc = Control::prepare(Int(i64::MAX), Int(i64::MIN), Int(i64::MIN))?.unwrap();
    assert!(desc.advance()?);
    assert_eq!(desc.index, Int(-1));
    assert!(!desc.advance()?);
    for (limit, step, end) in [(2.99, 1, 2), (-2.99, -1, -2)] {
        let mut c = Control::prepare(Int(0), Float(limit), Int(step))?.unwrap();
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

#[cfg(any(test, kani))]
fn check_integer_bounds(start: i64, end: i64) {
    check_integer_step::<1>(start, end);
    check_integer_step::<-1>(start, end);
    check_integer_step::<2>(start, end);
    check_integer_step::<-2>(start, end);
    check_integer_step::<{ i64::MIN }>(start, end);
}

#[cfg(kani)]
#[kani::proof]
fn integer_preparation_and_first_advance() {
    check_integer_bounds(kani::any(), kani::any());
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
