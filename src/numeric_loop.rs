//! FORPREP stores the remaining count as an unsigned bit pattern for integer
//! loops. Floating loops instead retain the comparison bound.
use crate::Value::{self, Float, Int};

pub(crate) struct Control {
    pub counter: Value,
    pub step: Value,
    pub index: Value,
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
                if (*delta > 0 && *start > end) || (*delta < 0 && *start < end) {
                    return Ok(None);
                }
                Int((start.abs_diff(end) / delta.unsigned_abs()) as i64)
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
                if *count == 0 {
                    return Ok(false);
                }
                *count = count.wrapping_sub(1);
                *x = x.wrapping_add(*delta);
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

#[cfg(kani)]
#[kani::proof]
fn signed_distance_covers_the_integer_range() {
    let start: i64 = kani::any();
    let end: i64 = kani::any();
    let distance = start.abs_diff(end);
    let signed = i128::from(start) - i128::from(end);
    assert_eq!(i128::from(distance), signed.abs());
    let mut bits = distance as i64;
    if bits != 0 {
        bits = bits.wrapping_sub(1);
        assert_eq!(bits as u64, distance - 1);
    }
}
