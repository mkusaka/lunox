//! Primitive operations. The VM handles metatables and short-circuit evaluation.
use crate::stdlib::{as_float, exact_int, integer, less, numeric, type_name};
use crate::vm::Value::{self, *};

pub fn truth(v: &Value) -> bool {
    !matches!(v, Nil | Bool(false))
}

// Lua 5.5 starts with 15 significant digits and retries with 17 if needed.
fn float_text(x: f64) -> String {
    use crate::stdlib::format::decimal;
    if !x.is_finite() {
        // The Linux reference preserves a supplied NaN sign in number
        // conversions. Rust Display omits the sign for either NaN.
        if cfg!(target_os = "linux") && x.is_nan() && x.is_sign_negative() {
            return "-nan".into();
        }
        return x.to_string().to_ascii_lowercase();
    }
    let mut s = decimal(x, b'g', 15, false);
    if s.parse::<f64>() != Ok(x) {
        s = decimal(x, b'g', 17, false);
    }
    if !s.contains(['.', 'e']) {
        s.push_str(".0");
    }
    s
}

pub fn render(v: &Value) -> Vec<u8> {
    match v {
        Nil => b"nil".to_vec(),
        Bool(b) => b.to_string().into_bytes(),
        Int(i) => i.to_string().into_bytes(),
        Float(x) => float_text(*x).into_bytes(),
        Bytes(bytes) => bytes.as_ref().clone(),
        Userdata(id) => format!("userdata: {id:#x}").into_bytes(),
        Table(id) => format!("table: {id:#x}").into_bytes(),
        Thread(id) => format!("thread: {id:#x}").into_bytes(),
        Function(id) => format!("function: {id:#x}").into_bytes(),
        Native(name) => format!("function: {name}").into_bytes(),
        UpvalueId(id) => format!("userdata: {id:#x}").into_bytes(),
    }
}

// Integer iteration depends on the original types of the initial value
// and step. A numeric string in either position forces float iteration.
// Mixed comparison with the limit avoids rounding i64::MAX up to 2^63.
#[derive(Debug, PartialEq)]
pub(crate) enum ForError {
    Initial(Value),
    Limit(Value),
    Step(Value),
    ZeroStep,
    InvalidLimit,
    InvalidLoop,
}

pub(crate) fn numeric_for(
    initial: Value,
    limit: Value,
    step: Value,
) -> Result<(Value, Value, Value), ForError> {
    numeric_for_with(initial, limit, step, numeric)
}

// Only byte strings require a parser. Keep parsing lazy so an earlier
// invalid operand wins and the integer zero-step case never reads limit.
pub(crate) fn numeric_for_with(
    initial: Value,
    limit: Value,
    step: Value,
    parse_string: impl Fn(&Value) -> Option<Value>,
) -> Result<(Value, Value, Value), ForError> {
    let number = |value: &Value| match value {
        Int(i) => Some(Int(*i)),
        Float(x) => Some(Float(*x)),
        Bytes(_) => parse_string(value),
        _ => None,
    };
    let to_float = |value: &Value| match number(value) {
        Some(Float(n)) => Some(n),
        Some(Int(n)) => Some(n as f64),
        _ => None,
    };
    if matches!((&initial, &step), (Int(_), Int(_))) {
        if matches!(step, Int(0)) {
            return Err(ForError::ZeroStep);
        }
        let bound = number(&limit).ok_or(ForError::Limit(limit))?;
        return Ok((initial, bound, step));
    }
    let bound = to_float(&limit).ok_or(ForError::Limit(limit))?;
    let delta = to_float(&step).ok_or(ForError::Step(step))?;
    let start = to_float(&initial).ok_or(ForError::Initial(initial))?;
    if delta == 0.0 {
        return Err(ForError::ZeroStep);
    }
    Ok((Float(start), Float(bound), Float(delta)))
}

fn invalid(op: &str, value: &Value) -> String {
    let action = match op {
        "#" => "get length of",
        ".." => "concatenate",
        "&" | "|" | "~" | "<<" | ">>" => "perform bitwise operation on",
        _ => "perform arithmetic on",
    };
    format!("attempt to {action} a {} value", type_name(value))
}

fn bit_operand(value: &Value) -> Result<i64, String> {
    integer(value).map_err(|err| {
        if err == "integer expected" {
            invalid("&", value)
        } else {
            err
        }
    })
}

pub fn unary(op: &str, a: Value) -> Result<Value, String> {
    match (op, a) {
        ("not", v) => Ok(Bool(!truth(&v))),
        ("#", Bytes(b)) => Ok(Int(b.len() as i64)),
        ("~", v) => Ok(Int(!bit_operand(&v)?)),
        ("-", Int(x)) => Ok(Int(x.wrapping_neg())),
        ("-", v) => Ok(Float(-as_float(&v).map_err(|_| invalid(op, &v))?)),
        (_, v) => Err(invalid(op, &v)),
    }
}

pub(crate) fn shift(x: i64, n: i64) -> i64 {
    match n {
        0..=63 => x.wrapping_shl(n as u32),
        -63..=-1 => ((x as u64) >> (-n as u32)) as i64,
        _ => 0,
    }
}

// Checked against the executable body in verification/floor.rs.
fn floor_pair(a: i64, b: i64) -> Option<(i64, i64)> {
    if b == 0 {
        return None;
    }
    if a == i64::MIN && b == -1 {
        return Some((i64::MIN, 0));
    }
    let q = a / b;
    let r = a % b;
    // Arithmetic right shift yields the sign mask, even for i64::MIN.
    if r != 0 && (r >> 63) != (b >> 63) {
        Some((q - 1, r + b))
    } else {
        Some((q, r))
    }
}

pub(crate) fn fold_floor_pair(a: i64, b: i64) -> (i64, i64) {
    floor_pair(a, b).expect("constant folding checks the divisor")
}

fn div_rem(a: i64, b: i64) -> Result<(i64, i64), String> {
    floor_pair(a, b).ok_or_else(|| "attempt to divide by zero".into())
}

fn equal(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Int(n), Float(x)) | (Float(x), Int(n)) => exact_int(*x) == Some(*n),
        _ => a == b,
    }
}

pub fn binary(op: &str, a: Value, b: Value) -> Result<Value, String> {
    match op {
        "==" => return Ok(Bool(equal(&a, &b))),
        "~=" => return Ok(Bool(!equal(&a, &b))),
        "<" | "<=" => return Ok(Bool(less(&a, &b)? || (op == "<=" && equal(&a, &b)))),
        ">" | ">=" => return Ok(Bool(less(&b, &a)? || (op == ">=" && equal(&a, &b)))),
        ".." => {
            if !matches!(a, Int(_) | Float(_) | Bytes(_))
                || !matches!(b, Int(_) | Float(_) | Bytes(_))
            {
                return Err(invalid(
                    op,
                    if matches!(a, Int(_) | Float(_) | Bytes(_)) {
                        &b
                    } else {
                        &a
                    },
                ));
            }
            let mut buf = render(&a);
            buf.extend(render(&b));
            return Ok(Value::bytes(buf));
        }
        "&" | "|" | "~" | "<<" | ">>" => {
            // A type error takes precedence over a failed integer
            // conversion. Check the right type only on that error path.
            let x = bit_operand(&a).map_err(|err| {
                if matches!(a, Float(_)) && !matches!(b, Int(_) | Float(_) | Bytes(_)) {
                    invalid(op, &b)
                } else {
                    err
                }
            })?;
            let y = bit_operand(&b)?;
            return Ok(Int(match op {
                "&" => x & y,
                "|" => x | y,
                "~" => x ^ y,
                "<<" => shift(x, y),
                _ => shift(x, y.wrapping_neg()),
            }));
        }
        _ => {}
    }
    let x = numeric(&a).ok_or_else(|| invalid(op, &a))?;
    let y = numeric(&b).ok_or_else(|| invalid(op, &b))?;
    if let (Int(i), Int(j)) = (&x, &y) {
        match op {
            "+" => return Ok(Int(i.wrapping_add(*j))),
            "-" => return Ok(Int(i.wrapping_sub(*j))),
            "*" => return Ok(Int(i.wrapping_mul(*j))),
            "//" => return Ok(Int(div_rem(*i, *j)?.0)),
            "%" if *j == 0 => return Err("attempt to perform 'n%0'".into()),
            "%" => return Ok(Int(div_rem(*i, *j)?.1)),
            _ => {}
        }
    }
    let (x, y) = (as_float(&x)?, as_float(&y)?);
    binary64(op, x, y, <f64 as std::ops::Mul>::mul)
        .map(Float)
        .ok_or_else(|| format!("unsupported operator {op}"))
}

// Both the register fast path and the primitive used by folding end here.
#[inline]
pub(crate) fn binary64(
    op: &str,
    x: f64,
    y: f64,
    multiply: impl FnOnce(f64, f64) -> f64,
) -> Option<f64> {
    Some(match op {
        "+" => x + y,
        "-" => x - y,
        "*" => multiply(x, y),
        "/" => x / y,
        "//" => (x / y).floor(),
        "%" => {
            let r = x % y;
            if r != 0.0 && r.is_sign_negative() != y.is_sign_negative() {
                r + y
            } else {
                r
            }
        }
        "^" => x.powf(y),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(target_os = "linux")]
    #[test]
    fn supplied_nan_sign_survives_text_conversion() {
        for payload in [1, 0x8000_0000_0001, 0xf_ffff_ffff_ffff] {
            let bits = 0x7ff0_0000_0000_0000 | payload;
            assert_eq!(float_text(f64::from_bits(bits)), "nan");
            assert_eq!(float_text(f64::from_bits(bits | (1 << 63))), "-nan");
        }
        assert_eq!(float_text(f64::NEG_INFINITY), "-inf");
        assert_eq!(float_text(f64::INFINITY), "inf");
    }

    #[test]
    fn float_round_trip() {
        for n in [
            0.0_f64,
            -0.0,
            0.1,
            1.0 / 3.0,
            1.0e-5,
            f64::MAX,
            f64::MIN_POSITIVE,
        ] {
            assert_eq!(float_text(n).parse::<f64>().unwrap().to_bits(), n.to_bits());
        }
        assert_eq!(float_text(42.0), "42.0");
        assert_eq!(float_text(1e-5), "1e-05");
    }

    #[test]
    fn floor_division_laws() {
        for a in -128..128 {
            for b in -128..128 {
                if b != 0 {
                    let (q, r) = div_rem(a, b).unwrap();
                    assert_eq!(q * b + r, a);
                    assert!(r.abs() < b.abs());
                    assert!(r == 0 || r.signum() == b.signum());
                }
            }
        }
        assert_eq!(div_rem(i64::MIN, -1), Ok((i64::MIN, 0)));
        assert!(div_rem(1, 0).is_err());
    }

    #[test]
    fn floor_extremes_match_widened_division() {
        let edges = [i64::MIN, i64::MIN + 1, -3, -1, 0, 1, 2, i64::MAX];
        for a in edges {
            for b in edges {
                if b == 0 {
                    assert_eq!(div_rem(a, b).unwrap_err(), "attempt to divide by zero");
                    continue;
                }
                let (x, y) = (i128::from(a), i128::from(b));
                let q = if y > 0 {
                    x.div_euclid(y)
                } else {
                    (-x).div_euclid(-y)
                };
                assert_eq!(div_rem(a, b), Ok((q as i64, (x - q * y) as i64)));
            }
        }
    }

    #[test]
    fn modulo_sign_survives_tiny_operands() {
        let small = 2.0_f64.powi(-900);
        assert_eq!(
            binary("%", Float(-small), Float(4.0 * small)),
            Ok(Float(3.0 * small))
        );
        assert_eq!(
            binary("%", Float(small), Float(-4.0 * small)),
            Ok(Float(-3.0 * small))
        );
    }

    #[test]
    fn numeric_loop_modes_follow_initial_and_step_types() {
        let text = || Value::bytes(b"1".to_vec());
        assert_eq!(
            numeric_for(text(), Int(2), Int(1)),
            Ok((Float(1.0), Float(2.0), Float(1.0)))
        );
        assert_eq!(
            numeric_for(Int(1), text(), Int(1)),
            Ok((Int(1), Int(1), Int(1)))
        );
        assert!(numeric_for(Int(1), Int(2), Float(-0.0)).is_err());
    }

    #[test]
    fn integer_boundaries() {
        assert_eq!(shift(-1, -1), i64::MAX);
        assert_eq!(shift(1, i64::MIN), 0);
        assert_eq!(shift(1, 64), 0);
        assert!(!equal(&Int(i64::MAX), &Float(i64::MAX as f64)));
        assert_eq!(binary("+", Int(i64::MAX), Int(1)), Ok(Int(i64::MIN)));
    }
}

#[cfg(kani)]
#[path = "ops_proofs.rs"]
mod verification;

#[cfg(test)]
mod operator_regressions {
    use super::*;

    #[test]
    fn unary_numeric_paths() {
        assert_eq!(unary("~", Int(10)), Ok(Int(-11)));
        assert_eq!(unary("-", Float(1.25)), Ok(Float(-1.25)));
        assert_eq!(unary("-", Int(i64::MIN)), Ok(Int(i64::MIN)));
        assert_eq!(unary("-", Value::bytes(b"42".to_vec())), Ok(Float(-42.)));
        assert_eq!(unary("not", Nil), Ok(Bool(true)));
        assert_eq!(unary("not", Int(0)), Ok(Bool(false)));
        assert_eq!(unary("#", Value::bytes(vec![0, 255])), Ok(Int(2)));
        assert!(unary("#", Bool(true)).is_err());
    }

    #[test]
    fn logical_shifts_and_bit_masks() {
        for (op, result) in [("&", 2), ("|", 11), ("~", 9), ("<<", 80), (">>", 1)] {
            assert_eq!(binary(op, Int(10), Int(3)), Ok(Int(result)));
        }
        for (n, result) in [
            (-64, 0),
            (-63, 1),
            (-1, i64::MAX),
            (0, -1),
            (1, -2),
            (63, i64::MIN),
            (64, 0),
        ] {
            assert_eq!(binary("<<", Int(-1), Int(n)), Ok(Int(result)));
            assert_eq!(binary(">>", Int(-1), Int(-n)), Ok(Int(result)));
        }
    }

    #[test]
    fn bitwise_type_errors_precede_failed_numeric_conversions() {
        for op in ["&", "|", "~", "<<", ">>"] {
            assert_eq!(
                binary(op, Float(1.25), Int(1)),
                Err("number has no integer representation".into())
            );
            assert_eq!(
                binary(op, Float(1.25), Bool(false)),
                Err("attempt to perform bitwise operation on a boolean value".into())
            );
            assert_eq!(
                binary(op, Nil, Bool(false)),
                Err("attempt to perform bitwise operation on a nil value".into())
            );
        }
    }

    #[test]
    fn mixed_comparison_matrix() {
        for (op, results) in [
            ("==", [false, true, false]),
            ("~=", [true, false, true]),
            ("<", [true, false, false]),
            ("<=", [true, true, false]),
            (">", [false, false, true]),
            (">=", [false, true, true]),
        ] {
            for (i, b) in results.into_iter().enumerate() {
                assert_eq!(binary(op, Int(i as i64), Float(1.)), Ok(Bool(b)));
            }
        }
        assert_eq!(
            binary("~=", Float(f64::NAN), Float(f64::NAN)),
            Ok(Bool(true))
        );
    }

    #[test]
    fn mixed_arithmetic_matrix() {
        for (op, result) in [
            ("+", -3.),
            ("-", -7.),
            ("*", -10.),
            ("/", -2.5),
            ("//", -3.),
            ("%", 1.),
            ("^", 25.),
        ] {
            assert_eq!(binary(op, Float(-5.), Int(2)), Ok(Float(result)));
        }
        assert_eq!(binary("%", Float(5.), Float(2.)), Ok(Float(1.)));
        assert_eq!(binary("%", Float(-5.), Float(-2.)), Ok(Float(-1.)));
        assert_eq!(binary("%", Float(4.), Float(-2.)), Ok(Float(0.)));
        assert_eq!(binary("%", Float(-4.), Float(2.)), Ok(Float(0.)));
        assert_eq!(
            binary("..", Int(12), Int(34)),
            Ok(Value::bytes(b"1234".to_vec()))
        );
        assert!(binary("..", Bool(true), Int(1)).is_err());
        assert!(binary("..", Int(1), Nil).is_err());
    }
}

#[test]
fn integer_result_tags_and_type_diagnostics() {
    for (op, result) in [("+", -3), ("-", -7), ("*", -10), ("//", -3), ("%", 1)] {
        assert_eq!(binary(op, Int(-5), Int(2)), Ok(Int(result)));
    }
    assert_eq!(
        unary("#", Nil),
        Err("attempt to get length of a nil value".into())
    );
    assert_eq!(
        binary("..", Int(1), Bool(true)),
        Err("attempt to concatenate a boolean value".into())
    );
    assert_eq!(
        binary("&", Nil, Int(1)),
        Err("attempt to perform bitwise operation on a nil value".into())
    );
    assert_eq!(
        binary("+", Int(1), Nil),
        Err("attempt to perform arithmetic on a nil value".into())
    );
}
