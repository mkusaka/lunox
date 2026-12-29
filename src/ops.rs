//! Primitive operations. The VM handles metatables and short-circuit evaluation.
use crate::stdlib::{as_float, exact_int, integer, less, numeric};
use crate::vm::Value::{self, *};

pub fn truth(v: &Value) -> bool {
    !matches!(v, Nil | Bool(false))
}

// Lua 5.5 starts with 15 significant digits and retries with 17 if needed.
fn float_text(x: f64) -> String {
    use crate::stdlib::format::decimal;
    if !x.is_finite() {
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
pub(crate) fn numeric_for(initial: Value, limit: Value, step: Value) -> Result<(Value, Value, Value), String> {
    let invalid = |which: &str, value: &Value| {
        let kind = match value {
            Nil => "nil",
            Bool(_) => "boolean",
            Int(_) | Float(_) => "number",
            Bytes(_) => "string",
            Table(_) => "table",
            Userdata(_) => "userdata",
            Function(_) | Native(_) => "function",
            Thread(_) => "thread",
            UpvalueId(_) => "userdata",
        };
        format!("bad 'for' {which} (number expected, got {kind})")
    };
    if matches!((&initial, &step), (Int(_), Int(_))) {
        if step == Int(0) { return Err("'for' step is zero".into()); }
        let bound = numeric(&limit).ok_or_else(|| invalid("limit", &limit))?;
        return Ok((initial, bound, step));
    }
    let bound = as_float(&limit).map_err(|_| invalid("limit", &limit))?;
    let delta = as_float(&step).map_err(|_| invalid("step", &step))?;
    let start = as_float(&initial).map_err(|_| invalid("initial value", &initial))?;
    if delta == 0.0 { return Err("'for' step is zero".into()); }
    Ok((Float(start), Float(bound), Float(delta)))
}

pub fn unary(op: &str, a: Value) -> Result<Value, String> {
    match (op, a) {
        ("not", v) => Ok(Bool(!truth(&v))),
        ("#", Bytes(b)) => Ok(Int(b.len() as i64)),
        ("~", v) => Ok(Int(!integer(&v)?)),
        ("-", Int(x)) => Ok(Int(x.wrapping_neg())),
        ("-", v) => Ok(Float(-as_float(&v)?)),
        _ => Err("invalid unary operand".into()),
    }
}

fn shift(x: i64, n: i64) -> i64 {
    match n {
        0..=63 => x.wrapping_shl(n as u32),
        -63..=-1 => ((x as u64) >> (-n as u32)) as i64,
        _ => 0,
    }
}

fn div_rem(a: i64, b: i64) -> Result<(i64, i64), String> {
    if b == 0 {
        return Err("attempt to divide by zero".into());
    }
    let (q, r) = (a.wrapping_div(b), a.wrapping_rem(b));
    if r != 0 && (r ^ b) < 0 {
        Ok((q - 1, r + b))
    } else {
        Ok((q, r))
    }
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
                return Err("invalid concatenation operand".into());
            }
            let mut buf = render(&a);
            buf.extend(render(&b));
            return Ok(Value::bytes(buf));
        }
        "&" | "|" | "~" | "<<" | ">>" => {
            let (x, y) = (integer(&a)?, integer(&b)?);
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
    let x = numeric(&a).ok_or("number expected")?;
    let y = numeric(&b).ok_or("number expected")?;
    if let (Int(i), Int(j)) = (&x, &y) {
        match op {
            "+" => return Ok(Int(i.wrapping_add(*j))),
            "-" => return Ok(Int(i.wrapping_sub(*j))),
            "*" => return Ok(Int(i.wrapping_mul(*j))),
            "//" => return Ok(Int(div_rem(*i, *j)?.0)),
            "%" => return Ok(Int(div_rem(*i, *j)?.1)),
            _ => {}
        }
    }
    let (x, y) = (as_float(&x)?, as_float(&y)?);
    Ok(Float(match op {
        "+" => x + y,
        "-" => x - y,
        "*" => x * y,
        "/" => x / y,
        "//" => (x / y).floor(),
        "%" => {
            let r = x % y;
            if (r < 0.0 && y > 0.0) || (r > 0.0 && y < 0.0) { r + y } else { r }
        }
        "^" => x.powf(y),
        _ => return Err(format!("unsupported operator {op}")),
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn float_round_trip() {
        for n in [0.0_f64, -0.0, 0.1, 1.0 / 3.0, 1.0e-5, f64::MAX, f64::MIN_POSITIVE] {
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
    fn modulo_sign_survives_tiny_operands() {
        let small = 2.0_f64.powi(-900);
        assert_eq!(binary("%", Float(-small), Float(4.0 * small)), Ok(Float(3.0 * small)));
        assert_eq!(binary("%", Float(small), Float(-4.0 * small)), Ok(Float(-3.0 * small)));
    }

    #[test]
    fn numeric_loop_modes_follow_initial_and_step_types() {
        let text = || Value::bytes(b"1".to_vec());
        assert_eq!(numeric_for(text(), Int(2), Int(1)), Ok((Float(1.0), Float(2.0), Float(1.0))));
        assert_eq!(numeric_for(Int(1), text(), Int(1)), Ok((Int(1), Int(1), Int(1))));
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
mod proofs {
    use super::*;

    #[kani::proof]
    fn logical_shift() {
        let x: i64 = kani::any();
        let n: i64 = kani::any();
        let result = shift(x, n);
        if n.unsigned_abs() >= 64 {
            assert_eq!(result, 0);
        } else if n < 0 {
            assert_eq!(result as u64, (x as u64) >> n.unsigned_abs());
        } else {
            assert_eq!(result as u64, (x as u64) << n);
        }
    }
}

#[cfg(kani)]
#[kani::proof]
fn signed_division_small_domain() {
    let a = i64::from(kani::any::<i8>());
    let b = i64::from(kani::any::<i8>());
    if b == 0 {
        assert!(div_rem(a, b).is_err());
    } else {
        let (q, r) = div_rem(a, b).unwrap();
        assert_eq!(q * b + r, a);
        assert!(r.abs() < b.abs());
        assert!(r == 0 || r.signum() == b.signum());
    }
}
