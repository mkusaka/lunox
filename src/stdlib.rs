//! Stateless Lua library functions. All byte indices exposed to Lua are one-based.
#[path = "format.rs"]
pub(crate) mod format;
#[path = "pack.rs"]
pub(crate) mod pack;

use crate::lexer::{Token, hex_number};
use crate::vm::Value::{self, *};
use std::cmp::Ordering;

// luaL_checkoption compares C strings. Ordinary Lua byte strings and
// paths passed to a host loader must keep their original length.
pub(crate) fn option_name(bytes: &[u8]) -> &[u8] {
    &bytes[..option_length(bytes)]
}

fn option_length(bytes: &[u8]) -> usize {
    let mut n = 0;
    while n < bytes.len() && bytes[n] != 0 {
        n += 1;
    }
    n
}

fn text(s: &str) -> Value {
    Value::bytes(s.as_bytes().to_vec())
}

fn number_space(byte: u8) -> bool {
    byte == b' ' || matches!(byte, 9..=13)
}

fn numeric_span(bytes: &[u8]) -> (usize, usize, bool) {
    let mut lo = 0;
    let mut hi = bytes.len();
    while lo < bytes.len() && number_space(bytes[lo]) {
        lo += 1;
    }
    while lo < hi && number_space(bytes[hi - 1]) {
        hi -= 1;
    }
    let negative = lo < hi && bytes[lo] == b'-';
    if negative || (lo < hi && bytes[lo] == b'+') {
        lo += 1;
    }
    (lo, hi, negative)
}

fn radix_step(value: u64, base: u32, byte: u8) -> Option<u64> {
    let digit = match byte {
        b'0'..=b'9' => byte - b'0',
        b'A'..=b'Z' => byte - b'A' + 10,
        b'a'..=b'z' => byte - b'a' + 10,
        _ => return None,
    };
    if digit as u32 >= base {
        return None;
    }
    Some(value.wrapping_mul(base as u64).wrapping_add(digit as u64))
}

fn radix_integer(bytes: &[u8], base: u32, negative: bool) -> Option<i64> {
    if bytes.is_empty() {
        return None;
    }
    let mut value = 0u64;
    let mut i = 0;
    while i < bytes.len() {
        value = radix_step(value, base, bytes[i])?;
        i += 1;
    }
    if negative {
        value = 0u64.wrapping_sub(value);
    }
    Some(value as i64)
}

fn numeric_string(bytes: &[u8], base: Option<u32>) -> Option<Value> {
    let (lo, hi, negative) = numeric_span(bytes);
    if let Some(radix) = base {
        return radix_integer(&bytes[lo..hi], radix, negative).map(Int);
    }
    let unsigned = str::from_utf8(&bytes[lo..hi]).ok()?;
    if unsigned.is_empty() {
        return None;
    }
    if let Some(n) = crate::lexer::decimal_integer(unsigned.as_bytes(), negative) {
        return Some(Int(n));
    }
    // Both parsers require the entire string. Enforce Lua's initial
    // byte rule first, since Rust accepts signs and names such as inf.
    let token = match unsigned.as_bytes() {
        [b'0', b'x' | b'X', ..] => hex_number(&unsigned[2..])?,
        [first, ..] if first.is_ascii_digit() || *first == b'.' => {
            Token::Float(unsigned.parse().ok()?)
        }
        _ => return None,
    };
    match token {
        Token::Int(n) => Some(Int(if negative { n.wrapping_neg() } else { n })),
        Token::Float(n) => Some(Float(if negative { -n } else { n })),
        _ => None,
    }
}

pub(crate) fn numeric(value: &Value) -> Option<Value> {
    match value {
        Int(_) | Float(_) => Some(value.clone()),
        Bytes(s) => numeric_string(s, None),
        _ => None,
    }
}

pub(crate) fn exact_int(n: f64) -> Option<i64> {
    ((i64::MIN as f64..-(i64::MIN as f64)).contains(&n) && n.fract() == 0.0).then_some(n as i64)
}

pub(crate) fn integer(value: &Value) -> Result<i64, String> {
    match numeric(value) {
        Some(Int(n)) => Ok(n),
        Some(Float(n)) => exact_int(n).ok_or_else(|| "number has no integer representation".into()),
        _ => Err("integer expected".into()),
    }
}

fn opt_int(value: Option<&Value>, fallback: i64) -> Result<i64, String> {
    match value {
        Some(v) if !matches!(v, Nil) => integer(v),
        _ => Ok(fallback),
    }
}

pub(crate) fn as_float(value: &Value) -> Result<f64, String> {
    match numeric(value) {
        Some(Float(n)) => Ok(n),
        Some(Int(n)) => Ok(n as f64),
        _ => Err("number expected".into()),
    }
}

fn rounded(n: f64) -> Value {
    exact_int(n).map_or(Float(n), Int)
}

fn integer_float_order(i: i64, f: f64) -> Option<Ordering> {
    // i64::MAX rounds up to 2^63 as a float, so casting i first would
    // incorrectly compare these unequal values as equal.
    if f >= -(i64::MIN as f64) {
        Some(Ordering::Less)
    } else if let Some(n) = exact_int(f) {
        Some(i.cmp(&n))
    } else {
        (i as f64).partial_cmp(&f)
    }
}

// Independent bit-level oracle. A fractional remainder breaks an
// integer tie in magnitude. Reverse the order for a negative pair.
#[cfg(any(test, kani))]
fn binary64_rank(i: i64, raw: u64) -> Option<Ordering> {
    let exp = (raw >> 52) & 0x7ff;
    let fraction = raw & ((1u64 << 52) - 1);
    if exp == 0x7ff && fraction != 0 {
        return None;
    }
    let negative = raw >> 63 != 0 && raw << 1 != 0;
    if (i < 0) != negative {
        return Some(if negative {
            Ordering::Greater
        } else {
            Ordering::Less
        });
    }
    // The remaining exponents >= 1087 represent at least 2^64 or infinity.
    let magnitude = if exp >= 1087 {
        Ordering::Less
    } else {
        let significand = fraction | (1u64 << 52);
        let (whole, remainder) = if exp < 1023 {
            (0, raw << 1 != 0)
        } else if exp < 1075 {
            let shift = 1075 - exp;
            (
                significand >> shift,
                significand & ((1u64 << shift) - 1) != 0,
            )
        } else {
            (significand << (exp - 1075), false)
        };
        match i.unsigned_abs().cmp(&whole) {
            Ordering::Equal if remainder => Ordering::Less,
            order => order,
        }
    };
    Some(if negative {
        magnitude.reverse()
    } else {
        magnitude
    })
}

#[cfg(kani)]
#[kani::proof]
fn mixed_large_binary64() {
    let raw = kani::any::<u64>();
    let i = kani::any::<i64>();
    kani::assume(((raw >> 52) & 0x7ff) >= 1075);
    assert!(integer_float_order(i, f64::from_bits(raw)) == binary64_rank(i, raw));
}

#[cfg(kani)]
#[kani::proof]
fn mixed_small_binary64() {
    let raw = kani::any::<u64>();
    let i = kani::any::<i64>();
    kani::assume(((raw >> 52) & 0x7ff) < 1075);
    assert!(integer_float_order(i, f64::from_bits(raw)) == binary64_rank(i, raw));
}

#[test]
fn mixed_order_edges() {
    let beyond = (1i64 << 53) + 1;
    for exponent in 0..=2047u64 {
        for sign in [0, 1u64 << 63] {
            for fraction in [0, 1, 1 << 51, (1 << 52) - 1] {
                let raw = sign | (exponent << 52) | fraction;
                let f = Float(f64::from_bits(raw));
                for i in [i64::MIN, -beyond, -1, 0, 1, beyond, i64::MAX] {
                    let expected = binary64_rank(i, raw);
                    assert_eq!(less(&Int(i), &f), Ok(expected == Some(Ordering::Less)));
                    assert_eq!(less(&f, &Int(i)), Ok(expected == Some(Ordering::Greater)));
                }
            }
        }
    }
}

pub(crate) fn less(a: &Value, b: &Value) -> Result<bool, String> {
    Ok(match (a, b) {
        (Bytes(a), Bytes(b)) => a < b,
        (Int(a), Int(b)) => a < b,
        (Float(a), Float(b)) => a < b,
        (Int(a), Float(b)) => integer_float_order(*a, *b) == Some(Ordering::Less),
        (Float(a), Int(b)) => integer_float_order(*b, *a) == Some(Ordering::Greater),
        _ => {
            let (left, right) = (type_name(a), type_name(b));
            return Err(if left == right {
                format!("attempt to compare two {left} values")
            } else {
                format!("attempt to compare {left} with {right}")
            });
        }
    })
}

// GNU libc on x86-64 quiets a signaling NaN even on the paths that
// return the original number without performing an exponent change.
fn decomposition_nan(x: f64) -> Option<f64> {
    if cfg!(all(
        target_arch = "x86_64",
        target_os = "linux",
        target_env = "gnu"
    )) && x.is_nan()
    {
        Some(f64::from_bits(x.to_bits() | (1 << 51)))
    } else {
        None
    }
}

// Leave at least 54 downward steps for the last multiplication. A
// preliminary product that rounds to at most the least normal value
// then finishes at signed zero, even if it rounded upward.
fn ldexp_step(remaining: i32) -> i32 {
    if remaining < -1022 {
        -969
    } else if remaining > 1023 {
        1023
    } else {
        remaining
    }
}

// All factors are normal powers of two. Construct the biased exponent
// directly, without an integer power loop or reciprocal.
fn scale_bits(step: i32) -> u64 {
    ((step + 1023) as u64) << 52
}

#[cfg(kani)]
#[kani::proof]
fn scale_factors_are_normal_and_exact() {
    let exponent = kani::any::<i64>();
    let n = (exponent as std::ffi::c_int).clamp(-4096, 4096);
    let step = ldexp_step(n);
    let bits = scale_bits(step);
    assert!((1..=2046).contains(&(bits >> 52)));
    assert_eq!(bits & ((1_u64 << 52) - 1), 0);
    assert_eq!((bits >> 52) as i32 - 1023, step);
    assert_eq!(n, (exponent as u32 as i32).clamp(-4096, 4096));
}

#[test]
fn ldexp_preserves_full_exponent_range() {
    for n in -4096..=4096 {
        let mut rest = n;
        let mut count = 0;
        while rest != 0 {
            let step = ldexp_step(rest);
            assert_eq!(scale_bits(step), 2_f64.powi(step).to_bits());
            rest -= step;
            if n < 0 && rest != 0 {
                assert!(rest <= -54);
            }
            count += 1;
            assert!(count <= 5);
        }
        assert_eq!(
            ldexp(1.0, i64::from(n)),
            ldexp(1.0, (1_i64 << 32) + i64::from(n))
        );
        assert_eq!(ldexp(-0.0, i64::from(n)).to_bits(), (-0.0_f64).to_bits());
    }
}

fn ldexp(mut x: f64, exponent: i64) -> f64 {
    if let Some(nan) = decomposition_nan(x) {
        return nan;
    }
    // Lua converts to C int before scaling. Any remaining magnitude
    // above 4096 already forces overflow or underflow for finite x != 0.
    let mut n = (exponent as std::ffi::c_int).clamp(-4096, 4096);
    while n != 0 {
        let step = ldexp_step(n);
        x *= f64::from_bits(scale_bits(step));
        n -= step;
    }
    x
}

#[test]
fn ldexp_subnormal_rounding() {
    // A normalized significand scaled to the subnormal range is an
    // integer number of 2^-1074 units after a rounded right shift.
    let hidden = 1u64 << 52;
    for biased in 1..=2046u64 {
        for shift in 1..=54 {
            let half = 1u64 << (shift - 1);
            for tail in [half - 1, half, half + 1] {
                for parity in [0, 1u64 << shift] {
                    let fraction = (tail | parity) & (hidden - 1);
                    let number = f64::from_bits((biased << 52) | fraction);
                    let significand = hidden | fraction;
                    let whole = significand >> shift;
                    let remainder = significand & (2 * half - 1);
                    let round_up = remainder > half || (remainder == half && whole & 1 == 1);
                    let expected = whole + u64::from(round_up);
                    let n = 1 - biased as i64 - i64::from(shift);
                    assert_eq!(ldexp(number, n).to_bits(), expected);
                }
            }
        }
    }
}

#[cfg(all(test, target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
#[test]
fn decomposition_preserves_quiet_nan_payloads() {
    for sign in [0, 1u64 << 63] {
        for payload in [1, 0x123456789abc, 0x8000000000042] {
            let bits = sign | 0x7ff0000000000000 | payload;
            let expected = bits | (1 << 51);
            let x = f64::from_bits(bits);
            let results = math("math.frexp", &[Float(x)]).unwrap();
            let [Float(mantissa), Int(0)] = results.as_slice() else {
                panic!("expected a mantissa and exponent zero");
            };
            assert_eq!(mantissa.to_bits(), expected);
            for n in [-1, 0, 1] {
                assert_eq!(ldexp(x, n).to_bits(), expected);
            }
        }
    }
}

pub(crate) fn math(name: &str, args: &[Value]) -> Result<Vec<Value>, String> {
    let x = args.first().ok_or("value expected")?;
    let second = || args.get(1).ok_or("second argument expected");
    let float = || as_float(x);
    let result = match name {
        "math.type" => match x {
            Int(_) => text("integer"),
            Float(_) => text("float"),
            _ => Nil,
        },
        "math.tointeger" => integer(x).map_or(Nil, Int),
        "math.ult" => Bool((integer(x)? as u64) < integer(second()?)? as u64),
        "math.abs" => match x {
            Int(i) => Int(i.wrapping_abs()),
            _ => Float(float()?.abs()),
        },
        "math.ceil" | "math.floor" if matches!(x, Int(_)) => x.clone(),
        "math.ceil" => rounded(float()?.ceil()),
        "math.floor" => rounded(float()?.floor()),
        "math.fmod" => match (x, second()?) {
            (Int(_), Int(0)) => return Err("zero divisor".into()),
            (Int(i), Int(j)) => Int(i.wrapping_rem(*j)),
            (_, y) => Float(float()? % as_float(y)?),
        },
        "math.modf" => {
            if matches!(x, Int(_)) {
                return Ok(vec![x.clone(), Float(0.0)]);
            }
            let n = float()?;
            let fraction = if n == n.trunc() { 0.0 } else { n.fract() };
            return Ok(vec![rounded(n.trunc()), Float(fraction)]);
        }
        "math.sinh" => Float(float()?.sinh()),
        "math.cosh" => Float(float()?.cosh()),
        "math.tanh" => Float(float()?.tanh()),
        "math.pow" => Float(float()?.powf(as_float(second()?)?)),
        "math.log10" => Float(float()?.log10()),
        "math.sin" => Float(float()?.sin()),
        "math.cos" => Float(float()?.cos()),
        "math.tan" => Float(float()?.tan()),
        "math.asin" => Float(float()?.asin()),
        "math.acos" => Float(float()?.acos()),
        "math.atan" => Float(float()?.atan2(match args.get(1) {
            None | Some(Nil) => 1.0,
            Some(y) => as_float(y)?,
        })),
        "math.exp" => Float(float()?.exp()),
        "math.log" => Float(match args.get(1) {
            None | Some(Nil) => float()?.ln(),
            Some(y) => match as_float(y)? {
                2.0 => float()?.log2(),
                10.0 => float()?.log10(),
                base => float()?.log(base),
            },
        }),
        "math.rad" => Float(float()?.to_radians()),
        "math.deg" => Float(float()?.to_degrees()),
        "math.sqrt" => Float(float()?.sqrt()),
        "math.frexp" => {
            let mut f = float()?;
            let mut exponent = 0;
            if let Some(nan) = decomposition_nan(f) {
                f = nan;
            } else if f != 0.0 && f.is_finite() {
                if f.is_subnormal() {
                    f *= 2_f64.powi(54);
                    exponent -= 54;
                }
                let bits = f.to_bits();
                exponent += ((bits >> 52) & 2047) as i64 - 1022;
                f = f64::from_bits((bits & !(2047 << 52)) | (1022 << 52));
            }
            return Ok(vec![Float(f), Int(exponent)]);
        }
        "math.ldexp" => Float(ldexp(float()?, integer(second()?)?)),
        _ => return Err(format!("unknown builtin {name}")),
    };
    Ok(vec![result])
}

fn relative(pos: i64, len: i64) -> i64 {
    if pos < 0 { (len + pos + 1).max(0) } else { pos }
}

// string.byte and utf8.codepoint default the final position to
// the initial one. string.sub and utf8.len extend to the last byte.
pub(crate) fn slice_positions(
    args: &[Value],
    len: i64,
    to_end: bool,
) -> Result<[i64; 2], (usize, String)> {
    let start = relative(opt_int(args.get(1), 1).map_err(|reason| (2, reason))?, len);
    let end = relative(
        opt_int(args.get(2), if to_end { -1 } else { start }).map_err(|reason| (3, reason))?,
        len,
    );
    Ok([start, end])
}

fn utf_char(code: i64, output: &mut Vec<u8>) -> Result<(), String> {
    if !(0..=0x7fff_ffff).contains(&code) {
        return Err("value out of range".into());
    }
    if code < 128 {
        output.push(code as u8);
        return Ok(());
    }
    let mut n = code;
    let mut mask = 63;
    let start = output.len();
    while n > mask {
        output.push(0x80 | (n & 63) as u8);
        n >>= 6;
        mask >>= 1;
    }
    output.push((!((mask << 1) | 1) | n) as u8);
    output[start..].reverse();
    Ok(())
}

fn decode(s: &[u8], lax: bool) -> Option<(i64, usize)> {
    let first = *s.first()?;
    if first < 128 {
        return Some((first.into(), 1));
    }
    let width = first.leading_ones() as usize;
    if !(2..=6).contains(&width) {
        return None;
    }
    let mut code = i64::from(first & (127 >> width));
    for b in s.get(1..width)? {
        if b & 192 != 128 {
            return None;
        }
        code = (code << 6) | i64::from(b & 63);
    }
    let minimum = [0, 0, 128, 2048, 65536, 2097152, 67108864];
    if code < minimum[width] || (!lax && char::from_u32(code as u32).is_none()) {
        return None;
    }
    Some((code, width))
}

pub(crate) enum Utf8Error {
    Integer(usize, String),
    Argument(usize, &'static str),
    // Values pushed before luaL_error stay visible on failed threads.
    Decode(Vec<Value>, &'static str),
}

pub(crate) fn utf8(name: &str, args: &[Value]) -> Result<Vec<Value>, Utf8Error> {
    let Some(Bytes(s)) = args.first() else {
        return Err(Utf8Error::Argument(1, "string expected"));
    };
    if name == "utf8.offset" {
        return offset(s, args);
    }
    if matches!(name, "utf8.codes" | "utf8.codes.strict" | "utf8.codes.lax") {
        return codes(name, s, args.get(1));
    }
    let len = s.len() as i64;
    let count = name == "utf8.len";
    let [start, end] =
        slice_positions(args, len, count).map_err(|(i, e)| Utf8Error::Integer(i, e))?;
    if start < 1 || (count && start > len + 1) {
        return Err(Utf8Error::Argument(
            2,
            if count {
                "initial position out of bounds"
            } else {
                "out of bounds"
            },
        ));
    }
    if end > len {
        return Err(Utf8Error::Argument(
            3,
            if count {
                "final position out of bounds"
            } else {
                "out of bounds"
            },
        ));
    }
    let lax = !matches!(args.get(3), None | Some(Nil | Bool(false)));
    let mut pos = (start - 1) as usize;
    let mut values = Vec::new();
    let mut n = 0;
    while pos < end as usize {
        let Some((code, width)) = decode(&s[pos..], lax) else {
            if count {
                return Ok(vec![Nil, Int(pos as i64 + 1)]);
            }
            return Err(Utf8Error::Decode(values, "invalid UTF-8 code"));
        };
        pos += width;
        n += 1;
        if !count {
            values.push(Int(code));
        }
    }
    if !count {
        return Ok(values);
    }
    Ok(vec![Int(n)])
}

// Keep the step functions private to the iterator protocol: the module
// exports only utf8.codes, which returns the callable, state and initial index.
fn codes(
    name: &str,
    s: &std::rc::Rc<Vec<u8>>,
    control: Option<&Value>,
) -> Result<Vec<Value>, Utf8Error> {
    let continuation = |i: usize| s.get(i).is_some_and(|b| b & 192 == 128);
    if name == "utf8.codes" {
        if continuation(0) {
            return Err(Utf8Error::Argument(1, "invalid UTF-8 code"));
        }
        let step = if matches!(control, None | Some(Nil | Bool(false))) {
            "utf8.codes.strict"
        } else {
            "utf8.codes.lax"
        };
        return Ok(vec![Native(step), Bytes(s.clone()), Int(0)]);
    }
    // The previous one-based byte offset is also the next zero-based
    // candidate. Skip the trailing bytes of the previous character.
    let prior = control.and_then(|v| integer(v).ok()).unwrap_or(0);
    let Ok(mut pos) = usize::try_from(prior) else {
        return Ok(vec![]);
    };
    while continuation(pos) {
        pos += 1;
    }
    if pos >= s.len() {
        return Ok(vec![]);
    }
    let (code, width) = decode(&s[pos..], name == "utf8.codes.lax")
        .ok_or_else(|| Utf8Error::Decode(vec![], "invalid UTF-8 code"))?;
    if continuation(pos + width) {
        return Err(Utf8Error::Decode(vec![], "invalid UTF-8 code"));
    }
    Ok(vec![Int(pos as i64 + 1), Int(code)])
}

fn offset(s: &[u8], args: &[Value]) -> Result<Vec<Value>, Utf8Error> {
    let len = s.len() as i64;
    let mut n = integer(args.get(1).unwrap_or(&Nil)).map_err(|e| Utf8Error::Integer(2, e))?;
    let default = if n < 0 { len + 1 } else { 1 };
    let pos = relative(
        opt_int(args.get(2), default).map_err(|e| Utf8Error::Integer(3, e))?,
        len,
    );
    if !(1..=len + 1).contains(&pos) {
        return Err(Utf8Error::Argument(3, "position out of bounds"));
    }
    let mut pos = (pos - 1) as usize;
    let continuation = |i| s.get(i).is_some_and(|b: &u8| b & 192 == 128);
    if n == 0 {
        while pos > 0 && continuation(pos) {
            pos -= 1;
        }
    } else if continuation(pos) {
        return Err(Utf8Error::Decode(
            vec![],
            "initial position is a continuation byte",
        ));
    } else if n < 0 {
        while n < 0 && pos > 0 {
            pos -= 1;
            while pos > 0 && continuation(pos) {
                pos -= 1;
            }
            n += 1;
        }
    } else {
        n -= 1;
        while n > 0 && pos < s.len() {
            pos += 1;
            while continuation(pos) {
                pos += 1;
            }
            n -= 1;
        }
    }
    if n != 0 {
        return Ok(vec![Nil]);
    }
    if continuation(pos) {
        // The initial position was pushed before checking its leading byte.
        return Err(Utf8Error::Decode(
            vec![Int(pos as i64 + 1)],
            "initial position is a continuation byte",
        ));
    }
    let mut end = pos;
    if s.get(pos).is_some_and(|b| *b >= 128) {
        while continuation(end + 1) {
            end += 1;
        }
    }
    Ok(vec![Int(pos as i64 + 1), Int(end as i64 + 1)])
}

pub(crate) fn string_buffer(
    size: usize,
    charge: impl FnOnce(usize) -> Result<(), String>,
) -> Result<Vec<u8>, String> {
    if size > 0 {
        charge(
            size.checked_add(size_of::<Vec<u8>>())
                .ok_or("string length overflow")?,
        )?;
    }
    let mut out = Vec::new();
    out.try_reserve_exact(size)
        .map_err(|_| "not enough memory")?;
    Ok(out)
}

// str_rep bounds the full period product first, before removing the
// trailing separator. A maximum-length payload then fails separately
// when the auxiliary buffer reserves its terminator. Only that second
// failure has a buffer placeholder on the Lua stack.
pub(crate) fn repeat_overflow(len: usize, separator: usize, count: i64) -> Option<bool> {
    if count <= 0 {
        return None;
    }
    let limit = (usize::MAX as u64).min(i64::MAX as u64);
    let period = (len as u64).saturating_add(separator as u64);
    let full = period.saturating_mul(count as u64);
    if full > limit {
        return Some(false);
    }
    (full == limit && separator == 0).then_some(true)
}

pub(crate) fn repeat(
    args: &[Value],
    charge: impl FnOnce(usize) -> Result<(), String>,
) -> Result<Value, String> {
    let Some(Bytes(s)) = args.first() else {
        return Err("string expected".into());
    };
    let count = integer(args.get(1).ok_or("count expected")?)?.max(0) as usize;
    let sep: &[u8] = match args.get(2) {
        None | Some(Nil) => &[],
        Some(Bytes(v)) => v,
        _ => return Err("string expected".into()),
    };
    let limit = 64 * 1024 * 1024;
    let size = s
        .len()
        .saturating_mul(count)
        .saturating_add(sep.len().saturating_mul(count.saturating_sub(1)));
    if size > limit {
        return Err("string result too large".into());
    }
    let mut out = string_buffer(size, charge)?;
    if size != 0 {
        // Repeat the period (text, separator), cutting off the last
        // separator. At least one byte is seeded even for empty text.
        out.extend_from_slice(s);
        if count > 1 {
            out.extend_from_slice(sep);
        }
        while out.len() < size {
            let copy = out.len().min(size - out.len());
            out.extend_from_within(..copy);
        }
    }

    Ok(Value::bytes(out))
}

pub(crate) fn append_char(utf8: bool, value: i64, out: &mut Vec<u8>) -> Result<(), String> {
    if utf8 {
        utf_char(value, out)
    } else {
        out.push(u8::try_from(value).map_err(|_| "value out of range")?);
        Ok(())
    }
}

pub(crate) fn string(name: &str, args: &[Value], work: usize) -> Result<Vec<Value>, String> {
    string_with_prefix(name, args, work, &mut Vec::new())
}

pub(crate) fn string_with_prefix(
    name: &str,
    args: &[Value],
    work: usize,
    prefix: &mut Vec<Value>,
) -> Result<Vec<Value>, String> {
    if name == "string.char" || name == "utf8.char" {
        let mut bytes = Vec::new();
        for v in args {
            let n = integer(v)?;
            append_char(name == "utf8.char", n, &mut bytes)?;
        }
        return Ok(vec![Value::bytes(bytes)]);
    }
    let Some(Bytes(s)) = args.first() else {
        return Err("string expected".into());
    };
    let len = s.len() as i64;
    let result = match name {
        "string.find" | "string.match" | "string.gsub" => {
            let Some(Bytes(pattern)) = args.get(1) else {
                return Err("pattern expected".into());
            };
            if name == "string.gsub" {
                let count = opt_int(args.get(3), len.saturating_add(1))?.max(0) as usize;
                let number;
                let replacement = match args.get(2) {
                    Some(Bytes(bytes)) => bytes.as_slice(),
                    Some(v @ (Int(_) | Float(_))) => {
                        number = crate::ops::render(v);
                        number.as_slice()
                    }
                    _ => return Err("string or number replacement expected".into()),
                };
                return crate::pattern::gsub_shared(s.clone(), pattern, replacement, count, work);
            }
            let start = relative(opt_int(args.get(2), 1)?, len).max(1) - 1;
            let plain = !matches!(args.get(3), None | Some(Nil | Bool(false)));
            return crate::pattern::search_with_prefix(
                s,
                pattern,
                start as usize,
                name == "string.find",
                plain,
                work,
                prefix,
            );
        }
        "string.pack" => pack::pack(s, &args[1..])?,
        "string.unpack" => return pack::unpack(s, &args[1..]),
        "string.packsize" => pack::packsize(s)?,
        "string.format" => Value::bytes(format::apply(s, &args[1..])?),
        "string.len" => Int(len),
        "string.lower" => Value::bytes(s.to_ascii_lowercase()),
        "string.upper" => Value::bytes(s.to_ascii_uppercase()),
        "string.reverse" => Value::bytes(s.iter().rev().copied().collect()),
        "string.rep" => repeat(args, |_| Ok(()))?,
        "string.sub" | "string.byte" => {
            if name == "string.sub" && matches!(args.get(1), None | Some(Nil)) {
                return Err("index expected".into());
            }
            let [start, end] =
                slice_positions(args, len, name == "string.sub").map_err(|(_, e)| e)?;
            let end = end.min(len);
            let slice = s
                .get((start.max(1) - 1) as usize..end as usize)
                .unwrap_or_default();
            if name == "string.byte" {
                return Ok(slice.iter().map(|&b| Int(b.into())).collect());
            }
            Value::bytes(slice.to_vec())
        }
        _ => return Err(format!("unknown builtin {name}")),
    };
    Ok(vec![result])
}

pub(crate) fn type_name(value: &Value) -> &'static str {
    match value {
        Nil => "nil",
        Bool(_) => "boolean",
        Int(_) | Float(_) => "number",
        Bytes(_) => "string",
        Table(_) => "table",
        Userdata(_) | UpvalueId(_) => "userdata",
        Thread(_) => "thread",
        Function(_) | Native(_) => "function",
    }
}

pub fn call(name: &str, args: Vec<Value>) -> Result<Vec<Value>, String> {
    if name.starts_with("utf8.") && name != "utf8.char" {
        return utf8(name, &args).map_err(|e| match e {
            Utf8Error::Integer(_, reason) => reason,
            Utf8Error::Argument(_, reason) | Utf8Error::Decode(_, reason) => reason.into(),
        });
    }
    if name.starts_with("math.") {
        return math(name, &args);
    }
    if name != "type" && name != "tonumber" {
        return string(name, &args, crate::pattern::MAX_WORK);
    }
    let x = args.first().ok_or("value expected")?;
    let result = if name == "type" {
        text(type_name(x))
    } else if let Some(base) = args.get(1).filter(|v| !matches!(v, Nil)) {
        let radix = integer(base)?;
        if !(2..=36).contains(&radix) {
            return Err("base out of range".into());
        }
        let Bytes(s) = x else {
            return Err("string expected".into());
        };
        numeric_string(s, Some(radix as u32)).unwrap_or(Nil)
    } else {
        numeric(x).unwrap_or(Nil)
    };
    Ok(vec![result])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn explicit_base_digit_and_wraparound() {
        for base in 2..=36 {
            for byte in 0..=255u8 {
                for value in [0, 1, 42, i64::MAX as u64, u64::MAX] {
                    let expected = char::from(byte).to_digit(base).map(|digit| {
                        (u128::from(value) * u128::from(base) + u128::from(digit)) as u64
                    });
                    assert_eq!(radix_step(value, base, byte), expected);
                }
            }
        }
        assert_eq!(
            numeric_string(b" -10000000000000001 ", Some(16)),
            Some(Int(-1))
        );
        assert_eq!(
            numeric_string(b"+18446744073709551616", Some(10)),
            Some(Int(0))
        );
        assert_eq!(numeric_string(b" + ", Some(10)), None);
        assert_eq!(numeric_string(b"1\0", Some(2)), None);
    }

    #[test]
    fn mixed_comparison_at_integer_limits() -> Result<(), String> {
        let upper = Float(2.0_f64.powi(63));
        let largest = Int(i64::MAX);
        assert!(less(&largest, &upper)?);
        assert!(!less(&upper, &largest)?);
        assert!(!less(&Int(i64::MIN), &Float(i64::MIN as f64))?);
        assert!(!less(&largest, &Float(f64::NAN))?);
        assert!(!less(&Float(f64::NAN), &largest)?);
        Ok(())
    }

    #[test]
    fn direct_number_fallback_matches_full_lexing() {
        for prefix in ["", ".", "1", "1e", "0x", "0Xf", "0x.1p", "0xfp+"] {
            for suffix in 0..=u8::MAX {
                let mut raw = prefix.as_bytes().to_vec();
                raw.push(suffix);
                // This checks unsigned strings without outer whitespace.
                if matches!(suffix, b' ' | b'\t'..=b'\r') {
                    continue;
                }
                let expected = match crate::lexer::lex(&raw).as_deref() {
                    Ok([Token::Int(i), Token::Eof]) => Some(Int(*i)),
                    Ok([Token::Float(n), Token::Eof]) => Some(Float(*n)),
                    _ => None,
                };
                assert_eq!(numeric_string(&raw, None), expected, "{raw:?}");
            }
        }
    }

    #[test]
    fn decimal_midpoints_and_signed_zero() {
        let one = 1.0_f64.to_bits();
        // The two exact midpoints are 1 + 2^-53 and 1 + 3 * 2^-53.
        // The last decimal place also checks both sides of the first tie.
        for (raw, bits) in [
            (
                "1.00000000000000011102230246251565404236316680908203124",
                one,
            ),
            (
                "1.00000000000000011102230246251565404236316680908203125",
                one,
            ),
            (
                "1.00000000000000011102230246251565404236316680908203126",
                one + 1,
            ),
            (
                "1.00000000000000033306690738754696212708950042724609375",
                one + 2,
            ),
            ("0.0", 0),
            ("2.4703282292062327e-324", 0),
            ("2.4703282292062328e-324", 1),
            ("2.2250738585072011e-308", f64::MIN_POSITIVE.to_bits() - 1),
            ("2.2250738585072012e-308", f64::MIN_POSITIVE.to_bits()),
            ("1.7976931348623158e308", f64::MAX.to_bits()),
            ("1.7976931348623159e308", f64::INFINITY.to_bits()),
        ] {
            match crate::lexer::lex(raw.as_bytes()).as_deref() {
                Ok([Token::Float(n), Token::Eof]) => assert_eq!(n.to_bits(), bits, "{raw}"),
                other => panic!("unexpected tokenization of {raw}: {other:?}"),
            }
            for (sign, expected) in [("+", bits), ("-", bits | (1_u64 << 63))] {
                let text = format!(" \t{sign}{raw}\r");
                let Some(Float(value)) = numeric_string(text.as_bytes(), None) else {
                    panic!("expected a float for {text:?}");
                };
                assert_eq!(value.to_bits(), expected, "{text:?}");
            }
        }
        assert!(matches!(numeric_string(b"-0", None), Some(Int(0))));
    }

    #[test]
    fn numeric_base_and_extremes() {
        assert!(matches!(
            numeric_string(b" -FF ", Some(16)),
            Some(Int(-255))
        ));
        assert!(numeric_string(b"1--note", None).is_none());
        assert_eq!(exact_int(i64::MIN as f64), Some(i64::MIN));
        assert_eq!(exact_int(-(i64::MIN as f64)), None);
    }

    #[test]
    fn extended_utf8_round_trip() -> Result<(), String> {
        for n in [0, 127, 128, 2048, 0xd800, 0x1f600, 0x7fff_ffff] {
            let mut bytes = Vec::new();
            utf_char(n, &mut bytes)?;
            assert_eq!(decode(&bytes, true), Some((n, bytes.len())));
            assert_eq!(
                decode(&bytes, false).is_some(),
                char::from_u32(n as u32).is_some()
            );
        }
        Ok(())
    }

    #[test]
    fn byte_offsets_and_invalid_sequences() -> Result<(), String> {
        let bounds = call("utf8.offset", vec![text("Aあ"), Int(-1)])?;
        assert!(matches!(bounds.as_slice(), [Int(2), Int(4)]));
        let err = call("utf8.len", vec![Value::bytes(vec![12, 255])])?;
        assert!(matches!(err.as_slice(), [Nil, Int(2)]));
        Ok(())
    }
}
