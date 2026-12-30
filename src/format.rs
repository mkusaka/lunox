//! Byte-oriented string.format. Never forwards Lua format strings to a C formatter.
use super::{as_float, integer};
use crate::ops::render;
use crate::vm::Value;

const OUTPUT_LIMIT: usize = 64 * 1024 * 1024;

struct Spec<'a> {
    flags: &'a [u8],
    width: usize,
    precision: Option<usize>,
    kind: u8,
}

fn digits(input: &mut &[u8]) -> usize {
    let mut n = 0;
    for _ in 0..2 {
        let Some((&b, rest)) = input.split_first() else {
            break;
        };
        if !b.is_ascii_digit() {
            break;
        }
        n = n * 10 + usize::from(b - b'0');
        *input = rest;
    }
    n
}

impl<'a> Spec<'a> {
    fn parse(input: &mut &'a [u8]) -> Result<Self, String> {
        let len = input.iter().take_while(|b| b"-+#0 ".contains(b)).count();
        let (flags, rest) = input.split_at(len);
        *input = rest;
        let width = digits(input);
        let precision = if let Some(rest) = input.strip_prefix(b".") {
            *input = rest;
            Some(digits(input))
        } else {
            None
        };
        let (&kind, rest) = input
            .split_first()
            .ok_or("invalid conversion specification")?;
        *input = rest;
        let allowed: &[u8] = match kind {
            b'd' | b'i' => b"-+0 ",
            b'u' => b"-0",
            b'o' | b'x' | b'X' => b"-#0",
            b'a' | b'A' | b'f' | b'e' | b'E' | b'g' | b'G' => b"-+#0 ",
            b'c' | b'p' if precision.is_none() => b"-",
            b's' => b"-",
            b'q' if precision.is_none() && width == 0 && flags.is_empty() => b"",
            b'q' => return Err("specifier '%q' cannot have modifiers".into()),
            _ => return Err("invalid conversion specification".into()),
        };
        if !flags.iter().all(|b| allowed.contains(b)) {
            return Err("invalid conversion specification".into());
        }
        Ok(Self {
            flags,
            width,
            precision,
            kind,
        })
    }

    fn sign(&self, negative: bool) -> &'static str {
        if negative {
            "-"
        } else if self.flags.contains(&b'+') {
            "+"
        } else if self.flags.contains(&b' ') {
            " "
        } else {
            ""
        }
    }

    fn padded(&self, prefix: &str, body: &[u8], zero: bool) -> Vec<u8> {
        let pad = self.width.saturating_sub(prefix.len() + body.len());
        let left = self.flags.contains(&b'-');
        let zeros = zero && self.flags.contains(&b'0') && !left;
        let mut out = Vec::new();
        if !zeros && !left {
            out.resize(pad, b' ');
        }
        out.extend_from_slice(prefix.as_bytes());
        if zeros {
            out.resize(out.len() + pad, b'0');
        }
        out.extend_from_slice(body);
        if left {
            out.resize(out.len() + pad, b' ');
        }
        out
    }

    fn int(&self, n: i64) -> Vec<u8> {
        let mut prefix = "";
        let mut s = match self.kind {
            b'd' | b'i' => {
                prefix = self.sign(n < 0);
                n.unsigned_abs().to_string()
            }
            b'o' => format!("{n:o}"),
            b'x' => format!("{n:x}"),
            b'X' => format!("{n:X}"),
            _ => (n as u64).to_string(),
        };
        if self.precision == Some(0) && n == 0 {
            s.clear();
        }
        if let Some(width) = self.precision {
            s = format!("{s:0>width$}");
        }
        if self.flags.contains(&b'#') {
            prefix = match self.kind {
                b'o' if !s.starts_with('0') => "0",
                b'x' if n != 0 => "0x",
                b'X' if n != 0 => "0X",
                _ => "",
            };
        }
        self.padded(prefix, s.as_bytes(), self.precision.is_none())
    }

    fn float(&self, n: f64) -> Vec<u8> {
        let mut prefix = self.sign(n.is_sign_negative()).to_owned();
        let absolute = n.abs();
        let alt = self.flags.contains(&b'#');
        let mut body = if !n.is_finite() {
            String::from(if n.is_nan() { "nan" } else { "inf" })
        } else if matches!(self.kind, b'a' | b'A') {
            prefix.push_str("0x");
            hex_float(absolute, self.precision, alt)
        } else {
            decimal(absolute, self.kind, self.precision.unwrap_or(6), alt)
        };
        if self.kind.is_ascii_uppercase() {
            body.make_ascii_uppercase();
            prefix.make_ascii_uppercase();
        }
        self.padded(&prefix, body.as_bytes(), n.is_finite())
    }

    fn value(
        &self,
        value: &Value,
        convert: &mut impl FnMut(u8, &Value) -> Result<Vec<u8>, String>,
    ) -> Result<Vec<u8>, String> {
        Ok(match self.kind {
            // addliteral delegates only nil and booleans to
            // luaL_tolstring, so their __tostring result is not quoted.
            b'q' if matches!(value, Value::Nil | Value::Bool(_)) => {
                return convert(self.kind, value);
            }
            b'q' => return quoted(value),
            b'p' => self.padded("", &convert(self.kind, value)?, false),
            b's' => {
                let mut s = convert(self.kind, value)?;
                if (self.width != 0 || self.precision.is_some() || !self.flags.is_empty())
                    && s.contains(&0)
                {
                    return Err("string contains zeros".into());
                }
                if let Some(limit) = self.precision {
                    s.truncate(limit);
                }
                self.padded("", &s, false)
            }
            b'c' => self.padded("", &[integer(value)? as u8], false),
            b'd' | b'i' | b'x' | b'X' | b'o' | b'u' => self.int(integer(value)?),
            _ => self.float(as_float(value)?),
        })
    }
}

pub(crate) fn decimal(n: f64, kind: u8, precision: usize, alt: bool) -> String {
    let general = matches!(kind, b'g' | b'G');
    let places = if general {
        precision.saturating_sub(1)
    } else {
        precision
    };
    let mut exponent = None;
    let mut digits = if kind == b'f' {
        format!("{n:.places$}")
    } else {
        let exp = format!("{n:.places$e}");
        let Some((mantissa, power)) = exp.split_once('e') else {
            return exp;
        };
        let power = power.parse::<i32>().unwrap_or(0);
        if general && (-4..=places as i32).contains(&power) {
            let count = (places as i32 - power) as usize;
            format!("{n:.count$}")
        } else {
            exponent = Some(power);
            // glibc retains the zero fractional places of a fixed
            // conversion that carried into scientific notation. From
            // 10^16 on, adjacent binary64 values are at least 2 apart,
            // so no smaller input rounds up across the integer boundary.
            if cfg!(all(target_os = "linux", target_env = "gnu"))
                && general
                && alt
                && (2..=15).contains(&power)
                && power as usize == precision
                && n.abs() < 10_u64.pow(power as u32) as f64
            {
                mantissa.trim_end_matches('0').to_owned()
            } else {
                mantissa.to_owned()
            }
        }
    };
    if general && !alt && digits.contains('.') {
        digits.truncate(digits.trim_end_matches('0').trim_end_matches('.').len());
    }
    if alt && !digits.contains('.') {
        digits.push('.');
    }
    if let Some(e) = exponent {
        digits.push_str(&format!("e{e:+03}"));
    }
    digits
}

// Return the unsigned mantissa and binary exponent, without the "0x" prefix.
fn hex_float(n: f64, precision: Option<usize>, alternate: bool) -> String {
    let bits = n.to_bits();
    let raw = (bits >> 52) as i32;
    let power = if n == 0.0 { 0 } else { raw.max(1) - 1023 };
    let mut mantissa = bits & ((1_u64 << 52) - 1);
    if raw != 0 {
        mantissa |= 1_u64 << 52;
    }
    if let Some(p @ 0..=12) = precision {
        let unit = 1_u64 << (52 - 4 * p);
        let low = mantissa % unit;
        if low > unit / 2 || (low == unit / 2 && mantissa & unit != 0) {
            mantissa += unit;
        }
    }
    let high = mantissa >> 52;
    let mut fraction = format!("{:013x}", mantissa & ((1_u64 << 52) - 1));
    if let Some(places) = precision {
        fraction.truncate(places);
        fraction.extend(std::iter::repeat_n('0', places.saturating_sub(13)));
    } else {
        fraction.truncate(fraction.trim_end_matches('0').len());
    }
    let dot = if !fraction.is_empty() || alternate {
        "."
    } else {
        ""
    };
    format!("{high}{dot}{fraction}p{power:+}")
}

fn quoted(value: &Value) -> Result<Vec<u8>, String> {
    match value {
        Value::Bytes(bytes) => {
            let mut output = vec![b'"'];
            for (i, &b) in bytes.iter().enumerate() {
                match b {
                    b'"' | b'\\' | b'\n' => output.extend_from_slice(&[b'\\', b]),
                    b if b.is_ascii_control() => {
                        let width = if bytes.get(i + 1).is_some_and(u8::is_ascii_digit) {
                            3
                        } else {
                            1
                        };
                        output.extend_from_slice(format!("\\{b:0width$}").as_bytes());
                    }
                    _ => output.push(b),
                }
                if output.len() >= OUTPUT_LIMIT {
                    return Err("formatted string too large".into());
                }
            }
            output.push(b'"');
            Ok(output)
        }
        Value::Int(i64::MIN) => Ok(b"0x8000000000000000".to_vec()),
        Value::Int(_) => Ok(render(value)),
        Value::Float(f) => {
            let sign = if f.is_sign_negative() { "-" } else { "" };
            let s = if f.is_nan() {
                "(0/0)".to_owned()
            } else if f.is_infinite() {
                format!("{sign}1e9999")
            } else {
                format!("{sign}0x{}", hex_float(f.abs(), None, false))
            };
            Ok(s.into_bytes())
        }
        _ => Err("value has no literal form".into()),
    }
}

pub(crate) fn opaque_pointer(value: &Value) -> Vec<u8> {
    // Hash opaque identities with a per-process random key. No host
    // address is exposed. Lua interns strings of at most 40 bytes.
    use std::hash::{BuildHasher, RandomState};
    use std::sync::LazyLock;
    static HASHER: LazyLock<RandomState> = LazyLock::new(RandomState::new);
    let tag = std::mem::discriminant(value);
    let id = match value {
        Value::Nil | Value::Bool(_) | Value::Int(_) | Value::Float(_) => {
            return b"(null)".to_vec();
        }
        Value::Bytes(data) if data.len() > 40 => {
            let address = std::rc::Rc::as_ptr(data);
            HASHER.hash_one((tag, address))
        }
        Value::Bytes(data) => HASHER.hash_one((tag, data)),
        Value::Userdata(i) | Value::Table(i) | Value::Thread(i) | Value::Function(i) => {
            HASHER.hash_one((tag, i))
        }
        Value::Native(name) => HASHER.hash_one((tag, name)),
        Value::UpvalueId(id) => HASHER.hash_one((tag, id)),
    };
    format!("{id:#x}").into_bytes()
}

pub(super) fn apply(template: &[u8], args: &[Value]) -> Result<Vec<u8>, String> {
    apply_with(template, args, |value| Ok(render(value)))
}

pub(crate) fn apply_with(
    template: &[u8],
    args: &[Value],
    mut stringify: impl FnMut(&Value) -> Result<Vec<u8>, String>,
) -> Result<Vec<u8>, String> {
    apply_converting(template, args, |step| match step {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        FormatStep::Argument(_, _) => Ok(Vec::new()),
        FormatStep::Reserve(_) => Ok(Vec::new()),
        FormatStep::Convert(b'p', value, _, _) => Ok(opaque_pointer(value)),
        FormatStep::Convert(_, value, _, _) => stringify(value),
    })
    .map_err(|failure| match failure {
        FormatError::Syntax(raw) => String::from_utf8_lossy(&raw).into_owned(),
        FormatError::Argument(_, reason) | FormatError::Nested(reason) => reason,
    })
}

pub(crate) enum FormatError {
    Syntax(Vec<u8>),
    Argument(usize, String),
    Nested(String),
}

// The diagnostic quotes the complete conversion, including width digits
// beyond the two accepted by a valid specification.
fn invalid_spec(
    input: &[u8],
    n: usize,
    position: usize,
    arg: &Value,
    convert: &mut impl FnMut(u8, &Value, bool) -> Result<Vec<u8>, String>,
) -> FormatError {
    let kind = input.get(n).copied().unwrap_or(0);
    // str_format validates integer and decimal arguments before the
    // modifiers. A malformed %s still runs __tostring and checks zeros.
    // %c, %a and %A instead validate their modifiers first.
    if b"diuoxX".contains(&kind) {
        if let Err(reason) = integer(arg) {
            return FormatError::Argument(position, reason);
        }
    } else if b"feEgG".contains(&kind) {
        if let Err(reason) = as_float(arg) {
            return FormatError::Argument(position, reason);
        }
    } else if kind == b's' {
        match convert(kind, arg, true) {
            Err(reason) => return FormatError::Nested(reason),
            Ok(text) if text.contains(&0) => {
                return FormatError::Argument(position, "string contains zeros".into());
            }
            Ok(_) => {}
        }
    }
    let end = n + usize::from(kind != 0);
    let form = &input[..end];
    let text = if kind == b'q' {
        b"specifier '%q' cannot have modifiers".to_vec()
    } else if b"cdiuoxXaAfeEgGps".contains(&kind) {
        [
            b"invalid conversion specification: '%".as_slice(),
            form,
            b"'",
        ]
        .concat()
    } else {
        [b"invalid conversion '%".as_slice(), form, b"' to 'format'"].concat()
    };
    FormatError::Syntax(text)
}

pub(crate) enum FormatStep<'a> {
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    Argument(usize, &'a mut Option<Value>),
    Reserve(usize),
    Convert(u8, &'a Value, bool, Option<usize>),
}

fn prepare_format(
    size: usize,
    capacity: &mut usize,
    convert: &mut impl FnMut(FormatStep<'_>) -> Result<Vec<u8>, String>,
) -> Result<(), FormatError> {
    if size > *capacity {
        convert(FormatStep::Reserve(size)).map_err(FormatError::Nested)?;
        *capacity = (*capacity + *capacity / 2).max(size + 1);
    }
    Ok(())
}

pub(crate) fn apply_converting(
    mut template: &[u8],
    args: &[Value],
    mut convert: impl FnMut(FormatStep<'_>) -> Result<Vec<u8>, String>,
) -> Result<Vec<u8>, FormatError> {
    let mut out = Vec::new();
    let mut capacity = 1024;
    let mut values = args.iter();
    while let Some((&b, rest)) = template.split_first() {
        template = rest;
        if b != b'%' {
            out.push(b);
        } else if let Some(tail) = template.strip_prefix(b"%") {
            template = tail;
            out.push(b'%');
        } else {
            // str_format prepares MAX_ITEM before validating the
            // argument or examining even an invalid conversion.
            prepare_format(out.len() + 120, &mut capacity, &mut convert)?;
            let position = args.len() - values.len() + 2;
            let arg = values
                .next()
                .ok_or_else(|| FormatError::Argument(position, "no value".into()))?;
            // A previous __tostring may have replaced this C slot. Read
            // it once, after the arity check and before validating the
            // conversion. No extra lookup in a worker without a C host.
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            let mut current = None;
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            let arg = {
                convert(FormatStep::Argument(position - 1, &mut current))
                    .map_err(FormatError::Nested)?;
                current.as_ref().unwrap_or(arg)
            };
            // getformat reads all modifiers before checkformat decides
            // whether they are valid. Even a malformed %f needs MAX_ITEMF.
            let modifiers = template
                .iter()
                .take_while(|c| b"-+#0 .123456789".contains(c))
                .take(21)
                .count();
            if modifiers > 20 {
                return Err(FormatError::Syntax(b"invalid format (too long)".to_vec()));
            }
            if template.get(modifiers) == Some(&b'f') {
                prepare_format(out.len() + 418, &mut capacity, &mut convert)?;
            }
            let original = template;
            let spec = Spec::parse(&mut template).map_err(|_| {
                invalid_spec(
                    original,
                    modifiers,
                    position,
                    arg,
                    &mut |kind, value, malformed| {
                        convert(FormatStep::Convert(kind, value, malformed, None))
                    },
                )
            })?;
            let room = spec.precision.is_none().then_some(capacity - out.len());
            // An error thrown by __tostring belongs to that call, even if
            // its text coincides with a formatter diagnostic.
            let mut nested = false;
            let value = spec
                .value(arg, &mut |kind, input| {
                    convert(FormatStep::Convert(kind, input, false, room))
                        .inspect_err(|_| nested = true)
                })
                .map_err(|reason| {
                    if nested {
                        FormatError::Nested(reason)
                    } else {
                        FormatError::Argument(position, reason)
                    }
                })?;
            if value.len() > OUTPUT_LIMIT - out.len() {
                return Err(FormatError::Syntax(b"formatted string too large".to_vec()));
            }
            // addquoted appends one character or a short escape at a
            // time. Every growth therefore uses the geometric capacity,
            // unlike luaL_addvalue for %s and nil/boolean %q values.
            if spec.kind == b'q' && matches!(arg, Value::Bytes(_)) {
                while out.len() + value.len() > capacity {
                    prepare_format(capacity + 1, &mut capacity, &mut convert)?;
                }
            }
            out.extend(value);
        }
        prepare_format(out.len(), &mut capacity, &mut convert)?;
        if out.len() > OUTPUT_LIMIT {
            return Err(FormatError::Syntax(b"formatted string too large".to_vec()));
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vm::Value::{Float, Int};

    #[test]
    fn signed_width_and_precision() -> Result<(), String> {
        let args = [Int(-7), Int(31), Int(0), Int(-1)];
        assert_eq!(
            apply(b"%+05d %#06x %.0d %u", &args)?,
            b"-0007 0x001f  18446744073709551615"
        );
        Ok(())
    }

    #[test]
    fn strings_are_byte_sequences() -> Result<(), String> {
        assert_eq!(
            apply(b"%-4.2s%%", &[Value::bytes(vec![255, 1, 2])])?,
            [255, 1, 32, 32, 37]
        );
        assert_eq!(
            apply(b"%q", &[Value::bytes(vec![0, b'2', b'"'])])?,
            b"\"\\0002\\\"\""
        );
        assert!(apply(b"%3s", &[Value::bytes(vec![0])]).is_err());
        Ok(())
    }

    #[test]
    fn real_conversions() -> Result<(), String> {
        let args = [
            Float(1.25),
            Float(125.0),
            Float(0.1),
            Float(-0.0),
            Float(1.5),
        ];
        assert_eq!(
            apply(b"%.1f %.2E %g %q %a", &args)?,
            b"1.2 1.25E+02 0.1 -0x0p+0 0x1.8p+0"
        );
        Ok(())
    }

    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    #[test]
    fn general_format_carry_across_fixed_threshold() -> Result<(), String> {
        for precision in 2..=15 {
            let boundary = 10_u64.pow(precision) as f64;
            let fmt = format!("%#.{precision}g");
            let rounded = format!("1.e+{precision:02}");
            let exact = format!("1.{}e+{precision:02}", "0".repeat(precision as usize - 1));
            assert_eq!(
                apply(fmt.as_bytes(), &[Float(boundary - 0.5)])?,
                rounded.as_bytes()
            );
            assert_eq!(apply(fmt.as_bytes(), &[Float(boundary)])?, exact.as_bytes());
        }
        assert_eq!(
            apply(
                b"%#09.2G %#.2g %.2g",
                &[Float(-99.9), Float(999.9), Float(99.9)]
            )?,
            b"-001.E+02 1.0e+03 1e+02"
        );
        Ok(())
    }

    #[test]
    fn seventeen_decimal_digits_recover_each_binary64_exponent() -> Result<(), String> {
        // Retain the decimal point in %g so that even whole values go
        // through the floating-point parser, including negative zero.
        for field in 0..=2046_u64 {
            for fraction in [0, 1, (1_u64 << 52) - 1] {
                let bits = (field << 52) | fraction;
                let sign = u64::from(fraction == 1 || bits == 0) << 63;
                let input = Float(f64::from_bits(bits | sign));
                for form in [b"%.16e".as_slice(), b"%#.17g"] {
                    let text = apply(form, std::slice::from_ref(&input))?;
                    let Some(Float(value)) = crate::stdlib::numeric(&Value::bytes(text)) else {
                        panic!("failed to reparse {input:?} with {form:?}");
                    };
                    assert_eq!(value.to_bits(), bits | sign, "{input:?} with {form:?}");
                }
            }
        }
        Ok(())
    }

    #[test]
    fn sixteen_decimal_digits_can_merge_adjacent_values() -> Result<(), String> {
        let next = f64::from_bits(1.0_f64.to_bits() + 1);
        for form in [b"%.15e".as_slice(), b"%#.16g"] {
            let text = apply(form, &[Float(next)])?;
            assert_eq!(text, apply(form, &[Float(1.0)])?);
        }
        Ok(())
    }

    #[test]
    fn hex_float_round_trip() -> Result<(), String> {
        // The implicit leading bit is one for normal numbers. At precision
        // zero it decides the tie independently of the biased exponent.
        let check = |field: u64, fraction: u64| -> Result<(), String> {
            let magnitude = (field << 52) | fraction;
            for sign in [0, 1_u64 << 63] {
                let args = [Float(f64::from_bits(magnitude | sign))];
                let round_trip = |form: &str, precision: usize| -> Result<(), String> {
                    let shift = 52 - 4 * precision.min(13);
                    let expected = if shift == 0 {
                        magnitude
                    } else {
                        let lower = magnitude >> shift;
                        let floor = lower << shift;
                        let residual = magnitude - floor;
                        let half = 1_u64 << (shift - 1);
                        let odd = if precision == 0 {
                            field != 0
                        } else {
                            lower & 1 != 0
                        };
                        let advance = residual > half || (residual == half && odd);
                        (lower + u64::from(advance)) << shift
                    };
                    let output = apply(form.as_bytes(), &args)?;
                    let Some(Float(value)) = crate::stdlib::numeric(&Value::bytes(output)) else {
                        panic!("failed to parse {form} for {args:?}");
                    };
                    assert_eq!(value.to_bits(), expected | sign, "{form} for {args:?}");
                    Ok(())
                };
                for form in ["%a", "%A", "%#a", "%#A", "%+#020a", "%-#28A"] {
                    round_trip(form, 13)?;
                }
                for p in 0..=15 {
                    round_trip(&format!("%.{p}a"), p)?;
                    round_trip(&format!("%#.{p}A"), p)?;
                }
                round_trip("%.99A", 99)?;
                round_trip("%+020.4a", 4)?;
                round_trip("% 015.3a", 3)?;
            }
            Ok(())
        };
        let one = 1_u64 << 52;
        for field in [0, 1, 2, 1022, 1023, 1024, 2045, 2046] {
            for fraction in [
                0,
                1,
                7,
                8,
                9,
                24,
                one / 2 - 1,
                one / 2,
                one / 2 + 1,
                one - 8,
                one - 1,
            ] {
                check(field, fraction)?;
            }
        }
        for bit in 1..=51 {
            check(0, 1 << bit)?;
        }
        Ok(())
    }

    #[test]
    fn hex_float_text_keeps_the_input_binade() -> Result<(), String> {
        let values = [
            Float(-0.0),
            Float(f64::from_bits(1)),
            Float(f64::MIN_POSITIVE),
            Float(1.5),
            Float(f64::MAX),
        ];
        assert_eq!(
            apply(b"%a %A %#.0a %.0A %.0a", &values)?,
            b"-0x0p+0 0X0.0000000000001P-1022 0x1.p-1022 0X2P+0 0x2p+1023"
        );
        Ok(())
    }

    #[test]
    fn unsupported_or_incomplete_format() {
        for format in [b"%".as_slice(), b"%100d", b"%0s", b"%+u", b"%.1q", b"%*s"] {
            assert!(apply(format, &[Int(1)]).is_err());
        }
    }
}
