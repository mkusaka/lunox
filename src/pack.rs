//! Lua binary data formats. Alignment is relative to the start of the data.
use super::{as_float, integer, opt_int, relative};
use crate::kernels::string_batch::pack_field_fits;
use crate::vm::Value::{self, Bytes, Float, Int};
use std::ffi::c_long;

type Result<T> = std::result::Result<T, String>;
const MAX_OUTPUT: usize = 64 * 1024 * 1024;
const NATIVE_LE: bool = cfg!(target_endian = "little");

struct Format<'a> {
    rest: &'a [u8],
    little: bool,
    alignment: usize,
}

struct Field {
    kind: u8,
    len: usize,
    pad: usize,
    little: bool,
}

impl<'a> Format<'a> {
    fn new(format: &'a [u8]) -> Self {
        Self {
            rest: format,
            little: NATIVE_LE,
            alignment: 1,
        }
    }

    fn size(&mut self, default: Option<usize>) -> Result<usize> {
        let mut value = None;
        while let Some((&b, rest)) = self.rest.split_first() {
            if !b.is_ascii_digit() {
                break;
            }
            let n = value
                .unwrap_or(0_usize)
                .checked_mul(10)
                .and_then(|n| n.checked_add(usize::from(b - b'0')))
                .ok_or("invalid format option size")?;
            value = Some(n);
            self.rest = rest;
            // getnum stops before consuming another digit unless every
            // possible next digit fits. Leftover digits remain options.
            let max = usize::try_from(i64::MAX).unwrap_or(usize::MAX);
            if n > (max - 9) / 10 {
                break;
            }
        }
        value
            .or(default)
            .ok_or_else(|| "missing size for format option 'c'".into())
    }

    fn small_size(&mut self, default: usize) -> Result<usize> {
        let n = self.size(Some(default))?;
        if !(1..=16).contains(&n) {
            // The reference diagnostic formats the low C int with %d.
            return Err(format!("integral size ({}) out of limits [1,16]", n as i32));
        }
        Ok(n)
    }

    fn next(&mut self, pos: usize) -> Result<Option<Field>> {
        self.next_with(pos, || Ok(()))
    }

    // Even options without a field check for two free slots in unpack.
    fn next_with(
        &mut self,
        pos: usize,
        mut skipped: impl FnMut() -> Result<()>,
    ) -> Result<Option<Field>> {
        while let Some((&initial, tail)) = self.rest.split_first() {
            self.rest = tail;
            let mut kind = initial;
            match kind {
                0 => return Ok(None),
                b' ' => {
                    skipped()?;
                    continue;
                }
                b'<' | b'>' | b'=' => {
                    self.little = kind == b'<' || (kind == b'=' && NATIVE_LE);
                    skipped()?;
                    continue;
                }
                b'!' => {
                    self.alignment = self.small_size(align_of::<f64>().max(align_of::<i64>()))?;
                    skipped()?;
                    continue;
                }
                _ => {}
            }
            let align_only = kind == b'X';
            if align_only {
                let (&next, tail) = self
                    .rest
                    .split_first()
                    .ok_or("invalid next option for option 'X'")?;
                self.rest = tail;
                kind = next;
                // X parses its following option before checking whether
                // that option has a usable alignment.
                if kind == b'!' {
                    self.small_size(align_of::<f64>().max(align_of::<i64>()))?;
                }
                if matches!(kind, 0 | b'X' | b' ' | b'!' | b'=' | b'<' | b'>') {
                    return Err("invalid next option for option 'X'".into());
                }
            }
            let size = match kind {
                b'b' | b'B' | b'x' => 1,
                b'h' | b'H' => 2,
                b'l' | b'L' => size_of::<c_long>(),
                b'j' | b'J' | b'd' | b'n' => 8,
                b'f' => 4,
                b'T' => size_of::<usize>(),
                b'i' | b'I' => self.small_size(4)?,
                b's' => self.small_size(size_of::<usize>())?,
                b'c' => self.size(None)?,
                b'z' => 0,
                _ => return Err(format!("invalid format option '{}'", char::from(kind))),
            };
            if align_only && (kind == b'c' || size == 0) {
                return Err("invalid next option for option 'X'".into());
            }
            let align = if kind == b'c' {
                1
            } else {
                size.min(self.alignment).max(1)
            };
            if !align.is_power_of_two() {
                return Err("format asks for alignment not power of 2".into());
            }
            return Ok(Some(Field {
                kind: if align_only { b'x' } else { kind },
                len: if align_only { 0 } else { size },
                pad: (align - pos % align) % align,
                little: self.little,
            }));
        }
        Ok(None)
    }
}

impl Field {
    fn signed(&self) -> bool {
        matches!(self.kind, b'b' | b'h' | b'l' | b'j' | b'i')
    }

    fn write(&self, out: &mut Vec<u8>, bits: u128) {
        let bytes = bits.to_le_bytes();
        let low = &bytes[..self.len];
        if self.little {
            out.extend_from_slice(low);
        } else {
            out.extend(low.iter().rev());
        }
    }

    fn write_integer(&self, out: &mut Vec<u8>, n: i64) -> Result<()> {
        if self.len < 8 {
            let bound = 1_i64 << (self.len * 8 - 1);
            if self.signed() {
                if !(-bound..bound).contains(&n) {
                    return Err("integer overflow".into());
                }
            } else if !(0..2 * bound).contains(&n) {
                return Err("unsigned overflow".into());
            }
        }
        self.write(
            out,
            if self.signed() {
                n as u128
            } else {
                u128::from(n as u64)
            },
        );
        Ok(())
    }

    fn read_bits(&self, input: &[u8]) -> u128 {
        let mut data = [0_u8; 16];
        data[..self.len].copy_from_slice(input);
        if !self.little {
            data[..self.len].reverse();
        }
        u128::from_le_bytes(data)
    }

    fn read_integer(&self, input: &[u8]) -> Result<i64> {
        let bits = self.read_bits(input);
        let overflow = || format!("{}-byte integer does not fit into Lua Integer", self.len);
        if self.signed() {
            let shift = 128 - self.len * 8;
            i64::try_from(((bits << shift) as i128) >> shift).map_err(|_| overflow())
        } else {
            let n = u64::try_from(bits).map_err(|_| overflow())?;
            Ok(n as i64)
        }
    }
}

fn grow(output: &mut Vec<u8>, n: usize) -> Result<()> {
    if n > MAX_OUTPUT - output.len() {
        return Err("packed string too long".into());
    }
    output.resize(output.len() + n, 0);
    Ok(())
}

pub(super) fn pack(format: &[u8], args: &[Value]) -> Result<Value> {
    let mut args = args.iter();
    let mut out = Vec::new();
    pack_with(format, &mut out, |_| {
        args.next()
            .cloned()
            .ok_or_else(|| "missing value to pack".into())
    })?;
    Ok(Value::bytes(out))
}

// The VM supplies values on demand. A numeric argument is converted in
// place only after all preceding fields and padding have succeeded.
// The caller retains the initialized prefix if a later field fails.
pub(crate) fn pack_with(
    format: &[u8],
    out: &mut Vec<u8>,
    mut next: impl FnMut(bool) -> Result<Value>,
) -> Result<()> {
    let mut fields = Format::new(format);
    while let Some(f) = fields.next(out.len())? {
        if !pack_field_fits(out.len(), f.pad, f.len) {
            return Err("result too long".into());
        }
        grow(out, f.pad)?;
        if f.len > MAX_OUTPUT - out.len() {
            return Err("packed string too long".into());
        }
        if f.kind == b'x' {
            grow(out, f.len)?;
            continue;
        }
        let value = &next(matches!(f.kind, b'c' | b'z' | b's'))?;
        match f.kind {
            b'f' => f.write(out, (as_float(value)? as f32).to_bits().into()),
            b'n' | b'd' => f.write(out, as_float(value)?.to_bits().into()),
            b'c' | b'z' | b's' => {
                let Bytes(bytes) = value else {
                    return Err("string expected".into());
                };
                let trailing = match f.kind {
                    b'c' => f
                        .len
                        .checked_sub(bytes.len())
                        .ok_or("string longer than given size")?,
                    b'z' => {
                        if bytes.contains(&0) {
                            return Err("string contains zeros".into());
                        }
                        1
                    }
                    _ => {
                        f.write_integer(out, bytes.len() as i64)
                            .map_err(|_| "string length does not fit in given size")?;
                        0
                    }
                };
                if bytes.len() > MAX_OUTPUT - out.len() {
                    return Err("packed string too long".into());
                }
                out.extend_from_slice(bytes);
                grow(out, trailing)?;
            }
            _ => f.write_integer(out, integer(value)?)?,
        }
    }
    Ok(())
}

pub(crate) fn packsize(format: &[u8]) -> Result<Value> {
    let mut fields = Format::new(format);
    let mut pos = 0_usize;
    while let Some(f) = fields.next(pos)? {
        if matches!(f.kind, b's' | b'z') {
            return Err("variable-length format".into());
        }
        if !pack_field_fits(pos, f.pad, f.len) {
            return Err("format result too large".into());
        }
        pos += f.pad + f.len;
    }
    Ok(Int(pos as i64))
}

#[cfg(kani)]
#[kani::proof]
fn fixed_fields_fit_lua_size() {
    let (total, padding, size): (usize, usize, usize) = kani::any();
    let result = total as u128 + padding as u128 + size as u128;
    assert_eq!(
        pack_field_fits(total, padding, size),
        result <= usize::MAX as u128 && result <= i64::MAX as u128,
    );
}

pub(super) fn unpack(format: &[u8], args: &[Value]) -> Result<Vec<Value>> {
    let mut result = vec![];
    unpack_into(format, args, &mut result, |_| Ok(()))?;
    Ok(result)
}

pub(crate) enum UnpackStep<'a> {
    Reserve(usize),
    Publish(&'a Value),
}

// Commit each decoded field independently. The caller can reject a
// string allocation without losing earlier results on the C stack.
pub(crate) fn unpack_into(
    format: &[u8],
    args: &[Value],
    result: &mut Vec<Value>,
    mut step: impl FnMut(UnpackStep<'_>) -> Result<()>,
) -> Result<()> {
    let Some(Bytes(input)) = args.first() else {
        return Err("data string expected".into());
    };
    let start = relative(opt_int(args.get(1), 1)?, input.len() as i64).max(1) - 1;
    let mut pos = usize::try_from(start).map_err(|_| "initial position out of string")?;
    if pos > input.len() {
        return Err("initial position out of string".into());
    }
    let mut fields = Format::new(format);
    let short = "data string too short";
    while let Some(f) = fields.next_with(pos, || step(UnpackStep::Reserve(result.len())))? {
        pos += f.pad;
        let data = input.get(pos..).and_then(|s| s.get(..f.len)).ok_or(short)?;
        pos += f.len;
        // The fixed field must fit before the check. Variable-length
        // contents and integer overflow are diagnosed after the check.
        step(UnpackStep::Reserve(result.len()))?;
        if result.len() >= 1_000_000 {
            return Err("too many unpacked values".into());
        }
        let value = match f.kind {
            b'x' => continue,
            b'f' => Float(f32::from_bits(f.read_bits(data) as u32).into()),
            b'n' | b'd' => Float(f64::from_bits(f.read_bits(data) as u64)),
            b'c' => Value::bytes(data.to_vec()),
            b's' => {
                let n = usize::try_from(f.read_integer(data)? as u64).map_err(|_| short)?;
                let bytes = input[pos..].get(..n).ok_or(short)?;
                pos += n;
                Value::bytes(bytes.to_vec())
            }
            b'z' => {
                let n = input[pos..]
                    .iter()
                    .position(|&b| b == 0)
                    .ok_or("unfinished string for format 'z'")?;
                let bytes = &input[pos..pos + n];
                pos += n + 1;
                Value::bytes(bytes.to_vec())
            }
            _ => Int(f.read_integer(data)?),
        };
        if matches!(value, Bytes(_)) {
            step(UnpackStep::Publish(&value))?;
        }
        result.push(value);
    }
    result.push(Int(pos as i64 + 1));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn big_and_little_endian_integers() -> Result<()> {
        for endian in ["<", ">"] {
            for width in 1..=16 {
                let format = format!("{endian}i{width}I{width}");
                let packed = pack(format.as_bytes(), &[Int(-128), Int(255)])?;
                let decoded = unpack(format.as_bytes(), &[packed])?;
                assert_eq!(decoded, [Int(-128), Int(255), Int(2 * width + 1)]);
            }
        }
        assert_eq!(
            pack(b"<I2>I2", &[Int(258), Int(258)])?,
            Value::bytes(vec![2, 1, 1, 2])
        );
        Ok(())
    }

    #[test]
    fn align_and_strings() -> Result<()> {
        let fmt = b"<!4bXi4c3s1z";
        let packed = pack(
            fmt,
            &[
                Int(2),
                Value::bytes(vec![3]),
                Value::bytes(vec![4, 0]),
                Value::bytes(vec![5]),
            ],
        )?;
        assert_eq!(
            packed,
            Value::bytes(vec![2, 0, 0, 0, 3, 0, 0, 2, 4, 0, 5, 0])
        );
        let decoded = unpack(fmt, &[packed])?;
        assert_eq!(
            decoded,
            [
                Int(2),
                Value::bytes(vec![3, 0, 0]),
                Value::bytes(vec![4, 0]),
                Value::bytes(vec![5]),
                Int(13)
            ]
        );
        assert_eq!(packsize(b"<!4bXi4c3")?, Int(7));
        Ok(())
    }

    #[test]
    fn numeric_fields_and_relative_offset() -> Result<()> {
        let packed = pack(b">xfnd", &[Float(-1.25), Float(1.0), Float(0.5)])?;
        let values = unpack(b">fnd", &[packed, Int(-20)])?;
        assert_eq!(values, [Float(-1.25), Float(1.0), Float(0.5), Int(22)]);
        Ok(())
    }

    #[test]
    fn invalid_formats_and_values() {
        assert!(packsize(b"s").is_err());
        assert!(packsize(b"!4i3").is_err());
        assert!(pack(b"i17", &[Int(1)]).is_err());
        assert!(pack(b"B", &[Int(-1)]).is_err());
        assert!(pack(b"b", &[Int(128)]).is_err());
        assert!(unpack(b"z", &[Value::bytes(vec![1])]).is_err());
        assert!(unpack(b"s1", &[Value::bytes(vec![5])]).is_err());
    }
}
