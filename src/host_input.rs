//! Read the embedding process's standard stream via bounded C requests.
//! One byte of lookahead suffices for read(0) and the number scanner.
use super::super::host_api::read_stdin;
use super::{Format, NumberCursor, Value, Values, failure};
use std::io;

fn input_count(goal: usize, done: usize) -> Option<i64> {
    if done > goal {
        None
    } else {
        Some((goal - done).min(1024) as i64)
    }
}

fn pushback(byte: u8) -> i64 {
    -2 - byte as i64
}

fn number() -> io::Result<Value> {
    let mut token = Vec::new();
    let mut result = Value::Nil;
    while let Some(&byte) = read_stdin(1)?.first() {
        if token.is_empty() && (byte.is_ascii_whitespace() || byte == 11) {
            continue;
        }
        token.push(byte);
        let mut cursor = NumberCursor {
            data: &token,
            position: 0,
        };
        result = cursor.number();
        if cursor.position < token.len() {
            read_stdin(pushback(byte))?;
            break;
        }
    }
    Ok(result)
}

fn one(format: &Format) -> io::Result<Value> {
    if matches!(format, Format::Number) {
        return number();
    }
    let mut bytes = Vec::new();
    loop {
        let request = match format {
            Format::Line(_) => -1,
            Format::All => 1024,
            Format::Count(n) => input_count(*n, bytes.len())
                .ok_or_else(|| io::Error::other("invalid input count"))?,
            Format::Number => unreachable!(),
        };
        let chunk = read_stdin(request)?;
        if chunk.is_empty() {
            if bytes.is_empty() && !matches!(format, Format::All) {
                return Ok(Value::Nil);
            }
            break;
        }
        if request == 0 {
            break;
        }
        bytes.extend_from_slice(&chunk);
        if let Format::Line(keep) = format
            && bytes.ends_with(b"\n")
        {
            if !keep {
                bytes.pop();
            }
            break;
        }
        if matches!(format, Format::Count(n) if *n == bytes.len()) || chunk.len() < 1024 {
            break;
        }
    }
    Ok(Value::bytes(bytes))
}

pub(super) fn read(formats: &[Format]) -> Values {
    let mut values = Vec::new();
    for format in formats {
        match one(format) {
            Ok(Value::Nil) => {
                values.push(Value::Nil);
                break;
            }
            Ok(value) => values.push(value),
            Err(error) => {
                return failure(
                    &error.to_string(),
                    i64::from(error.raw_os_error().unwrap_or(5)),
                );
            }
        }
    }
    values
}
