//! Read the embedding process's input stream via bounded C requests.
//! One byte of lookahead suffices for read(0) and the number scanner.
use super::super::host_api::read_stream;
use super::{Format, NumberStep, Numeral, Result, Value, number_step};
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

fn number(mut read: impl FnMut(i64) -> io::Result<Vec<u8>>) -> io::Result<Value> {
    let mut token = Vec::new();
    let mut state = Numeral::Start;
    while let Some(&byte) = read(1)?.first() {
        match number_step(state, token.len(), byte) {
            NumberStep::Space => {}
            NumberStep::Take(next) => {
                state = next;
                token.push(byte);
            }
            NumberStep::End => {
                read(pushback(byte))?;
                break;
            }
            NumberStep::TooLong => {
                read(pushback(byte))?;
                return Ok(Value::Nil);
            }
        }
    }
    Ok(super::numeric(&Value::bytes(token)).unwrap_or(Value::Nil))
}

pub(super) fn one(
    stream: &[u8],
    format: &Format,
    mut reserve: impl FnMut(usize) -> Result<()>,
) -> Result<io::Result<Value>> {
    read_field(
        &mut reserve,
        format,
        |f, bytes| f(bytes.len()),
        |_, request| read_stream(stream, request),
    )
}

pub(super) fn read_field<C>(
    context: &mut C,
    format: &Format,
    mut reserve: impl FnMut(&mut C, &[u8]) -> Result<()>,
    mut read: impl FnMut(&mut C, i64) -> io::Result<Vec<u8>>,
) -> Result<io::Result<Value>> {
    if matches!(format, Format::Number) {
        return Ok(number(|request| read(context, request)));
    }
    let mut bytes = Vec::new();
    loop {
        if !bytes.is_empty() && matches!(format, Format::All | Format::Line(_)) {
            reserve(context, &bytes)?;
        }
        let request = match format {
            Format::Line(_) => -1,
            Format::All => 1024,
            Format::Count(n) => input_count(*n, bytes.len()).ok_or("invalid input count")?,
            Format::Number => unreachable!(),
        };
        let chunk = match read(context, request) {
            Ok(bytes) => bytes,
            Err(error) => return Ok(Err(error)),
        };
        if chunk.is_empty() {
            if bytes.is_empty() && !matches!(format, Format::All) {
                return Ok(Ok(Value::Nil));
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
    Ok(Ok(Value::bytes(bytes)))
}
