//! Reproducible generated cases, including binary Lua strings and non-BMP characters.
use lunox::lexer::{Token, lex};
use lunox::{Lua, Value};

fn words() -> impl Iterator<Item = u64> {
    let mut x = 0x9e37_79b9_7f4a_7c15_u64;
    std::iter::from_fn(move || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        Some(x)
    })
}

#[test]
fn all_byte_escapes_have_identical_decimal_and_hex_forms() {
    for b in 0..=255_u8 {
        let src = format!("'\\{b:03}' \"\\x{b:02X}\"");
        let expected = Token::Bytes(vec![b]);
        assert_eq!(
            lex(src.as_bytes()),
            Ok(vec![expected.clone(), expected, Token::Eof])
        );
    }
}

#[test]
fn hex_literals_preserve_low_64_bits() {
    for bits in words().take(2048) {
        let src = format!("0x{bits:x} 0Xff{bits:016X}");
        let expected = Token::Int(bits as i64);
        assert_eq!(
            lex(src.as_bytes()),
            Ok(vec![expected.clone(), expected, Token::Eof])
        );
    }
}

#[test]
fn long_brackets_only_close_at_matching_level() {
    for n in 0..32 {
        let equals = "=".repeat(n);
        let payload = format!("A]{equals}=]B");
        for newline in ["\n", "\r", "\r\n", "\n\r"] {
            let src = format!("[{equals}[{newline}{payload}{newline}C]{equals}]");
            let expected = Token::Bytes(format!("{payload}\nC").into_bytes());
            assert_eq!(lex(src.as_bytes()), Ok(vec![expected, Token::Eof]));
        }
    }
}

#[test]
fn byte_strings_survive_reversal_and_splitting() -> Result<(), String> {
    let mut lua = Lua::new();
    let mut stream = words();
    for len in 0..=256 {
        let data: Vec<u8> = stream.by_ref().take(len).map(|x| x as u8).collect();
        for split in [0, len / 2, len] {
            let src = format!(
                "local s = ...; local i = {split}; return string.len(s), \
                 string.reverse(string.reverse(s)), string.sub(s,1,i)..string.sub(s,i+1)"
            );
            let actual = lua.run_script(src.as_bytes(), std::slice::from_ref(&data))?;
            let expected = Value::bytes(data.clone());
            assert_eq!(
                actual,
                vec![Value::Int(len as i64), expected.clone(), expected]
            );
        }
    }
    Ok(())
}

#[test]
fn unicode_scalar_encoding_agrees_with_rust() -> Result<(), String> {
    let mut lua = Lua::new();
    for c in words()
        .filter_map(|n| char::from_u32((n % 0x110000) as u32))
        .take(512)
    {
        let n = u32::from(c);
        let src = format!(
            "local x = utf8.char({n}); return x, '\\u{{{n:x}}}', utf8.len(x), utf8.codepoint(x)"
        );
        let expected = Value::bytes(c.to_string().into_bytes());
        assert_eq!(
            lua.run(src.as_bytes())?,
            vec![
                expected.clone(),
                expected,
                Value::Int(1),
                Value::Int(n.into())
            ]
        );
    }
    Ok(())
}

#[test]
fn plain_search_agrees_with_byte_window_search() -> Result<(), String> {
    let mut lua = Lua::new();
    let mut stream = words();
    for len in 1..=128 {
        let data: Vec<u8> = stream.by_ref().take(len).map(|x| x as u8).collect();
        for needle in [data[len / 2..].to_vec(), vec![0, 255], vec![b'.']] {
            let expected = match data
                .windows(needle.len())
                .position(|window| window == needle)
            {
                Some(i) => vec![
                    Value::Int(i as i64 + 1),
                    Value::Int((i + needle.len()) as i64),
                ],
                None => vec![Value::Nil],
            };
            let actual = lua.run_script(
                b"local s, needle = ...; return string.find(s, needle, 1, true)",
                &[data.clone(), needle],
            )?;
            assert_eq!(actual, expected);
        }
    }
    Ok(())
}
