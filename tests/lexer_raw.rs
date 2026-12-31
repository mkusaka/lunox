use lunox::lexer::{Token, lex};

#[test]
fn public_lexer_rejects_raw_tokens() {
    for (byte, spelling) in [
        (b'@', "'@'"),
        (b'!', "'!'"),
        (b'?', "'?'"),
        (b'`', "'`'"),
        (0, "'<\\0>'"),
        (1, "'<\\1>'"),
        (255, "'<\\255>'"),
    ] {
        let mut source = b"return ".to_vec();
        source.push(byte);
        assert_eq!(
            lex(&source),
            Err(format!("line 1: unexpected symbol near {spelling}"))
        );
    }
}

#[test]
fn public_lexer_allows_raw_bytes_in_strings_and_comments() {
    assert_eq!(
        lex(b"-- @!? `\nreturn '@!? `\0\xff'"),
        Ok(vec![
            Token::Sym("return"),
            Token::Bytes(b"@!? `\0\xff".to_vec()),
            Token::Eof,
        ])
    );
}
