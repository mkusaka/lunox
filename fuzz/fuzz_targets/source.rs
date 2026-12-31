#![no_main]
#![forbid(unsafe_code)]

use libfuzzer_sys::fuzz_target;
use lunox::lexer::{Token, lex};
use lunox::{chunk, codegen, compiler};

fuzz_target!(|data: &[u8]| {
    if data.len() > 65_536 {
        return;
    }
    let parsed = compiler::compile(data);
    let tokens = match lex(data) {
        Ok(tokens) => tokens,
        // The parser can report an earlier grammar error instead.
        Err(_) => {
            assert!(parsed.is_err());
            return;
        }
    };
    assert_eq!(tokens.last(), Some(&Token::Eof));
    assert!(!tokens[..tokens.len() - 1].contains(&Token::Eof));
    assert!(tokens.len() <= data.len() + 1);

    // Some syntax cannot yet be lowered to bytecode. Never run the input.
    let Ok(proto) = parsed.and_then(|block| codegen::generate(&block)) else {
        return;
    };
    if let Ok(encoded) = chunk::dump(&proto, true) {
        let decoded = chunk::load(&encoded).expect("generated chunk must decode");
        assert_eq!(decoded.code, proto.code);
        assert_eq!(decoded.protos.len(), proto.protos.len());
        assert_eq!(decoded.constants.len(), proto.constants.len());
        assert_eq!(chunk::dump(&decoded, true).as_ref(), Ok(&encoded));
    }
});
