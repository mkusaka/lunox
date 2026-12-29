//! Single-input parser fuzz harness. Pipe one test case to stdin per invocation.
//! Syntax errors are normal. No input is evaluated, and no source is printed.
use lunox::compiler::compile;
use lunox::lexer::{Token, lex};
use std::io::{self, Read};

fn main() -> io::Result<()> {
    let mut source = Vec::new();
    io::stdin().lock().take(65_536).read_to_end(&mut source)?;
    match lex(&source) {
        Ok(tokens) => {
            assert_eq!(tokens.last(), Some(&Token::Eof));
            assert!(!tokens[..tokens.len() - 1].contains(&Token::Eof));
            assert!(tokens.len() <= source.len() + 1);
            let _ = compile(&source);
        }
        Err(error) => {
            assert!(matches!(compile(&source), Err(message) if message == error));
        }
    }
    Ok(())
}
