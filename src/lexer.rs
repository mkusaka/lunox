//! Lua 5.5 source lexer. Input and string literals are byte sequences.
use crate::kernels::hexadecimal::exponent_digits;
use crate::kernels::lexer::{identifier_len, literal_run};
pub(crate) use crate::kernels::loops::decimal_integer;
#[cfg(kani)]
use crate::kernels::loops::signed_digit;

#[derive(Debug, Clone, PartialEq)]
pub enum Token {
    Name(String),
    Int(i64),
    Float(f64),
    Bytes(Vec<u8>),
    Sym(&'static str),
    Eof,
}

// Keep one keyword list and let the compiler discriminate by length
// before checking the spelling of individual identifiers.
macro_rules! keywords {
    ($($word:literal),* $(,)?) => {
        fn keyword(word: &str) -> Option<&'static str> {
            match word {
                $($word => Some($word),)*
                _ => None,
            }
        }
    }
}

keywords! {
    "and", "break", "do", "else", "elseif", "end", "false", "for", "function", "goto", "if", "in",
    "local", "nil", "not", "or", "repeat", "return", "then", "true", "until", "while",
}

// Lua symbols have at most three bytes. Longer patterns must precede
// any one- or two-byte prefix. Numeric dots and comments are handled
// separately before reaching this lookup.
fn symbol(input: &[u8]) -> Option<&'static str> {
    match input {
        [b'.', b'.', b'.', ..] => Some("..."),
        [b'.', b'.', ..] => Some(".."),
        [b'/', b'/', ..] => Some("//"),
        [b'=', b'=', ..] => Some("=="),
        [b'>', b'=', ..] => Some(">="),
        [b'<', b'=', ..] => Some("<="),
        [b'~', b'=', ..] => Some("~="),
        [b'<', b'<', ..] => Some("<<"),
        [b'>', b'>', ..] => Some(">>"),
        [b':', b':', ..] => Some("::"),
        [b'+', ..] => Some("+"),
        [b'-', ..] => Some("-"),
        [b'*', ..] => Some("*"),
        [b'/', ..] => Some("/"),
        [b'%', ..] => Some("%"),
        [b'^', ..] => Some("^"),
        [b'#', ..] => Some("#"),
        [b'&', ..] => Some("&"),
        [b'~', ..] => Some("~"),
        [b'|', ..] => Some("|"),
        [b'<', ..] => Some("<"),
        [b'>', ..] => Some(">"),
        [b'=', ..] => Some("="),
        [b'(', ..] => Some("("),
        [b')', ..] => Some(")"),
        [b'{', ..] => Some("{"),
        [b'}', ..] => Some("}"),
        [b'[', ..] => Some("["),
        [b']', ..] => Some("]"),
        [b';', ..] => Some(";"),
        [b':', ..] => Some(":"),
        [b',', ..] => Some(","),
        [b'.', ..] => Some("."),
        _ => None,
    }
}

#[cfg(test)]
const SYMBOLS: &[&str] = &[
    "...", "..", "//", "==", ">=", "<=", "~=", "<<", ">>", "::", "+", "-", "*", "/", "%", "^", "#",
    "&", "~", "|", "<", ">", "=", "(", ")", "{", "}", "[", "]", ";", ":", ",", ".",
];

#[cfg(kani)]
#[kani::proof]
fn punctuation_is_the_longest_matching_prefix() {
    let prefix = kani::any::<[u8; 3]>();
    let n = kani::any::<u8>() as usize;
    kani::assume(n <= prefix.len());
    let input = &prefix[..n];
    let [first, second, third] = prefix;
    let single = matches!(
        first,
        b'+' | b'-'
            | b'*'
            | b'/'
            | b'%'
            | b'^'
            | b'#'
            | b'&'
            | b'~'
            | b'|'
            | b'<'
            | b'>'
            | b'='
            | b'('
            | b')'
            | b'{'
            | b'}'
            | b'['
            | b']'
            | b';'
            | b':'
            | b','
            | b'.'
    );
    let double = matches!((first, second), (b'=' | b'>' | b'<' | b'~', b'='))
        || (first == second && matches!(first, b'.' | b'/' | b'<' | b'>' | b':'));
    let triple = first == b'.' && second == b'.' && third == b'.';
    let width = if n >= 3 && triple {
        3
    } else if n >= 2 && double {
        2
    } else if n >= 1 && single {
        1
    } else {
        0
    };
    match symbol(input) {
        Some(token) => {
            assert!(width > 0 && width <= n);
            assert!(token.len() == width);
            assert!(token.as_bytes()[0] == first);
            if width >= 2 {
                assert!(token.as_bytes()[1] == second);
            }
            if width >= 3 {
                assert!(token.as_bytes()[2] == third);
            }
        }
        None => assert!(width == 0),
    }
}

#[test]
fn punctuation_matches_the_reference_scan() {
    let check = |input: &[u8]| {
        let expected = SYMBOLS
            .iter()
            .copied()
            .find(|s| input.starts_with(s.as_bytes()));
        assert_eq!(symbol(input), expected, "{input:?}");
    };
    check(&[]);
    for a in 0..=255 {
        check(&[a]);
        check(&[b'.', b'.', a, b'.']);
        for b in 0..=255 {
            check(&[a, b]);
        }
    }
}

// Keep token and line buffers in step. Short chunks often alternate
// identifiers and punctuation. Allow one token per two bytes plus EOF
// up to 64 slots, then let the more conservative long-input hint take
// over. A single large literal must not trigger an unbounded reservation.
pub(crate) fn token_capacity(source: &[u8]) -> usize {
    let short = (source.len() / 2 + 1).min(64);
    let long = source.len() / 3 + 1;
    short.max(long).clamp(8, 128)
}

#[test]
fn token_hints_are_bounded_and_allow_dense_input_to_grow() -> Result<(), String> {
    let input = [b';'; 512];
    let mut prior = 0;
    for end in 0..=input.len() {
        let hint = token_capacity(&input[..end]);
        assert!((8..=128).contains(&hint) && hint >= prior);
        prior = hint;
    }
    let mut lines = Vec::with_capacity(token_capacity(&input));
    let tokens = lex_with_lines(&input, |line| lines.push(line))?;
    assert_eq!(tokens.len(), input.len() + 1);
    assert_eq!(lines.len(), tokens.len());
    assert!(lines.iter().all(|&line| line == 1));
    assert_eq!(tokens.last(), Some(&Token::Eof));
    Ok(())
}

pub fn lex(source: &[u8]) -> Result<Vec<Token>, String> {
    scan::<false>(source, |_| {})
}

pub(crate) fn lex_with_lines(
    source: &[u8],
    record: impl FnMut(usize),
) -> Result<Vec<Token>, String> {
    scan::<true>(source, record)
}

fn scan<const PARSER: bool>(
    source: &[u8],
    mut record: impl FnMut(usize),
) -> Result<Vec<Token>, String> {
    let mut scanner = Scanner::new(source);
    let mut tokens = Vec::with_capacity(token_capacity(source));
    loop {
        let token = scanner
            .next_token::<PARSER>()
            .map_err(|message| scanner.diagnostic(message))?;
        record(scanner.token_line);
        if PARSER && token == Token::Sym("\0") {
            // No production accepts a raw byte. A later malformed literal
            // must not replace the grammar diagnostic at or before it.
            tokens.push(token);
            record(scanner.line);
            tokens.push(Token::Eof);
            return Ok(tokens);
        }
        if token == Token::Eof {
            tokens.push(token);
            return Ok(tokens);
        }
        tokens.push(token);
    }
}

// Recover the spelling and final line only on a parse error. Keeping a second
// copy of each literal would penalize all successful compilations.
#[cold]
pub(crate) fn token_at(source: &[u8], index: usize) -> Option<(String, usize)> {
    let mut scanner = Scanner::new(source);
    for _ in 0..index {
        scanner.next_token::<true>().ok()?;
    }
    let token = scanner.next_token::<true>().ok()?;
    let raw = scanner.spelling();
    // Lua quotes the scanner buffer, including delimiters but with
    // escapes and physical newlines already decoded. Its %s stops at NUL.
    let decoded;
    let text = match token {
        Token::Eof => return Some(("<eof>".to_owned(), scanner.line)),
        // Lua omits the entire near clause for token number zero.
        Token::Sym("\0") if raw[0] == 0 => return Some((String::new(), scanner.line)),
        Token::Sym("\0") if !raw[0].is_ascii_graphic() => {
            return Some((format!("'<\\{}>'", raw[0]), scanner.line));
        }
        Token::Bytes(bytes) => {
            let width = if let [b'[', rest @ ..] = raw {
                rest.iter().position(|&c| c == b'[')? + 2
            } else {
                1
            };
            decoded = [&raw[..width], bytes.as_slice(), &raw[raw.len() - width..]].concat();
            decoded.split(|&c| c == 0).next()?
        }
        _ => raw,
    };
    Some((format!("'{}'", String::from_utf8_lossy(text)), scanner.line))
}

// Complete sources scan a borrowed slice. A load reader appends pieces.
pub(crate) trait Input: AsRef<[u8]> {
    const STREAMING: bool;
    fn fill(&mut self);
    fn reserve_lexeme(&mut self, _len: usize) -> bool {
        true
    }
}

impl Input for &[u8] {
    const STREAMING: bool = false;
    fn fill(&mut self) {}
}

#[derive(Clone, Copy)]
pub(crate) enum ParseEvent {
    Refill,
    ChildPrototype,
    CloseChild,
    GrowLexer(usize),
}

// A refill appends bytes at the given native depth and returns false
// at EOF. A parser event returns false when it cannot proceed.
pub(crate) type Refill<'a> = dyn FnMut(&mut Vec<u8>, usize, ParseEvent) -> bool + 'a;

pub(crate) const INITIAL_LEXER_CAPACITY: usize = 32;

pub(crate) struct Stream<'a> {
    source: Vec<u8>,
    refill: &'a mut Refill<'a>,
    exhausted: bool,
    depth: usize,
    lexer_capacity: usize,
}

impl AsRef<[u8]> for Stream<'_> {
    fn as_ref(&self) -> &[u8] {
        &self.source
    }
}

impl Input for Stream<'_> {
    const STREAMING: bool = true;
    fn fill(&mut self) {
        if !self.exhausted {
            self.exhausted = !(self.refill)(&mut self.source, self.depth, ParseEvent::Refill);
        }
    }

    fn reserve_lexeme(&mut self, len: usize) -> bool {
        while len > self.lexer_capacity {
            let Some(capacity) = self.lexer_capacity.checked_add(self.lexer_capacity / 2) else {
                return false;
            };
            if !(self.refill)(
                &mut self.source,
                self.depth,
                ParseEvent::GrowLexer(capacity),
            ) {
                return false;
            }
            self.lexer_capacity = capacity;
        }
        true
    }
}

pub(crate) struct Scanner<I> {
    input: I,
    pos: usize,
    token: usize,
    line: usize,
    token_line: usize,
}

impl<'a> Scanner<Stream<'a>> {
    pub(crate) fn stream(first: Vec<u8>, refill: &'a mut Refill<'a>) -> Self {
        Self::new(Stream {
            exhausted: first.is_empty(),
            refill,
            source: first,
            depth: 0,
            lexer_capacity: INITIAL_LEXER_CAPACITY,
        })
    }

    pub(crate) fn source(&self) -> &[u8] {
        self.input.as_ref()
    }

    pub(crate) fn event(&mut self, depth: usize, event: ParseEvent) -> bool {
        (self.input.refill)(&mut self.input.source, depth, event)
    }

    pub(crate) fn read(&mut self, depth: usize) -> Result<(Token, u32), String> {
        self.input.depth = depth;
        match self.next_token::<true>() {
            Ok(token) => Ok((token, self.token_line as u32)),
            Err(message) => Err(self.diagnostic(message)),
        }
    }
}

fn space(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t'..=b'\r')
}

fn digit(byte: u8) -> Option<u32> {
    char::from(byte).to_digit(16)
}

#[test]
fn identifier_and_literal_prefixes_match_byte_scans() {
    for a in 0..=u8::MAX {
        for b in 0..=u8::MAX {
            let bytes = [a, b, b'_', b'0'];
            let name = bytes
                .iter()
                .enumerate()
                .take_while(|&(i, &c)| {
                    c == b'_' || c.is_ascii_alphabetic() || (i > 0 && c.is_ascii_digit())
                })
                .count();
            assert_eq!(identifier_len(&bytes), name);
            for (delimiter, escape) in [(b'"', b'\\'), (b']', b']')] {
                let end = bytes
                    .iter()
                    .position(|&c| c == delimiter || c == escape || c == 10 || c == 13)
                    .unwrap_or(bytes.len());
                assert_eq!(literal_run(&bytes, delimiter, escape), end);
            }
        }
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(10)]
fn literal_run_stops_at_the_first_control_byte() {
    let bytes: [u8; 8] = kani::any();
    let delimiter: u8 = kani::any();
    let escape: u8 = kani::any();
    let n = literal_run(&bytes, delimiter, escape);
    assert!(n <= bytes.len());
    let j: usize = kani::any();
    if j < bytes.len() && j <= n {
        let b = bytes[j];
        assert_eq!(j == n, b == delimiter || b == escape || b == 10 || b == 13);
    }
}

impl<I: Input> Scanner<I> {
    fn new(input: I) -> Self {
        Self {
            input,
            pos: 0,
            token: 0,
            line: 1,
            token_line: 1,
        }
    }

    fn rest(&self) -> &[u8] {
        &self.input.as_ref()[self.pos..]
    }

    fn spelling(&self) -> &[u8] {
        &self.input.as_ref()[self.token..self.pos]
    }

    #[cold]
    fn diagnostic(&self, message: &str) -> String {
        let text = self.spelling();
        let near = match message {
            "unexpected symbol" if text.len() == 1 && !text[0].is_ascii_graphic() => {
                format!("'<\\{}>'", text[0])
            }
            "unfinished long string" | "unfinished long comment" => "<eof>".into(),
            "unfinished string" if self.rest().is_empty() => "<eof>".into(),
            _ => format!("'{}'", String::from_utf8_lossy(text)),
        };
        if matches!(
            message,
            "unfinished long string" | "unfinished long comment"
        ) {
            format!(
                "line {}: {message} (starting at line {}) near {near}",
                self.line, self.token_line
            )
        } else {
            format!("line {}: {message} near {near}", self.line)
        }
    }

    fn peek(&self) -> Option<u8> {
        self.input.as_ref().get(self.pos).copied()
    }

    // Lua keeps one current byte: consuming the last byte in a piece
    // immediately requests its successor, even before returning a token.
    fn advance(&mut self, n: usize) {
        self.pos += n;
        if I::STREAMING && self.pos == self.input.as_ref().len() {
            self.input.fill();
        }
    }

    fn look(&mut self, n: usize) -> Option<u8> {
        if I::STREAMING && self.pos + n == self.input.as_ref().len() {
            self.input.fill();
        }
        self.input.as_ref().get(self.pos + n).copied()
    }

    fn pop(&mut self) -> Option<u8> {
        let head = self.peek()?;
        self.advance(1);
        Some(head)
    }

    fn take(&mut self, expected: u8) -> bool {
        if self.peek() == Some(expected) {
            self.advance(1);
            true
        } else {
            false
        }
    }

    fn newline(&mut self) -> bool {
        if self.take(b'\n') {
            self.take(b'\r');
        } else if self.take(b'\r') {
            self.take(b'\n');
        } else {
            return false;
        }
        self.line += 1;
        true
    }

    fn skip_space(&mut self) {
        while self.peek().is_some_and(space) {
            if !self.newline() {
                self.pop();
            }
        }
    }

    fn next_token<const PARSER: bool>(&mut self) -> Result<Token, &'static str> {
        let first = loop {
            self.skip_space();
            self.token = self.pos;
            self.token_line = self.line;
            let Some(first) = self.peek() else {
                return Ok(Token::Eof);
            };
            if first != b'-' || self.look(1) != Some(b'-') {
                break first;
            }
            self.advance(2);
            if self.peek() == Some(b'[') {
                let mut scratch = 0;
                let equals = self.bracket_prefix(b'[', &mut scratch)?;
                // The attempted opener affects capacity, but comments discard
                // that prefix before saving the second opening bracket.
                scratch = 0;
                if self.take_saved(b'[', &mut scratch)? {
                    self.long_string(equals, scratch, true)?;
                    continue;
                }
            }
            while !matches!(self.peek(), None | Some(b'\r' | b'\n')) {
                self.pop();
            }
        };
        if first == b'[' {
            let mut scratch = 0;
            let equals = self.bracket_prefix(b'[', &mut scratch)?;
            return if self.take_saved(b'[', &mut scratch)? {
                self.long_string(equals, scratch, false).map(Token::Bytes)
            } else if equals == 0 {
                Ok(Token::Sym("["))
            } else {
                Err("invalid long string delimiter")
            };
        }
        if matches!(first, b'\'' | b'"') {
            return self.quoted(first).map(Token::Bytes);
        }
        let n = identifier_len(self.rest());
        if n != 0 {
            if !self.input.reserve_lexeme(n) {
                return Err("cannot grow lexer buffer");
            }
            self.advance(n);
            if I::STREAMING {
                while self
                    .peek()
                    .is_some_and(|b| b.is_ascii_alphanumeric() || b == b'_')
                {
                    if !self.input.reserve_lexeme(self.pos - self.token + 1) {
                        return Err("cannot grow lexer buffer");
                    }
                    self.advance(1);
                }
            }
            let word = str::from_utf8(self.spelling()).map_err(|_| "invalid identifier")?;
            return Ok(match keyword(word) {
                Some(keyword) => Token::Sym(keyword),
                None => Token::Name(word.to_owned()),
            });
        }
        if first.is_ascii_digit()
            || (first == b'.' && self.look(1).is_some_and(|b| b.is_ascii_digit()))
        {
            return self.number(first);
        }
        if I::STREAMING {
            // Only these symbols inspect the successor before deciding
            // how many bytes to consume. A third byte can extend '..'.
            match first {
                b'.' if self.look(1) == Some(b'.') => {
                    self.look(2);
                }
                b'=' | b'<' | b'>' | b'/' | b'~' | b':' => {
                    self.look(1);
                }
                _ => {}
            }
        }
        if let Some(token) = symbol(self.rest()) {
            self.advance(token.len());
            return Ok(Token::Sym(token));
        }
        self.pop();
        if PARSER {
            // Lua forwards unrecognized bytes to the grammar. None can
            // match a valid symbol, so use one internal marker and recover
            // the original byte in token_at only on a diagnostic.
            Ok(Token::Sym("\0"))
        } else {
            Err("unexpected symbol")
        }
    }

    fn reserve_lexeme(&mut self, len: usize) -> Result<(), &'static str> {
        if I::STREAMING && !self.input.reserve_lexeme(len) {
            return Err("cannot grow lexer buffer");
        }
        Ok(())
    }

    fn take_saved(&mut self, expected: u8, scratch: &mut usize) -> Result<bool, &'static str> {
        if self.peek() != Some(expected) {
            return Ok(false);
        }
        self.save_current(scratch)?;
        Ok(true)
    }

    fn save_current(&mut self, scratch: &mut usize) -> Result<(), &'static str> {
        *scratch += 1;
        self.reserve_lexeme(*scratch)?;
        self.advance(1);
        Ok(())
    }

    fn bracket_prefix(&mut self, bracket: u8, scratch: &mut usize) -> Result<usize, &'static str> {
        self.take_saved(bracket, scratch)?;
        let start = self.pos;
        while self.take_saved(b'=', scratch)? {}
        Ok(self.pos - start)
    }

    fn plain(
        &mut self,
        delimiter: u8,
        escape: u8,
        scratch: Option<&mut usize>,
    ) -> Result<(), &'static str> {
        let mut scratch = scratch;
        loop {
            let rest = self.rest();
            let n = literal_run(rest, delimiter, escape);
            let boundary = I::STREAMING && n != 0 && n == rest.len();
            if let Some(scratch) = scratch.as_deref_mut() {
                *scratch += n;
                self.reserve_lexeme(*scratch)?;
            }
            self.advance(n);
            if !boundary {
                return Ok(());
            }
        }
    }

    fn long_string(
        &mut self,
        equals: usize,
        mut scratch: usize,
        comment: bool,
    ) -> Result<Vec<u8>, &'static str> {
        self.newline();
        let mut bytes = Vec::new();
        loop {
            let start = self.pos;
            self.plain(b']', b']', (!comment).then_some(&mut scratch))?;
            if !comment {
                bytes.extend_from_slice(&self.input.as_ref()[start..self.pos]);
            }
            let start = self.pos;
            if self.peek() == Some(b']') {
                if self.bracket_prefix(b']', &mut scratch)? == equals
                    && self.take_saved(b']', &mut scratch)?
                {
                    return Ok(bytes);
                }
                if !comment {
                    bytes.extend_from_slice(&self.input.as_ref()[start..self.pos]);
                }
            } else if matches!(self.peek(), Some(b'\n' | b'\r')) {
                // Lua saves one normalized byte before reading the next line.
                scratch += 1;
                self.reserve_lexeme(scratch)?;
                self.newline();
                if comment {
                    scratch = 0;
                } else {
                    bytes.push(b'\n');
                }
            } else {
                return Err(if comment {
                    "unfinished long comment"
                } else {
                    "unfinished long string"
                });
            }
        }
    }

    fn quoted(&mut self, quote: u8) -> Result<Vec<u8>, &'static str> {
        let mut bytes = Vec::new();
        let mut scratch = 0;
        self.take_saved(quote, &mut scratch)?;
        loop {
            let start = self.pos;
            self.plain(quote, b'\\', Some(&mut scratch))?;
            let end = self.pos;
            if self.take_saved(quote, &mut scratch)? {
                if bytes.is_empty() {
                    return Ok(self.input.as_ref()[start..end].to_vec());
                }
                bytes.extend_from_slice(&self.input.as_ref()[start..end]);
                return Ok(bytes);
            }
            if !self.take_saved(b'\\', &mut scratch)? {
                return Err("unfinished string");
            }
            bytes.extend_from_slice(&self.input.as_ref()[start..end]);
            if self.newline() {
                bytes.push(b'\n');
            } else {
                self.escape(&mut bytes, scratch)?;
            }
            scratch = 1 + bytes.len();
        }
    }

    fn escape_error<T>(
        &mut self,
        scratch: &mut usize,
        message: &'static str,
    ) -> Result<T, &'static str> {
        if self.peek().is_some() {
            self.save_current(scratch)?;
        }
        // Lua terminates the saved spelling after reading the offending
        // byte's successor. This save can grow a full lexer buffer.
        self.reserve_lexeme(*scratch + 1)?;
        Err(message)
    }

    // Read the next digit after saving the escape introducer or previous digit.
    fn escape_hex_digit(&mut self, scratch: &mut usize) -> Result<u32, &'static str> {
        self.save_current(scratch)?;
        match self.peek().and_then(digit) {
            Some(value) => Ok(value),
            None => self.escape_error(scratch, "hexadecimal digit expected"),
        }
    }

    #[inline(never)]
    fn escape(&mut self, bytes: &mut Vec<u8>, mut scratch: usize) -> Result<(), &'static str> {
        let value = match self.peek().ok_or("unfinished string")? {
            b'a' => 7,
            b'b' => 8,
            b'f' => 12,
            b'n' => b'\n',
            b'r' => b'\r',
            b't' => b'\t',
            b'v' => 11,
            b @ (b'\\' | b'\'' | b'"') => b,
            b'z' => {
                self.advance(1);
                self.skip_space();
                return Ok(());
            }
            b'x' => {
                let hi = self.escape_hex_digit(&mut scratch)?;
                let lo = self.escape_hex_digit(&mut scratch)?;
                (hi * 16 + lo) as u8
            }
            b'u' => return self.unicode(bytes, scratch),
            b'0'..=b'9' => {
                let mut n = 0;
                for _ in 0..3 {
                    let Some(d @ b'0'..=b'9') = self.peek() else {
                        break;
                    };
                    n = n * 10 + u16::from(d - b'0');
                    self.save_current(&mut scratch)?;
                }
                let Ok(value) = u8::try_from(n) else {
                    return self.escape_error(&mut scratch, "decimal escape too large");
                };
                bytes.push(value);
                return Ok(());
            }
            _ => return self.escape_error(&mut scratch, "invalid escape sequence"),
        };
        self.advance(1);
        bytes.push(value);
        Ok(())
    }

    // Lua accepts the original UTF-8 range up to 31 bits, including surrogates.
    fn unicode(&mut self, bytes: &mut Vec<u8>, mut scratch: usize) -> Result<(), &'static str> {
        self.save_current(&mut scratch)?;
        if self.peek() != Some(b'{') {
            return self.escape_error(&mut scratch, "missing '{'");
        }
        let mut code = self.escape_hex_digit(&mut scratch)?;
        loop {
            self.save_current(&mut scratch)?;
            let Some(n) = self.peek().and_then(digit) else {
                break;
            };
            if code > 0x07ff_ffff {
                return self.escape_error(&mut scratch, "UTF-8 value too large");
            }
            code = (code << 4) | n;
        }
        if !self.take(b'}') {
            return self.escape_error(&mut scratch, "missing '}'");
        }
        if code < 128 {
            bytes.push(code as u8);
            return Ok(());
        }
        let mut tail = [0; 5];
        let mut mask = 0x3f;
        let mut count = 0;
        while code > mask {
            tail[count] = 0x80 | (code & 63) as u8;
            code >>= 6;
            mask >>= 1;
            count += 1;
        }
        bytes.push((!((mask << 1) | 1) | code) as u8);
        bytes.extend(tail[..count].iter().rev());
        Ok(())
    }

    fn reserve_numeral_byte(&mut self) -> Result<(), &'static str> {
        self.input
            .reserve_lexeme(self.pos - self.token + 1)
            .then_some(())
            .ok_or("cannot grow lexer buffer")
    }

    fn take_numeral_byte(&mut self) -> Result<(), &'static str> {
        self.reserve_numeral_byte()?;
        self.advance(1);
        Ok(())
    }

    fn number(&mut self, first: u8) -> Result<Token, &'static str> {
        self.take_numeral_byte()?;
        let hex = first == b'0' && matches!(self.peek(), Some(b'x' | b'X'));
        if hex {
            self.take_numeral_byte()?;
        }
        let exp = if hex { b'p' } else { b'e' };
        while let Some(b) = self.peek() {
            if b.eq_ignore_ascii_case(&exp) {
                self.take_numeral_byte()?;
                if matches!(self.peek(), Some(b'+' | b'-')) {
                    self.take_numeral_byte()?;
                }
            } else if b.is_ascii_hexdigit() || b == b'.' {
                self.take_numeral_byte()?;
            } else {
                break;
            }
        }
        // Lua consumes the first adjacent identifier byte so malformed
        // numbers report the same prefix without swallowing a whole name.
        if self
            .peek()
            .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        {
            self.take_numeral_byte()?;
        }
        // Lua saves a trailing NUL after looking at the next byte.
        self.reserve_numeral_byte()?;
        let raw = self.spelling();
        // The integer parser already validates every byte as ASCII.
        if !hex && let Some(n) = decimal_integer(raw, false) {
            return Ok(Token::Int(n));
        }
        let raw = str::from_utf8(raw).map_err(|_| "malformed number")?;
        if hex {
            hex_number(&raw[2..]).ok_or("malformed number")
        } else {
            raw.parse()
                .map(Token::Float)
                .map_err(|_| "malformed number")
        }
    }
}

#[cfg(kani)]
#[kani::proof]
fn decimal_digit_matches_wider_sum() {
    let value = kani::any::<i64>();
    let byte = kani::any::<u8>();
    let negative = kani::any::<bool>();
    kani::assume(if negative { value <= 0 } else { value >= 0 });
    let digit = i128::from(byte) - 48;
    let wide = i128::from(value) * 10 + if negative { -digit } else { digit };
    let expected = if byte.is_ascii_digit() {
        i64::try_from(wide).ok()
    } else {
        None
    };
    assert_eq!(signed_digit(value, byte, negative), expected);
}

fn binary_exponent(text: &str) -> Option<i64> {
    let digits = text.strip_prefix(['-', '+']).unwrap_or(text);
    exponent_digits(digits.as_bytes(), text.starts_with('-'))
}

fn hex_integer_step(value: i64, byte: u8) -> Option<i64> {
    Some(value.wrapping_mul(16).wrapping_add(i64::from(digit(byte)?)))
}

// Retain 61..64 significant bits. A discarded nonzero tail distinguishes
// a halfway case from a value just above it during the final rounding.
#[inline]
fn hex_mantissa_step(
    value: u64,
    scale: i64,
    sticky: bool,
    point: bool,
    byte: u8,
) -> Option<(u64, i64, bool)> {
    let n = u64::from(digit(byte)?);
    let scale = if point {
        scale.saturating_sub(4)
    } else {
        scale
    };
    if value >> 60 == 0 {
        Some(((value << 4) | n, scale, sticky))
    } else {
        Some((value, scale.saturating_add(4), sticky || n != 0))
    }
}

#[cfg(kani)]
#[kani::proof]
fn hexadecimal_digit_paths_match_widened_accumulation() {
    let value = kani::any::<u64>();
    let byte = kani::any::<u8>();
    let scale = kani::any::<i64>();
    let point = kani::any::<bool>();
    let sticky = kani::any::<bool>() && value >> 60 != 0;
    let mantissa = hex_mantissa_step(value, scale, sticky, point, byte);
    let integer = hex_integer_step(value as i64, byte);
    let digit = match byte {
        b'0'..=b'9' => byte - b'0',
        b'A'..=b'F' => byte - b'A' + 10,
        b'a'..=b'f' => byte - b'a' + 10,
        _ => {
            assert!(mantissa.is_none() && integer.is_none());
            return;
        }
    };
    let wide = u128::from(value) * 16 + u128::from(digit);
    assert_eq!(integer, Some(wide as i64));
    let clipped = wide > u128::from(u64::MAX);
    let retained = if clipped { wide / 16 } else { wide };
    let discarded = clipped && wide & 15 != 0;
    let adjusted = i128::from(scale) - if point { 4 } else { 0 };
    let restored = adjusted.max(i128::from(i64::MIN)) + if clipped { 4 } else { 0 };
    let expected_scale = restored.min(i128::from(i64::MAX)) as i64;
    assert_eq!(
        mantissa,
        Some((retained as u64, expected_scale, sticky || discarded))
    );
    let (retained, _, lost) = mantissa.unwrap();
    assert!(!lost || retained >> 60 != 0);
}

// The caller consumes the 0x prefix. Require the entire remainder,
// including any binary exponent, to be a single valid numeral.
pub(crate) fn hex_number(raw: &str) -> Option<Token> {
    if raw.is_empty() {
        return None;
    }
    if !raw.contains(['.', 'p', 'P']) {
        let n = raw.bytes().try_fold(0_i64, hex_integer_step)?;
        return Some(Token::Int(n));
    }
    let (mantissa, mut scale) = match raw.split_once(['p', 'P']) {
        Some((m, e)) => (m, binary_exponent(e)?),
        None => (raw, 0),
    };
    let mut point = false;
    let mut seen = false;
    let mut significand = 0_u64;
    let mut sticky = false;
    for byte in mantissa.bytes() {
        if byte == b'.' && !point {
            point = true;
            continue;
        }
        (significand, scale, sticky) = hex_mantissa_step(significand, scale, sticky, point, byte)?;
        seen = true;
    }
    seen.then(|| Token::Float(hex_float(significand, scale, sticky)))
}

// Round exactly once, including when the result is subnormal. Adding the
// retained leading bit to the exponent field handles a carry into the next
// binade, the smallest normal value, or infinity.
fn hex_float(significand: u64, scale: i64, sticky: bool) -> f64 {
    if significand == 0 {
        return 0.0;
    }
    let zeros = significand.leading_zeros();
    let bits = significand << zeros;
    let exponent = scale.saturating_add(i64::from(63 - zeros));
    if exponent < -1075 {
        return 0.0;
    }
    if exponent > 1023 {
        return f64::INFINITY;
    }
    let discard = 11 + (-1022 - exponent).max(0) as u32;
    let keep = bits.checked_shr(discard).unwrap_or(0);
    let half = 1_u64 << (discard - 1);
    let round_up = bits & half != 0 && (sticky || bits & (half - 1) != 0 || keep & 1 != 0);
    let biased = (exponent + 1022).max(0) as u64;
    f64::from_bits((biased << 52) + keep + u64::from(round_up))
}

// Work in units of the spacing at the input exponent. Compare the
// integer distances to both neighbors before encoding the selected one.
// This avoids normalizing the significand and testing guard bits.
#[cfg(any(test, kani))]
fn nearest_hex_bits(significand: u64, scale: i64, sticky: bool) -> u64 {
    if significand == 0 {
        return 0;
    }
    let top = 63 - significand.leading_zeros();
    assert_eq!(significand >> top, 1);
    let exponent = i128::from(scale) + i128::from(top);
    if exponent < -1075 {
        return 0;
    }
    if exponent > 1023 {
        return f64::INFINITY.to_bits();
    }
    let spacing = (exponent - 52).max(-1074);
    let shift = spacing - i128::from(scale);
    assert!((-52..=64).contains(&shift));
    let n = u128::from(significand);
    let units = if shift <= 0 {
        n << (-shift as u32)
    } else {
        let shift = shift as u32;
        let lower = n >> shift;
        let down = n - (lower << shift);
        let up = (1_u128 << shift) - down;
        let increment = down > up || (down == up && (sticky || lower % 2 == 1));
        lower + u128::from(increment)
    };
    if exponent < -1022 {
        return units as u64;
    }
    let field = ((exponent + 1023) as u128) << 52;
    (field + (units - (1_u128 << 52))) as u64
}

#[cfg(kani)]
#[kani::proof]
fn hexadecimal_rounding_selects_the_nearest_binary64() {
    let significand = kani::any::<u64>();
    let scale = kani::any::<i64>();
    // A discarded nonzero tail is possible only after 61 bits have
    // accumulated. Its magnitude is less than one retained unit.
    let sticky = kani::any::<bool>() && significand >> 60 != 0;
    assert_eq!(
        hex_float(significand, scale, sticky).to_bits(),
        nearest_hex_bits(significand, scale, sticky)
    );
}

#[test]
fn hexadecimal_rounding_crosses_each_binade_and_extreme_scale() {
    for top in 0..64 {
        let high = 1_u64 << top;
        for significand in [high - 1, high, high + 1, high | (high - 1)] {
            for scale in (-1140..=1025).chain([i64::MIN, i64::MAX]) {
                for sticky in [false, true] {
                    if sticky && significand >> 60 == 0 {
                        continue;
                    }
                    assert_eq!(
                        hex_float(significand, scale, sticky).to_bits(),
                        nearest_hex_bits(significand, scale, sticky),
                        "{significand:x} * 2^{scale}, sticky={sticky}"
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{ParseEvent, Scanner, Token::*, lex};

    #[test]
    fn numeral_buffer_reserves_terminator_after_refill() {
        let mut spelling = vec![b'0'; 32];
        spelling[30..].copy_from_slice(b"42");
        let mut growth = Vec::new();
        let mut refill = |source: &mut Vec<u8>, _, event| match event {
            ParseEvent::Refill => {
                source.push(b';');
                true
            }
            ParseEvent::GrowLexer(capacity) => {
                growth.push((source.len(), capacity));
                true
            }
            _ => unreachable!(),
        };
        let mut scanner = Scanner::stream(spelling, &mut refill);
        assert_eq!(scanner.read(0), Ok((Int(42), 1)));
        assert_eq!(growth, [(33, 48)]);
    }

    #[test]
    fn long_comment_discards_opening_prefix_and_resets_on_newline() {
        let mut source = b"--[=[".to_vec();
        source.extend([b']'; 30]);
        source.extend_from_slice(b"\r\n");
        source.extend([b']'; 29]);
        source.extend_from_slice(b"]=]42");
        let mut refill = |_: &mut Vec<u8>, _, event| match event {
            ParseEvent::Refill => false,
            _ => panic!("long comment exceeded the initial lexer capacity"),
        };
        let mut scanner = Scanner::stream(source, &mut refill);
        assert_eq!(scanner.read(0), Ok((Int(42), 2)));
    }

    #[test]
    fn identifiers_comments_and_longest_symbols() {
        assert_eq!(
            lex(b"--[=[foo\n]=]global g_1 = ... // 2 -- end"),
            Ok(vec![
                Name("global".into()),
                Name("g_1".into()),
                Sym("="),
                Sym("..."),
                Sym("//"),
                Int(2),
                Eof
            ])
        );
    }

    #[test]
    fn literal_bytes_and_lines() {
        assert_eq!(
            lex(b"[=[\r\none\n\rtwo]=] '\\xFF\\000\\z \n\\u{1f600}'"),
            Ok(vec![
                Bytes(b"one\ntwo".to_vec()),
                Bytes(vec![255, 0, 240, 159, 152, 128]),
                Eof
            ])
        );
    }

    #[test]
    fn literal_runs_keep_binary_data_and_exact_delimiters() {
        let plain = b"\x00\xffabc".repeat(2048);
        let mut source = vec![b'\''];
        source.extend_from_slice(&plain);
        source.extend_from_slice(
            b"' --[==[x]=]y]==]\r\n[=[one]]two\r\nthree]=] \"a\\\r\nb\\z  \rc\"",
        );
        let mut lines = Vec::new();
        let tokens = super::lex_with_lines(&source, |line| lines.push(line)).unwrap();
        assert_eq!(
            tokens,
            [
                Bytes(plain),
                Bytes(b"one]]two\nthree".to_vec()),
                Bytes(b"a\nbc".to_vec()),
                Eof
            ]
        );
        assert_eq!(lines, [1, 2, 3, 5]);
        assert!(lex(b"'run\nnext'").unwrap_err().ends_with("near ''run'"));
    }

    #[test]
    fn decimal_tokens_keep_overflow_and_malformed_suffixes() {
        assert_eq!(
            lex(b"00012 9223372036854775807 9223372036854775808 42e0"),
            Ok(vec![
                Int(12),
                Int(i64::MAX),
                Float(9223372036854775808.0),
                Float(42.0),
                Eof
            ])
        );
        for bad in ["1a", "2_", "3e+", "4.2.0"] {
            assert!(lex(bad.as_bytes()).is_err());
        }
    }

    #[test]
    fn integer_wrap_and_floats() {
        assert_eq!(
            lex(b"0xffffffffffffffff .5 1e-2 0x1.8p+2"),
            Ok(vec![Int(-1), Float(0.5), Float(0.01), Float(6.0), Eof])
        );
    }

    #[test]
    fn hex_float_rounding_and_exponent_boundaries() {
        for (literal, expected) in [
            ("0x1.00000000000008p0", 1.0),
            ("0x1.0000000000000800001p0", 1.0 + f64::EPSILON),
            ("0x1.00000000000018p0", 1.0 + 2.0 * f64::EPSILON),
            ("0x1p-1075", 0.0),
            ("0x1.0000000000000001p-1075", f64::from_bits(1)),
            ("0x3p-1075", f64::from_bits(2)),
            ("0x0.fffffffffffff8p-1022", f64::MIN_POSITIVE),
            ("0x1.fffffffffffff7ffp1023", f64::MAX),
            ("0x1.fffffffffffff8p1023", f64::INFINITY),
            ("0x1p+999999999999999999999999", f64::INFINITY),
            ("0x1p-999999999999999999999999", 0.0),
            ("0x0p2147483648", 0.0),
        ] {
            assert_eq!(
                lex(literal.as_bytes()),
                Ok(vec![Float(expected), Eof]),
                "{literal}"
            );
        }
        for literal in ["0x.p0", "0x1p+", "0x1p-2f", "0x1p999999999999999999999999x"] {
            assert!(lex(literal.as_bytes()).is_err(), "{literal}");
        }
    }

    #[test]
    fn hexadecimal_text_at_every_exponent() {
        // Express each input in units of the local binary64 spacing.
        // The hexadecimal fraction then straddles exactly half a unit.
        let check = |field: u64, fraction: u64| {
            let scale = field.max(1) as i64 - 1075;
            let head = (u64::from(field != 0) << 52) | fraction;
            let lower = (field << 52) | fraction;
            for (tail, expected) in [
                ("7ffffffffffffffff", lower),
                ("8", lower + (lower & 1)),
                ("80000000000000001", lower + 1),
            ] {
                let raw = format!("{head:x}.{tail}p{scale}");
                let Some(Float(value)) = super::hex_number(&raw) else {
                    panic!("failed to parse 0x{raw}");
                };
                assert_eq!(value.to_bits(), expected, "0x{raw}");
            }
        };
        for field in 0..=2046 {
            check(field, 0);
            check(field, 1);
            // The last finite value rounds up to infinity at the tie.
            check(field, (1 << 52) - 1);
        }
        for bit in 1..=51 {
            check(0, 1 << bit);
        }
    }

    #[test]
    fn hexadecimal_mantissa_grammar() {
        let alphabet = b"0aF.g+";
        for len in 0..=4 {
            for mut code in 0..alphabet.len().pow(len) {
                let mut raw = String::new();
                for _ in 0..len {
                    raw.push(char::from(alphabet[code % alphabet.len()]));
                    code /= alphabet.len();
                }
                let digits = raw.bytes().filter(u8::is_ascii_hexdigit).count();
                let points = raw.matches('.').count();
                let valid = digits != 0 && points <= 1 && digits + points == raw.len();
                raw.push_str("p0");
                assert_eq!(super::hex_number(&raw).is_some(), valid, "{raw}");
            }
        }
    }

    #[test]
    fn hexadecimal_long_tails_and_exponent_saturation() {
        let zeros = "0".repeat(4096);
        for (literal, expected) in [
            (format!("0x1.00000000000008{zeros}p0"), 1.0),
            (format!("0x1.00000000000008{zeros}1p0"), 1.0 + f64::EPSILON),
            (format!("0x1.00000000000007{}p0", "f".repeat(4096)), 1.0),
            (format!("0x0.{zeros}1P+16388"), 1.0),
            (format!("0x1{zeros}P-16384"), 1.0),
            (format!("0x1.{zeros}1p-1075"), f64::from_bits(1)),
        ] {
            assert_eq!(lex(literal.as_bytes()), Ok(vec![Float(expected), Eof]));
        }
        for negative in [true, false] {
            let digits = |s: &str| super::exponent_digits(s.as_bytes(), negative);
            let bound = if negative { -i64::MAX } else { i64::MAX };
            assert_eq!(digits("9223372036854775807"), Some(bound));
            assert_eq!(digits("9223372036854775808"), Some(bound));
            assert_eq!(digits("92233720368547758070"), Some(bound));
            assert_eq!(digits("92233720368547758070/"), None);
            assert_eq!(digits("92233720368547758070:"), None);
        }
    }

    #[test]
    fn invalid_literals() {
        for src in [
            "1..2",
            "0x",
            "2abc",
            "1e+",
            "'\\256'",
            "'\\u{80000000}'",
            "--[=[",
            "[==x",
        ] {
            assert!(lex(src.as_bytes()).is_err(), "{src}");
        }
    }
}

#[test]
fn diagnostic_includes_offending_escape_but_not_following_bytes() {
    for (source, suffix) in [
        (r#""abc\u{100000000}""#, r#"near '"abc\u{100000000'"#),
        (r#""abc\u11r""#, r#"near '"abc\u1'"#),
        (r#""abc\x""#, r#"near '"abc\x"'"#),
        (r#""abc\x"#, r#"near '"abc\x'"#),
        (r#""xyz\300""#, r#"near '"xyz\300"'"#),
        ("'abc", "near <eof>"),
        ("'alo \\z  \n\n", "near <eof>"),
        ("[==[abc", "near <eof>"),
        ("[==x", "near '[=='"),
        ("1print()", "malformed number near '1p'"),
    ] {
        let err = lex(source.as_bytes()).unwrap_err();
        assert!(err.ends_with(suffix), "{source}: {err}");
    }
}
