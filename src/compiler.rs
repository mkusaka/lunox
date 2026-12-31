//! Lua source parser. Expressions use the binding powers from Lua's lparser.c.
use crate::lexer::{Token, lex_with_lines};

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

pub type Block = Vec<Stmt>;

#[derive(Debug, Clone, PartialEq)]
pub enum Stmt {
    Local(Vec<String>, Vec<Expr>),
    CloseLocal(Vec<String>, Vec<Expr>, usize),
    Global(Vec<String>, Vec<Expr>),
    LocalFunction(String, Expr),
    Assign(Vec<Expr>, Vec<Expr>),
    Call(Expr),
    Return(Vec<Expr>),
    Break,
    Label(String),
    Goto(String),
    Do(Block),
    If(Vec<(Expr, Block)>, Block),
    While(Expr, Block),
    Repeat(Block, Expr),
    For(String, Expr, Expr, Box<Expr>, Block),
    ForIn(Vec<String>, Vec<Expr>, Block),
}

#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    Nil,
    Bool(bool),
    Int(i64),
    Float(f64),
    Bytes(Rc<Vec<u8>>),
    Var(String),
    Vararg,
    Paren(Box<Expr>),
    Table(Vec<(Option<Expr>, Expr)>),
    Index(Box<Expr>, Box<Expr>),
    Unary(&'static str, Box<Expr>),
    /// The optional pair identifies the operator and final operand on
    /// expressions spanning multiple source lines.
    Binary(&'static str, Box<Expr>, Box<Expr>, Option<(u32, u32)>),
    /// A long left-associated sequence can use one accumulator. Keep its
    /// operands flat so traversal and destruction do not consume host stack.
    Chain(Box<Expr>, Vec<(&'static str, Expr)>),
    Concat(Vec<Expr>),
    /// None represents fixed arity, Some("") anonymous varargs, otherwise
    /// the name of the read-only binding to the mutable vararg table.
    Function(Vec<String>, Option<String>, Block, FunctionLines),
    /// Last operand is the line of the argument list, as in Lua's funcargs.
    Call(Box<Expr>, Vec<Expr>, u32),
    Method(Box<Expr>, String, Vec<Expr>, u32),
}

pub(crate) type Parsed<T> = Result<T, String>;

/// Parse a text chunk, including its top-level vararg scope.
pub fn compile(source: &[u8]) -> Result<Block, String> {
    parse(source).map(|(block, _)| block)
}

/// File loaders preserve the interpreter line for source diagnostics, but
/// a binary chunk must start with its signature.
pub fn script_body(input: &[u8]) -> &[u8] {
    let input = input.strip_prefix(b"\xef\xbb\xbf").unwrap_or(input);
    if !input.starts_with(b"#") {
        return input;
    }
    let Some(line) = input.iter().position(|&b| b == b'\n') else {
        return &[];
    };
    let binary = input.get(line + 1) == Some(&0x1b);
    &input[line + usize::from(binary)..]
}

/// Statement lines in lexical preorder, excluding nested function bodies.
/// Shared across AST clones so suspended closures keep source positions.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct FunctionLines {
    pub source: Option<Rc<Vec<u8>>>,
    pub first: u32,
    pub last: u32,
    pub return_line: u32,
    pub statements: Rc<Vec<u32>>,
    /// Lexically captured bindings, including those needed by nested
    /// functions. Constant-folded reads do not need a live slot.
    pub captures: Rc<Vec<String>>,
}

// Long identifiers share the scanner's literal owners, including those
// used later by nested function prototypes. Most loads need no side table.
pub(crate) type Identifiers = Option<Rc<IdentifierSet>>;
pub(crate) type FieldPool = std::cell::OnceCell<Option<HashSet<Vec<u8>>>>;

#[derive(Clone, Default)]
pub(crate) struct IdentifierSet {
    pub(crate) names: HashSet<Rc<Vec<u8>>>,
    fields: HashMap<*const Vec<u32>, FieldPool>,
}

impl IdentifierSet {
    fn insert(&mut self, owner: Rc<Vec<u8>>) {
        self.names.insert(owner);
    }

    pub(crate) fn get(&self, label: &Rc<Vec<u8>>) -> Option<&Rc<Vec<u8>>> {
        self.names.get(label)
    }

    pub(crate) fn fields(&self, info: &FunctionLines) -> Option<&FieldPool> {
        self.fields.get(&Rc::as_ptr(&info.statements))
    }
}

// Every distinct literal or name needs at least one token. The bound
// intentionally includes nested bodies; the emitter later decides the
// exact set for each function. Its immutable statement vector already
// identifies the prototype across closures, even for same-line siblings.
fn statement_lines(ids: &mut Identifiers, lines: Vec<u32>, tokens: usize) -> Rc<Vec<u32>> {
    let statements = Rc::new(lines);
    if tokens > 256 {
        Rc::make_mut(ids.get_or_insert_with(Rc::default))
            .fields
            .insert(Rc::as_ptr(&statements), FieldPool::new());
    }
    statements
}
pub(crate) type ParsedChunk = (Block, (FunctionLines, Identifiers), bool, usize);

pub(crate) fn parse(source: &[u8]) -> Parsed<(Block, FunctionLines)> {
    parse_named(source, None, false)
}

pub(crate) fn parse_named(
    source: &[u8],
    name: Option<Rc<Vec<u8>>>,
    reserve_global: bool,
) -> Parsed<(Block, FunctionLines)> {
    parse_bounded(source, name, false, reserve_global).map(|(body, (lines, _), _, _)| (body, lines))
}

// Each non-EOF token consumes at least one byte. On a short source with
// at most one final Lua newline only EOF can be on line two. Align that
// token with either the last one or the trailing two of one shared map.
fn short_lines(source: &[u8]) -> Option<&'static [u32]> {
    static LINES: [u32; 130] = {
        let mut lines = [1; 130];
        lines[129] = 2;
        lines
    };
    if source.len() > 128 {
        return None;
    }
    let line = match source {
        [line @ .., b'\n', b'\r'] | [line @ .., b'\r', b'\n'] | [line @ .., b'\n' | b'\r'] => line,
        _ => source,
    };
    if line.contains(&b'\n') || line.contains(&b'\r') {
        return None;
    }
    Some(&LINES[..129 + usize::from(line.len() != source.len())])
}

// A shallow load can use a larger parser budget. Report whether it was
// needed so the VM can use register execution instead of walking the tree.
pub(crate) fn parse_bounded(
    source: &[u8],
    name: Option<Rc<Vec<u8>>>,
    allow_deep: bool,
    reserve_global: bool,
) -> Parsed<ParsedChunk> {
    parse_runtime(source, name, allow_deep, reserve_global, None)
}

// Standalone compilation has no surrounding Lua C call stack. At a
// protected loader boundary, account for Lua's parser recursion even
// where this parser uses iterative lists instead of Rust recursion.
pub(crate) fn parse_runtime(
    source: &[u8],
    name: Option<Rc<Vec<u8>>>,
    allow_deep: bool,
    reserve_global: bool,
    parser_depth: Option<usize>,
) -> Parsed<ParsedChunk> {
    let mut lines = Vec::new();
    let shared = short_lines(source);
    let lexed = if shared.is_some() {
        lex_with_lines(source, |_| {})
    } else {
        lines.reserve(crate::lexer::token_capacity(source));
        lex_with_lines(source, |line| lines.push(line as u32))
    };
    let mut tokens = match lexed {
        Ok(tokens) => tokens,
        // Lua reports a grammar error found before the bad token instead.
        Err(error) => {
            let mut end = |_: &mut Vec<u8>, _: usize| false;
            return match parse_pieces(
                source.to_vec(),
                name,
                allow_deep,
                reserve_global,
                parser_depth,
                &mut end,
            ) {
                Ok(_) => Err(error),
                failed => failed,
            };
        }
    };
    let token_lines = match shared {
        Some(shared) => &shared[shared.len() - tokens.len()..],
        None => lines.as_slice(),
    };
    // The Lua test library is built with LUA_COMPAT_GLOBAL=0. Restrict
    // this extra pass to diagnostic states, including their nested loads.
    if reserve_global {
        for token in &mut tokens {
            if matches!(token, Token::Name(word) if word == "global") {
                *token = Token::Sym("global");
            }
        }
    }
    parse_tokens::<false>(
        source,
        name,
        allow_deep,
        parser_depth,
        tokens,
        token_lines,
        None,
    )
}

// Read tokens only as the parser needs them. Lua's reader observes the
// parser depth at each refill and is never called past an error.
pub(crate) fn parse_reader<'a>(
    first: Vec<u8>,
    name: Rc<Vec<u8>>,
    allow_deep: bool,
    reserve_global: bool,
    depth: usize,
    refill: &'a mut crate::lexer::Refill<'a>,
) -> Parsed<ParsedChunk> {
    parse_pieces(
        first,
        Some(name),
        allow_deep,
        reserve_global,
        Some(depth),
        refill,
    )
}

fn parse_pieces<'a>(
    first: Vec<u8>,
    name: Option<Rc<Vec<u8>>>,
    allow_deep: bool,
    reserve_global: bool,
    depth: Option<usize>,
    refill: &'a mut crate::lexer::Refill<'a>,
) -> Parsed<ParsedChunk> {
    let reader = ReaderTokens {
        scanner: crate::lexer::Scanner::stream(first, refill),
        current: Token::Eof,
        lookahead: None,
        lines: Vec::new(),
        error: None,
        reserve_global,
    };
    parse_tokens::<true>(&[], name, allow_deep, depth, Vec::new(), &[], Some(reader))
}

fn parse_tokens<'a, const STREAM: bool>(
    source: &'a [u8],
    name: Option<Rc<Vec<u8>>>,
    allow_deep: bool,
    parser_depth: Option<usize>,
    tokens: Vec<Token>,
    token_lines: &'a [u32],
    reader: Option<ReaderTokens<'a>>,
) -> Parsed<ParsedChunk> {
    let mut parser = Parser::<STREAM> {
        #[cfg(feature = "c-host")]
        functions: 1,
        input: source,
        limit: if allow_deep { 104 } else { 48 },
        deep: false,
        main_scope: FunctionScope::default(),
        scopes: FunctionScopes::default(),
        source: name.clone(),
        tokens: tokens.into_iter(),
        token_lines,
        reader,
        lines: Vec::new(),
        position: 0,
        nesting: 0,
        loops: 0,
        vararg: true,
        expression_slots: 0,
        parser_depth,
        labels: None,
        empty_names: None,
        environment_names: None,
        literals: LiteralPool::default(),
        identifiers: None,
        pending: Vec::new(),
        bindings: Vec::new(),
    };
    if STREAM {
        parser.advance_reader();
    }
    let parsed = parser.block().and_then(|block| {
        if parser.peek() != &Token::Eof {
            return Err(parser.error("<eof> expected"));
        }
        parser.check_jumps()?;
        Ok(block)
    });
    if STREAM && let Some(error) = parser.reader.as_mut().and_then(|r| r.error.take()) {
        return Err(error);
    }
    let block = parsed?;
    let return_line = parser
        .token_lines()
        .get(parser.position.saturating_sub(1))
        .copied()
        .unwrap_or(1);
    Ok((
        block,
        (
            FunctionLines {
                source: name,
                return_line,
                statements: statement_lines(&mut parser.identifiers, parser.lines, parser.position),
                first: 0,
                last: 0,
                captures: parser.empty_names.unwrap_or_default(),
            },
            parser.identifiers,
        ),
        parser.deep,
        #[cfg(feature = "c-host")]
        parser.functions,
        #[cfg(not(feature = "c-host"))]
        0,
    ))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Attribute {
    Mutable,
    Const,
    Close,
}

#[derive(Clone, PartialEq, Eq)]
enum LocalKind {
    Mutable,
    ReadOnly,
    Vararg,
    // The reference compiler can elide the final constant in a declaration.
    Foldable,
    Int(i64),
    Float(u64),
    Bool(bool),
    Nil,
    Text(Rc<Vec<u8>>),
}

fn integer_key(value: i64) -> Option<u8> {
    u8::try_from(value).ok()
}

fn key_falls_through(conjunction: bool, truth: Option<bool>) -> bool {
    match truth {
        Some(value) => value == conjunction,
        None => false,
    }
}

impl Expr {
    // Parentheses preserve a literal's constant identity. Callers that
    // require a bare upvalue or a multiple-result expression must still
    // inspect the original receiver or expression.
    pub(crate) fn unparen(&self) -> &Self {
        let mut expr = self;
        while let Self::Paren(inner) = expr {
            expr = inner;
        }
        expr
    }

    // A literal left operand can let the parser reach the right one
    // without any jump. Only then is the latter still a literal key or
    // a reusable local. A short circuit to the left needs a register.
    pub(crate) fn fallthrough_operand(&self) -> &Self {
        let mut key = self.unparen();
        loop {
            match key {
                Self::Binary(op @ ("and" | "or"), lhs, rhs, _)
                    if key_falls_through(*op == "and", lhs.key_truth()) =>
                {
                    key = rhs.unparen();
                }
                Self::Chain(first, steps) if !steps.is_empty() => {
                    let mut lhs = first.as_ref();
                    for (op, rhs) in steps {
                        if !matches!(*op, "and" | "or")
                            || !key_falls_through(*op == "and", lhs.key_truth())
                        {
                            return key;
                        }
                        lhs = rhs;
                    }
                    key = lhs.unparen();
                }
                _ => return key,
            }
        }
    }

    // Lua uses an immediate integer key after constant folding. Float
    // constants keep their own slot even if their value is integral.
    pub(crate) fn immediate_key(&self) -> Option<u8> {
        match self.numeric_constant()? {
            crate::Value::Int(i) => integer_key(i),
            _ => None,
        }
    }

    // These keys can be loaded after a captured receiver. An evaluated
    // call result instead occupies its register before GETUPVAL.
    pub(crate) fn deferred_key(&self) -> bool {
        matches!(
            self,
            Self::Nil
                | Self::Bool(_)
                | Self::Int(_)
                | Self::Float(_)
                | Self::Bytes(_)
                | Self::Var(_)
        ) || self.numeric_constant().is_some()
    }

    fn key_truth(&self) -> Option<bool> {
        match self.fallthrough_operand() {
            Self::Nil => Some(false),
            Self::Bool(value) => Some(*value),
            Self::Bytes(_) => Some(true),
            Self::Unary("not", inner) => Some(!inner.key_truth()?),
            expr => expr.numeric_constant().map(|_| true),
        }
    }

    // lcode.c constfolding: use the VM's integer wrapping and float rules,
    // but leave exceptional operations, zero divisors, NaN and signed floating
    // zero for the VM. Never evaluate a string coercion or a metamethod here.
    pub(crate) fn numeric_constant(&self) -> Option<crate::Value> {
        use crate::Value::{Float, Int};
        let result = match self {
            Self::Int(i) => return Some(Int(*i)),
            Self::Float(n) => return Some(Float(*n)),
            Self::Paren(inner) => return inner.numeric_constant(),
            Self::Unary(op @ ("-" | "~"), value) => {
                crate::ops::unary(op, value.numeric_constant()?).ok()?
            }
            Self::Binary(op, left, right, _) => {
                return Self::fold_step(op, left.numeric_constant()?, right);
            }
            Self::Chain(first, steps) => {
                let mut value = first.numeric_constant()?;
                for (op, right) in steps {
                    value = Self::fold_step(op, value, right)?;
                }
                return Some(value);
            }
            _ => return None,
        };
        Self::fold_result(result)
    }

    fn fold_step(op: &str, lhs: crate::Value, right: &Expr) -> Option<crate::Value> {
        use crate::Value::{Float, Int};
        if !matches!(
            op,
            "+" | "-" | "*" | "/" | "//" | "%" | "^" | "&" | "|" | "~" | "<<" | ">>"
        ) {
            return None;
        }
        let rhs = right.numeric_constant()?;
        if matches!(op, "/" | "//" | "%") && matches!(rhs, Int(0) | Float(0.0)) {
            return None;
        }
        Self::fold_result(crate::ops::binary(op, lhs, rhs).ok()?)
    }

    fn fold_result(result: crate::Value) -> Option<crate::Value> {
        use crate::Value::{Float, Int};
        match result {
            Int(_) => Some(result),
            Float(n) if n != 0.0 && !n.is_nan() => Some(result),
            _ => None,
        }
    }
}

enum Binding {
    Local(String, LocalKind),
    Global(String, bool),
    Wildcard(bool),
}

// This is a necessary frame bound for a direct call. Nested expressions
// may require more temporary registers during lowering.
pub(crate) fn registers_fit(limit: usize, hidden: usize, slots: usize, locals: usize) -> bool {
    let Some(free) = limit.checked_sub(hidden) else {
        return false;
    };
    let Some(remaining) = free.checked_sub(slots) else {
        return false;
    };
    locals <= remaining
}

fn live_registers(live: &[Binding]) -> usize {
    let mut used = 0usize;
    let mut i = 0usize;
    while i < live.len() {
        if matches!(
            &live[i],
            Binding::Local(
                _,
                LocalKind::Mutable | LocalKind::ReadOnly | LocalKind::Vararg
            )
        ) {
            used += 1;
        }
        i += 1;
    }
    used
}

fn binding_space(limit: usize, hidden: usize, slots: usize, live: &[Binding]) -> bool {
    if registers_fit(limit, hidden, slots, live.len()) {
        return true;
    }
    registers_fit(limit, hidden, slots, live_registers(live))
}

fn constructor_room(base: usize, hidden: usize, live: &[Binding]) -> Option<usize> {
    let free = 255usize.checked_sub(base)?;
    let available = free.checked_sub(hidden)?;
    available.checked_sub(live_registers(live))
}

// Lua 5.5 maxtostore chooses a SETLIST batch using the registers
// remaining after allocating the constructor itself.
pub(crate) fn constructor_batch(free: usize) -> usize {
    if free >= 160 {
        free / 5
    } else if free >= 80 {
        10
    } else {
        1
    }
}

fn list_field(free: usize, batch: usize, pending: usize) -> Option<usize> {
    if pending >= free {
        return None;
    }
    if pending + 1 == batch {
        Some(0)
    } else {
        Some(pending + 1)
    }
}

// The implicit environment and low lexical slots need no allocation.
// Large binding numbers can be sparse across multiple outer functions.
// Collection order is immaterial: the names are sorted before publication.
#[derive(Default)]
struct Captures {
    low: u64,
    high: std::collections::BTreeSet<usize>,
}

fn low_capture(bits: u64, id: usize) -> Option<u64> {
    if id < u64::BITS as usize {
        Some(bits | (1u64 << id))
    } else {
        None
    }
}

fn pop_capture(bits: &mut u64) -> Option<usize> {
    if *bits == 0 {
        return None;
    }
    let id = bits.trailing_zeros() as usize;
    *bits &= *bits - 1;
    Some(id)
}

impl Captures {
    fn insert(&mut self, id: usize) -> bool {
        if let Some(bits) = low_capture(self.low, id) {
            let added = self.low != bits;
            self.low = bits;
            added
        } else {
            self.high.insert(id)
        }
    }

    fn len(&self) -> usize {
        self.low.count_ones() as usize + self.high.len()
    }

    fn indices(self) -> impl Iterator<Item = usize> {
        let mut low = self.low;
        std::iter::from_fn(move || pop_capture(&mut low)).chain(self.high)
    }
}

#[cfg(kani)]
#[kani::proof]
fn inline_capture_changes_one_bit_and_pops_the_lowest() {
    let bits = kani::any::<u64>();
    let id = kani::any::<usize>();
    let probe = kani::any::<usize>();
    kani::assume(probe < 64);
    if let Some(next) = low_capture(bits, id) {
        assert!(id < 64);
        assert_eq!(
            next >> probe & 1 != 0,
            id == probe || bits >> probe & 1 != 0
        );
        assert_eq!(next != bits, bits >> id & 1 == 0);
    } else {
        assert!(id >= 64);
    }
    let mut rest = bits;
    if let Some(first) = pop_capture(&mut rest) {
        assert!(first < 64);
        assert_eq!(bits >> first & 1, 1);
        assert_eq!(rest, bits ^ (1u64 << first));
        if probe < first {
            assert_eq!(bits >> probe & 1, 0);
        }
    } else {
        assert_eq!(bits, 0);
    }
}

#[derive(Default)]
struct FunctionScope {
    base: usize,
    hidden_registers: usize,
    first: u32,
    // The main _ENV is implicit and has capture number zero. Explicit
    // bindings use one-based numbers so shadowing retains slot identity.
    captured: Captures,
}

fn capture_start(scopes: &[FunctionScope], index: usize) -> usize {
    let mut n = scopes.len();
    while n > 0 && index < scopes[n - 1].base {
        n -= 1;
    }
    n
}

fn capture_route(scopes: &[FunctionScope], binding: Option<usize>) -> (usize, usize) {
    match binding {
        Some(index) => (capture_start(scopes, index), index + 1),
        None => (0, 0),
    }
}

// Sibling functions reuse one scope without a heap allocation. Nested
// definitions promote the outer scope with its pending captures intact,
// retaining the vector for subsequent siblings. Capture routing always
// sees a contiguous slice in lexical order.
enum FunctionScopes {
    Inline(Option<FunctionScope>),
    Nested(Vec<FunctionScope>),
}

impl Default for FunctionScopes {
    fn default() -> Self {
        Self::Inline(None)
    }
}

impl std::ops::Deref for FunctionScopes {
    type Target = [FunctionScope];

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Inline(scope) => scope.as_slice(),
            Self::Nested(scopes) => scopes,
        }
    }
}

impl std::ops::DerefMut for FunctionScopes {
    fn deref_mut(&mut self) -> &mut Self::Target {
        match self {
            Self::Inline(scope) => scope.as_mut_slice(),
            Self::Nested(scopes) => scopes,
        }
    }
}

impl FunctionScopes {
    fn push(&mut self, scope: FunctionScope) {
        match self {
            Self::Inline(first) => {
                if let Some(outer) = first.take() {
                    let mut scopes = Vec::new();
                    scopes.extend([outer, scope]);
                    *self = Self::Nested(scopes);
                } else {
                    *first = Some(scope);
                }
            }
            Self::Nested(scopes) => scopes.push(scope),
        }
    }

    fn pop(&mut self) -> Option<FunctionScope> {
        match self {
            Self::Inline(scope) => scope.take(),
            Self::Nested(scopes) => scopes.pop(),
        }
    }
}

// Keep short source chunks out of the hash table. Promote all prior
// entries together so nested prototypes always reuse the same Rc.
#[derive(Default)]
struct LiteralPool {
    inline: [Option<Rc<Vec<u8>>>; 4],
    index: Option<HashSet<Rc<Vec<u8>>>>,
}

impl LiteralPool {
    fn intern(&mut self, bytes: Vec<u8>) -> Rc<Vec<u8>> {
        if self.index.is_none() {
            for slot in &mut self.inline {
                let Some(existing) = slot else {
                    let value = Rc::new(bytes);
                    *slot = Some(value.clone());
                    return value;
                };
                if existing.as_slice() == bytes.as_slice() {
                    return existing.clone();
                }
            }
        }
        self.indexed(bytes)
    }

    // Keep hashing and promotion off the first few literal reads.
    #[inline(never)]
    fn indexed(&mut self, bytes: Vec<u8>) -> Rc<Vec<u8>> {
        let index = self.index.get_or_insert_with(|| {
            let mut set = HashSet::with_capacity(self.inline.len() + 1);
            set.extend(self.inline.iter_mut().filter_map(Option::take));
            set
        });
        if let Some(existing) = index.get(&bytes) {
            return existing.clone();
        }
        let value = Rc::new(bytes);
        index.insert(value.clone());
        value
    }
}

// Function-local labels are visible to nested blocks, but only the
// declaring block can resolve jumps to them. Each active statements()
// has a distinct nesting level until it removes its labels at exit.
struct VisibleLabel {
    line: u32,
    level: usize,
    index: usize,
    depth: usize,
}

struct ReaderTokens<'a> {
    scanner: crate::lexer::Scanner<crate::lexer::Stream<'a>>,
    current: Token,
    lookahead: Option<Token>,
    lines: Vec<u32>,
    error: Option<String>,
    reserve_global: bool,
}

impl ReaderTokens<'_> {
    fn read(&mut self, depth: usize) -> Token {
        if self.error.is_some() {
            return Token::Eof;
        }
        match self.scanner.read(depth) {
            Ok((token, line)) => {
                self.lines.push(line);
                if self.reserve_global && matches!(&token, Token::Name(word) if word == "global") {
                    Token::Sym("global")
                } else {
                    token
                }
            }
            Err(error) => {
                self.lines.push(self.lines.last().copied().unwrap_or(1));
                self.error = Some(error);
                Token::Eof
            }
        }
    }
}

struct Parser<'a, const STREAM: bool> {
    #[cfg(feature = "c-host")]
    functions: usize,
    limit: usize,
    deep: bool,
    main_scope: FunctionScope,
    scopes: FunctionScopes,
    input: &'a [u8],
    source: Option<Rc<Vec<u8>>>,
    token_lines: &'a [u32],
    lines: Vec<u32>,
    tokens: std::vec::IntoIter<Token>,
    reader: Option<ReaderTokens<'a>>,
    position: usize,
    nesting: usize,
    loops: usize,
    vararg: bool,
    expression_slots: usize,
    parser_depth: Option<usize>,
    bindings: Vec<Binding>,
    labels: Option<HashMap<String, VisibleLabel>>,
    empty_names: Option<Rc<Vec<String>>>,
    environment_names: Option<Rc<Vec<String>>>,
    literals: LiteralPool,
    identifiers: Identifiers,
    pending: Vec<(String, usize, u32)>,
}

fn binding_power(op: &str) -> Option<(u8, u8)> {
    Some(match op {
        "or" => (1, 1),
        "and" => (2, 2),
        "<" | ">" | "<=" | ">=" | "~=" | "==" => (3, 3),
        "|" => (4, 4),
        "~" => (5, 5),
        "&" => (6, 6),
        "<<" | ">>" => (7, 7),
        ".." => (9, 8),
        "+" | "-" => (10, 10),
        "*" | "/" | "//" | "%" => (11, 11),
        "^" => (14, 13),
        _ => return None,
    })
}

// Each increment would check luaE_incCstack. An iterative batch must
// stop at the first threshold, even if it would cross both thresholds.
fn parser_advance(depth: usize, extra: usize) -> Option<usize> {
    let limit = if depth < 200 { 200 } else { 220 };
    let next = depth.checked_add(extra)?;
    if next < limit { Some(next) } else { None }
}

impl<const STREAM: bool> Parser<'_, STREAM> {
    fn parser_enter(&mut self, extra: usize) -> Parsed<Option<usize>> {
        let saved = self.parser_depth;
        if let Some(depth) = saved {
            let Some(next) = parser_advance(depth, extra) else {
                return Err(if depth < 200 {
                    "C stack overflow".into()
                } else {
                    "error in error handling".into()
                });
            };
            self.parser_depth = Some(next);
        }
        Ok(saved)
    }

    // Globals and folded constants are lexical bindings without registers.
    // Only count them individually when the conservative bound fails.
    fn has_registers(&self, limit: usize, slots: usize) -> bool {
        let scope = self.scopes.last().unwrap_or(&self.main_scope);
        let live = &self.bindings[scope.base..];
        binding_space(limit, scope.hidden_registers, slots, live)
    }

    fn check_locals(&self, extra: usize, position: usize) -> Parsed<()> {
        if self.has_registers(200, extra) {
            return Ok(());
        }
        Err(self.limit_error(position, "local variables", 200))
    }

    #[cold]
    fn limit_error(&self, position: usize, kind: &str, limit: usize) -> String {
        let scope = match self.scopes.last() {
            Some(function) => format!("function at line {}", function.first),
            None => "main function".to_owned(),
        };
        self.error_at(
            position,
            &format!("too many {kind} (limit is {limit}) in {scope}"),
        )
    }

    // Every intervening function captures the same outer binding. No
    // bookkeeping is needed for the main chunk itself.
    fn check_capture(&mut self, name: &str) -> Parsed<()> {
        if self.scopes.is_empty() {
            return Ok(());
        }
        let binding = self
            .bindings
            .iter()
            .rposition(|b| matches!(b, Binding::Local(n,_) if n==name));
        if binding.is_none() && name != "_ENV" {
            return Ok(());
        }
        let (start, capture) = capture_route(&self.scopes, binding);
        for scope in self.scopes[start..].iter_mut().rev() {
            if scope.captured.insert(capture) && scope.captured.len() > 255 {
                let first = scope.first;
                return Err(self.error(&format!(
                    "too many upvalues (limit is 255) in function at line {first}"
                )));
            }
        }
        Ok(())
    }

    // A chunk and its nested prototypes share the lexical string table.
    // Separately compiled chunks and runtime concatenations stay independent.
    fn literal(&mut self, bytes: Vec<u8>) -> Expr {
        Expr::Bytes(self.literals.intern(bytes))
    }

    fn token_lines(&self) -> &[u32] {
        if STREAM {
            &self.reader.as_ref().unwrap().lines
        } else {
            self.token_lines
        }
    }

    fn input(&self) -> &[u8] {
        if STREAM {
            self.reader.as_ref().unwrap().scanner.source()
        } else {
            self.input
        }
    }

    fn peek(&self) -> &Token {
        if STREAM {
            &self.reader.as_ref().unwrap().current
        } else {
            self.tokens.as_slice().first().unwrap_or(&Token::Eof)
        }
    }

    fn lookahead(&mut self) -> &Token {
        if STREAM {
            let reader = self.reader.as_mut().unwrap();
            if reader.lookahead.is_none() {
                reader.lookahead = Some(reader.read(self.parser_depth.unwrap_or(0)));
            }
            reader.lookahead.as_ref().unwrap()
        } else {
            self.tokens.as_slice().get(1).unwrap_or(&Token::Eof)
        }
    }

    fn advance_reader(&mut self) -> Token {
        let reader = self.reader.as_mut().unwrap();
        let next = reader
            .lookahead
            .take()
            .unwrap_or_else(|| reader.read(self.parser_depth.unwrap_or(0)));
        std::mem::replace(&mut reader.current, next)
    }

    fn take(&mut self) -> Token {
        self.position += 1;
        if STREAM {
            self.advance_reader()
        } else {
            self.tokens.next().unwrap_or(Token::Eof)
        }
    }

    fn eat(&mut self, symbol: &'static str) -> bool {
        if matches!(self.peek(), Token::Sym(found) if *found == symbol) {
            self.take();
            true
        } else {
            false
        }
    }

    fn error(&self, message: &str) -> String {
        self.error_at(self.position, message)
    }

    #[cold]
    fn error_at(&self, position: usize, message: &str) -> String {
        let (token, line) = crate::lexer::token_at(self.input(), position)
            .unwrap_or_else(|| ("<eof>".to_owned(), 1));
        Self::diagnostic(line, message, &token)
    }

    fn diagnostic(line: usize, message: &str, token: &str) -> String {
        if token.is_empty() {
            format!("chunk:{line}: {message}")
        } else {
            format!("chunk:{line}: {message} near {token}")
        }
    }

    // luaK_semerror uses the end of the most recently consumed token
    // and omits the lookahead. A multiline string can span several lines.
    #[cold]
    fn semantic_error(&self, message: &str) -> String {
        let line = crate::lexer::token_at(self.input(), self.position.saturating_sub(1))
            .map_or(1, |(_, line)| line);
        format!("chunk:{line}: {message}")
    }

    fn expect(&mut self, symbol: &'static str) -> Parsed<()> {
        if self.eat(symbol) {
            Ok(())
        } else {
            Err(self.missing_symbol(symbol, None))
        }
    }

    fn close(&mut self, symbol: &'static str, opener: &'static str, line: u32) -> Parsed<()> {
        if self.eat(symbol) {
            Ok(())
        } else {
            Err(self.missing_symbol(symbol, Some((opener, line))))
        }
    }

    #[cold]
    fn missing_symbol(&self, symbol: &str, opening: Option<(&str, u32)>) -> String {
        let (token, line) = crate::lexer::token_at(self.input(), self.position)
            .unwrap_or_else(|| ("<eof>".to_owned(), 1));
        let mut message = format!("'{symbol}' expected");
        if let Some((opener, first)) = opening
            && line != first as usize
        {
            message.push_str(&format!(" (to close '{opener}' at line {first})"));
        }
        Self::diagnostic(line, &message, &token)
    }

    fn name(&mut self) -> Parsed<String> {
        if !matches!(self.peek(), Token::Name(_)) {
            return Err(self.error("<name> expected"));
        }
        match self.take() {
            Token::Name(s) => {
                if s.len() > crate::chunk::MAX_SHORT_STRING {
                    let owner = self.literals.intern(s.as_bytes().to_vec());
                    Rc::make_mut(self.identifiers.get_or_insert_with(Rc::default)).insert(owner);
                }
                Ok(s)
            }
            _ => unreachable!("name token"),
        }
    }

    // Bound parser recursion and left-associated expression chains separately.
    fn enter(&mut self) -> Parsed<()> {
        if self.nesting >= self.limit {
            return Err(self.error("syntax nesting limit overflow"));
        }
        self.nesting += 1;
        self.deep |= self.nesting > 48;
        Ok(())
    }

    fn at_end(&self) -> bool {
        matches!(
            self.peek(),
            Token::Eof | Token::Sym("end" | "else" | "elseif" | "until")
        )
    }

    fn block(&mut self) -> Parsed<Block> {
        let saved = self.bindings.len();
        let (body, violation) = self.statements()?;
        self.bindings.truncate(saved);
        self.check_scope(violation)?;
        Ok(body)
    }

    // A function scope ends after 'end', and a repeat scope after the
    // condition. Delay only the semantic diagnostic until that boundary.
    fn check_scope(&self, violation: Option<String>) -> Parsed<()> {
        if let Some(message) = violation {
            return Err(self.semantic_error(&message));
        }
        Ok(())
    }

    fn check_jumps(&self) -> Parsed<()> {
        if let Some((name, _, line)) = self.pending.first() {
            return Err(self.semantic_error(&format!(
                "no visible label '{name}' for <goto> at line {line}"
            )));
        }
        Ok(())
    }

    fn statements(&mut self) -> Parsed<(Block, Option<String>)> {
        let base = self.bindings.len();
        let first_jump = self.pending.len();
        let mut labeled = false;
        self.enter()?;
        let depth = self.parser_enter(1)?;
        let mut body = Vec::new();
        while !self.at_end() {
            if self.eat(";") {
                continue;
            }
            let line_index = self.lines.len();
            let first_token = self.position;
            self.lines.push(self.token_lines()[self.position]);
            match self.peek() {
                Token::Sym("::") => {
                    self.take();
                    self.label_run(&mut body, line_index)?;
                    labeled = true;
                    continue;
                }
                Token::Sym("goto") => {
                    self.take();
                    let name = self.name()?;
                    self.pending.push((
                        name.clone(),
                        self.bindings.len(),
                        self.token_lines()[first_token],
                    ));
                    body.push(Stmt::Goto(name));
                    continue;
                }
                Token::Sym("return") => {
                    self.take();
                    let values = if self.at_end() || self.peek() == &Token::Sym(";") {
                        Vec::new()
                    } else {
                        self.register_exprs(0, None)?
                    };
                    // A fixed RETURN encodes count+1 in an eight-bit operand.
                    // An open final call or vararg uses zero instead.
                    if values.len() == 255
                        && !matches!(
                            values.last(),
                            Some(Expr::Call(..) | Expr::Method(..) | Expr::Vararg)
                        )
                    {
                        return Err(self.limit_error(self.position, "returns", 255));
                    }
                    // A return always ends this block. Avoid reserving a
                    // second half of unused statement slots on growth.
                    body.reserve_exact(1);
                    body.push(Stmt::Return(values));
                    self.eat(";");
                    break;
                }
                _ => {}
            }
            let stmt = self.statement()?;
            match &stmt {
                Stmt::Assign(targets, values) => {
                    if let Some(Expr::Binary(.., Some((operator, _)))) = values.first() {
                        self.lines[line_index] = *operator;
                    } else if matches!(values.first(), Some(Expr::Unary(..)))
                        && matches!(targets.as_slice(), [Expr::Var(_)])
                    {
                        self.lines[line_index] = self.token_lines()[first_token + 2];
                    }
                }
                Stmt::ForIn(names, ..) => {
                    let first_expr = first_token + 2 * names.len() + 1;
                    self.lines[line_index] = self.token_lines()[first_expr];
                }
                Stmt::Local(_, values) if matches!(values.first(), Some(Expr::Function(..))) => {
                    self.lines[line_index] = self.token_lines()[self.position - 1];
                }
                Stmt::Repeat(..) | Stmt::LocalFunction(..) => {
                    self.lines[line_index] = self.token_lines()[self.position - 1];
                }
                Stmt::While(..) | Stmt::If(..) => {
                    self.lines[line_index] = self.token_lines()[first_token + 1];
                }
                _ => {}
            }
            // Stmt includes the full operands of a numeric loop.
            // At a block boundary we know exactly how many slots we
            // need, even for a single statement in a nested function.
            if body.len() == body.capacity() && self.at_end() {
                body.reserve_exact(1);
            }
            body.push(stmt);
        }
        let violation = if labeled {
            self.finish_labels(&body, base, first_jump)
        } else {
            // No declarations can consume a jump here. Propagate only
            // jumps introduced by this block, without splitting the vector.
            for (_, depth, _) in &mut self.pending[first_jump..] {
                *depth = base;
            }
            None
        };
        self.nesting -= 1;
        self.parser_depth = depth;
        Ok((body, violation))
    }

    #[cold]
    fn label_run(&mut self, body: &mut Block, line_index: usize) -> Parsed<()> {
        let start = body.len();
        let depth = self.parser_depth;
        loop {
            let name = self.name()?;
            self.expect("::")?;
            body.push(Stmt::Label(name));
            if !matches!(self.peek(), Token::Sym(";" | "::")) {
                break;
            }
            // Lua parses these no-ops in statements nested in the label.
            self.parser_enter(1)?;
            while self.eat(";") {}
            if !self.eat("::") {
                break;
            }
            self.lines.push(self.token_lines()[self.position - 1]);
        }
        self.parser_depth = depth;
        // Lua installs consecutive labels in reverse order after
        // consuming the whole run of no-op statements.
        for (offset, statement) in body[start..].iter().enumerate().rev() {
            let Stmt::Label(name) = statement else {
                unreachable!()
            };
            let label = VisibleLabel {
                line: self.lines[line_index + offset],
                level: self.nesting,
                index: start + offset,
                depth: self.bindings.len(),
            };
            if let Some(old) = self
                .labels
                .get_or_insert_with(HashMap::new)
                .insert(name.clone(), label)
            {
                return Err(self.semantic_error(&format!(
                    "label '{name}' already defined on line {}",
                    old.line
                )));
            }
        }
        Ok(())
    }

    #[cold]
    fn finish_labels(&mut self, body: &Block, base: usize, first_jump: usize) -> Option<String> {
        // Resolve in the innermost block first. A jump leaving this block
        // cannot use its locals to enter a new scope in the outer block.
        if self.pending.len() > first_jump {
            let last = if self.peek() == &Token::Sym("until") {
                Some(body.len())
            } else {
                body.iter().rposition(|s| !matches!(s, Stmt::Label(_)))
            };
            let labels = self.labels.as_ref().expect("block has labels");
            for (name, depth, line) in self.pending.split_off(first_jump) {
                if let Some(label) = labels
                    .get(&name)
                    .filter(|label| label.level == self.nesting)
                {
                    if label.depth > depth && last.is_some_and(|end| label.index < end) {
                        let local = match &self.bindings[depth] {
                            Binding::Local(n, _) | Binding::Global(n, _) => n.as_str(),
                            Binding::Wildcard(_) => "*",
                        };
                        return Some(format!(
                            "<goto {name}> at line {line} jumps into the scope of '{local}'"
                        ));
                    }
                } else {
                    self.pending.push((name, base, line));
                }
            }
        }
        if let Some(visible) = self.labels.as_mut() {
            for stmt in body {
                if let Stmt::Label(name) = stmt {
                    visible.remove(name);
                }
            }
        }
        None
    }

    fn loop_body(&mut self, opener: &'static str, line: u32) -> Parsed<Block> {
        self.loops += 1;
        let body = self.block()?;
        self.loops -= 1;
        self.close("end", opener, line)?;
        Ok(body)
    }

    fn attribute(&mut self, default: Attribute) -> Parsed<Attribute> {
        if !self.eat("<") {
            return Ok(default);
        }
        let attr = self.name()?;
        self.expect(">")?;
        match attr.as_str() {
            "const" => Ok(Attribute::Const),
            "close" => Ok(Attribute::Close),
            _ => Err(self.semantic_error(&format!("unknown attribute '{attr}'"))),
        }
    }

    fn global_attribute(&mut self, default: Attribute) -> Parsed<Attribute> {
        match self.attribute(default)? {
            Attribute::Close => Err(self.semantic_error("global variables cannot be to-be-closed")),
            attr => Ok(attr),
        }
    }

    fn resolve(&self, name: &str) -> Parsed<(bool, LocalKind)> {
        let global = |ro| {
            (
                true,
                if ro {
                    LocalKind::ReadOnly
                } else {
                    LocalKind::Mutable
                },
            )
        };
        let mut wildcard = None;
        let mut strict = false;
        for binding in self.bindings.iter().rev() {
            match binding {
                Binding::Local(n, kind) if n == name => {
                    return Ok((false, kind.clone()));
                }
                Binding::Global(n, ro) if n == name => return Ok(global(*ro)),
                Binding::Global(..) => strict = true,
                Binding::Wildcard(ro) if wildcard.is_none() => wildcard = Some(*ro),
                _ => {}
            }
        }
        // The implicit main binding predates every declaration. An
        // explicit local or global _ENV above always takes precedence.
        if name == "_ENV" {
            return Ok((false, LocalKind::Mutable));
        }
        if strict && wildcard.is_none() {
            return Err(self.semantic_error(&format!("variable '{name}' not declared")));
        }
        Ok(global(wildcard.unwrap_or(false)))
    }

    // Identify a named vararg before lowering implicit environment
    // accesses. An inner binding may shadow it in any lexical block.
    fn check_environment(&self, name: &str) -> Parsed<bool> {
        let (global, kind) = self.resolve("_ENV")?;
        if global {
            return Err(
                self.semantic_error(&format!("_ENV is global when accessing variable '{name}'"))
            );
        }
        Ok(kind == LocalKind::Vararg)
    }

    fn variable(&mut self, assignment: bool, function: bool) -> Parsed<Expr> {
        let name = self.name()?;
        // Before any declaration there is only the implicit _ENV.
        // A named global and _ENV itself capture the same outer cell.
        if self.bindings.is_empty() {
            self.check_capture("_ENV")?;
            return Ok(Expr::Var(name));
        }
        let (global, kind) = self.resolve(&name)?;
        let vararg_env = global && self.check_environment(&name)?;
        let direct = if function {
            self.peek() == &Token::Sym("(")
        } else {
            matches!(self.peek(), Token::Sym("=" | ","))
        };
        if assignment && direct && kind != LocalKind::Mutable {
            return Err(
                self.semantic_error(&format!("attempt to assign to const variable '{name}'"))
            );
        }
        match kind {
            LocalKind::Nil => return Ok(Expr::Nil),
            LocalKind::Bool(b) => return Ok(Expr::Bool(b)),
            LocalKind::Text(s) => return Ok(Expr::Bytes(s)),
            LocalKind::Int(i) => return Ok(Expr::Int(i)),
            LocalKind::Float(bits) => return Ok(Expr::Float(f64::from_bits(bits))),
            _ => self.check_capture(if global { "_ENV" } else { &name })?,
        }
        // Make the receiver explicit for both vararg analysis and
        // globals that shadow an active local of the same name.
        if vararg_env
            || (global
                && self
                    .bindings
                    .iter()
                    .any(|b| matches!(b, Binding::Local(n, _) if n == &name)))
        {
            return Ok(Expr::Index(
                Box::new(Expr::Var("_ENV".into())),
                Box::new(self.literal(name.into_bytes())),
            ));
        }
        Ok(Expr::Var(name))
    }

    fn global(&mut self) -> Parsed<Stmt> {
        if self.eat("function") {
            let name = self.name()?;
            let line = self.token_lines()[self.position];
            self.bindings.push(Binding::Global(name.clone(), false));
            self.check_environment(&name)?;
            self.check_capture("_ENV")?;
            return Ok(Stmt::Global(vec![name], vec![self.function(false, line)?]));
        }
        let default = self.global_attribute(Attribute::Mutable)?;
        if self.eat("*") {
            self.bindings
                .push(Binding::Wildcard(default == Attribute::Const));
            return Ok(Stmt::Do(Vec::new()));
        }
        let mut names = Vec::new();
        // Keep the final binding outside the prefix vector. A single
        // declaration needs no temporary binding allocation, and none
        // of these names is visible in its own initializer.
        let mut prefix = Vec::new();
        let last = loop {
            let name = self.name()?;
            let constant = self.global_attribute(default)? == Attribute::Const;
            let binding = Binding::Global(name.clone(), constant);
            names.push(name);
            if !self.eat(",") {
                break binding;
            }
            prefix.push(binding);
        };
        // A declaration's initializer is in the outer lexical scope.
        let stmt = if self.eat("=") {
            self.check_environment(&names[0])?;
            self.check_capture("_ENV")?;
            let depth = self.parser_enter(names.len())?;
            let values = self.register_exprs(0, None)?;
            self.parser_depth = depth;
            Stmt::Global(names, values)
        } else {
            Stmt::Do(Vec::new())
        };
        self.bindings.extend(prefix);
        self.bindings.push(last);
        Ok(stmt)
    }

    fn for_body(&mut self, names: &[String], hidden: usize, line: u32) -> Parsed<Block> {
        // Lua activates the control registers before consuming 'do' and
        // activates the visible loop variables at the first body token.
        self.check_locals(hidden, self.position)?;
        self.expect("do")?;
        self.check_locals(hidden + names.len(), self.position)?;
        let saved = self.bindings.len();
        for (i, name) in names.iter().enumerate() {
            let kind = if i == 0 {
                LocalKind::ReadOnly
            } else {
                LocalKind::Mutable
            };
            self.bindings.push(Binding::Local(name.clone(), kind));
        }
        let first_jump = self.pending.len();
        self.scopes
            .last_mut()
            .unwrap_or(&mut self.main_scope)
            .hidden_registers += hidden;
        let body = self.loop_body("for", line)?;
        self.scopes
            .last_mut()
            .unwrap_or(&mut self.main_scope)
            .hidden_registers -= hidden;
        for (_, depth, _) in &mut self.pending[first_jump..] {
            *depth = saved;
        }
        self.bindings.truncate(saved);
        Ok(body)
    }

    // Classify the current token once. A name normally begins a
    // call or assignment, except for Lua 5.5's contextual "global".
    fn statement(&mut self) -> Parsed<Stmt> {
        let line = self.token_lines()[self.position];
        match self.peek() {
            Token::Sym("break") => {
                if self.loops == 0 {
                    return Err(self.error("break outside loop"));
                }
                self.take();
                Ok(Stmt::Break)
            }
            Token::Sym("do") => {
                self.take();
                self.do_statement(line)
            }
            Token::Sym("if") => {
                self.take();
                self.if_statement(line)
            }
            Token::Sym("while") => {
                self.take();
                self.while_statement(line)
            }
            Token::Sym("repeat") => {
                self.take();
                self.repeat_statement(line)
            }
            Token::Sym("for") => {
                self.take();
                self.for_statement(line)
            }
            Token::Sym("local") => {
                self.take();
                self.local_statement()
            }
            Token::Sym("function") => {
                self.take();
                self.function_statement(line)
            }
            // The C test build reserves the keyword even without
            // the declaration lookahead used for ordinary identifiers.
            Token::Sym("global") => {
                self.take();
                self.global()
            }
            Token::Name(name) if name == "global" => {
                if matches!(
                    self.lookahead(),
                    Token::Name(_) | Token::Sym("<" | "*" | "function")
                ) {
                    self.take();
                    self.global()
                } else {
                    self.assignment_or_call()
                }
            }
            _ => self.assignment_or_call(),
        }
    }

    fn assignment_or_call(&mut self) -> Parsed<Stmt> {
        let next = self.prefix(true)?;
        if matches!(next, Expr::Call(..) | Expr::Method(..))
            && !matches!(self.peek(), Token::Sym("," | "="))
        {
            return Ok(Stmt::Call(next));
        }
        self.assignment(next)
    }

    // A call statement needs neither assignment target storage nor
    // the additional parser-depth checks for comma-separated lvalues.
    #[inline(never)]
    fn assignment(&mut self, mut next: Expr) -> Parsed<Stmt> {
        let mut targets = if matches!(self.peek(), Token::Sym("=")) {
            Vec::with_capacity(1)
        } else {
            Vec::new()
        };
        let depth = self.parser_depth;
        loop {
            if !matches!(next, Expr::Var(_) | Expr::Index(..)) {
                return Err(self.error("syntax error"));
            }
            if targets.len() >= 200 {
                return Err(self.error("C stack overflow"));
            }
            targets.push(next);
            if !self.eat(",") {
                break;
            }
            next = self.prefix(true)?;
            let _ = self.parser_enter(1)?;
        }
        if targets.len() == 1 && self.peek() != &Token::Sym("=") {
            return Err(self.error("syntax error"));
        }
        self.expect("=")?;
        let values = self.register_exprs(0, None)?;
        self.parser_depth = depth;
        Ok(Stmt::Assign(targets, values))
    }

    fn do_statement(&mut self, line: u32) -> Parsed<Stmt> {
        let body = self.block()?;
        self.close("end", "do", line)?;
        Ok(Stmt::Do(body))
    }

    #[inline(never)]
    fn if_statement(&mut self, line: u32) -> Parsed<Stmt> {
        let mut branches = Vec::new();
        loop {
            let cond = self.expr(0)?;
            self.expect("then")?;
            branches.push((cond, self.block()?));
            if !self.eat("elseif") {
                break;
            }
        }
        let otherwise = if self.eat("else") {
            self.block()?
        } else {
            Vec::new()
        };
        self.close("end", "if", line)?;
        Ok(Stmt::If(branches, otherwise))
    }

    fn while_statement(&mut self, line: u32) -> Parsed<Stmt> {
        let cond = self.expr(0)?;
        self.expect("do")?;
        Ok(Stmt::While(cond, self.loop_body("while", line)?))
    }

    #[inline(never)]
    fn repeat_statement(&mut self, line: u32) -> Parsed<Stmt> {
        let saved = self.bindings.len();
        self.loops += 1;
        let (body, violation) = self.statements()?;
        self.loops -= 1;
        self.close("until", "repeat", line)?;
        let condition = self.expr(0)?;
        self.check_scope(violation)?;
        self.bindings.truncate(saved);
        Ok(Stmt::Repeat(body, condition))
    }

    fn for_statement(&mut self, line: u32) -> Parsed<Stmt> {
        let first = self.name()?;
        if self.eat("=") {
            let from = self.expr(0)?;
            self.expect(",")?;
            // The initial value, then the limit, each remain live while
            // evaluating the next numeric control expression.
            let to = self.with_expression_slots(1, |p| p.expr(0))?;
            let step = if self.eat(",") {
                self.with_expression_slots(2, |p| p.expr(0))?
            } else {
                Expr::Int(1)
            };
            let body = self.for_body(std::slice::from_ref(&first), 2, line)?;
            return Ok(Stmt::For(first, from, to, Box::new(step), body));
        }
        if !matches!(self.peek(), Token::Sym("," | "in")) {
            return Err(self.error("'=' or 'in' expected"));
        }
        let names = self.names(first)?;
        self.expect("in")?;
        let values = self.register_exprs(0, None)?;
        let body = self.for_body(&names, 3, line)?;
        Ok(Stmt::ForIn(names, values, body))
    }

    #[inline(never)]
    fn local_statement(&mut self) -> Parsed<Stmt> {
        if self.eat("function") {
            let name = self.name()?;
            let line = self.token_lines()[self.position];
            self.check_locals(1, self.position)?;
            self.bindings
                .push(Binding::Local(name.clone(), LocalKind::Mutable));
            return Ok(Stmt::LocalFunction(name, self.function(false, line)?));
        }
        let default = self.attribute(Attribute::Mutable)?;
        let mut close = None;
        let mut names = Vec::new();
        // Keep the final binding outside the prefix vector. A single
        // declaration needs no temporary binding allocation, and none
        // of these names is visible in its own initializer.
        let mut prefix = Vec::new();
        let mut last = loop {
            let name = self.name()?;
            let attr = self.attribute(default)?;
            if attr == Attribute::Close && close.replace(names.len()).is_some() {
                return Err(self.semantic_error("multiple to-be-closed variables in local list"));
            }
            let kind = match attr {
                Attribute::Mutable => LocalKind::Mutable,
                Attribute::Const if self.peek() == &Token::Sym("=") => LocalKind::Foldable,
                _ => LocalKind::ReadOnly,
            };
            let binding = Binding::Local(name.clone(), kind);
            names.push(name);
            if !self.eat(",") {
                break binding;
            }
            prefix.push(binding);
        };
        let mut values = if self.eat("=") {
            // NEWTABLE is emitted before consuming the opening brace,
            // while '=' is still the last token. A scalar initializer
            // instead starts on its first expression line.
            let start = if self.peek() == &Token::Sym("{") {
                self.position - 1
            } else {
                self.position
            };
            if let Some(line) = self.token_lines().get(start).copied()
                && let Some(statement) = self.lines.last_mut()
            {
                *statement = line;
            }
            self.register_exprs(0, None)?
        } else {
            Vec::new()
        };
        // Only the final declaration can be a compile-time constant. Leave
        // _ENV materialized because global references implicitly capture it.
        if let Binding::Local(name, kind @ LocalKind::Foldable) = &mut last {
            *kind = if names.len() != values.len() || name == "_ENV" {
                LocalKind::ReadOnly
            } else {
                match values.last() {
                    Some(Expr::Nil) => LocalKind::Nil,
                    Some(Expr::Bool(b)) => LocalKind::Bool(*b),
                    Some(Expr::Bytes(s)) => LocalKind::Text(s.clone()),
                    Some(expr) => match expr.numeric_constant() {
                        Some(crate::Value::Int(i)) => LocalKind::Int(i),
                        Some(crate::Value::Float(n)) => LocalKind::Float(n.to_bits()),
                        _ => LocalKind::ReadOnly,
                    },
                    _ => LocalKind::ReadOnly,
                }
            };
            if *kind != LocalKind::ReadOnly {
                names.pop();
                values.pop();
            }
        }
        self.check_locals(names.len(), self.position)?;
        self.bindings.extend(prefix);
        self.bindings.push(last);
        Ok(match close {
            Some(index) => Stmt::CloseLocal(names, values, index),
            None => Stmt::Local(names, values),
        })
    }

    #[inline(never)]
    fn function_statement(&mut self, line: u32) -> Parsed<Stmt> {
        let mut target = self.variable(true, true)?;
        let saved = self.nesting;
        while self.eat(".") {
            self.enter()?;
            target = self.field(target)?;
        }
        self.nesting = saved;
        let method = self.eat(":");
        if method {
            target = self.field(target)?;
        }
        Ok(Stmt::Assign(
            vec![target],
            vec![self.function(method, line)?],
        ))
    }

    fn names(&mut self, first: String) -> Parsed<Vec<String>> {
        let mut names = vec![first];
        while self.eat(",") {
            names.push(self.name()?);
        }
        Ok(names)
    }

    // Share only the immutable lists of names. Actual upvalue slots
    // are resolved in the environment where each closure is created.
    fn capture_names(&mut self, captured: Captures) -> Rc<Vec<String>> {
        if captured.high.is_empty() {
            match captured.low {
                0 => return self.empty_names.get_or_insert_default().clone(),
                // Only bit zero denotes the implicit environment.
                1 => {
                    return self
                        .environment_names
                        .get_or_insert_with(|| Rc::new(vec!["_ENV".into()]))
                        .clone();
                }
                _ => {}
            }
        }
        let mut captures = Vec::with_capacity(captured.len());
        for capture in captured.indices() {
            if capture == 0 {
                captures.push("_ENV".into());
            } else if let Binding::Local(name, _) = &self.bindings[capture - 1] {
                captures.push(name.clone());
            }
        }
        captures.sort_unstable();
        Rc::new(captures)
    }

    fn function(&mut self, method: bool, first: u32) -> Parsed<Expr> {
        #[cfg(feature = "c-host")]
        {
            self.functions += 1;
        }
        self.expect("(")?;
        let mut params = Vec::new();
        let mut vararg = None;
        if method {
            params.push("self".to_owned());
        }
        if !self.eat(")") {
            loop {
                if self.eat("...") {
                    vararg = Some(if matches!(self.peek(), Token::Name(_)) {
                        self.name()?
                    } else {
                        String::new()
                    });
                    break;
                }
                if !matches!(self.peek(), Token::Name(_)) {
                    return Err(self.error("<name> or '...' expected"));
                }
                params.push(self.name()?);
                if !self.eat(",") {
                    break;
                }
            }
            self.expect(")")?;
        }
        let saved = self.bindings.len();
        self.scopes.push(FunctionScope {
            base: saved,
            hidden_registers: usize::from(vararg.as_deref() == Some("")),
            first,
            captured: Captures::default(),
        });
        self.check_locals(
            params.len() + usize::from(vararg.as_ref().is_some_and(|name| !name.is_empty())),
            self.position - 1,
        )?;
        self.bindings.extend(
            params
                .iter()
                .cloned()
                .map(|p| Binding::Local(p, LocalKind::Mutable)),
        );
        if let Some(name) = &vararg
            && !name.is_empty()
        {
            self.bindings
                .push(Binding::Local(name.clone(), LocalKind::Vararg));
        }
        let old = (self.loops, self.vararg, self.expression_slots);
        self.loops = 0;
        self.vararg = vararg.is_some();
        self.expression_slots = 0;
        let labels = self.labels.take();
        let pending = std::mem::take(&mut self.pending);
        let outer = std::mem::take(&mut self.lines);
        let start = self.position;
        let (body, violation) = self.statements()?;
        self.close("end", "function", first)?;
        self.check_scope(violation)?;
        let statements = statement_lines(
            &mut self.identifiers,
            std::mem::replace(&mut self.lines, outer),
            self.position - start,
        );
        self.check_jumps()?;
        let scope = self.scopes.pop().expect("function scope");
        let captures = self.capture_names(scope.captured);
        self.labels = labels;
        self.pending = pending;
        self.bindings.truncate(saved);
        (self.loops, self.vararg, self.expression_slots) = old;
        let last = self.token_lines()[self.position - 1];
        Ok(Expr::Function(
            params,
            vararg,
            body,
            FunctionLines {
                first,
                last,
                return_line: last,
                statements,
                captures,
                source: self.source.clone(),
            },
        ))
    }

    fn primary(&mut self) -> Parsed<Expr> {
        Ok(match self.peek() {
            Token::Name(_) | Token::Sym("(") => self.prefix(false)?,
            Token::Sym("...") if !self.vararg => {
                return Err(self.error("cannot use '...' outside a vararg function"));
            }
            Token::Int(_)
            | Token::Float(_)
            | Token::Bytes(_)
            | Token::Sym(
                "nil" | "true" | "false" | "..." | "function" | "{" | "not" | "#" | "-" | "~",
            ) => match self.take() {
                Token::Int(i) => Expr::Int(i),
                Token::Float(f) => Expr::Float(f),
                Token::Bytes(s) => self.literal(s),
                Token::Sym("nil") => Expr::Nil,
                Token::Sym("true") => Expr::Bool(true),
                Token::Sym("false") => Expr::Bool(false),
                Token::Sym("...") => Expr::Vararg,
                Token::Sym("function") => {
                    let closure = self.function(false, self.token_lines()[self.position])?;
                    if self.register_overflow(self.expression_slots + 1) {
                        return Err(self.limit_error(self.position, "registers", 255));
                    }
                    closure
                }
                Token::Sym("{") => self.table()?,
                Token::Sym(op @ ("not" | "#" | "-" | "~")) => {
                    Expr::Unary(op, Box::new(self.expr(12)?))
                }
                _ => unreachable!("simple expression token"),
            },
            _ => return Err(self.error("unexpected symbol")),
        })
    }

    // Lua can reuse a local's own register while evaluating the RHS.
    // A global, upvalue, indexed read or call result instead occupies a
    // temporary. Leave literals and foldable expressions to the emitter.
    fn operand_temporary(&self, value: &Expr) -> bool {
        match value.unparen() {
            Expr::Var(name) => {
                let scope = self.scopes.last().unwrap_or(&self.main_scope);
                !self.bindings[scope.base..]
                    .iter()
                    .rev()
                    .any(|b| matches!(b, Binding::Local(local, _) if local == name))
            }
            Expr::Call(..)
            | Expr::Method(..)
            | Expr::Index(..)
            | Expr::Vararg
            | Expr::Table(..)
            | Expr::Function(..)
            | Expr::Concat(..)
            | Expr::Binary("..", ..) => true,
            _ => false,
        }
    }

    fn concat_operand(&mut self, precedence: u8, preceding: usize) -> Parsed<Expr> {
        // CONCAT always uses consecutive registers, including locals.
        // Each infix commits the preceding value after consuming '..'.
        let live = self.expression_slots + preceding;
        if self.register_overflow(live) {
            return Err(self.limit_error(self.position, "registers", 255));
        }
        let value = self.with_expression_slots(live, |p| p.expr(precedence))?;
        if self.register_overflow(live + 1) && self.peek() != &Token::Sym("..") {
            return Err(self.limit_error(self.position, "registers", 255));
        }
        Ok(value)
    }

    fn expr(&mut self, limit: u8) -> Parsed<Expr> {
        let saved = self.nesting;
        self.enter()?;
        let depth = self.parser_enter(1)?;
        let first = self.position;
        let mut lhs = self.primary()?;
        while let Token::Sym(op) = *self.peek() {
            let Some((left, right)) = binding_power(op) else {
                break;
            };
            if left <= limit {
                break;
            }
            let operator = self.token_lines()[self.position];
            self.take();
            // A concat chain is one Lua CONCAT instruction. Read each
            // operand at higher precedence without recursing per link.
            let concat = op == "..";
            let next = if concat {
                self.concat_operand(left, 1)?
            } else {
                let live = self.expression_slots + usize::from(self.operand_temporary(&lhs));
                if self.register_overflow(live) {
                    return Err(self.limit_error(self.position, "registers", 255));
                }
                if matches!(op, "and" | "or") {
                    // The branch consumes the left operand before the right.
                    self.expr(right)?
                } else {
                    let rhs = self.with_expression_slots(live, |p| p.expr(right))?;
                    if self.register_overflow(live + 1) && self.operand_temporary(&rhs) {
                        return Err(self.limit_error(self.position, "registers", 255));
                    }
                    rhs
                }
            };
            self.enter()?;
            if concat && self.peek() == &Token::Sym("..") {
                let mut parts = vec![lhs, next];
                // Lua's right-associative subexpr call for each link is
                // still active when it consumes the following operator.
                let depth = self.parser_depth;
                while self.peek() == &Token::Sym("..") {
                    self.parser_enter(1)?;
                    self.take();
                    if parts.len() >= 199 {
                        return Err(self.error("too many concatenation operands"));
                    }
                    parts.push(self.concat_operand(left, parts.len())?);
                }
                self.parser_depth = depth;
                lhs = Expr::Concat(parts);
                continue;
            }
            // A primary without an infix operator needs no line lookup.
            let start = self.token_lines()[first];
            let end = self.token_lines()[self.position - 1];
            if start == end && left == right && self.nesting > saved + 3 {
                if let Expr::Chain(_, steps) = &mut lhs {
                    steps.push((op, next));
                    self.nesting -= 1;
                } else {
                    lhs = Expr::Chain(Box::new(lhs), vec![(op, next)]);
                }
            } else {
                lhs = Expr::Binary(
                    op,
                    Box::new(lhs),
                    Box::new(next),
                    (start != end || self.lines.last() != Some(&operator))
                        .then_some((operator, end)),
                );
            }
        }
        self.nesting = saved;
        self.parser_depth = depth;
        Ok(lhs)
    }

    fn field(&mut self, base: Expr) -> Parsed<Expr> {
        let name = self.name()?;
        let key = self.literal(name.into_bytes());
        Ok(Expr::Index(Box::new(base), Box::new(key)))
    }

    fn prefix(&mut self, assignment: bool) -> Parsed<Expr> {
        let saved = self.nesting;
        let base = if self.eat("(") {
            let line = self.token_lines()[self.position - 1];
            let inner = self.expr(0)?;
            self.close(")", "(", line)?;
            Expr::Paren(Box::new(inner))
        } else {
            if !matches!(self.peek(), Token::Name(_)) {
                return Err(self.error("unexpected symbol"));
            }
            self.variable(assignment, false)?
        };
        self.suffix(base, saved)
    }

    fn suffix(&mut self, mut base: Expr, saved: usize) -> Parsed<Expr> {
        loop {
            base = match self.peek() {
                Token::Sym(".") => {
                    self.take();
                    self.field(base)?
                }
                Token::Sym("[") => {
                    self.take();
                    let index = self.expr(0)?;
                    self.expect("]")?;
                    Expr::Index(Box::new(base), Box::new(index))
                }
                Token::Sym(":") => {
                    self.take();
                    let name = self.name()?;
                    let line = self.token_lines()[self.position];
                    Expr::Method(Box::new(base), name, self.arguments(2)?, line)
                }
                Token::Sym("(" | "{") | Token::Bytes(_) => {
                    let line = self.token_lines()[self.position];
                    Expr::Call(Box::new(base), self.arguments(1)?, line)
                }
                _ => {
                    self.nesting = saved;
                    return Ok(base);
                }
            };
            self.enter()?;
        }
    }

    // Only the callee, receiver and preceding results stay live while
    // parsing a nested call. Its own arguments are released on return.
    fn with_expression_slots<T>(
        &mut self,
        slots: usize,
        parse: impl FnOnce(&mut Self) -> Parsed<T>,
    ) -> Parsed<T> {
        let saved = std::mem::replace(&mut self.expression_slots, slots);
        let result = parse(self);
        self.expression_slots = saved;
        result
    }

    fn register_overflow(&self, slots: usize) -> bool {
        // At most 200 locals (including hidden registers) are live.
        slots > 255 - 200 && !self.has_registers(255, slots)
    }

    // The function and optional receiver precede call arguments.
    // Other lists have no prefix. Lua commits each preceding expression
    // after consuming the comma, and the last scalar after matching ')'.
    fn register_exprs(&mut self, prefix: usize, closing: Option<u32>) -> Parsed<Vec<Expr>> {
        let mut value = self.with_expression_slots(prefix, |p| p.expr(0))?;
        let mut values = Vec::new();
        loop {
            let end = self.position;
            let more = self.eat(",");
            if !more && let Some(line) = closing {
                self.close(")", "(", line)?;
            }
            let slots = prefix + values.len() + 1;
            if self.register_overflow(slots) {
                let position = match value {
                    Expr::Vararg if !more => end,
                    _ => self.position,
                };
                return Err(self.limit_error(position, "registers", 255));
            }
            // A single expression gets an exact allocation. Once a
            // comma is seen, start with the ordinary growing Vec and
            // avoid relocating a one-element allocation immediately.
            if !more && values.is_empty() {
                return Ok(vec![value]);
            }
            values.push(value);
            if !more {
                return Ok(values);
            }
            value = self.with_expression_slots(slots, |p| p.expr(0))?;
        }
    }

    fn arguments(&mut self, prefix: usize) -> Parsed<Vec<Expr>> {
        let prefix = self.expression_slots + prefix;
        if self.register_overflow(prefix) {
            return Err(self.limit_error(self.position, "registers", 255));
        }
        if !matches!(self.peek(), Token::Sym("(" | "{") | Token::Bytes(_)) {
            return Err(self.error("function arguments expected"));
        }
        match self.take() {
            Token::Sym("(") => {
                if self.eat(")") {
                    return Ok(Vec::new());
                }
                let line = self.token_lines()[self.position - 1];
                self.register_exprs(prefix, Some(line))
            }
            Token::Sym("{") => Ok(vec![self.with_expression_slots(prefix, Self::table)?]),
            Token::Bytes(s) => {
                if self.register_overflow(prefix + 1) {
                    return Err(self.limit_error(self.position, "registers", 255));
                }
                Ok(vec![self.literal(s)])
            }
            _ => unreachable!("argument token"),
        }
    }

    fn table(&mut self) -> Parsed<Expr> {
        let line = self.token_lines()[self.position - 1];
        let base = self.expression_slots + 1;
        let mut fields = Vec::new();
        if self.eat("}") {
            if self.register_overflow(base) {
                return Err(self.limit_error(self.position - 2, "registers", 255));
            }
            return Ok(Expr::Table(fields));
        }
        let scope = self.scopes.last().unwrap_or(&self.main_scope);
        let free = constructor_room(base, scope.hidden_registers, &self.bindings[scope.base..])
            .ok_or_else(|| self.limit_error(self.position - 1, "registers", 255))?;
        let batch = constructor_batch(free);
        let mut pending = 0;
        loop {
            let next = base + pending;
            let key = if self.eat("[") {
                let key = self.with_expression_slots(next, |p| p.expr(0))?;
                self.expect("]")?;
                self.expect("=")?;
                Some(key)
            } else if matches!(self.peek(), Token::Name(_)) && self.lookahead() == &Token::Sym("=")
            {
                let name = self.name()?;
                let key = self.literal(name.into_bytes());
                self.expect("=")?;
                Some(key)
            } else {
                None
            };
            let list = key.is_none();
            let value = self.with_expression_slots(next, |p| p.expr(0))?;
            fields.push((key, value));
            let last = if self.eat(",") || self.eat(";") {
                self.eat("}")
            } else {
                self.close("}", "{", line)?;
                true
            };
            // A list item is committed at the next field, or after '}'.
            // Record fields preserve the unflushed list prefix.
            if list {
                pending = list_field(free, batch, pending)
                    .ok_or_else(|| self.limit_error(self.position, "registers", 255))?;
            }
            if last {
                break;
            }
        }
        Ok(Expr::Table(fields))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn delimiters_use_the_opening_line_and_the_actual_error_token() {
        for (source, message) in [
            ("do", "1: 'end' expected near <eof>"),
            ("local [[\na]]", "2: <name> expected near '[[a]]'"),
            ("local 'a\\0b'", "1: <name> expected near ''a'"),
            ("local 'a\\z \n b'", "2: <name> expected near ''ab''"),
            (
                "if true then return 1 [=[x\r\ny]=]",
                "2: 'end' expected (to close 'if' at line 1) near '[=[x\ny]=]'",
            ),
            (
                "f(1\n",
                "2: ')' expected (to close '(' at line 1) near <eof>",
            ),
            (
                "return {1\n)",
                "2: '}' expected (to close '{' at line 1) near ')'",
            ),
            (
                "repeat\nend",
                "2: 'until' expected (to close 'repeat' at line 1) near 'end'",
            ),
            ("function f(a\n", "2: ')' expected near <eof>"),
            (
                "local\nfunction f\n()\n",
                "4: 'end' expected (to close 'function' at line 3) near <eof>",
            ),
            ("f:method+1", "1: function arguments expected near '+'"),
        ] {
            assert_eq!(
                compile(source.as_bytes()).unwrap_err(),
                format!("chunk:{message}")
            );
        }
    }

    #[test]
    fn terminal_statements_allocate_exact_block_storage() -> Parsed<()> {
        let bytes = b"if flag then f() else return 1 end";
        let block = compile(bytes)?;
        let [Stmt::If(branches, fallback)] = block.as_slice() else {
            panic!("expected conditional");
        };
        for body in [&block, &branches[0].1, fallback] {
            assert_eq!(body.len(), 1);
            assert_eq!(body.capacity(), Block::with_capacity(body.len()).capacity());
        }
        for last in ["g()", "return 1;"] {
            let source = format!("f(); f(); f(); f(); {last}");
            let body = compile(source.as_bytes())?;
            assert_eq!(body.len(), 5);
            assert_eq!(body.capacity(), Block::with_capacity(body.len()).capacity());
        }
        Ok(())
    }

    #[test]
    fn lone_assignment_targets_reserve_only_one_expression() -> Parsed<()> {
        let block = compile(b"f(); x=1,2; t.x=g(); t[k]=v; a,b = b,a")?;
        assert!(matches!(block[0], Stmt::Call(_)));
        for stmt in &block[1..4] {
            let Stmt::Assign(targets, _) = stmt else {
                panic!("expected assignment");
            };
            assert_eq!(targets.len(), 1);
            assert_eq!(targets.capacity(), Vec::<Expr>::with_capacity(1).capacity());
        }
        assert!(matches!(&block[4], Stmt::Assign(t, v) if t.len() == 2 && v.len() == 2));
        for input in ["a", "f() = 1", "f(), b = 1,2", "a, b() = 1,2"] {
            assert!(
                compile(input.as_bytes())
                    .unwrap_err()
                    .contains("syntax error")
            );
        }
        Ok(())
    }

    #[test]
    fn mixed_suffixes_and_open_lists_keep_argument_order() -> Parsed<()> {
        let source = br#"local obj = {}
function obj:chain(a, b, c)
  assert(self == obj)
  return function(t)
    return function(s) return s, a, b, c, t[1] end
  end
end
local w,x,y,z,q = ({item = {obj}}).item[1]:chain(3,4,5){8}"ok"
assert(w == "ok" and x == 3 and y == 4 and z == 5 and q == 8)
local function echo(...) return ... end
x,y,z = 1, echo(2,3)
assert(x == 1 and y == 2 and z == 3)"#;
        crate::Lua::new().run(source)?;
        let proto = crate::codegen::compile_chunk(source, b"=suffix")?;
        crate::Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
        Ok(())
    }

    #[test]
    fn shared_line_suffix_matches_full_scanner() -> Parsed<()> {
        for sep in ["", "\r", "\n", "\r\n", "\n\r", "\n\n", "\r\r", "\r\n\n"] {
            for size in 0..=130 {
                let source = format!("{}{sep}", ";".repeat(size));
                let map = short_lines(source.as_bytes());
                let mut expected = Vec::new();
                let tokens = lex_with_lines(source.as_bytes(), |line| expected.push(line as u32))?;
                assert_eq!(
                    map.is_some(),
                    source.len() <= 128 && expected.last().is_some_and(|&line| line <= 2)
                );
                if let Some(lines) = map {
                    assert_eq!(&lines[lines.len() - tokens.len()..], expected);
                }
            }
        }
        Ok(())
    }

    #[test]
    fn line_map_includes_eof_and_preserves_every_lua_newline() -> Parsed<()> {
        for size in [0, 1, 127, 128, 129] {
            let (_, lines) = parse(&vec![b';'; size])?;
            assert_eq!(lines.return_line, 1);
        }
        for sep in ["\r", "\n", "\r\n", "\n\r"] {
            let text = format!("local x=1{sep}x=x+1{sep}return x");
            let (_, lines) = parse(text.as_bytes())?;
            assert_eq!(lines.statements.as_slice(), [1, 2, 3]);
            assert_eq!(lines.return_line, 3);
            let bad = format!("local x=1{sep}return (");
            assert!(parse(bad.as_bytes()).unwrap_err().contains("chunk:2:"));
        }
        Ok(())
    }

    #[test]
    fn literal_identity_survives_promotion_and_nested_functions() -> Parsed<()> {
        let mut pool = LiteralPool::default();
        let empty = pool.intern(Vec::new());
        for byte in [0, 127, 255] {
            let first = pool.intern(vec![byte]);
            assert!(Rc::ptr_eq(&first, &pool.intern(vec![byte])));
        }
        assert!(pool.index.is_none());
        pool.intern(vec![0, 255]);
        assert_eq!(pool.index.as_ref().map(HashSet::len), Some(5));
        assert!(Rc::ptr_eq(&empty, &pool.intern(Vec::new())));
        let source = b"return 'a','b','c','d','e',function() return 'a' end";
        let chunk = compile(source)?;
        let [Stmt::Return(values)] = chunk.as_slice() else {
            panic!("missing literal list");
        };
        let [Expr::Bytes(first), .., Expr::Function(_, _, body, _)] = values.as_slice() else {
            panic!("missing nested function");
        };
        let [Stmt::Return(nested)] = body.as_slice() else {
            panic!("missing nested return");
        };
        let [Expr::Bytes(last)] = nested.as_slice() else {
            panic!("missing repeated literal");
        };
        assert!(Rc::ptr_eq(first, last));
        Ok(())
    }

    #[test]
    fn protected_parser_counts_flattened_calls() -> Parsed<()> {
        for depth in [0usize, 1, 2, 3] {
            let parse = |src: &str| parse_runtime(src.as_bytes(), None, false, false, Some(depth));
            let chain = format!("{}x", "x..".repeat(197 - depth));
            parse(&format!("return {chain}"))?;
            for source in [
                format!("return {chain}..x"),
                format!("return f({chain})"),
                format!("return {chain}+1"),
                format!("do return {chain} end"),
            ] {
                assert_eq!(parse(&source).err().as_deref(), Some("C stack overflow"));
            }
            parse(&format!("local x={chain}; return {chain}"))?;
        }
        assert_eq!(parser_advance(199, 1), None);
        assert_eq!(parser_advance(198, 22), None);
        assert_eq!(parser_advance(200, 19), Some(219));
        assert_eq!(parser_advance(200, 20), None);
        assert_eq!(parser_advance(1, usize::MAX), None);
        Ok(())
    }

    #[test]
    fn multiline_binary_concat_retains_lines_and_chain_limit() -> Parsed<()> {
        let body = compile(b"return a\n .. b\n + c")?;
        let [Stmt::Return(values)] = body.as_slice() else {
            panic!("missing return");
        };
        let [Expr::Binary("..", _, right, Some((2, 3)))] = values.as_slice() else {
            panic!("missing concat lines");
        };
        assert!(matches!(**right, Expr::Binary("+", _, _, Some((3, 3)))));
        let source = format!("return {}x", "x..".repeat(198));
        let _ = compile(source.as_bytes())?;
        let longer = format!("{source}..x");
        assert!(
            compile(longer.as_bytes())
                .unwrap_err()
                .contains("too many concatenation operands")
        );
        Ok(())
    }

    #[test]
    fn every_binary_operator_pair_obeys_precedence() -> Parsed<()> {
        let levels: &[&[&str]] = &[
            &["or"],
            &["and"],
            &["<", "<=", ">", ">=", "~=", "=="],
            &["|"],
            &["~"],
            &["&"],
            &["<<", ">>"],
            &[".."],
            &["+", "-"],
            &["*", "/", "//", "%"],
            &["^"],
        ];
        let all = || {
            levels
                .iter()
                .enumerate()
                .flat_map(|(n, ops)| ops.iter().map(move |&op| (n, op)))
        };
        for (i, first) in all() {
            for (j, second) in all() {
                let source = format!("return 1 {first} 2 {second} 3");
                let chunk = compile(source.as_bytes())?;
                let [Stmt::Return(values)] = chunk.as_slice() else {
                    return Err(source);
                };
                if first == ".." && second == ".." {
                    assert!(matches!(values.as_slice(), [Expr::Concat(parts)] if parts.len() == 3));
                    continue;
                }
                let [Expr::Binary(op, left, right, _)] = values.as_slice() else {
                    return Err(source);
                };
                if i < j || (i == j && matches!(first, ".." | "^")) {
                    assert_eq!(*op, first);
                    assert!(matches!(**right, Expr::Binary(inner, ..) if inner == second));
                } else {
                    assert_eq!(*op, second);
                    assert!(matches!(**left, Expr::Binary(inner, ..) if inner == first));
                }
            }
        }
        Ok(())
    }

    #[test]
    fn unary_binds_less_tightly_than_power() {
        let result = compile(b"return -2^3^4");
        let power = Expr::Binary("^", Box::new(Expr::Int(3)), Box::new(Expr::Int(4)), None);
        let product = Expr::Binary("^", Box::new(Expr::Int(2)), Box::new(power), None);
        let value = Expr::Unary("-", Box::new(product));
        assert_eq!(result, Ok(vec![Stmt::Return(vec![value])]));
    }

    #[test]
    fn semantic_errors_use_consumed_tokens_and_the_correct_scope_boundary() {
        for (source, expected) in [
            (
                "goto m\nlocal a=[[x\ny]]\n",
                "3: no visible label 'm' for <goto> at line 1",
            ),
            (
                "local a <const> = 1\na\n=2",
                "2: attempt to assign to const variable 'a'",
            ),
            (
                "::a::\n; ::a::\n;\nreturn",
                "3: label 'a' already defined on line 2",
            ),
            (
                "function f()\ngoto l\nlocal a\n::l::\nreturn a\nend",
                "6: <goto l> at line 2 jumps into the scope of 'a'",
            ),
            (
                "repeat\ngoto l\nlocal a\n::l::\nuntil true",
                "5: <goto l> at line 2 jumps into the scope of 'a'",
            ),
        ] {
            assert_eq!(
                compile(source.as_bytes()).unwrap_err(),
                format!("chunk:{expected}")
            );
        }
    }

    #[test]
    fn label_visibility_and_scope() {
        for source in [
            "goto a local x ::a:: ::b:: ;",
            "do goto done end ::done:: return",
            "do ::a:: end ::a::",
            "::a:: local function f() ::a:: end",
            "::a:: local x=1 goto a",
            "::a:: do ::b:: do ::c:: goto a end goto b end",
            "do ::x:: end do ::x:: goto x end ::x::",
            "do goto a ::b:: end do ::b:: end ::a::",
            "::x:: do local function f() ::x:: goto x end ::y:: goto x end",
        ] {
            assert!(compile(source.as_bytes()).is_ok(), "{source}");
        }
        for source in [
            "goto missing",
            "goto a do ::a:: end",
            "do ::a:: end do ::b:: goto a end",
            "do ::b:: goto a end local n=1 ::a:: return n",
            "::a:: do ::b:: end do ::a:: end",
            "::a:: local function f() goto a end",
            "::a:: do ::a:: end",
            "goto a local x ::a:: return x",
            "do local x goto a end local y ::a:: return y",
            "do do local x goto a end end local y ::a:: return y",
            "goto a global x ::a:: return",
            "for i=1,2 do goto l end local x ::l:: return x",
            "repeat goto a local x ::a:: until true",
        ] {
            assert!(compile(source.as_bytes()).is_err(), "{source}");
        }
    }

    #[test]
    fn nested_control_flow_and_calls() {
        let source = br#"
            local t = { [2] = true; name = 'x', 5, }
            function t:test(x, ...)
                for i = 10, 1, -1 do
                    if i == 4 then break elseif x then self(i) else x = i end
                end
                repeat x = x - 1 until x < 1
                return ...
            end
            for k, v in pairs(t) do print(k, v) end
            t:test { 1, 2 }
        "#;
        assert!(compile(source).is_ok());
    }

    #[test]
    fn captures_match_the_distinct_binding_set_at_both_boundaries() {
        let mut captures = Captures::default();
        let mut oracle = HashSet::new();
        for id in (0..64).rev().chain([0, 63, 1]) {
            assert_eq!(captures.insert(id), oracle.insert(id));
            assert_eq!(captures.len(), oracle.len());
        }
        assert!(captures.high.is_empty());
        for id in [64, 255, 256, usize::MAX, 64, 0, 127, 128] {
            assert_eq!(captures.insert(id), oracle.insert(id));
            assert_eq!(captures.len(), oracle.len());
        }
        assert_eq!(captures.indices().collect::<HashSet<_>>(), oracle);
    }

    #[test]
    fn local_limit_counts_only_live_registers() -> Parsed<()> {
        let full = format!("local {}x\n", "x,".repeat(199));
        compile(format!("{full}local c <const> = 1").as_bytes())?;
        compile(format!("local c <const> = 1\n{full}").as_bytes())?;
        assert_eq!(
            compile(format!("{full}local c = 1\nreturn").as_bytes()).unwrap_err(),
            "chunk:3: too many local variables (limit is 200) in main function near 'return'"
        );
        assert_eq!(
            compile(format!("function f(...) {full}end").as_bytes()).unwrap_err(),
            "chunk:2: too many local variables (limit is 200) in function at line 1 near 'end'"
        );
        Ok(())
    }

    #[test]
    fn function_scopes_promote_in_order_without_losing_pending_captures() {
        let mut scopes = FunctionScopes::default();
        assert!(scopes.is_empty());
        for base in [1, 2] {
            scopes.push(FunctionScope {
                base,
                ..Default::default()
            });
            assert!(matches!(scopes, FunctionScopes::Inline(_)));
            assert_eq!(scopes.pop().unwrap().base, base);
        }
        scopes.push(FunctionScope {
            base: 2,
            ..Default::default()
        });
        scopes[0].captured.insert(68);
        scopes.push(FunctionScope {
            base: 4,
            ..Default::default()
        });
        assert_eq!(capture_route(&scopes, Some(3)), (1, 4));
        let (start, id) = capture_route(&scopes, Some(1));
        for scope in &mut scopes[start..] {
            scope.captured.insert(id);
        }
        assert_eq!(
            scopes.pop().unwrap().captured.indices().collect::<Vec<_>>(),
            [2]
        );
        assert_eq!(
            scopes.pop().unwrap().captured.indices().collect::<Vec<_>>(),
            [2, 68]
        );
        assert!(scopes.is_empty());
        scopes.push(FunctionScope::default());
        assert_eq!(scopes[0].captured.len(), 0);
    }

    #[test]
    fn captured_binding_limit_counts_distinct_slots_across_scopes() -> Parsed<()> {
        let names = |a, b| {
            (a..b)
                .map(|i| format!("v{i}"))
                .collect::<Vec<_>>()
                .join(",")
        };
        for count in [255, 256] {
            let source = format!(
                "local {} return function() local {} return function() return {{v0,v63,v64,{}}} end end",
                names(0, 128),
                names(128, count),
                names(0, count),
            );
            let parsed = compile(source.as_bytes());
            if count == 256 {
                assert_eq!(
                    parsed.unwrap_err(),
                    "chunk:1: too many upvalues (limit is 255) in function at line 1 near '}'"
                );
            } else {
                let block = parsed?;
                let [_, Stmt::Return(values)] = block.as_slice() else {
                    panic!("expected return")
                };
                let [Expr::Function(_, _, body, _)] = values.as_slice() else {
                    panic!("expected outer")
                };
                let [_, Stmt::Return(values)] = body.as_slice() else {
                    panic!("expected inner return")
                };
                let [Expr::Function(_, _, _, lines)] = values.as_slice() else {
                    panic!("expected inner")
                };
                assert_eq!(lines.captures.len(), 255);
            }
        }
        Ok(())
    }

    #[test]
    fn capture_names_are_shared_within_one_parse_only() -> Parsed<()> {
        let source = b"return function() end, function() return 1 end,
            function() return x end, function() return y end";
        let (body, main) = parse(source)?;
        let [Stmt::Return(items)] = body.as_slice() else {
            panic!("expected return");
        };
        let names = |i: usize| {
            let Expr::Function(_, _, _, lines) = &items[i] else {
                panic!("expected function");
            };
            &lines.captures
        };
        assert!(Rc::ptr_eq(names(0), &main.captures));
        assert!(Rc::ptr_eq(names(0), names(1)));
        assert!(names(0).is_empty());
        assert!(Rc::ptr_eq(names(2), names(3)));
        assert_eq!(names(2).as_slice(), ["_ENV"]);
        let (_, other) = parse(source)?;
        assert!(!Rc::ptr_eq(names(0), &other.captures));
        Ok(())
    }

    #[test]
    fn main_environment_and_local_shadows_capture_distinct_slots() -> Parsed<()> {
        crate::Lua::new().run(
            br#"
            local root = _ENV
            local function outer()
                local function original() return _ENV, print end
                local _ENV = { print = 42 }
                local function replacement() return _ENV, print end
                return original, replacement
            end
            local original, replacement = outer()
            local a, b = original()
            local c, d = replacement()
            assert(a == root and b == print and c ~= a and d == 42)
            for i = 1, 3 do
                local function nested() return function() return i, _ENV end end
                local k, env = nested()()
                assert(k == i and env == root)
            end
            "#,
        )?;
        Ok(())
    }

    #[test]
    fn declarations_keep_the_outer_environment_until_binding() -> Parsed<()> {
        let code = br#"
            local factory = function()
              return function() return _ENV, print end
            end
            local t, f = factory()()
            assert(t == _ENV and f == print)
            local a = 18
            local a, b <const> = a + 1, 23
            assert(a + b == 42)
            do
                global assert; global x, y = a, b
                assert(x == 19 and y == 23)
            end
        "#;
        crate::Lua::new().run(code)?;
        let proto = crate::codegen::compile_chunk(code, b"=bindings")?;
        crate::Lua::new().run_bytecode(&crate::chunk::dump(&proto, true)?)?;
        Ok(())
    }

    #[test]
    fn contextual_global_preserves_non_declaration_prefixes() -> Parsed<()> {
        for code in [
            "global(1)",
            "global.x = 2",
            "global[1] = 3",
            "global:method()",
            "global, x = 4, 5",
            "(global)(1)",
        ] {
            compile(code.as_bytes())?;
        }
        assert!(parse_bounded(b"global(1)", None, false, true).is_err());
        parse_bounded(b"global function f() end", None, false, true)?;
        Ok(())
    }

    #[test]
    fn global_scope_and_readonly_declarations() {
        for source in [
            "global _ENV, a; a=10",
            "global a; a = b",
            "global a <const> = 1; a = 2",
            "global <const> *; function f() end",
            "global f; function f() return missing end",
            "global print; do global a; a=2 end; print(a)",
        ] {
            assert!(compile(source.as_bytes()).is_err(), "{source}");
        }
        for source in [
            "global = 1; return global",
            "local global = {global=3}; return global.global",
            "global _ENV; local _ENV={}; global a; return a",
            "global print; global x = 2; print(x)",
            "global function f(n) if n>0 then return f(n-1) end end",
            "global <const> *; global x; x = y",
            "local x=1; do global x=2; x=x+1 end; return x",
            "global print; repeat local a=2 until a==2",
            "global a <const> = {}; a.b=2",
        ] {
            assert!(compile(source.as_bytes()).is_ok(), "{source}");
        }
    }

    #[test]
    fn named_varargs_are_readonly_and_last() {
        assert!(compile(b"local function f(a,...args) args[2]=1; return ... end").is_ok());
        for source in [
            "local function f(...args) args={} end",
            "local function f(...args,x) end",
            "local function f(...args) return function() args={} end end",
        ] {
            assert!(compile(source.as_bytes()).is_err(), "{source}");
        }
    }

    #[test]
    fn close_attributes_are_scoped_and_unique() -> Parsed<()> {
        let block = compile(b"local a, b <close>, c = 1, nil, 3")?;
        assert!(matches!(block.as_slice(), [Stmt::CloseLocal(_, _, 1)]));
        assert!(compile(b"local <close> a, b <const> = false, 3").is_ok());
        for source in [
            "local a <close>, b <close>",
            "local <close> a, b",
            "local a <close> = nil; a = false",
            "local a <close> = nil; local function f() a=nil end",
            "global <close> *",
            "global a <close>",
        ] {
            assert!(compile(source.as_bytes()).is_err(), "{source}");
        }
        Ok(())
    }

    #[test]
    fn checks_lexical_const_bindings() {
        assert!(compile(b"local a <const> = 2; function f() a = 1 end").is_err());
        assert!(compile(b"local <const> a,b = 1,2; b = 3").is_err());
        assert!(compile(b"for i = 1, 2 do i = 2 end").is_err());
        assert!(compile(b"local a <const> = {}; a.x = 1; do local a; a = 2 end").is_ok());
        assert!(compile(b"local a <const> = 1; function f(a) a = 2 end").is_ok());
    }

    #[test]
    fn rejects_invalid_scopes_and_targets() {
        for source in [
            "(x) = 1",
            "a, f() = 1, 2",
            "return 1; local a",
            "local function f() return ... end",
            "while true do local function f() break end end",
            "if true then x = 1",
            "end",
            "local x =",
        ] {
            assert!(compile(source.as_bytes()).is_err(), "{source}");
        }
    }
}
