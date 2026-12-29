//! Lua source parser. Expressions use the binding powers from Lua's lparser.c.
use crate::lexer::{Token, lex};

pub type Block = Vec<Stmt>;

#[derive(Debug, Clone, PartialEq)]
pub enum Stmt {
    Local(Vec<String>, Vec<Expr>),
    LocalFunction(String, Expr),
    Assign(Vec<Expr>, Vec<Expr>),
    Call(Expr),
    Return(Vec<Expr>),
    Break,
    Do(Block),
    If(Vec<(Expr, Block)>, Block),
    While(Expr, Block),
    Repeat(Block, Expr),
    For(String, Expr, Expr, Expr, Block),
    ForIn(Vec<String>, Vec<Expr>, Block),
}

#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    Nil,
    Bool(bool),
    Int(i64),
    Float(f64),
    Bytes(Vec<u8>),
    Var(String),
    Vararg,
    Paren(Box<Expr>),
    Table(Vec<(Option<Expr>, Expr)>),
    Index(Box<Expr>, Box<Expr>),
    Unary(&'static str, Box<Expr>),
    Binary(&'static str, Box<Expr>, Box<Expr>),
    Function(Vec<String>, bool, Block),
    Call(Box<Expr>, Vec<Expr>),
    Method(Box<Expr>, String, Vec<Expr>),
}

type Parsed<T> = Result<T, String>;

/// Parse a text chunk, including its top-level vararg scope.
pub fn compile(source: &[u8]) -> Result<Block, String> {
    let mut parser = Parser {
        tokens: lex(source)?.into(),
        position: 0,
        nesting: 0,
        loops: 0,
        vararg: true,
        bindings: Vec::new(),
    };
    let block = parser.block()?;
    if parser.peek() != &Token::Eof {
        return Err(parser.error("unexpected block terminator"));
    }
    Ok(block)
}

struct Parser {
    tokens: std::collections::VecDeque<Token>,
    position: usize,
    nesting: usize,
    loops: usize,
    vararg: bool,
    bindings: Vec<(String, bool)>,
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

impl Parser {
    fn peek(&self) -> &Token {
        self.tokens.front().unwrap_or(&Token::Eof)
    }

    fn take(&mut self) -> Token {
        self.position += 1;
        self.tokens.pop_front().unwrap_or(Token::Eof)
    }

    fn eat(&mut self, symbol: &'static str) -> bool {
        if self.peek() == &Token::Sym(symbol) {
            self.take();
            true
        } else {
            false
        }
    }

    fn error(&self, message: &str) -> String {
        if self.tokens.is_empty() || (message.starts_with("expected") && self.peek() == &Token::Eof) {
            format!("{message} near <eof>")
        } else {
            format!("{message} near token {}", self.position + 1)
        }
    }

    fn expect(&mut self, symbol: &'static str) -> Parsed<()> {
        if self.eat(symbol) {
            Ok(())
        } else {
            Err(self.error(&format!("expected '{symbol}'")))
        }
    }

    fn name(&mut self) -> Parsed<String> {
        match self.take() {
            Token::Name(s) => Ok(s),
            _ => Err(self.error("expected name")),
        }
    }

    // Bound parser recursion and left-associated expression chains separately.
    fn enter(&mut self) -> Parsed<()> {
        if self.nesting >= 48 {
            return Err(self.error("syntax nesting limit exceeded"));
        }
        self.nesting += 1;
        Ok(())
    }

    fn at_end(&mut self) -> bool {
        matches!(
            self.peek(),
            Token::Eof | Token::Sym("end" | "else" | "elseif" | "until")
        )
    }

    fn block(&mut self) -> Parsed<Block> {
        self.enter()?;
        let saved = self.bindings.len();
        let mut body = Vec::new();
        while !self.at_end() {
            if self.eat(";") {
                continue;
            }
            if self.eat("return") {
                let values = if self.at_end() || self.peek() == &Token::Sym(";") {
                    Vec::new()
                } else {
                    self.exprs()?
                };
                body.push(Stmt::Return(values));
                self.eat(";");
                break;
            }
            body.push(self.statement()?);
        }
        self.bindings.truncate(saved);
        self.nesting -= 1;
        Ok(body)
    }

    fn loop_body(&mut self, terminator: &'static str) -> Parsed<Block> {
        self.loops += 1;
        let body = self.block()?;
        self.loops -= 1;
        self.expect(terminator)?;
        Ok(body)
    }

    fn attribute(&mut self, default: bool) -> Parsed<bool> {
        if !self.eat("<") {
            return Ok(default);
        }
        let attr = self.name()?;
        self.expect(">")?;
        match attr.as_str() {
            "const" => Ok(true),
            _ => Err(self.error(&format!("unsupported attribute '{attr}'"))),
        }
    }

    fn writable(&self, target: &Expr) -> Parsed<()> {
        if let Expr::Var(name) = target
            && let Some((_, true)) = self.bindings.iter().rev().find(|(n, _)| n == name)
        {
            return Err(self.error(&format!("attempt to assign to const variable '{name}'")));
        }
        Ok(())
    }

    fn for_body(&mut self, names: &[String]) -> Parsed<Block> {
        let saved = self.bindings.len();
        for (i, name) in names.iter().enumerate() {
            self.bindings.push((name.clone(), i == 0));
        }
        let body = self.loop_body("end")?;
        self.bindings.truncate(saved);
        Ok(body)
    }

    fn statement(&mut self) -> Parsed<Stmt> {
        if self.eat("break") {
            if self.loops == 0 {
                return Err(self.error("break outside loop"));
            }
            return Ok(Stmt::Break);
        }
        if self.eat("do") {
            let body = self.block()?;
            self.expect("end")?;
            return Ok(Stmt::Do(body));
        }
        if self.eat("if") {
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
            self.expect("end")?;
            return Ok(Stmt::If(branches, otherwise));
        }
        if self.eat("while") {
            let cond = self.expr(0)?;
            self.expect("do")?;
            return Ok(Stmt::While(cond, self.loop_body("end")?));
        }
        if self.eat("repeat") {
            let body = self.loop_body("until")?;
            return Ok(Stmt::Repeat(body, self.expr(0)?));
        }
        if self.eat("for") {
            let first = self.name()?;
            if self.eat("=") {
                let from = self.expr(0)?;
                self.expect(",")?;
                let to = self.expr(0)?;
                let step = if self.eat(",") {
                    self.expr(0)?
                } else {
                    Expr::Int(1)
                };
                self.expect("do")?;
                let body = self.for_body(std::slice::from_ref(&first))?;
                return Ok(Stmt::For(first, from, to, step, body));
            }
            let names = self.names(first)?;
            self.expect("in")?;
            let values = self.exprs()?;
            self.expect("do")?;
            let body = self.for_body(&names)?;
            return Ok(Stmt::ForIn(names, values, body));
        }
        if self.eat("local") {
            if self.eat("function") {
                let name = self.name()?;
                self.bindings.push((name.clone(), false));
                return Ok(Stmt::LocalFunction(name, self.function(false)?));
            }
            let default = self.attribute(false)?;
            let mut names = Vec::new();
            let mut bindings = Vec::new();
            loop {
                let name = self.name()?;
                let constant = self.attribute(default)?;
                bindings.push((name.clone(), constant));
                names.push(name);
                if !self.eat(",") {
                    break;
                }
            }
            let values = if self.eat("=") {
                self.exprs()?
            } else {
                Vec::new()
            };
            self.bindings.extend(bindings);
            return Ok(Stmt::Local(names, values));
        }
        if self.eat("function") {
            let mut target = Expr::Var(self.name()?);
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
            self.writable(&target)?;
            return Ok(Stmt::Assign(vec![target], vec![self.function(method)?]));
        }
        let mut next = self.prefix()?;
        if matches!(next, Expr::Call(..) | Expr::Method(..)) {
            return Ok(Stmt::Call(next));
        }
        let mut targets = Vec::new();
        loop {
            if !matches!(next, Expr::Var(_) | Expr::Index(..)) {
                return Err(self.error("invalid assignment target"));
            }
            self.writable(&next)?;
            targets.push(next);
            if !self.eat(",") {
                break;
            }
            next = self.prefix()?;
        }
        self.expect("=")?;
        Ok(Stmt::Assign(targets, self.exprs()?))
    }

    fn names(&mut self, first: String) -> Parsed<Vec<String>> {
        let mut names = vec![first];
        while self.eat(",") {
            names.push(self.name()?);
        }
        Ok(names)
    }

    fn function(&mut self, method: bool) -> Parsed<Expr> {
        self.expect("(")?;
        let mut params = Vec::new();
        let mut vararg = false;
        if method {
            params.push("self".to_owned());
        }
        if !self.eat(")") {
            loop {
                if self.eat("...") {
                    vararg = true;
                    break;
                }
                params.push(self.name()?);
                if !self.eat(",") {
                    break;
                }
            }
            self.expect(")")?;
        }
        let saved = self.bindings.len();
        self.bindings.extend(params.iter().cloned().map(|p| (p, false)));
        let old = (self.loops, self.vararg);
        self.loops = 0;
        self.vararg = vararg;
        let body = self.block()?;
        self.bindings.truncate(saved);
        (self.loops, self.vararg) = old;
        self.expect("end")?;
        Ok(Expr::Function(params, vararg, body))
    }

    fn exprs(&mut self) -> Parsed<Vec<Expr>> {
        let mut result = vec![self.expr(0)?];
        while self.eat(",") {
            result.push(self.expr(0)?);
        }
        Ok(result)
    }

    fn expr(&mut self, limit: u8) -> Parsed<Expr> {
        let saved = self.nesting;
        self.enter()?;
        let mut lhs = match self.peek() {
            Token::Name(_) | Token::Sym("(") => self.prefix()?,
            _ => match self.take() {
                Token::Int(i) => Expr::Int(i),
                Token::Float(f) => Expr::Float(f),
                Token::Bytes(s) => Expr::Bytes(s),
                Token::Sym("nil") => Expr::Nil,
                Token::Sym("true") => Expr::Bool(true),
                Token::Sym("false") => Expr::Bool(false),
                Token::Sym("...") if self.vararg => Expr::Vararg,
                Token::Sym("function") => self.function(false)?,
                Token::Sym("{") => self.table()?,
                Token::Sym(op @ ("not" | "#" | "-" | "~")) => {
                    Expr::Unary(op, Box::new(self.expr(12)?))
                }
                _ => return Err(self.error("expected expression")),
            },
        };
        while let Token::Sym(op) = *self.peek() {
            let Some((left, right)) = binding_power(op) else {
                break;
            };
            if left <= limit {
                break;
            }
            self.enter()?;
            self.take();
            lhs = Expr::Binary(op, Box::new(lhs), Box::new(self.expr(right)?));
        }
        self.nesting = saved;
        Ok(lhs)
    }

    fn field(&mut self, base: Expr) -> Parsed<Expr> {
        let key = Expr::Bytes(self.name()?.into_bytes());
        Ok(Expr::Index(Box::new(base), Box::new(key)))
    }

    fn prefix(&mut self) -> Parsed<Expr> {
        let saved = self.nesting;
        let mut base = if self.eat("(") {
            let inner = self.expr(0)?;
            self.expect(")")?;
            Expr::Paren(Box::new(inner))
        } else {
            Expr::Var(self.name()?)
        };
        loop {
            if self.eat(".") {
                self.enter()?;
                base = self.field(base)?;
            } else if self.eat("[") {
                self.enter()?;
                let index = self.expr(0)?;
                self.expect("]")?;
                base = Expr::Index(Box::new(base), Box::new(index));
            } else if self.eat(":") {
                self.enter()?;
                base = Expr::Method(Box::new(base), self.name()?, self.arguments()?);
            } else if matches!(self.peek(), Token::Sym("(" | "{") | Token::Bytes(_)) {
                self.enter()?;
                base = Expr::Call(Box::new(base), self.arguments()?);
            } else {
                self.nesting = saved;
                return Ok(base);
            }
        }
    }

    fn arguments(&mut self) -> Parsed<Vec<Expr>> {
        match self.take() {
            Token::Sym("(") => {
                if self.eat(")") {
                    return Ok(Vec::new());
                }
                let args = self.exprs()?;
                self.expect(")")?;
                Ok(args)
            }
            Token::Sym("{") => Ok(vec![self.table()?]),
            Token::Bytes(s) => Ok(vec![Expr::Bytes(s)]),
            _ => Err(self.error("expected function arguments")),
        }
    }

    fn table(&mut self) -> Parsed<Expr> {
        let mut fields = Vec::new();
        while !self.eat("}") {
            let key = if self.eat("[") {
                let key = self.expr(0)?;
                self.expect("]")?;
                self.expect("=")?;
                Some(key)
            } else if matches!(self.peek(), Token::Name(_))
                && self.tokens.get(1) == Some(&Token::Sym("="))
            {
                let key = Expr::Bytes(self.name()?.into_bytes());
                self.expect("=")?;
                Some(key)
            } else {
                None
            };
            fields.push((key, self.expr(0)?));
            if !self.eat(",") && !self.eat(";") {
                self.expect("}")?;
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
        let all = || levels.iter().enumerate().flat_map(|(n, ops)| {
            ops.iter().map(move |&op| (n, op))
        });
        for (i, first) in all() {
            for (j, second) in all() {
                let source = format!("return 1 {first} 2 {second} 3");
                let chunk = compile(source.as_bytes())?;
                let [Stmt::Return(values)] = chunk.as_slice() else {
                    return Err(source);
                };
                let [Expr::Binary(op, left, right)] = values.as_slice() else {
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
        let power = Expr::Binary("^", Box::new(Expr::Int(3)), Box::new(Expr::Int(4)));
        let product = Expr::Binary("^", Box::new(Expr::Int(2)), Box::new(power));
        let value = Expr::Unary("-", Box::new(product));
        assert_eq!(result, Ok(vec![Stmt::Return(vec![value])]));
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
