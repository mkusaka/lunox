//! Stack and operand reader for the opt-in Lua API test interpreter.
//! Numeric operands end at the first non-digit, even without whitespace.
//! Keep a cursor instead of expanding a large stress program into tokens.
use super::{Result, Value, Values, bytes};
use crate::ops::{render, truth};
use crate::stdlib::{as_float, integer, numeric, type_name};
use Value::*;

pub(super) const REGISTRY: i64 = -(i32::MAX as i64 / 2 + 1000);
const MAX_STACK: i64 = 68_000; // LUAI_MAXSTACK in the 5.5.1 test build.

// Lua stack slots start at one. Negative ordinary indices are relative to
// the top, while registry and upvalue pseudo-indices must remain unchanged.
fn absolute(index: i64, top: i64) -> i64 {
    if index < 0 && index > REGISTRY {
        // Index zero denotes a missing slot. Avoid reinterpreting an invalid
        // relative index as another relative slot during subsequent lookup.
        (top + index + 1).max(0)
    } else {
        index
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Address {
    Registry,
    Upvalue(usize),
    Stack(usize),
}

fn address(index: i64, top: usize, upvalues: usize) -> Option<Address> {
    if index == REGISTRY {
        return Some(Address::Registry);
    }
    if index < REGISTRY {
        let pos = usize::try_from(REGISTRY - 1 - index).ok()?;
        return (pos < upvalues).then_some(Address::Upvalue(pos));
    }
    let pos = usize::try_from(index - 1).ok()?;
    (pos < top).then_some(Address::Stack(pos))
}

// Convert Lua's signed rotation to a right rotation of a nonempty slice.
// One full turn in either direction is legal and leaves the slice unchanged.
fn right_rotation(width: usize, n: i64) -> Option<usize> {
    let amount = usize::try_from(n.unsigned_abs()).ok()?;
    if width == 0 || amount > width {
        None
    } else if amount == width {
        Some(0)
    } else if n < 0 {
        Some(width - amount)
    } else {
        Some(amount)
    }
}

pub(super) struct ApiStack {
    pub(super) values: Values,
    pub(super) status: String,
    pub(super) registry: Value,
    // Share the closure cells with debug.setupvalue, nested calls, and
    // continuations. Borrow a cell only for a single read or write.
    pub(super) upvalues: Vec<super::Slot>,
    program: Vec<u8>,
    pc: usize,
}

fn delimiter(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b',' | b';')
}

fn c_string(bytes: &[u8]) -> &[u8] {
    bytes.split(|b| *b == 0).next().unwrap_or_default()
}

impl ApiStack {
    pub(super) fn new(program: &[u8], values: Values) -> Result<Self> {
        if values.len() > MAX_STACK as usize {
            return Err("stack overflow".into());
        }
        Ok(Self {
            values,
            status: "OK".into(),
            registry: Nil,
            upvalues: Vec::new(),
            program: c_string(program).to_vec(),
            pc: 0,
        })
    }

    fn peek(&self) -> Option<u8> {
        self.program.get(self.pc).copied()
    }

    fn skip(&mut self) {
        loop {
            while self.peek().is_some_and(delimiter) {
                self.pc += 1;
            }
            if self.peek() != Some(b'#') {
                return;
            }
            while self.peek().is_some_and(|c| c != b'\n') {
                self.pc += 1;
            }
        }
    }

    pub(super) fn token_bytes(&mut self) -> Result<Vec<u8>> {
        self.skip();
        let quote = self.peek().filter(|b| matches!(b, b'\'' | b'"'));
        self.pc += usize::from(quote.is_some());
        let start = self.pc;
        while let Some(c) = self.peek() {
            if quote.map_or_else(|| delimiter(c), |q| c == q) {
                break;
            }
            self.pc += 1;
        }
        let end = self.pc;
        if quote.is_some() {
            if self.peek().is_none() {
                return Err("unfinished string in C script".into());
            }
            self.pc += 1;
        }
        Ok(self.program[start..end].to_vec())
    }

    pub(super) fn next(&mut self) -> Result<Option<String>> {
        let token = self.token_bytes()?;
        if token.is_empty() {
            return Ok(None);
        }
        String::from_utf8(token)
            .map(Some)
            .map_err(|_| "invalid instruction in C script".into())
    }

    pub(super) fn number(&mut self) -> Result<i64> {
        self.skip();
        let start = self.pc;
        let c = self.peek().ok_or("number expected")?;
        self.pc += 1;
        match c {
            b'.' => return Ok(i64::from(integer(&self.pop()?).unwrap_or(0) as i32)),
            b'*' => return Ok(self.top()),
            b'!' => {
                let value = match self.peek() {
                    Some(b'G') => 2,
                    Some(b'M') => 3,
                    _ => return Err("unknown registry entry".into()),
                };
                self.pc += 1;
                return Ok(value);
            }
            b'-' | b'0'..=b'9' => {}
            _ => return Err("number expected".into()),
        }
        while self.peek().is_some_and(|b| b.is_ascii_digit()) {
            self.pc += 1;
        }
        std::str::from_utf8(&self.program[start..self.pc])
            .ok()
            .and_then(|s| s.parse::<i32>().ok())
            .map(i64::from)
            .ok_or_else(|| "number expected".into())
    }

    pub(super) fn index(&mut self) -> Result<i64> {
        self.skip();
        match self.peek() {
            Some(b'R') => {
                self.pc += 1;
                Ok(REGISTRY)
            }
            Some(b'U') => {
                self.pc += 1;
                Ok(REGISTRY - self.number()?)
            }
            _ => {
                let n = self.number()?;
                Ok(absolute(n, self.top()))
            }
        }
    }

    pub(super) fn top(&self) -> i64 {
        self.values.len() as i64
    }

    fn resolve(&self, n: i64) -> Option<Address> {
        address(
            absolute(n, self.top()),
            self.values.len(),
            self.upvalues.len(),
        )
    }

    pub(super) fn get(&self, n: i64) -> Value {
        match self.resolve(n) {
            Some(Address::Registry) => self.registry.clone(),
            Some(Address::Upvalue(i)) => self.upvalues[i].borrow().clone(),
            Some(Address::Stack(i)) => self.values[i].clone(),
            None => Nil,
        }
    }

    pub(super) fn valid(&self, n: i64) -> bool {
        self.resolve(n).is_some()
    }

    pub(super) fn put(&mut self, n: i64, value: Value) -> Result<()> {
        match self.resolve(n).ok_or("invalid stack index")? {
            Address::Registry => self.registry = value,
            Address::Upvalue(i) => *self.upvalues[i].borrow_mut() = value,
            Address::Stack(i) => self.values[i] = value,
        }
        Ok(())
    }

    pub(super) fn pop(&mut self) -> Result<Value> {
        self.values.pop().ok_or_else(|| "stack underflow".into())
    }

    fn push(&mut self, v: Value) -> Result<()> {
        if self.top() >= MAX_STACK {
            return Err("stack overflow".into());
        }
        self.values.push(v);
        Ok(())
    }

    fn converted(&mut self, n: i64) -> Result<Value> {
        match self.get(n) {
            v @ (Int(_) | Float(_)) => {
                let text = Value::bytes(render(&v));
                self.put(n, text.clone())?;
                Ok(text)
            }
            Bytes(s) => Ok(Value::bytes(c_string(&s).to_vec())),
            _ => Ok(Nil),
        }
    }

    fn gsub(&mut self) -> Result<Value> {
        let mut string = || -> Result<std::rc::Rc<Vec<u8>>> {
            let i = self.number()?;
            match self.converted(i)? {
                Bytes(s) => Ok(s),
                _ => Err("string expected".into()),
            }
        };
        let (s, p, replacement) = (string()?, string()?, string()?);
        if p.is_empty() {
            return Err("empty substitution pattern".into());
        }
        let mut out = Vec::new();
        let mut input = s.as_slice();
        while let Some((first, rest)) = input.split_first() {
            if let Some(tail) = input.strip_prefix(p.as_slice()) {
                out.try_reserve(replacement.len())
                    .map_err(|_| "string too large")?;
                out.extend_from_slice(&replacement);
                input = tail;
            } else {
                out.push(*first);
                input = rest;
            }
        }
        Ok(Value::bytes(out))
    }

    fn format(&mut self, command: &str) -> Result<Value> {
        let Bytes(template) = self.converted(-2)? else {
            return Err("format string expected".into());
        };
        let arg = match command {
            "pushfstringI" => Int(i64::from(integer(&self.get(-1)).unwrap_or(0) as i32)),
            "pushfstringS" => self.converted(-1)?,
            _ => self.get(-1),
        };
        crate::stdlib::format::apply_with(&template, &[arg], |v| Ok(render(v))).map(Value::bytes)
    }

    fn query(&mut self, name: &str) -> Result<Value> {
        let i = if name == "type" {
            self.number()?
        } else {
            self.index()?
        };
        let v = self.get(i);
        Ok(match name {
            "type" => bytes(if self.valid(i) {
                type_name(&v)
            } else {
                "no value"
            }),
            "isnull" => Bool(!self.valid(i)),
            "isnil" => Bool(self.valid(i) && matches!(v, Nil)),
            "isfunction" => Bool(matches!(v, Function(_) | Native(_))),
            "iscfunction" => Bool(matches!(v, Native(_))),
            "isnumber" => Bool(numeric(&v).is_some()),
            "isstring" => Bool(matches!(v, Bytes(_) | Int(_) | Float(_))),
            "istable" => Bool(matches!(v, Table(_))),
            "isudataval" => Bool(matches!(v, UpvalueId(_))),
            "isuserdata" => Bool(matches!(v, Userdata(_) | UpvalueId(_))),
            "tobool" => Bool(truth(&v)),
            "tointeger" => Int(integer(&v).unwrap_or(0)),
            "tonumber" => Float(as_float(&v).unwrap_or(0.0)),
            "tostring" => self.converted(i)?,
            _ => return Err("invalid query".into()),
        })
    }

    pub(super) fn basic(&mut self, command: &str) -> Result<bool> {
        let pushed = match command {
            "absindex" => Int(self.index()?),
            "gettop" => Int(self.top()),
            "pushbool" => Bool(self.number()? != 0),
            "pushnum" => Float(self.number()? as f64),
            "pushint" => Int(self.number()?),
            "pushnil" => Nil,
            "pushstring" => Value::bytes(self.token_bytes()?),
            "pushstatus" => bytes(&self.status),
            "pushupvalueindex" => Int(REGISTRY - self.number()?),
            "pushvalue" => {
                let i = self.index()?;
                self.get(i)
            }
            "type" | "isnull" | "isnil" | "isfunction" | "iscfunction" | "isnumber"
            | "isstring" | "istable" | "isudataval" | "isuserdata" | "tobool" | "tointeger"
            | "tonumber" | "tostring" => self.query(command)?,
            "pushfstringI" | "pushfstringS" | "pushfstringP" => self.format(command)?,
            "gsub" => self.gsub()?,
            "checkstack" | "rawcheckstack" => {
                let n = self.number()?;
                let available = (0..=MAX_STACK - self.top()).contains(&n);
                if command == "checkstack" {
                    let detail = self.token_bytes()?;
                    if !available {
                        return Err(if detail.is_empty() {
                            "stack overflow".into()
                        } else {
                            format!("stack overflow ({})", String::from_utf8_lossy(&detail))
                        });
                    }
                    return Ok(true);
                }
                Bool(available)
            }
            "pop" | "settop" => {
                let n = self.number()?;
                let top = if command == "pop" {
                    self.top() - n
                } else if n < 0 {
                    self.top() + n + 1
                } else {
                    n
                };
                if top < 0 {
                    return Err("stack underflow".into());
                }
                if top > MAX_STACK {
                    return Err("stack overflow".into());
                }
                self.values.resize(top as usize, Nil);
                return Ok(true);
            }
            "replace" | "copy" => {
                let src = if command == "replace" {
                    -1
                } else {
                    self.index()?
                };
                let dst = self.index()?;
                self.put(dst, self.get(src))?;
                if command == "replace" {
                    self.pop()?;
                }
                return Ok(true);
            }
            "remove" | "insert" | "rotate" => {
                let i = self.index()?;
                let n = match command {
                    "insert" => 1,
                    "remove" => -1,
                    _ => self.number()?,
                };
                let Some(Address::Stack(start)) =
                    address(i, self.values.len(), self.upvalues.len())
                else {
                    return Err("invalid stack index".into());
                };
                let slots = &mut self.values[start..];
                let right = right_rotation(slots.len(), n).ok_or("invalid rotation")?;
                slots.rotate_right(right);
                if command == "remove" {
                    self.pop()?;
                }
                return Ok(true);
            }
            _ => return Ok(false),
        };
        self.push(pushed)?;
        Ok(true)
    }
}

// Clamp only the stack and closure lengths, covering every supported
// depth. Indices and rotation counts range over all signed 64-bit values.
#[cfg(kani)]
#[kani::proof]
fn resolved_api_indices_are_in_bounds() {
    let top = kani::any::<usize>().min(MAX_STACK as usize);
    let upvalues = usize::from(kani::any::<u8>());
    let index = kani::any::<i64>();
    let abs = absolute(index, top as i64);
    assert_eq!(absolute(abs, top as i64), abs);
    let actual = address(abs, top, upvalues);
    if index == REGISTRY {
        assert!(matches!(actual, Some(Address::Registry)));
    } else if index < REGISTRY && index >= REGISTRY - upvalues as i64 {
        let Some(Address::Upvalue(i)) = actual else {
            panic!("missing upvalue")
        };
        assert!(i < upvalues);
        assert_eq!(index, REGISTRY - 1 - i as i64);
    } else if index != 0 && index.unsigned_abs() <= top as u64 {
        let Some(Address::Stack(i)) = actual else {
            panic!("missing stack slot")
        };
        assert!(i < top);
        assert_eq!(
            index,
            if index > 0 {
                i as i64 + 1
            } else {
                i as i64 - top as i64
            }
        );
    } else {
        assert!(actual.is_none());
    }
}

#[cfg(kani)]
#[kani::proof]
fn rotation_amount_fits_the_selected_suffix() {
    let top = kani::any::<usize>().min(MAX_STACK as usize);
    let start = kani::any::<usize>().min(top);
    let width = top - start;
    let n = kani::any::<i64>();
    let shift = right_rotation(width, n);
    assert_eq!(
        shift.is_some(),
        width > 0 && -(width as i64) <= n && n <= width as i64
    );
    if let Some(right) = shift {
        assert!(right < width);
        assert!(start + right < top);
        let difference = i128::from(n) - right as i128;
        assert!(difference == 0 || difference == width as i128 || difference == -(width as i128));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(program: &[u8], values: Values) -> Result<Values> {
        let mut stack = ApiStack::new(program, values)?;
        while let Some(command) = stack.next()? {
            assert!(stack.basic(&command)?, "unhandled command {command}");
        }
        Ok(stack.values)
    }

    #[test]
    fn index_and_rotation_boundaries() {
        for top in [0, 1, 2, 15, MAX_STACK] {
            let resolve = |n| address(absolute(n, top), top as usize, 255);
            assert_eq!(resolve(REGISTRY), Some(Address::Registry));
            assert_eq!(resolve(REGISTRY - 255), Some(Address::Upvalue(254)));
            for missing in [i64::MIN, REGISTRY - 256, -top - 1, 0, top + 1, i64::MAX] {
                assert_eq!(resolve(missing), None);
            }
            if top > 0 {
                assert_eq!(resolve(-top), Some(Address::Stack(0)));
                assert_eq!(resolve(-1), Some(Address::Stack(top as usize - 1)));
                for n in [-top, -1, 0, 1, top] {
                    assert_eq!(
                        right_rotation(top as usize, n),
                        Some(n.rem_euclid(top) as usize)
                    );
                }
            }
            for n in [i64::MIN, -top - 1, top + 1, i64::MAX] {
                assert_eq!(right_rotation(top as usize, n), None);
            }
        }
        assert_eq!(right_rotation(0, 0), None);
        assert_eq!(
            run(b"isnull -4", vec![Int(1), Int(2)]).unwrap(),
            [Int(1), Int(2), Bool(true)]
        );
    }

    #[test]
    fn byte_tokens_comments_and_adjacent_operands() -> Result<()> {
        let s = run(
            b"# ignored\n; checkstack 12msg, pushstring 'a,b # c' ;\n pushstring \"\\\xff\"; pushstring ''; pushstring # skip\n tail\0 pushnil",
            vec![],
        )?;
        assert_eq!(
            s,
            [
                bytes("a,b # c"),
                Value::bytes(vec![b'\\', 255]),
                bytes(""),
                bytes("tail")
            ]
        );
        assert_eq!(
            run(b"pushstring '", vec![]).unwrap_err(),
            "unfinished string in C script"
        );
        assert!(run(b"pushint -", vec![]).is_err());
        assert!(run(b"pushint 2147483648", vec![]).is_err());
        Ok(())
    }

    #[test]
    fn number_operands_and_pseudo_indices() -> Result<()> {
        let mut stack = ApiStack::new(
            b"pushvalue R;pushvalue U0;pushint !M;pushint !G;pushnum U",
            vec![],
        )?;
        stack.registry = Table(5);
        for cmd in ["pushvalue", "pushvalue", "pushint", "pushint"] {
            assert_eq!(stack.next()?.as_deref(), Some(cmd));
            assert!(stack.basic(cmd)?);
        }
        assert_eq!(stack.values, [Table(5), Table(5), Int(3), Int(2)]);
        assert_eq!(stack.next()?.as_deref(), Some("pushnum"));
        assert!(stack.basic("pushnum").is_err());
        let mut stack = ApiStack::new(
            b"replace U1;pushvalue U1;isnull U2;isnil U2;pushupvalueindex 1;absindex -2",
            vec![Int(8)],
        )?;
        stack.upvalues = vec![std::rc::Rc::new(std::cell::RefCell::new(Int(0)))];
        while let Some(cmd) = stack.next()? {
            assert!(stack.basic(&cmd)?);
        }
        assert_eq!(stack.get(REGISTRY - 1), Int(8));
        assert_eq!(
            stack.values,
            [Int(8), Bool(true), Bool(false), Int(-1_073_742_824), Int(3)]
        );
        assert_eq!(
            run(b"pushnum 11 pushint . pushint * gettop", vec![])?,
            [Int(11), Int(1), Int(2)]
        );
        Ok(())
    }

    #[test]
    fn rearrangement_preserves_order_and_fills_gaps() -> Result<()> {
        let values = vec![Int(11), Int(22), Int(33), Int(44)];
        for n in -3i64..=3 {
            let result = run(format!("rotate 2 {n}").as_bytes(), values.clone())?;
            for i in 0..3 {
                assert_eq!(
                    result[1 + (i + n).rem_euclid(3) as usize],
                    values[i as usize + 1]
                );
            }
        }
        assert_eq!(
            run(
                b"insert 2; copy -1 1; remove 3; replace -2; settop 5; settop -2; pop 1",
                values
            )?,
            [Int(33), Int(33), Nil]
        );
        assert!(run(b"rotate 2 1", vec![]).is_err());
        assert!(run(b"pop 1", vec![]).is_err());
        assert_eq!(run(b"rawcheckstack 500000", vec![])?, [Bool(false)]);
        assert_eq!(
            run(b"checkstack 1000023 ''", vec![]).unwrap_err(),
            "stack overflow"
        );
        assert_eq!(
            run(b"checkstack 1000023 test", vec![]).unwrap_err(),
            "stack overflow (test)"
        );
        Ok(())
    }

    #[test]
    fn conversions_preserve_none_nil_and_numeric_subtypes() -> Result<()> {
        let values = run(
            b"pushnum 12; tostring 1; type 1; tointeger 2; tonumber 1; isnumber 1; isstring 4; pushnil;isnil 8; isnull 40; type 40",
            vec![],
        )?;
        assert_eq!(
            values,
            [
                bytes("12.0"),
                bytes("12.0"),
                bytes("string"),
                Int(12),
                Float(12.0),
                Bool(true),
                Bool(true),
                Nil,
                Bool(true),
                Bool(true),
                bytes("no value")
            ]
        );
        let values = run(
            b"tostring 1;tonumber 1;tointeger 1;tobool 1",
            vec![Table(1)],
        )?;
        assert_eq!(values, [Table(1), Nil, Float(0.0), Int(0), Bool(true)]);
        let values = run(b"tostring 1", vec![bytes("a\0b")])?;
        assert_eq!(values, [bytes("a\0b"), bytes("a")]);
        Ok(())
    }

    #[test]
    fn literal_substitution_and_formatted_push() -> Result<()> {
        let v = run(b"gsub 1 2 3", vec![bytes("a.a."), bytes("."), bytes("//")])?;
        assert_eq!(v.last(), Some(&bytes("a//a//")));
        let v = run(b"pushfstringI", vec![bytes("a%%:%c"), Int(255)])?;
        assert_eq!(v.last(), Some(&Value::bytes(b"a%:\xff".to_vec())));
        let v = run(b"pushfstringS", vec![bytes("hello %s"), bytes("world")])?;
        assert_eq!(v.last(), Some(&bytes("hello world")));
        Ok(())
    }
}

// A relative index must be frozen before pushing the next argument.
// Check both the preserved absolute address and the shifted relative
// address, including separation from the registry and all upvalues.
#[cfg(kani)]
#[kani::proof]
fn pushing_arguments_preserves_frozen_stack_addresses() {
    let top = i64::from(kani::any::<u32>());
    let added = i64::from(kani::any::<u32>());
    kani::assume(top + added <= MAX_STACK);
    let n = kani::any::<i64>();
    kani::assume(n >= -top && n < 0);
    let upvalues = usize::from(kani::any::<u8>());
    let frozen = absolute(n, top);
    let old = address(frozen, top as usize, upvalues);
    let new_top = top + added;
    assert!(matches!(old, Some(Address::Stack(_))));
    assert_eq!(
        address(absolute(frozen, new_top), new_top as usize, upvalues),
        old
    );
    assert_eq!(
        address(absolute(n - added, new_top), new_top as usize, upvalues),
        old
    );
    if added > 0 {
        assert_ne!(
            address(absolute(n, new_top), new_top as usize, upvalues),
            old
        );
    }
}
