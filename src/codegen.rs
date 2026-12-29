//! Lower supported syntax to stripped, register-based Lua 5.5 instructions.
//! Each expression owns its destination register and all higher temporaries.
use crate::chunk::{Constant, Proto, Upvalue};
use crate::compiler::{Block, Expr, Stmt};
use crate::opcode::Instruction;

// The two mutually exclusive vararg storage kinds in Lua 5.5's lobject.h.
const PF_VAHID: u8 = 1;
const PF_VATAB: u8 = 2;

type Result<T> = std::result::Result<T, String>;

fn byte(n: usize) -> Result<u8> {
    n.try_into().map_err(|_| "bytecode operand overflow".into())
}

fn bx(op: &str, dest: usize, index: usize) -> Result<u32> {
    if index > 131_071 {
        return Err("bytecode index out of range".into());
    }
    let opcode = Instruction::abc(op, byte(dest)?, 0, 0, false)?;
    Ok(opcode.0 | ((index as u32) << 15))
}

fn jump(from: usize, to: usize) -> Result<u32> {
    let delta = to as i64 - from as i64 - 1 + 16_777_215;
    if !(0..=33_554_431).contains(&delta) {
        return Err("jump out of range".into());
    }
    let opcode = Instruction::abc("JMP", 0, 0, 0, false)?;
    Ok(opcode.0 | ((delta as u32) << 7))
}

#[derive(Clone, Copy)]
enum Place {
    Local(usize),
    Upvalue(usize),
    Index(usize, usize),
    Field(usize, usize),
    Upfield(usize, usize),
}

struct Generator {
    proto: Proto,
    top: usize,
    locals: Vec<(String, usize)>,
    exits: Vec<usize>,
    inside_closing_scope: bool,
    captured: Vec<String>,
}

impl Generator {
    fn emit(&mut self, op: &str, a: usize, b: usize, c: usize) -> Result<()> {
        self.emit_k(op, a, b, c, false)
    }

    fn emit_k(&mut self, op: &str, a: usize, b: usize, c: usize, k: bool) -> Result<()> {
        self.proto.code.push(Instruction::abc(op, byte(a)?, byte(b)?, byte(c)?, k)?.0);
        Ok(())
    }

    fn reserve_jump(&mut self) -> Result<usize> {
        let pc = self.proto.code.len();
        self.emit("JMP", 0, 0, 0)?;
        Ok(pc)
    }

    fn patch(&mut self, pc: usize) -> Result<()> {
        self.proto.code[pc] = jump(pc, self.proto.code.len())?;
        Ok(())
    }

    fn local(&self, name: &str) -> Option<usize> {
        self.locals.iter().rev().find(|(s, _)| s == name).map(|v| v.1)
    }

    fn upvalue(&self, name: &str) -> Option<usize> {
        self.captured.iter().rposition(|n| n == name)
    }

    fn return_adjustment(&self) -> usize {
        if self.proto.flags == PF_VAHID {
            usize::from(self.proto.num_params) + 1
        } else {
            0
        }
    }

    fn return_values(&mut self, base: usize, count: usize) -> Result<()> {
        self.emit_k("RETURN", base, count, self.return_adjustment(), true)
    }

    fn closure(&mut self, params: &[String], variadic: Option<&str>, body: &Block, dest: usize) -> Result<()> {
        let mut child = Generator {
            proto: Proto {
                num_params: byte(params.len())?,
                flags: match variadic {
                    None => 0,
                    Some("") => PF_VAHID,
                    Some(_) => PF_VATAB,
                },
                max_stack: byte(params.len().max(2))?,
                ..Proto::default()
            },
            top: params.len(),
            locals: params.iter().cloned().enumerate().map(|(i, n)| (n, i)).collect(),
            exits: Vec::new(),
            inside_closing_scope: false,
            captured: Vec::new(),
        };
        // Keep _ENV first, followed by lexically visible parent bindings.
        // Shadowing chooses the innermost entry during lookup.
        for (i, name) in self.captured.iter().enumerate() {
            child.captured.push(name.clone());
            child.proto.upvalues.push(Upvalue { in_stack: false, index: byte(i)?, kind: 0 });
        }
        for (name, reg) in &self.locals {
            child.captured.push(name.clone());
            child.proto.upvalues.push(Upvalue { in_stack: true, index: byte(*reg)?, kind: 0 });
        }
        byte(child.captured.len())?;
        if let Some(name) = variadic {
            child.register(params.len())?;
            child.emit("VARARGPREP", 0, 0, 0)?;
            if !name.is_empty() {
                child.locals.push((name.to_owned(), child.top));
                child.top += 1;
            }
        }
        child.scope(body)?;
        child.return_values(0, 1)?;
        let index = self.proto.protos.len();
        self.proto.protos.push(child.proto);
        self.proto.code.push(bx("CLOSURE", dest, index)?);
        Ok(())
    }

    fn condition(&mut self, expr: &Expr) -> Result<usize> {
        self.expr(expr, self.top)?;
        self.emit("TEST", self.top, 0, 0)?;
        self.reserve_jump()
    }

    fn scope(&mut self, body: &Block) -> Result<()> {
        let start = (self.locals.len(), self.top);
        for stmt in body {
            self.statement(stmt)?;
        }
        if self.top > start.1 && !self.proto.protos.is_empty() {
            self.emit("CLOSE", start.1, 0, 0)?;
        }
        self.locals.truncate(start.0);
        self.top = start.1;
        Ok(())
    }

    fn finish_loop(&mut self, outer: usize) -> Result<()> {
        for i in outer..self.exits.len() {
            self.patch(self.exits[i])?;
        }
        self.exits.truncate(outer);
        Ok(())
    }

    // A bare local stays in its own register until a later assignment
    // conflicts with it. Other operands are evaluated once, left to right.
    fn operand(&mut self, expr: &Expr, next: &mut usize) -> Result<usize> {
        if let Expr::Var(name) = expr
            && let Some(reg) = self.local(name)
        {
            return Ok(reg);
        }
        let reg = *next;
        self.expr(expr, reg)?;
        *next += 1;
        Ok(reg)
    }

    fn place(&mut self, expr: &Expr, next: &mut usize) -> Result<Place> {
        match expr {
            Expr::Var(name) => {
                if let Some(reg) = self.local(name) {
                    Ok(Place::Local(reg))
                } else if let Some(id) = self.upvalue(name) {
                    Ok(Place::Upvalue(id))
                } else {
                    Ok(self.global(name, next)?.0)
                }
            }
            Expr::Index(table, key) => {
                if let Expr::Bytes(bytes) = key.as_ref()
                    && bytes.len() <= 40
                {
                    let k = self.constant(Constant::Bytes(bytes.clone()));
                    if u8::try_from(k).is_ok() {
                        if let Expr::Var(name) = table.as_ref()
                            && self.local(name).is_none()
                            && let Some(id) = self.upvalue(name)
                        {
                            return Ok(Place::Upfield(id, k));
                        }
                        return Ok(Place::Field(self.operand(table, next)?, k));
                    }
                }
                let reg = self.operand(table, next)?;
                Ok(Place::Index(reg, self.operand(key, next)?))
            }
            _ => Err("expected an assignment target".into()),
        }
    }

    // Match lparser.c's check_conflict. Stores happen in reverse order, so
    // t[i], i = x, y must save i before evaluating the right-hand side.
    fn protect(&mut self, places: &mut [Place], target: Place, next: &mut usize) -> Result<()> {
        let (opcode, src) = match target {
            Place::Local(reg) => ("MOVE", reg),
            Place::Upvalue(id) => ("GETUPVAL", id),
            _ => return Ok(()),
        };
        let mut save = false;
        for earlier in places {
            match (target, *earlier) {
                (Place::Local(r), Place::Index(table, key)) if r == table || r == key => {
                    *earlier = Place::Index(
                        if r == table { *next } else { table },
                        if r == key { *next } else { key },
                    );
                }
                (Place::Local(r), Place::Field(table, key)) if r == table => {
                    *earlier = Place::Field(*next, key);
                }
                (Place::Upvalue(i), Place::Upfield(table, key)) if i == table => {
                    *earlier = Place::Field(*next, key);
                }
                _ => continue,
            }
            save = true;
        }
        if save {
            self.register(*next)?;
            self.emit(opcode, *next, src, 0)?;
            *next += 1;
        }
        Ok(())
    }

    fn assign(&mut self, targets: &[Expr], values: &[Expr]) -> Result<()> {
        let mut next = self.top;
        let mut places = Vec::with_capacity(targets.len());
        for expr in targets {
            let place = self.place(expr, &mut next)?;
            self.protect(&mut places, place, &mut next)?;
            places.push(place);
        }
        // Keep every table/key temporary below the entire RHS result list.
        self.adjust(values, next, places.len())?;
        for (i, place) in places.into_iter().enumerate().rev() {
            let value = next + i;
            self.store(place, value)?;
        }
        Ok(())
    }

    fn store(&mut self, place: Place, value: usize) -> Result<()> {
        match place {
            Place::Local(reg) => self.emit("MOVE", reg, value, 0),
            Place::Upvalue(id) => self.emit("SETUPVAL", value, id, 0),
            Place::Index(t, k) => self.emit("SETTABLE", t, k, value),
            Place::Field(t, k) => self.emit("SETFIELD", t, k, value),
            Place::Upfield(t, k) => self.emit("SETTABUP", t, k, value),
        }
    }

    fn read(&mut self, dest: usize, place: Place) -> Result<()> {
        match place {
            Place::Local(reg) => self.emit("MOVE", dest, reg, 0),
            Place::Upvalue(id) => self.emit("GETUPVAL", dest, id, 0),
            Place::Index(t, k) => self.emit("GETTABLE", dest, t, k),
            Place::Field(t, k) => self.emit("GETFIELD", dest, t, k),
            Place::Upfield(t, k) => self.emit("GETTABUP", dest, t, k),
        }
    }

    // Resolve the lexical _ENV for each global access. Direct field opcodes
    // require a short string constant whose index fits in the C or B operand.
    fn global(&mut self, name: &str, next: &mut usize) -> Result<(Place, usize)> {
        let k = self.constant(Constant::Bytes(name.as_bytes().to_vec()));
        let field = name.len() <= 40 && u8::try_from(k).is_ok();
        let table = if let Some(reg) = self.local("_ENV") {
            if field {
                return Ok((Place::Field(reg, k), k));
            }
            reg
        } else {
            let id = self.upvalue("_ENV").ok_or("missing environment")?;
            if field {
                return Ok((Place::Upfield(id, k), k));
            }
            let reg = *next;
            self.register(reg)?;
            self.emit("GETUPVAL", reg, id, 0)?;
            *next += 1;
            reg
        };
        let key = *next;
        self.register(key)?;
        self.proto.code.push(bx("LOADK", key, k)?);
        *next += 1;
        Ok((Place::Index(table, key), k))
    }

    fn statement(&mut self, stmt: &Stmt) -> Result<()> {
        let base = self.top;
        match stmt {
            Stmt::Global(names, exprs) => {
                let mut next = base;
                let mut globals = Vec::with_capacity(names.len());
                for name in names {
                    globals.push(self.global(name, &mut next)?);
                }
                self.adjust(exprs, next, names.len())?;
                let temp = next + names.len();
                self.register(temp)?;
                for (i, (place, key)) in globals.into_iter().enumerate().rev() {
                    self.read(temp, place)?;
                    self.proto.code.push(bx("ERRNNIL", temp, key + 1)?);
                    self.store(place, next + i)?;
                }
            }
            Stmt::Local(names, exprs) => {
                self.adjust(exprs, base, names.len())?;
                for name in names {
                    self.locals.push((name.clone(), self.top));
                    self.top += 1;
                }
            }
            Stmt::Assign(targets, values) => self.assign(targets, values)?,
            Stmt::Return(exprs) => {
                self.register(base)?;
                // Only a bare, single call can transfer its frame. An iterator
                // may still have a pending close operation, even in nested blocks.
                if !self.inside_closing_scope
                    && let [call @ (Expr::Call(..) | Expr::Method(..))] = exprs.as_slice()
                {
                    let argc = self.call_operands(call, base)?;
                    self.emit_k("TAILCALL", base, argc, self.return_adjustment(), true)?;
                    self.return_values(base, 0)?;
                } else {
                    let b = self.list(exprs, base)?;
                    self.return_values(base, b)?;
                }
            }
            Stmt::Call(expr) => self.call(expr, base, 1)?,
            Stmt::Do(body) => self.scope(body)?,
            Stmt::If(branches, fallback) => {
                let mut ends = Vec::new();
                for (condition, body) in branches {
                    let skip = self.condition(condition)?;
                    self.scope(body)?;
                    ends.push(self.reserve_jump()?);
                    self.patch(skip)?;
                }
                self.scope(fallback)?;
                for end in ends {
                    self.patch(end)?;
                }
            }
            Stmt::Break => {
                let pc = self.reserve_jump()?;
                self.exits.push(pc);
            }
            Stmt::While(condition, body) => {
                let outer = self.exits.len();
                let start = self.proto.code.len();
                let skip = self.condition(condition)?;
                self.scope(body)?;
                self.proto.code.push(jump(self.proto.code.len(), start)?);
                self.patch(skip)?;
                self.finish_loop(outer)?;
                if usize::from(self.proto.max_stack) > base && !self.proto.protos.is_empty() {
                    self.emit("CLOSE", base, 0, 0)?;
                }
            }
            Stmt::Repeat(body, condition) => {
                let outer = self.exits.len();
                let start = self.proto.code.len();
                let locals = self.locals.len();
                for stmt in body {
                    self.statement(stmt)?;
                }
                self.expr(condition, self.top)?;
                if !self.proto.protos.is_empty() {
                    self.emit("CLOSE", base, 0, 0)?;
                }
                self.emit("TEST", self.top, 0, 0)?;
                self.proto.code.push(jump(self.proto.code.len(), start)?);
                self.locals.truncate(locals);
                self.top = base;
                self.finish_loop(outer)?;
                if usize::from(self.proto.max_stack) > base && !self.proto.protos.is_empty() {
                    self.emit("CLOSE", base, 0, 0)?;
                }
            }
            Stmt::For(name, first, last, step, body) => {
                let outer = self.exits.len();
                self.expr(first, base)?;
                self.expr(last, base + 1)?;
                self.expr(step, base + 2)?;
                self.top += 3;
                self.locals.push((name.clone(), base + 2));
                let pc = self.reserve_jump()?;
                self.scope(body)?;
                if !self.proto.protos.is_empty() {
                    self.emit("CLOSE", base + 2, 0, 0)?;
                }
                let count = self.proto.code.len() - pc;
                self.proto.code[pc] = bx("FORPREP", base, count - 1)?;
                self.proto.code.push(bx("FORLOOP", base, count)?);
                self.top = base;
                self.locals.pop();
                self.finish_loop(outer)?;
                if usize::from(self.proto.max_stack) > base && !self.proto.protos.is_empty() {
                    self.emit("CLOSE", base, 0, 0)?;
                }
            }
            Stmt::ForIn(names, values, body) => {
                let outer = self.exits.len();
                let nlocals = self.locals.len();
                self.adjust(values, base, 4)?;
                self.register(base + 2 + names.len().max(3))?;
                self.top = base + 3 + names.len();
                for (i, name) in names.iter().enumerate() {
                    self.locals.push((name.clone(), base + 3 + i));
                }
                let prep = self.reserve_jump()?;
                let previous = self.inside_closing_scope;
                self.inside_closing_scope = true;
                self.scope(body)?;
                self.inside_closing_scope = previous;
                if !self.proto.protos.is_empty() {
                    self.emit("CLOSE", base + 3, 0, 0)?;
                }
                let size = self.proto.code.len() - prep - 1;
                self.proto.code[prep] = bx("TFORPREP", base, size)?;
                self.emit("TFORCALL", base, 0, names.len())?;
                self.proto.code.push(bx("TFORLOOP", base, size + 2)?);
                self.finish_loop(outer)?;
                self.emit("CLOSE", base, 0, 0)?;
                self.locals.truncate(nlocals);
                self.top = base;
            }
            Stmt::LocalFunction(name, expr) => {
                self.locals.push((name.clone(), base));
                self.top += 1;
                self.expr(expr, base)?;
            }
        }
        Ok(())
    }

    // Lua's open lists encode B=0. Otherwise the operand is the count plus one.
    fn list(&mut self, exprs: &[Expr], base: usize) -> Result<usize> {
        for (i, expr) in exprs.iter().enumerate() {
            if i + 1 == exprs.len() && self.multiple(expr, base + i, 0)? {
                return Ok(0);
            }
            self.expr(expr, base + i)?;
        }
        Ok(exprs.len() + 1)
    }

    fn adjust(&mut self, exprs: &[Expr], base: usize, count: usize) -> Result<()> {
        if count != 0 {
            self.register(base + count - 1)?;
        }
        for (i, expr) in exprs.iter().enumerate() {
            if i + 1 == exprs.len() && self.multiple(expr, base + i, count.saturating_sub(i) + 1)? {
                return Ok(());
            }
            self.expr(expr, base + i)?;
        }
        if exprs.len() < count {
            self.emit("LOADNIL", base + exprs.len(), count - exprs.len() - 1, 0)?;
        }
        Ok(())
    }

    fn varargs(&mut self, dest: usize, count: usize) -> Result<()> {
        let table = self.proto.flags == PF_VATAB;
        let reg = usize::from(self.proto.num_params);
        self.emit_k("VARARG", dest, reg, count, table)
    }

    fn multiple(&mut self, expr: &Expr, base: usize, count: usize) -> Result<bool> {
        match expr {
            Expr::Call(..) | Expr::Method(..) => self.call(expr, base, count)?,
            Expr::Vararg => {
                self.register(base)?;
                self.varargs(base, count)?;
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    fn call(&mut self, expr: &Expr, base: usize, count: usize) -> Result<()> {
        let b = self.call_operands(expr, base)?;
        self.emit("CALL", base, b, count)
    }

    fn call_operands(&mut self, expr: &Expr, base: usize) -> Result<usize> {
        let (args, offset) = match expr {
            Expr::Call(func, args) => {
                self.expr(func, base)?;
                (args, 1)
            }
            Expr::Method(obj, key, args) => {
                self.expr(obj, base + 1)?;
                let k = self.constant(Constant::Bytes(key.as_bytes().to_vec()));
                if key.len() <= 40 && u8::try_from(k).is_ok() {
                    self.emit("GETFIELD", base, base + 1, k)?;
                } else {
                    self.proto.code.push(bx("LOADK", base, k)?);
                    self.emit("GETTABLE", base, base + 1, base)?;
                }
                (args, 2)
            }
            _ => return Err("function call expected".into()),
        };
        let n = self.list(args, base + offset)?;
        Ok(if n == 0 { 0 } else { n + offset - 1 })
    }

    fn register(&mut self, dest: usize) -> Result<()> {
        self.proto.max_stack = self.proto.max_stack.max(byte(dest + 1)?);
        Ok(())
    }

    fn constant(&mut self, value: Constant) -> usize {
        // Do not merge signed zeroes: division can distinguish them.
        if let Some(i) = self.proto.constants.iter().position(|k| match (k, &value) {
            (Constant::Float(x), Constant::Float(y)) => x.to_bits() == y.to_bits(),
            _ => k == &value,
        }) {
            return i;
        }
        let i = self.proto.constants.len();
        self.proto.constants.push(value);
        i
    }

    fn load(&mut self, dest: usize, value: Constant) -> Result<()> {
        let index = self.constant(value);
        self.proto.code.push(bx("LOADK", dest, index)?);
        Ok(())
    }

    fn expr(&mut self, expr: &Expr, dest: usize) -> Result<()> {
        self.register(dest)?;
        match expr {
            Expr::Nil => self.emit("LOADNIL", dest, 0, 0),
            Expr::Bool(b) => self.emit(if *b { "LOADTRUE" } else { "LOADFALSE" }, dest, 0, 0),
            Expr::Int(i) => self.load(dest, Constant::Int(*i)),
            Expr::Float(f) => self.load(dest, Constant::Float(*f)),
            Expr::Bytes(s) => self.load(dest, Constant::Bytes(s.clone())),
            Expr::Var(_) => {
                let mut next = dest;
                let place = self.place(expr, &mut next)?;
                self.read(dest, place)
            }
            Expr::Vararg => self.varargs(dest, 2),
            Expr::Paren(inner) => self.expr(inner, dest),
            Expr::Table(fields) => {
                self.emit("NEWTABLE", dest, 0, 0)?;
                self.emit("EXTRAARG", 0, 0, 0)?;
                let mut next = 1;
                for (i, (key, value)) in fields.iter().enumerate() {
                    if let Some(key) = key {
                        self.expr(key, dest + 1)?;
                        self.expr(value, dest + 2)?;
                        self.emit("SETTABLE", dest, dest + 1, dest + 2)?;
                    } else {
                        if i + 1 == fields.len() && self.multiple(value, dest + 1, 0)? {
                            let offset = next - 1;
                            let word = Instruction::abc("SETLIST", byte(dest)?, 0, 0, false)?;
                            self.proto.code.push(word.0 | ((offset as u32) << 22));
                            continue;
                        }
                        self.expr(value, dest + 1)?;
                        self.emit("SETI", dest, next, dest + 1)?;
                        next += 1;
                    }
                }
                Ok(())
            }
            Expr::Index(table, key) => {
                self.expr(table, dest)?;
                self.expr(key, dest + 1)?;
                self.emit("GETTABLE", dest, dest, dest + 1)
            }
            Expr::Unary(op, value) => {
                self.expr(value, dest)?;
                let name = match *op {
                    "-" => "UNM",
                    "~" => "BNOT",
                    "not" => "NOT",
                    "#" => "LEN",
                    _ => return Err("unknown unary operator".into()),
                };
                self.emit(name, dest, dest, 0)
            }
            Expr::Binary(op, left, right) => {
                self.expr(left, dest)?;
                if matches!(*op, "and" | "or") {
                    self.emit_k("TEST", dest, 0, 0, *op == "or")?;
                    let skip = self.reserve_jump()?;
                    self.expr(right, dest)?;
                    return self.patch(skip);
                }
                self.expr(right, dest + 1)?;
                self.binary(op, dest)
            }
            Expr::Call(..) | Expr::Method(..) => self.call(expr, dest, 2),
            Expr::Function(params, vararg, body) => self.closure(params, vararg.as_deref(), body, dest),
        }
    }

    fn binary(&mut self, op: &str, reg: usize) -> Result<()> {
        if op == ".." {
            return self.emit("CONCAT", reg, 2, 0);
        }
        let (opcode, event) = match op {
            "+" => ("ADD", 6),
            "-" => ("SUB", 7),
            "*" => ("MUL", 8),
            "%" => ("MOD", 9),
            "^" => ("POW", 10),
            "/" => ("DIV", 11),
            "//" => ("IDIV", 12),
            "&" => ("BAND", 13),
            "|" => ("BOR", 14),
            "~" => ("BXOR", 15),
            "<<" => ("SHL", 16),
            ">>" => ("SHR", 17),
            _ => {
                let (name, left, right) = match op {
                    "==" | "~=" => ("EQ", reg, reg + 1),
                    "<" => ("LT", reg, reg + 1),
                    "<=" => ("LE", reg, reg + 1),
                    ">" => ("LT", reg + 1, reg),
                    ">=" => ("LE", reg + 1, reg),
                    _ => return Err("unknown binary operator".into()),
                };
                self.emit_k(name, left, right, 0, op != "~=")?;
                let yes = self.reserve_jump()?;
                self.emit("LFALSESKIP", reg, 0, 0)?;
                self.patch(yes)?;
                return self.emit("LOADTRUE", reg, 0, 0);
            }
        };
        self.emit(opcode, reg, reg, reg + 1)?;
        self.emit("MMBIN", reg, reg + 1, event)
    }
}

/// Emit the main prototype with an external _ENV upvalue and hidden varargs.
pub fn generate(block: &Block) -> Result<Proto> {
    let mut generator = Generator {
        proto: Proto {
            flags: PF_VAHID,
            max_stack: 2,
            upvalues: vec![Upvalue { in_stack: true, index: 0, kind: 0 }],
            ..Proto::default()
        },
        top: 0,
        locals: Vec::new(),
        exits: Vec::new(),
        inside_closing_scope: false,
        captured: vec!["_ENV".to_owned()],
    };
    generator.emit("VARARGPREP", 0, 0, 0)?;
    generator.scope(block)?;
    if !generator.exits.is_empty() {
        return Err("break outside loop".into());
    }
    generator.return_values(0, 1)?;
    Ok(generator.proto)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::compile;

    #[test]
    fn bytecode_matches_text_execution() -> Result<()> {
        for source in [
            "local function f(a,...args) args[1]=a return args.n,... end return f(5,1,2,nil)",
            "local function f(...args) local function g() return args[2] end return g() end return f(4,9)",
            "global x=4; global function add(y) return x+y end; return add(38)",
            "local x=1; do global x=2; x=x+1 end; return x,_ENV.x",
            "local f={} for i=1,3 do f[i]=function() return i end end return f[1](),f[3]()",
            "local s=0; for i,v in ipairs({5,7}) do s=s+i*v end; return s",
            "local n=0; repeat n=n+1 until n>5; return n",
            "local function inc(x) return function() x=x+1 return x end end local f=inc(3) return f(),f()",
        ] {
            let proto = generate(&compile(source.as_bytes())?)?;
            let chunk = crate::chunk::dump(&proto, true)?;
            let actual = crate::Lua::new().run_bytecode(&chunk)?;
            let expected = crate::Lua::new().run(source.as_bytes())?;
            assert_eq!(actual, expected, "{source}");
        }
        Ok(())
    }

    #[test]
    fn lexical_environment_matches_lua_5_5_1() -> Result<()> {
        for (source, expected) in [
            ("local p=print; local _ENV={x=3}; x=x+4; p(x)", "7\n"),
            ("local p=print; local _ENV={x=1}; local function f() x=x+1; return x end; _ENV={x=20}; p(f(),x)", "21\t21\n"),
            ("local function f(_ENV) x=x+1; return x end print(f({x=7}))", "8\n"),
            ("local p=print; local a,b={},{}; local _ENV=a; x,_ENV=1,b; p(a.x,b.x)", "1\tnil\n"),
            ("local p=print; local _ENV={}; global a,b=2,3; p(a,b)", "2\t3\n"),
            ("local p=print; local _ENV={}; do local _ENV={x=3} p(x) end p(x)", "3\nnil\n"),
            ("this_is_a_long_global_identifier_that_needs_a_register=42; print(this_is_a_long_global_identifier_that_needs_a_register)", "42\n"),
        ] {
            let proto = generate(&compile(source.as_bytes())?)?;
            let chunk = crate::chunk::dump(&proto, true)?;
            let mut vm = crate::Lua::new();
            vm.run_bytecode(&chunk)?;
            assert_eq!(vm.take_output(), expected.as_bytes(), "{source}");
        }
        Ok(())
    }

    #[test]
    fn indexed_store_order_matches_lua_5_5_1() -> Result<()> {
        // Expected output collected by executing these chunks with Lua 5.5.1.
        for (source, expected) in [
            ("local t={1,2}; t[1],t[2]=t[2],t[1]; print(t[1],t[2])", "2\t1\n"),
            ("local a={}; local t=a; t.x,t=1,{}; print(a.x,t.x)", "1\tnil\n"),
            ("local t={}; local i=1; t[i],i=11,2; print(t[1],t[2],i)", "11\tnil\t2\n"),
            ("local t={}; local i=1; i,t[i]=2,11; print(t[1],t[2],i)", "11\tnil\t2\n"),
            ("local t={}; t[1],t[1]=20,30; print(t[1])", "20\n"),
            ("local t={} local seq='' local function k(s) seq=seq..s return s end local function rhs() seq=seq..'R' return 3,4 end t[k('a')],t[k('b')]=rhs() print(seq,t.a,t.b)", "abR\t3\t4\n"),
            ("local t={}; local i=1; local function update() i=2 return 7 end; t[i],t.x=update(),3; print(t[1],t[2],t.x)", "nil\t7\t3\n"),
            ("local t={}; local i=1; local function update() i=2 return 7 end; local function test() t[i],t.x=update(),3 end test(); print(t[1],t[2],t.x)", "7\tnil\t3\n"),
        ] {
            let proto = generate(&compile(source.as_bytes())?)?;
            let chunk = crate::chunk::dump(&proto, true)?;
            let mut vm = crate::Lua::new();
            vm.run_bytecode(&chunk)?;
            assert_eq!(vm.take_output(), expected.as_bytes(), "{source}");
        }
        Ok(())
    }

    #[test]
    fn tailcall_only_for_unadjusted_final_calls() -> Result<()> {
        for (source, expected) in [
            ("return f(...)", true),
            ("return t:m(1)", true),
            ("return (f())", false),
            ("return 1,f()", false),
            ("for k in pairs(t) do return f(k) end", false),
        ] {
            let proto = generate(&compile(source.as_bytes())?)?;
            let tail = proto.code.iter().copied().map(Instruction)
                .find(|i| i.name() == Ok("TAILCALL"));
            assert_eq!(tail.is_some(), expected, "{source}");
            if let Some(op) = tail {
                assert_eq!(op.c(), 1);
                assert!(op.k());
            }
        }
        Ok(())
    }

    #[test]
    fn numeric_loop_offsets_follow_the_body() -> Result<()> {
        let proto = generate(&compile(b"local s=0 for i=1,10 do s=s+i end return s")?)?;
        for (pc, &word) in proto.code.iter().enumerate() {
            let op = Instruction(word);
            if op.name()? == "FORPREP" {
                let end = pc + op.bx() + 1;
                let back = Instruction(proto.code[end]);
                assert_eq!(back.name()?, "FORLOOP");
                assert_eq!(end - back.bx(), pc);
                return Ok(());
            }
        }
        Err("missing FORPREP".into())
    }

    #[test]
    fn vararg_table_is_a_real_register() -> Result<()> {
        let block = compile(b"local function f(x,...v) v[1]=x; return ... end return f(4,5,6)")?;
        let proto = generate(&block)?;
        let nested = &proto.protos[0];
        assert_eq!(nested.flags, PF_VATAB);
        for &word in &nested.code {
            let op = Instruction(word);
            match op.name()? {
                "VARARG" => assert!(op.k() && op.b() == 1),
                "RETURN" => assert_eq!(op.c(), 0),
                _ => {}
            }
        }
        let chunk = crate::chunk::dump(&proto, true)?;
        let expected = vec![crate::Value::Int(4), crate::Value::Int(6)];
        assert_eq!(crate::Lua::new().run_bytecode(&chunk)?, expected);
        Ok(())
    }

    #[test]
    fn generation_rejects_register_overflow() -> Result<()> {
        let block = compile(format!("return {}0", "1,".repeat(256)).as_bytes())?;
        assert!(generate(&block).is_err());
        Ok(())
    }
}
