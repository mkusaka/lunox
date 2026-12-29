//! Lower supported syntax to stripped, register-based Lua 5.5 instructions.
//! Each expression owns its destination register and all higher temporaries.
use crate::chunk::{Constant, Proto, Upvalue};
use crate::compiler::{Block, Expr, FunctionLines, Stmt};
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

struct Label {
    level: usize,
    pc: usize,
    jumps: Vec<usize>,
}

// Keep integer, float and string literals distinct. Float bit patterns
// preserve the sign of zero, which arithmetic can observe.
#[derive(PartialEq, Eq, Hash)]
enum Literal {
    Nil,
    Bool(bool),
    Int(i64),
    Float(u64),
    Bytes(std::rc::Rc<Vec<u8>>),
}

impl From<&Constant> for Literal {
    fn from(value: &Constant) -> Self {
        match value {
            Constant::Nil => Self::Nil,
            Constant::Bool(v) => Self::Bool(*v),
            Constant::Int(v) => Self::Int(*v),
            Constant::Float(v) => Self::Float(v.to_bits()),
            Constant::Bytes(v) => Self::Bytes(v.clone()),
        }
    }
}

struct Generator<'a> {
    literals: std::collections::HashMap<Literal, usize>,
    debug_slots: Vec<usize>,
    indexed_vararg: Option<String>,
    lines: Option<&'a [u32]>,
    line: u32,
    previous_line: u32,
    labels: Vec<std::collections::HashMap<String, Label>>,
    proto: Proto,
    top: usize,
    locals: Vec<(String, usize)>,
    exits: Vec<usize>,
    inside_closing_scope: bool,
    captured: Vec<String>,
    outer: std::collections::HashSet<String>,
}

impl Generator<'_> {
    // Record instruction ranges lazily, including opcodes written directly
    // into the code vector. Lua reserves -128 for an absolute line record.
    fn flush_lines(&mut self) {
        if self.lines.is_none() {
            return;
        }
        let debug = &mut self.proto.debug;
        for pc in debug.line_deltas.len()..self.proto.code.len() {
            let delta = i64::from(self.line) - i64::from(self.previous_line);
            if !(-127..=127).contains(&delta) || (pc > 0 && pc % 128 == 0) {
                debug.absolute_lines.push((pc as u32, self.line));
                debug.line_deltas.push(i8::MIN);
            } else {
                debug.line_deltas.push(delta as i8);
            }
            self.previous_line = self.line;
        }
    }

    fn begin_locals(&mut self) {
        if self.lines.is_none() {
            return;
        }
        let end = self.locals.last().map_or(0, |(_, i)| *i + 1);
        while self.debug_slots.len() < end {
            let reg = self.debug_slots.len();
            let name = self
                .locals
                .iter()
                .find(|(_, r)| *r == reg)
                .map_or("(for state)", |(n, _)| n.as_str());
            self.debug_slots.push(self.proto.debug.locals.len());
            self.proto.debug.locals.push(crate::chunk::Local {
                name: Some(name.as_bytes().to_vec()),
                start_pc: self.proto.code.len() as u32,
                end_pc: 0,
            });
        }
    }

    fn end_locals(&mut self, top: usize) {
        while self.debug_slots.len() > top {
            if let Some(i) = self.debug_slots.pop() {
                self.proto.debug.locals[i].end_pc = self.proto.code.len() as u32;
            }
        }
    }

    fn finish_debug(&mut self) {
        self.end_locals(0);
        self.flush_lines();
        self.proto.debug.upvalue_names = self
            .captured
            .iter()
            .map(|name| Some(name.as_bytes().to_vec()))
            .collect();
    }

    fn emit(&mut self, op: &str, a: usize, b: usize, c: usize) -> Result<()> {
        self.emit_k(op, a, b, c, false)
    }

    fn emit_k(&mut self, op: &str, a: usize, b: usize, c: usize, k: bool) -> Result<()> {
        self.proto
            .code
            .push(Instruction::abc(op, byte(a)?, byte(b)?, byte(c)?, k)?.0);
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
        self.locals
            .iter()
            .rev()
            .find(|(s, _)| s == name)
            .map(|v| v.1)
    }

    // Upvalue indices follow first use, including references from children.
    fn upvalue(&mut self, name: &str) -> Option<usize> {
        if let Some(i) = self.captured.iter().position(|n| n == name) {
            return Some(i);
        }
        if !self.outer.contains(name) {
            return None;
        }
        self.captured.push(name.to_owned());
        Some(self.captured.len() - 1)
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

    // Specialize after lowering the whole body. Even a later closure can
    // capture a local before a backwards jump reaches an earlier return.
    fn specialize_returns(&mut self) -> Result<()> {
        use crate::opcode::Opcode;
        if self.proto.flags != 0
            || self
                .proto
                .protos
                .iter()
                .any(|p| p.upvalues.iter().any(|u| u.in_stack))
            || self.proto.code.iter().any(|&word| {
                matches!(
                    Instruction(word).opcode(),
                    Ok(Opcode::Tbc | Opcode::Tforprep)
                )
            })
        {
            return Ok(());
        }
        for word in &mut self.proto.code {
            let i = Instruction(*word);
            if i.opcode()? == Opcode::Return {
                let op = match i.b() {
                    1 => "RETURN0",
                    2 => "RETURN1",
                    _ => continue,
                };
                *word = Instruction::abc(op, byte(i.a())?, byte(i.b())?, 0, false)?.0;
            }
        }
        Ok(())
    }

    fn closure(
        &mut self,
        params: &[String],
        variadic: Option<&str>,
        body: &Block,
        info: &FunctionLines,
        dest: usize,
    ) -> Result<()> {
        let indexed = variadic.filter(|n| crate::vararg::indexed_only(n, body));
        let mut child = Generator {
            literals: Default::default(),
            debug_slots: Vec::new(),
            indexed_vararg: indexed.map(str::to_owned),
            lines: Some(&info.statements),
            line: info.first,
            previous_line: info.first,
            labels: Vec::new(),
            proto: Proto {
                source: self
                    .proto
                    .source
                    .clone()
                    .or_else(|| info.source.as_deref().cloned()),
                line_defined: info.first,
                last_line_defined: info.last,
                num_params: byte(params.len())?,
                flags: match variadic {
                    None => 0,
                    Some("") => PF_VAHID,
                    Some(_) if indexed.is_some() => PF_VAHID,
                    Some(_) => PF_VATAB,
                },
                max_stack: byte(params.len().max(2))?,
                ..Proto::default()
            },
            top: params.len(),
            locals: params
                .iter()
                .cloned()
                .enumerate()
                .map(|(i, n)| (n, i))
                .collect(),
            exits: Vec::new(),
            inside_closing_scope: false,
            captured: Vec::new(),
            outer: self
                .outer
                .iter()
                .chain(&self.captured)
                .chain(self.locals.iter().map(|(name, _)| name))
                .cloned()
                .collect(),
        };
        if let Some(name) = variadic {
            child.register(params.len())?;
            child.emit("VARARGPREP", 0, 0, 0)?;
            let label = if name.is_empty() {
                "(vararg table)"
            } else {
                name
            };
            child.locals.push((label.to_owned(), child.top));
            child.top += 1;
        }
        child.begin_locals();
        child.scope(body)?;
        child.line = info.return_line;
        child.return_values(0, 1)?;
        child.specialize_returns()?;
        byte(child.captured.len())?;
        for name in &child.captured {
            let (in_stack, index) = if let Some(reg) = self.local(name) {
                (true, reg)
            } else {
                (
                    false,
                    self.upvalue(name).ok_or("unresolved parent upvalue")?,
                )
            };
            child.proto.upvalues.push(Upvalue {
                in_stack,
                index: byte(index)?,
                kind: 0,
            });
        }
        child.finish_debug();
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

    fn open_labels(&mut self, body: &Block, repeat: bool) -> Result<()> {
        // Labels at the end of a block are outside its locals, except
        // before 'until', where the condition can still use those locals.
        let mut labels = std::collections::HashMap::new();
        let mut level = self.top;
        let last = if repeat {
            Some(body.len())
        } else {
            body.iter().rposition(|s| !matches!(s, Stmt::Label(_)))
        };
        for (index, stmt) in body.iter().enumerate() {
            match stmt {
                Stmt::Local(names, _) | Stmt::CloseLocal(names, _, _) => level += names.len(),
                Stmt::LocalFunction(_, _) => level += 1,
                Stmt::Label(name) => {
                    let level = if last.is_some_and(|end| index < end) {
                        level
                    } else {
                        self.top
                    };
                    let label = Label {
                        level,
                        pc: 0,
                        jumps: Vec::new(),
                    };
                    if labels.insert(name.clone(), label).is_some() {
                        return Err("duplicate label".into());
                    }
                }
                _ => {}
            }
        }
        self.labels.push(labels);
        Ok(())
    }

    fn statements(&mut self, body: &Block, repeat: bool) -> Result<()> {
        self.open_labels(body, repeat)?;
        let outer_line = self.line;
        for stmt in body {
            if let Some(lines) = self.lines {
                self.flush_lines();
                let (&line, remaining) = lines.split_first().ok_or("missing statement line")?;
                self.lines = Some(remaining);
                self.line = line;
                if self.proto.line_defined != 0 {
                    self.proto.last_line_defined = self.proto.last_line_defined.max(self.line);
                }
            }
            self.statement(stmt)?;
        }
        self.flush_lines();
        self.line = outer_line;
        for label in self
            .labels
            .pop()
            .ok_or("missing label scope")?
            .into_values()
        {
            for pc in label.jumps {
                self.proto.code[pc] = jump(pc, label.pc)?;
            }
        }
        Ok(())
    }

    fn scope(&mut self, body: &Block) -> Result<()> {
        self.begin_locals();
        let start = (self.locals.len(), self.top);
        let previous = self.inside_closing_scope;
        self.statements(body, false)?;
        if self.top > start.1 && (self.inside_closing_scope || !self.proto.protos.is_empty()) {
            self.emit("CLOSE", start.1, 0, 0)?;
        }
        self.inside_closing_scope = previous;
        self.end_locals(start.1);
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
                    && bytes.len() <= crate::chunk::MAX_SHORT_STRING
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
        if let ([Expr::Var(name)], [expr]) = (targets, values)
            && let Some(dest) = self.local(name)
        {
            // A literal cannot observe the old destination or invoke a
            // metamethod. Load it directly so count hooks see one instruction.
            if matches!(
                expr,
                Expr::Nil | Expr::Bool(_) | Expr::Int(_) | Expr::Float(_) | Expr::Bytes(_)
            ) {
                return self.expr(expr, dest);
            }
            if self.local_math(expr, dest)? {
                return Ok(());
            }
        }
        let mut places = Vec::with_capacity(targets.len());
        for expr in targets {
            let place = self.place(expr, &mut next)?;
            self.protect(&mut places, place, &mut next)?;
            places.push(place);
        }
        if let ([place], [expr]) = (places.as_slice(), values) {
            let table = match *place {
                Place::Index(t, key) => Some(("SETTABLE", t, key)),
                Place::Field(t, key) => Some(("SETFIELD", t, key)),
                Place::Upfield(t, key) => Some(("SETTABUP", t, key)),
                _ => None,
            };
            if let Some((op, t, key)) = table {
                return self.store_field(op, t, key, expr, next);
            }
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
        let k = self.constant(Constant::Bytes(name.as_bytes().to_vec().into()));
        let field = name.len() <= crate::chunk::MAX_SHORT_STRING && u8::try_from(k).is_ok();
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
        self.load_index(key, k)?;
        *next += 1;
        Ok((Place::Index(table, key), k))
    }

    fn statement(&mut self, stmt: &Stmt) -> Result<()> {
        match stmt {
            Stmt::Global(names, exprs) => self.global_declaration(names, exprs),
            Stmt::Local(names, exprs) => self.local_declaration(names, exprs, None),
            Stmt::CloseLocal(names, exprs, index) => {
                self.local_declaration(names, exprs, Some(*index))
            }
            Stmt::LocalFunction(name, expr) => self.local_function(name, expr),
            Stmt::Assign(targets, values) => self.assign(targets, values),
            Stmt::Return(exprs) => self.return_statement(exprs),
            Stmt::Call(expr) => self.call(expr, self.top, 1),
            Stmt::Do(body) => self.scope(body),
            Stmt::If(branches, fallback) => self.conditional(branches, fallback),
            Stmt::Label(name) => self.mark_label(name),
            Stmt::Goto(name) => self.jump_to(name),
            Stmt::Break => {
                let pc = self.reserve_jump()?;
                self.exits.push(pc);
                Ok(())
            }
            Stmt::While(condition, body) => self.while_loop(condition, body),
            Stmt::Repeat(body, condition) => self.repeat_loop(body, condition),
            Stmt::For(name, first, last, step, body) => {
                self.numeric_loop(name, first, last, step, body)
            }
            Stmt::ForIn(names, values, body) => self.generic_loop(names, values, body),
        }
    }

    fn global_declaration(&mut self, names: &[String], exprs: &[Expr]) -> Result<()> {
        let base = self.top;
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
            // Zero means the name does not fit the Bx operand.
            let name_index = if key < 131_071 { key + 1 } else { 0 };
            self.proto.code.push(bx("ERRNNIL", temp, name_index)?);
            self.store(place, next + i)?;
        }
        Ok(())
    }

    fn local_declaration(
        &mut self,
        names: &[String],
        exprs: &[Expr],
        close: Option<usize>,
    ) -> Result<()> {
        let base = self.top;
        self.adjust(exprs, base, names.len())?;
        for name in names {
            self.locals.push((name.clone(), self.top));
            self.top += 1;
        }
        self.begin_locals();
        if let Some(index) = close {
            if index >= names.len() {
                return Err("invalid to-be-closed local index".into());
            }
            self.inside_closing_scope = true;
            self.emit("TBC", base + index, 0, 0)?;
        }
        Ok(())
    }

    fn local_function(&mut self, name: &str, expr: &Expr) -> Result<()> {
        let base = self.top;
        self.locals.push((name.to_owned(), base));
        self.top += 1;
        self.expr(expr, base)?;
        self.begin_locals();
        Ok(())
    }

    fn return_statement(&mut self, exprs: &[Expr]) -> Result<()> {
        let base = self.top;
        self.register(base)?;
        // Only a bare, single call can transfer its frame. An iterator
        // may still have a pending close operation, even in nested blocks.
        if !self.inside_closing_scope
            && let [call @ (Expr::Call(..) | Expr::Method(..))] = exprs
        {
            let argc = self.call_operands(call, base)?;
            self.emit_call(call, base, argc, self.return_adjustment(), true)?;
            self.return_values(base, 0)?;
        } else {
            let b = self.list(exprs, base)?;
            self.return_values(base, b)?;
        }
        Ok(())
    }

    fn conditional(&mut self, branches: &[(Expr, Block)], fallback: &Block) -> Result<()> {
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
        Ok(())
    }

    fn mark_label(&mut self, name: &str) -> Result<()> {
        let label = self
            .labels
            .last_mut()
            .and_then(|m| m.get_mut(name))
            .ok_or("missing label")?;
        label.pc = self.proto.code.len();
        Ok(())
    }

    fn jump_to(&mut self, name: &str) -> Result<()> {
        let scope = self
            .labels
            .iter()
            .rposition(|m| m.contains_key(name))
            .ok_or("unresolved goto")?;
        let level = self.labels[scope][name].level;
        if level > self.top {
            return Err("goto enters a local scope".into());
        }
        if level < self.top {
            self.emit("CLOSE", level, 0, 0)?;
        }
        let pc = self.reserve_jump()?;
        self.labels[scope]
            .get_mut(name)
            .ok_or("missing label")?
            .jumps
            .push(pc);
        Ok(())
    }

    fn while_loop(&mut self, condition: &Expr, body: &Block) -> Result<()> {
        let base = self.top;
        let outer = self.exits.len();
        let start = self.proto.code.len();
        let skip = self.condition(condition)?;
        self.scope(body)?;
        self.proto.code.push(jump(self.proto.code.len(), start)?);
        self.patch(skip)?;
        if self.exits.len() > outer {
            self.finish_loop(outer)?;
            self.emit("CLOSE", base, 0, 0)?;
        }
        Ok(())
    }

    fn repeat_loop(&mut self, body: &Block, condition: &Expr) -> Result<()> {
        let base = self.top;
        let outer = self.exits.len();
        let start = self.proto.code.len();
        let locals = self.locals.len();
        let previous = self.inside_closing_scope;
        self.statements(body, true)?;
        self.expr(condition, self.top)?;
        // Test while the locals are live. A close handler may call
        // back into Lua or mutate an upvalue used in the condition.
        self.emit_k("TEST", self.top, 0, 0, true)?;
        let done = self.reserve_jump()?;
        let cleanup = self.inside_closing_scope || !self.proto.protos.is_empty();
        if cleanup {
            self.emit("CLOSE", base, 0, 0)?;
        }
        self.proto.code.push(jump(self.proto.code.len(), start)?);
        self.patch(done)?;
        if cleanup || self.exits.len() > outer {
            self.finish_loop(outer)?;
            self.emit("CLOSE", base, 0, 0)?;
        }
        self.end_locals(base);
        self.locals.truncate(locals);
        self.top = base;
        self.inside_closing_scope = previous;
        Ok(())
    }

    fn numeric_loop(
        &mut self,
        name: &str,
        first: &Expr,
        last: &Expr,
        step: &Expr,
        body: &Block,
    ) -> Result<()> {
        let base = self.top;
        let outer = self.exits.len();
        self.expr(first, base)?;
        self.expr(last, base + 1)?;
        self.expr(step, base + 2)?;
        self.top += 3;
        self.locals.push((name.to_owned(), base + 2));
        let pc = self.reserve_jump()?;
        let first_child = self.proto.protos.len();
        self.scope(body)?;
        if self.proto.protos[first_child..].iter().any(|child| {
            child
                .upvalues
                .iter()
                .any(|u| u.in_stack && usize::from(u.index) == base + 2)
        }) {
            self.emit("CLOSE", base + 2, 0, 0)?;
        }
        let count = self.proto.code.len() - pc;
        self.proto.code[pc] = bx("FORPREP", base, count - 1)?;
        self.proto.code.push(bx("FORLOOP", base, count)?);
        self.top = base;
        self.end_locals(base);
        self.locals.pop();
        if self.exits.len() > outer {
            self.finish_loop(outer)?;
            self.emit("CLOSE", base, 0, 0)?;
        }
        Ok(())
    }

    fn generic_loop(&mut self, names: &[String], values: &[Expr], body: &Block) -> Result<()> {
        let base = self.top;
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
        self.end_locals(base);
        self.locals.truncate(nlocals);
        self.top = base;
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
        self.emit_call(expr, base, b, count, false)
    }

    fn emit_call(
        &mut self,
        expr: &Expr,
        base: usize,
        argc: usize,
        count: usize,
        tail: bool,
    ) -> Result<()> {
        let line = match expr {
            Expr::Call(_, _, line) | Expr::Method(_, _, _, line) => *line,
            _ => return Err("function call expected".into()),
        };
        let previous = self.line;
        self.flush_lines();
        self.line = line;
        self.emit_k(
            if tail { "TAILCALL" } else { "CALL" },
            base,
            argc,
            count,
            tail,
        )?;
        self.flush_lines();
        self.line = previous;
        Ok(())
    }

    fn call_operands(&mut self, expr: &Expr, base: usize) -> Result<usize> {
        let (args, offset) = match expr {
            Expr::Call(func, args, _) => {
                self.expr(func, base)?;
                (args, 1)
            }
            Expr::Method(obj, key, args, _) => {
                self.expr(obj, base + 1)?;
                let k = self.constant(Constant::Bytes(key.as_bytes().to_vec().into()));
                if key.len() <= crate::chunk::MAX_SHORT_STRING && u8::try_from(k).is_ok() {
                    self.emit("GETFIELD", base, base + 1, k)?;
                } else {
                    self.load_index(base, k)?;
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
        *self
            .literals
            .entry(Literal::from(&value))
            .or_insert_with(|| {
                let index = self.proto.constants.len();
                self.proto.constants.push(value);
                index
            })
    }

    fn load(&mut self, dest: usize, value: Constant) -> Result<()> {
        // Lua's signed Bx operand is biased by 65535. Avoid inserting
        // small numeric literals into the function's constant table.
        let immediate = match &value {
            Constant::Int(n) if (-65_535..=65_536).contains(n) => Some(("LOADI", *n)),
            Constant::Float(n)
                if (-65_535.0..=65_536.0).contains(n)
                    && n.fract() == 0.0
                    && n.to_bits() != (-0.0f64).to_bits() =>
            {
                Some(("LOADF", *n as i64))
            }
            _ => None,
        };
        if let Some((name, n)) = immediate {
            self.proto.code.push(bx(name, dest, (n + 65_535) as usize)?);
            return Ok(());
        }
        let index = self.constant(value);
        self.load_index(dest, index)
    }

    fn load_index(&mut self, dest: usize, index: usize) -> Result<()> {
        if index <= 131_071 {
            self.proto.code.push(bx("LOADK", dest, index)?);
        } else {
            if index > 33_554_431 {
                return Err("too many constants".into());
            }
            self.emit("LOADKX", dest, 0, 0)?;
            let extra = Instruction::abc("EXTRAARG", 0, 0, 0, false)?;
            self.proto.code.push(extra.0 | ((index as u32) << 7));
        }
        Ok(())
    }

    // Lua 5.5 uses a 6-bit vB and a 10-bit vC for table sizes and
    // SETLIST offsets. NEWTABLE always consumes the following EXTRAARG.
    fn table_instruction(
        &mut self,
        op: &str,
        dest: usize,
        count: usize,
        offset: usize,
    ) -> Result<()> {
        let offset = u32::try_from(offset).map_err(|_| "table too large")?;
        let extra = offset >> 10;
        let word = Instruction::abc(op, byte(dest)?, byte(count)?, 0, extra != 0)?;
        self.proto.code.push(word.0 | ((offset & 1023) << 22));
        if extra != 0 || op == "NEWTABLE" {
            let word = Instruction::abc("EXTRAARG", 0, 0, 0, false)?;
            self.proto.code.push(word.0 | (extra << 7));
        }
        Ok(())
    }

    // A literal key can travel in the opcode itself. All other keys must
    // still be evaluated once before the value expression.
    fn key_operand(&mut self, key: &Expr) -> Option<(&'static str, &'static str, usize)> {
        match key {
            Expr::Int(i) => Some(("GETI", "SETI", usize::from(u8::try_from(*i).ok()?))),
            Expr::Bytes(s) if s.len() <= crate::chunk::MAX_SHORT_STRING => {
                let index = self.constant(Constant::Bytes(s.clone()));
                (index <= 255).then_some(("GETFIELD", "SETFIELD", index))
            }
            _ => None,
        }
    }

    fn folded_number(expr: &Expr) -> Option<Constant> {
        match expr.numeric_constant()? {
            crate::Value::Int(i) => Some(Constant::Int(i)),
            crate::Value::Float(f) => Some(Constant::Float(f)),
            _ => None,
        }
    }

    // SET* can embed an 8-bit constant index. The key has already been
    // evaluated, so no key temporary is overwritten when C needs a register.
    fn store_field(
        &mut self,
        op: &str,
        table: usize,
        key: usize,
        value: &Expr,
        next: usize,
    ) -> Result<()> {
        let literal = match value {
            Expr::Bytes(s) => Some(Constant::Bytes(s.clone())),
            Expr::Bool(b) => Some(Constant::Bool(*b)),
            Expr::Nil => Some(Constant::Nil),
            _ => Self::folded_number(value),
        };
        if let Some(literal) = literal {
            let k = self.constant(literal);
            if u8::try_from(k).is_ok() {
                return self.emit_k(op, table, key, k, true);
            }
        }
        self.expr(value, next)?;
        self.emit(op, table, key, next)
    }

    fn constructor(&mut self, fields: &[(Option<Expr>, Expr)], dest: usize) -> Result<()> {
        let array = fields.iter().filter(|(key, _)| key.is_none()).count();
        let hash = fields.len() - array;
        let hash_bits = if hash == 0 {
            0
        } else {
            hash.next_power_of_two().ilog2() as usize + 1
        };
        let open = matches!(
            fields.last(),
            Some((None, Expr::Call(..) | Expr::Method(..) | Expr::Vararg))
        );
        self.table_instruction("NEWTABLE", dest, hash_bits, array - usize::from(open))?;
        // Match maxtostore in Lua's lparser.c. Keep list values in
        // order across record fields and release registers per batch.
        let batch = match 255 - (dest + 1) {
            free @ 160.. => free / 5,
            80.. => 10,
            _ => 1,
        };
        let mut stored = 0;
        let mut pending = 0;
        for (i, (key, value)) in fields.iter().enumerate() {
            let next = dest + 1 + pending;
            if let Some(key) = key {
                if let Some((_, store, index)) = self.key_operand(key) {
                    self.store_field(store, dest, index, value, next)?;
                } else {
                    self.expr(key, next)?;
                    self.store_field("SETTABLE", dest, next, value, next + 1)?;
                }
            } else if i + 1 == fields.len() && self.multiple(value, next, 0)? {
                self.table_instruction("SETLIST", dest, 0, stored)?;
                pending = 0;
            } else {
                self.expr(value, next)?;
                pending += 1;
                if pending == batch {
                    self.table_instruction("SETLIST", dest, pending, stored)?;
                    stored += pending;
                    pending = 0;
                }
            }
        }
        if pending != 0 {
            self.table_instruction("SETLIST", dest, pending, stored)?;
        }
        Ok(())
    }

    fn chain(&mut self, first: &Expr, steps: &[(&'static str, Expr)], dest: usize) -> Result<()> {
        self.expr(first, dest)?;
        for (op, rhs) in steps {
            if matches!(*op, "and" | "or") {
                self.emit_k("TEST", dest, 0, 0, *op == "or")?;
                let skip = self.reserve_jump()?;
                self.expr(rhs, dest)?;
                self.patch(skip)?;
            } else {
                self.expr(rhs, dest + 1)?;
                self.binary(op, dest)?;
            }
        }
        Ok(())
    }

    fn expr(&mut self, expr: &Expr, dest: usize) -> Result<()> {
        self.register(dest)?;
        if matches!(expr, Expr::Unary(..) | Expr::Binary(..))
            && let Some(n) = Self::folded_number(expr)
        {
            return self.load(dest, n);
        }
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
            Expr::Table(fields) => self.constructor(fields, dest),
            Expr::Index(table, key) if matches!(table.as_ref(), Expr::Var(v) if Some(v) == self.indexed_vararg.as_ref()) =>
            {
                self.expr(key, dest)?;
                self.emit("GETVARG", dest, usize::from(self.proto.num_params), dest)
            }
            Expr::Index(table, key) => {
                self.expr(table, dest)?;
                if let Some((load, _, index)) = self.key_operand(key) {
                    self.emit(load, dest, dest, index)
                } else {
                    self.expr(key, dest + 1)?;
                    self.emit("GETTABLE", dest, dest, dest + 1)
                }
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
            Expr::Chain(first, steps) => self.chain(first, steps, dest),
            Expr::Concat(parts) => {
                if parts.len() < 2 {
                    return Err("invalid concatenation".into());
                }
                for (i, part) in parts.iter().enumerate() {
                    self.expr(part, dest + i)?;
                }
                self.emit("CONCAT", dest, parts.len(), 0)
            }
            Expr::Binary(op, left, right, span) => {
                if self.local_math(expr, dest)? {
                    return Ok(());
                }
                if let Some((line, _)) = span {
                    self.flush_lines();
                    self.line = *line;
                }
                self.expr(left, dest)?;
                if matches!(*op, "and" | "or") {
                    self.emit_k("TEST", dest, 0, 0, *op == "or")?;
                    let skip = self.reserve_jump()?;
                    self.expr(right, dest)?;
                    return self.patch(skip);
                }
                if let Some((_, line)) = span {
                    self.flush_lines();
                    self.line = *line;
                }
                self.expr(right, dest + 1)?;
                if let Some((line, _)) = span {
                    self.flush_lines();
                    self.line = *line;
                }
                self.binary(op, dest)?;
                if let Some((_, line)) = span {
                    self.flush_lines();
                    self.line = *line;
                }
                Ok(())
            }
            Expr::Call(..) | Expr::Method(..) => self.call(expr, dest, 2),
            Expr::Function(params, vararg, body, info) => {
                self.closure(params, vararg.as_deref(), body, info, dest)
            }
        }
    }

    fn arithmetic(op: &str) -> Option<(&'static str, usize)> {
        Some(match op {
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
            _ => return None,
        })
    }

    // Read lexical registers directly when neither operand has observable
    // evaluation. A single store may alias either operand. The slow path
    // still receives the original operands and metamethod event.
    fn local_math(&mut self, expr: &Expr, dest: usize) -> Result<bool> {
        let Expr::Binary(op, left, right, None) = expr else {
            return Ok(false);
        };
        let Some((opcode, event)) = Self::arithmetic(op) else {
            return Ok(false);
        };
        let Expr::Var(x) = left.as_ref() else {
            return Ok(false);
        };
        let Some(lhs) = self.local(x) else {
            return Ok(false);
        };
        match right.as_ref() {
            Expr::Var(y) => {
                let Some(rhs) = self.local(y) else {
                    return Ok(false);
                };
                self.emit(opcode, dest, lhs, rhs)?;
                self.emit("MMBIN", lhs, rhs, event)?;
            }
            Expr::Int(n) if *op == "+" && (-127..=128).contains(n) => {
                let encoded = (n + 127) as usize;
                self.emit("ADDI", dest, lhs, encoded)?;
                self.emit("MMBINI", lhs, encoded, event)?;
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    fn binary(&mut self, op: &str, reg: usize) -> Result<()> {
        if op == ".." {
            return self.emit("CONCAT", reg, 2, 0);
        }
        let Some((opcode, event)) = Self::arithmetic(op) else {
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
        };
        self.emit(opcode, reg, reg, reg + 1)?;
        self.emit("MMBIN", reg, reg + 1, event)
    }
}

/// Emit the main prototype with an external _ENV upvalue and hidden varargs.
pub fn generate(block: &Block) -> Result<Proto> {
    lower(block, None, None)
}

/// Compile source with statement-level line records and lexical upvalue names.
/// The caller supplies the Lua chunk name, including its '@' or '=' prefix.
pub fn compile_chunk(source: &[u8], name: &[u8]) -> Result<Proto> {
    let (block, lines) = crate::compiler::parse(source)?;
    lower(&block, Some(&lines.statements), Some(name.to_vec()))
}

pub(crate) fn lower(
    block: &Block,
    lines: Option<&[u32]>,
    source: Option<Vec<u8>>,
) -> Result<Proto> {
    let mut generator = Generator {
        literals: Default::default(),
        debug_slots: Vec::new(),
        indexed_vararg: None,
        lines,
        line: u32::from(lines.is_some()),
        previous_line: 0,
        labels: Vec::new(),
        proto: Proto {
            source,
            flags: PF_VAHID,
            max_stack: 2,
            upvalues: vec![Upvalue {
                in_stack: true,
                index: 0,
                kind: 0,
            }],
            ..Proto::default()
        },
        top: 0,
        locals: Vec::new(),
        exits: Vec::new(),
        inside_closing_scope: false,
        captured: vec!["_ENV".to_owned()],
        outer: Default::default(),
    };
    generator.emit("VARARGPREP", 0, 0, 0)?;
    generator.scope(block)?;
    if !generator.exits.is_empty() {
        return Err("break outside loop".into());
    }
    generator.line = generator.previous_line;
    generator.return_values(0, 1)?;
    generator.finish_debug();
    Ok(generator.proto)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::compile;

    #[test]
    fn only_closed_fixed_frames_use_short_returns() -> Result<()> {
        let source = b"local function f(a) return a end
             local function g(a) return function() return a end end
             local function h() local x <close> = nil; return 1 end
             local function v(...) return 1 end";
        let p = compile_chunk(source, b"=short-returns")?;
        crate::validate::validate(&p)?;
        for child in &p.protos {
            let ops = child
                .code
                .iter()
                .copied()
                .map(Instruction)
                .map(Instruction::name)
                .collect::<Result<Vec<_>>>()?;
            if child.line_defined == 1 {
                assert!(ops.contains(&"RETURN1") && ops.contains(&"RETURN0"));
            } else {
                assert!(ops.contains(&"RETURN"));
                assert!(!ops.contains(&"RETURN1") && !ops.contains(&"RETURN0"));
            }
        }
        Ok(())
    }

    #[test]
    fn local_literal_assignments_need_no_temporary_move() -> Result<()> {
        let p = compile_chunk(
            b"local a
a=1
a=1
a=1
",
            b"=hooks",
        )?;
        let code: Vec<_> = p.code.iter().copied().map(Instruction).collect();
        assert_eq!(code.iter().filter(|i| i.name() == Ok("LOADI")).count(), 3);
        assert!(!code.iter().any(|i| i.name() == Ok("MOVE")));
        for (pc, op) in code.iter().enumerate() {
            if op.name()? == "LOADI" {
                assert_eq!((op.a(), op.sbx()), (0, 1));
                assert_eq!(p.debug.line_deltas[pc], 1);
            }
        }
        Ok(())
    }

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
    fn wide_table_constructor_uses_extended_offsets() -> Result<()> {
        let fields = (1..=1100)
            .map(|n| n.to_string())
            .collect::<Vec<_>>()
            .join(",");
        let source = format!(
            "local function f() return 9,10 end local t={{{fields},z=3,f()}} print(#t,t[256],t[1025],t[1100],t.z,t[1102])"
        );
        let proto = generate(&compile(source.as_bytes())?)?;
        crate::validate::validate(&proto)?;
        let mut vm = crate::Lua::new();
        vm.run_bytecode(&crate::chunk::dump(&proto, true)?)?;
        assert_eq!(vm.take_output(), b"1102\t256\t1025\t1100\t3\t10\n");
        Ok(())
    }

    #[test]
    fn literal_keys_use_specialized_ops_only_when_they_fit() -> Result<()> {
        let src = b"local t={x=1, [255]=2, [256]=3} return t.x,t[255],t[256]";
        let p = compile_chunk(src, b"=fields")?;
        crate::validate::validate(&p)?;
        for name in [
            "SETI", "GETI", "GETFIELD", "SETFIELD", "GETTABLE", "SETTABLE",
        ] {
            assert!(
                p.code
                    .iter()
                    .any(|word| Instruction(*word).name() == Ok(name)),
                "{name}"
            );
        }
        let out = crate::Lua::new().run_bytecode(&crate::chunk::dump(&p, true)?)?;
        assert_eq!(out, crate::Lua::new().run(src)?);
        Ok(())
    }

    #[test]
    fn small_numbers_keep_their_type_and_negative_zero() -> Result<()> {
        let values = vec![
            Expr::Int(-65_535),
            Expr::Int(65_536),
            Expr::Float(1.0),
            Expr::Float(-0.0),
            Expr::Int(65_537),
            Expr::Float(0.25),
        ];
        let p = generate(&vec![Stmt::Return(values)])?;
        assert_eq!(p.constants.len(), 3);
        assert_eq!(Instruction(p.code[1]).sbx(), -65_535);
        assert_eq!(Instruction(p.code[2]).sbx(), 65_536);
        assert_eq!(Instruction(p.code[3]).name()?, "LOADF");
        let out = crate::Lua::new().run_bytecode(&crate::chunk::dump(&p, true)?)?;
        assert!(matches!(out[2], crate::Value::Float(1.0)));
        assert!(matches!(out[3], crate::Value::Float(n) if n == 0.0 && n.is_sign_negative()));
        Ok(())
    }

    #[test]
    fn wide_constant_pool_uses_extended_indexes() -> Result<()> {
        let fields = (0..=131_072)
            .map(|n| (None, Expr::Int(65_537 + n)))
            .collect();
        let proto = generate(&vec![Stmt::Return(vec![Expr::Table(fields)])])?;
        crate::validate::validate(&proto)?;
        let index = proto
            .code
            .iter()
            .position(|&word| Instruction(word).name() == Ok("LOADKX"))
            .ok_or("missing extended constant")?;
        let extra = Instruction(proto.code[index + 1]);
        assert_eq!(extra.name()?, "EXTRAARG");
        assert_eq!(extra.0 >> 7, 131_072);
        Ok(())
    }

    #[test]
    fn long_expressions_reuse_the_accumulator() -> Result<()> {
        let sum = (1..=200)
            .map(|n| n.to_string())
            .collect::<Vec<_>>()
            .join("+");
        let source =
            format!("local a={sum}; assert(a==20100 and a-1-2-3-4==20090 and true or error())");
        let proto = generate(&compile(source.as_bytes())?)?;
        crate::validate::validate(&proto)?;
        let mut vm = crate::Lua::new();
        vm.run(source.as_bytes())?;
        vm.run_bytecode(&crate::chunk::dump(&proto, false)?)?;
        Ok(())
    }

    #[test]
    fn long_concat_uses_one_instruction() -> Result<()> {
        let chain = vec!["x"; 100].join("..");
        let source = format!("local x='a'; print(#({chain}))");
        let proto = generate(&compile(source.as_bytes())?)?;
        let ops = proto.code.iter().map(|&word| Instruction(word));
        assert_eq!(
            ops.filter(|op| op.name() == Ok("CONCAT") && op.b() == 100)
                .count(),
            1
        );
        let mut vm = crate::Lua::new();
        vm.run(source.as_bytes())?;
        vm.run_bytecode(&crate::chunk::dump(&proto, true)?)?;
        assert_eq!(vm.take_output(), b"100\n100\n");
        Ok(())
    }

    #[test]
    fn jumps_match_lua_5_5_1() -> Result<()> {
        for (source, expected) in [
            (
                "local i=0 ::again:: i=i+1 if i<4 then goto again end print(i)",
                "4\n",
            ),
            ("do goto done local x=9 ::done:: end print(1)", "1\n"),
            (
                "local f={} local i=0 ::l:: i=i+1 local x=i f[i]=function() return x end if i<3 then goto l end print(f[1](),f[3]())",
                "1\t3\n",
            ),
            (
                "for i=1,3 do if i==2 then goto done end print(i) end ::done:: print(4)",
                "1\n4\n",
            ),
        ] {
            let proto = generate(&compile(source.as_bytes())?)?;
            let chunk = crate::chunk::dump(&proto, true)?;
            let mut vm = crate::Lua::new();
            vm.set_budget(Some(10_000));
            vm.run_bytecode(&chunk)?;
            assert_eq!(vm.take_output(), expected.as_bytes(), "{source}");
        }
        Ok(())
    }

    #[test]
    fn lexical_environment_matches_lua_5_5_1() -> Result<()> {
        for (source, expected) in [
            ("local p=print; local _ENV={x=3}; x=x+4; p(x)", "7\n"),
            (
                "local p=print; local _ENV={x=1}; local function f() x=x+1; return x end; _ENV={x=20}; p(f(),x)",
                "21\t21\n",
            ),
            (
                "local function f(_ENV) x=x+1; return x end print(f({x=7}))",
                "8\n",
            ),
            (
                "local p=print; local a,b={},{}; local _ENV=a; x,_ENV=1,b; p(a.x,b.x)",
                "1\tnil\n",
            ),
            (
                "local p=print; local _ENV={}; global a,b=2,3; p(a,b)",
                "2\t3\n",
            ),
            (
                "local p=print; local _ENV={}; do local _ENV={x=3} p(x) end p(x)",
                "3\nnil\n",
            ),
            (
                "this_is_a_long_global_identifier_that_needs_a_register=42; print(this_is_a_long_global_identifier_that_needs_a_register)",
                "42\n",
            ),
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
            (
                "local t={1,2}; t[1],t[2]=t[2],t[1]; print(t[1],t[2])",
                "2\t1\n",
            ),
            (
                "local a={}; local t=a; t.x,t=1,{}; print(a.x,t.x)",
                "1\tnil\n",
            ),
            (
                "local t={}; local i=1; t[i],i=11,2; print(t[1],t[2],i)",
                "11\tnil\t2\n",
            ),
            (
                "local t={}; local i=1; i,t[i]=2,11; print(t[1],t[2],i)",
                "11\tnil\t2\n",
            ),
            ("local t={}; t[1],t[1]=20,30; print(t[1])", "20\n"),
            (
                "local t={} local seq='' local function k(s) seq=seq..s return s end local function rhs() seq=seq..'R' return 3,4 end t[k('a')],t[k('b')]=rhs() print(seq,t.a,t.b)",
                "abR\t3\t4\n",
            ),
            (
                "local t={}; local i=1; local function update() i=2 return 7 end; t[i],t.x=update(),3; print(t[1],t[2],t.x)",
                "nil\t7\t3\n",
            ),
            (
                "local t={}; local i=1; local function update() i=2 return 7 end; local function test() t[i],t.x=update(),3 end test(); print(t[1],t[2],t.x)",
                "7\tnil\t3\n",
            ),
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
            let tail = proto
                .code
                .iter()
                .copied()
                .map(Instruction)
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
    fn never_omit_a_pending_close() -> Result<()> {
        let block = compile(b"local x, y <close> = 1, nil; return f()")?;
        let proto = generate(&block)?;
        let mut marked = false;
        for word in proto.code {
            let op = Instruction(word);
            match op.name()? {
                "TBC" => {
                    assert_eq!(op.a(), 1);
                    marked = true;
                }
                "TAILCALL" => return Err("tail call bypasses a pending close".into()),
                "RETURN" => assert!(op.k()),
                _ => {}
            }
        }
        assert!(marked);
        for source in [
            "while true do local x <close> = false; break end",
            "repeat local x <close> = nil until true",
            "for i=1,3 do local x <close> = nil end",
            "do local x <close> = nil end",
        ] {
            let proto = generate(&compile(source.as_bytes())?)?;
            assert!(
                proto
                    .code
                    .iter()
                    .any(|&word| Instruction(word).name() == Ok("CLOSE"))
            );
        }
        Ok(())
    }

    #[test]
    fn generation_rejects_register_overflow() -> Result<()> {
        assert!(compile(format!("return {}0", "1,".repeat(256)).as_bytes()).is_err());
        let block = vec![Stmt::Return(vec![Expr::Int(0); 257])];
        assert!(generate(&block).is_err());
        Ok(())
    }
}

#[test]
fn long_literal_identity_spans_nested_functions() -> Result<()> {
    let source = br#"
        local a = "01234567890123456789012345678901234567890123456789"
        local function b() return "01234567890123456789012345678901234567890123456789" end
        local function id(s) return string.format("%p",s) end
        local c = "0123456789" .. "0123456789012345678901234567890123456789"
        assert(a==c and id(a)==id(b()) and id(a)~=id(c))
    "#;
    let mut vm = crate::Lua::new();
    vm.run(source)?;
    let proto = compile_chunk(source, b"=literal")?;
    for strip in [false, true] {
        vm.run_bytecode(&crate::chunk::dump(&proto, strip)?)?;
    }
    Ok(())
}
