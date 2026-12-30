//! Visit literal owners at load time and find unexported references
//! when an exported short string loses all known Rc owners.
use super::super::{Lua, Value};
use crate::chunk::{Constant, Proto};
use crate::compiler::{Block, Expr, Stmt};
use std::rc::Rc;

type Literal<'a> = dyn FnMut(&[u8], Option<&Rc<Vec<u8>>>) + 'a;
type Visit<'a> = dyn FnMut(&[u8], Option<*const Vec<u8>>) + 'a;

fn prototype(p: &Proto, visit: &mut Literal<'_>) {
    for k in &p.constants {
        if let Constant::Bytes(text) = k {
            visit(text, Some(text));
        }
    }
    if let Some(source) = &p.source {
        visit(source, None);
    }
    for name in p.debug.upvalue_names.iter().flatten() {
        visit(name, None);
    }
    for local in &p.debug.locals {
        if let Some(name) = &local.name {
            visit(name, None);
        }
    }
    for child in &p.protos {
        prototype(child, visit);
    }
}

fn expressions(items: &[Expr], visit: &mut Literal<'_>) {
    for item in items {
        expression(item, visit);
    }
}

fn expression(item: &Expr, visit: &mut Literal<'_>) {
    match item {
        Expr::Bytes(text) => visit(text, Some(text)),
        Expr::Var(name) => visit(name.as_bytes(), None),
        Expr::Unary(_, x) | Expr::Paren(x) => expression(x, visit),
        Expr::Binary(_, x, y, _) | Expr::Index(x, y) => {
            expression(x, visit);
            expression(y, visit);
        }
        Expr::Table(entries) => {
            for (key, value) in entries {
                if let Some(key) = key {
                    expression(key, visit);
                }
                expression(value, visit);
            }
        }
        Expr::Chain(first, rest) => {
            expression(first, visit);
            for (_, x) in rest {
                expression(x, visit);
            }
        }
        Expr::Concat(items) => expressions(items, visit),
        Expr::Function(params, _, body, _) => {
            for name in params {
                visit(name.as_bytes(), None);
            }
            source(body, visit);
        }
        Expr::Method(f, _, args, _) | Expr::Call(f, args, _) => {
            if let Expr::Method(_, name, _, _) = item {
                visit(name.as_bytes(), None);
            }
            expression(f, visit);
            expressions(args, visit);
        }
        Expr::Nil | Expr::Bool(_) | Expr::Int(_) | Expr::Float(_) | Expr::Vararg => {}
    }
}

fn source(body: &Block, visit: &mut Literal<'_>) {
    for statement in body {
        match statement {
            Stmt::Local(names, items)
            | Stmt::CloseLocal(names, items, _)
            | Stmt::Global(names, items)
            | Stmt::ForIn(names, items, _) => {
                for name in names {
                    visit(name.as_bytes(), None);
                }
                expressions(items, visit);
                if let Stmt::ForIn(_, _, body) = statement {
                    source(body, visit);
                }
            }
            Stmt::Return(items) => expressions(items, visit),
            Stmt::Call(x) => expression(x, visit),
            Stmt::LocalFunction(name, x) => {
                visit(name.as_bytes(), None);
                expression(x, visit);
            }
            Stmt::Assign(left, right) => {
                expressions(left, visit);
                expressions(right, visit);
            }
            Stmt::Do(body) => source(body, visit),
            Stmt::If(branches, fallback) => {
                for (test, body) in branches {
                    expression(test, visit);
                    source(body, visit);
                }
                source(fallback, visit);
            }
            Stmt::While(test, body) | Stmt::Repeat(body, test) => {
                expression(test, visit);
                source(body, visit);
            }
            Stmt::For(name, first, last, step, body) => {
                visit(name.as_bytes(), None);
                expression(first, visit);
                expression(last, visit);
                expression(step, visit);
                source(body, visit);
            }
            Stmt::Break | Stmt::Label(_) | Stmt::Goto(_) => {}
        }
    }
}

#[cfg(target_os = "linux")]
impl Lua {
    pub(in crate::vm) fn host_loaded_literals(&mut self, id: usize) -> super::Result<()> {
        if !self.peer.as_ref().is_some_and(|peer| peer.custom_allocator) {
            return Ok(());
        }
        let compiled = self.byte_functions.get(&id).cloned();
        let closure = self.functions.get(id).and_then(Clone::clone);
        let mut result = Ok(());
        let mut charge = |bytes: &[u8], owner: Option<&Rc<Vec<u8>>>| {
            if result.is_err() {
                return;
            }
            result = match owner {
                Some(text) => self.host_string_handle(text),
                None if bytes.len() <= crate::chunk::MAX_SHORT_STRING => {
                    self.host_copy_string(bytes, None)
                }
                None => return,
            }
            .map(|_| ());
        };
        if let Some(f) = compiled {
            prototype(&f.proto, &mut charge);
        } else if let Some(f) = closure {
            if let Some(label) = &f.lines.source {
                charge(label, Some(label));
            }
            source(&f.body, &mut charge);
        }
        result
    }
}

pub(super) fn trace(vm: &Lua, visit: &mut Visit<'_>) {
    let mut trace_text = |text: &[u8], _: Option<&Rc<Vec<u8>>>| visit(text, None);
    for f in vm.byte_functions.values() {
        prototype(&f.proto, &mut trace_text);
    }
    for closure in vm.functions.iter().flatten() {
        if let Some(label) = &closure.lines.source {
            trace_text(label, None);
        }
        source(&closure.body, &mut trace_text);
    }
    let mut value = |v: &Value| {
        if let Value::Bytes(text) = v {
            visit(text, Some(Rc::as_ptr(text)));
        }
    };
    vm.roots.visit_values(&mut value);
    vm.threads.visit_values(&mut value);
    for f in vm.byte_functions.values() {
        for slot in &f.upvalues {
            value(&slot.borrow());
        }
    }
    for closure in vm.functions.iter().flatten() {
        for slot in closure.locals.values() {
            value(&slot.borrow());
        }
    }
    for slot in vm.callback_slots.values().flatten() {
        value(&slot.borrow());
    }
    if let Some(error) = &vm.pending_error {
        value(error);
    }
}
