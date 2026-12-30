//! Find unexported references to a short string at a C request boundary.
//! Only used when an exported short string loses all known Rc owners.
use super::super::{Lua, Value};
use crate::chunk::{Constant, Proto};
use crate::compiler::{Block, Expr, Stmt};
use std::rc::Rc;

type Visit<'a> = dyn FnMut(&[u8], Option<*const Vec<u8>>) + 'a;

fn prototype(p: &Proto, visit: &mut Visit<'_>) {
    for k in &p.constants {
        if let Constant::Bytes(text) = k {
            visit(text, None);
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

fn expressions(items: &[Expr], visit: &mut Visit<'_>) {
    for item in items {
        expression(item, visit);
    }
}

fn expression(item: &Expr, visit: &mut Visit<'_>) {
    match item {
        Expr::Bytes(text) => visit(text, None),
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

fn source(body: &Block, visit: &mut Visit<'_>) {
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

pub(super) fn trace(vm: &Lua, visit: &mut Visit<'_>) {
    for f in vm.byte_functions.values() {
        prototype(&f.proto, visit);
    }
    for closure in vm.functions.iter().flatten() {
        if let Some(label) = &closure.lines.source {
            visit(label, None);
        }
        source(&closure.body, visit);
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
