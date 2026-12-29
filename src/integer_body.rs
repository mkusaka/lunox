//! Resolve local-only integer assignments once for a counted loop.
//! All guards run before the first store. The selected operators are total
//! on integers and preserve the operand type. No guest allocation, calls,
//! hooks or visible intermediate observations can occur on this path.
use super::{Env, Expr, Slot, Stmt, Value};
use crate::numeric_loop::Control;
use std::rc::Rc;

enum Input<'a> {
    Index,
    Constant(i64),
    Local(&'a Slot),
}

impl Input<'_> {
    fn read(&self, index: i64) -> i64 {
        match self {
            Self::Index => index,
            Self::Constant(value) => *value,
            Self::Local(slot) => match *slot.borrow() {
                Value::Int(value) => value,
                _ => unreachable!("only integer stores after preflight"),
            },
        }
    }
}

enum Op {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
}

impl Op {
    #[inline]
    fn eval(&self, a: i64, b: i64) -> i64 {
        match self {
            Op::Add => a.wrapping_add(b),
            Op::Sub => a.wrapping_sub(b),
            Op::Mul => a.wrapping_mul(b),
            Op::And => a & b,
            Op::Or => a | b,
            Op::Xor => a ^ b,
        }
    }
}

struct Store<'a> {
    dest: &'a Slot,
    left: Input<'a>,
    right: Input<'a>,
    op: Op,
}

impl<'a> Store<'a> {
    fn resolve(env: &'a Env, name: &str, stmt: &Stmt) -> Option<Self> {
        let local = |var: &str| {
            let slot = env.locals.get(var)?;
            matches!(*slot.borrow(), Value::Int(_)).then_some(slot)
        };
        let source = |expr: &Expr| match expr {
            Expr::Var(var) if var == name => Some(Input::Index),
            Expr::Var(var) => Some(Input::Local(local(var)?)),
            Expr::Int(i) => Some(Input::Constant(*i)),
            _ => None,
        };
        let Stmt::Assign(targets, rhs) = stmt else {
            return None;
        };
        let ([Expr::Var(dest)], [Expr::Binary(op, left, right, _)]) =
            (targets.as_slice(), rhs.as_slice())
        else {
            return None;
        };
        if dest == name {
            return None;
        }
        let op = match *op {
            "+" => Op::Add,
            "-" => Op::Sub,
            "*" => Op::Mul,
            "&" => Op::And,
            "|" => Op::Or,
            "~" => Op::Xor,
            _ => return None,
        };
        Some(Self {
            dest: local(dest)?,
            left: source(left)?,
            right: source(right)?,
            op,
        })
    }

    #[inline]
    fn apply(&self, index: i64) {
        let a = self.left.read(index);
        let b = self.right.read(index);
        let value = self.op.eval(a, b);
        self.dest.replace(Value::Int(value));
    }
}

pub(super) fn execute(env: &Env, name: &str, body: &[Stmt], control: &Control) -> bool {
    let (Value::Int(mut x), Value::Int(step), Value::Int(count)) =
        (control.index.clone(), &control.step, &control.counter)
    else {
        return false;
    };
    let mut remaining = *count as u64;
    if remaining < 8 || body.is_empty() {
        return false;
    }
    let Some(stores) = body
        .iter()
        .map(|s| Store::resolve(env, name, s))
        .collect::<Option<Vec<_>>>()
    else {
        return false;
    };
    // A single self-update has no other readers. Keep its running value
    // in a register and write back to the original (possibly captured) slot.
    if let [
        Store {
            dest,
            left: Input::Local(lhs),
            right: Input::Index,
            op,
        },
    ] = stores.as_slice()
        && Rc::ptr_eq(dest, lhs)
    {
        let Value::Int(mut acc) = *dest.borrow() else {
            return false;
        };
        loop {
            acc = op.eval(acc, x);
            if remaining == 0 {
                break;
            }
            remaining -= 1;
            x = x.wrapping_add(*step);
        }
        dest.replace(Value::Int(acc));
        return true;
    }
    loop {
        for store in &stores {
            store.apply(x);
        }
        if remaining == 0 {
            return true;
        }
        remaining -= 1;
        x = x.wrapping_add(*step);
    }
}

// Check the exact implementation used by the counted-loop evaluator.
// Widening before narrowing models reduction modulo 2^64, including MIN.
#[cfg(kani)]
#[kani::proof]
fn integer_step_is_modular() {
    let a: i64 = kani::any();
    let b: i64 = kani::any();
    let (x, y) = (i128::from(a), i128::from(b));
    assert_eq!(Op::Add.eval(a, b), (x + y) as i64);
    assert_eq!(Op::Sub.eval(a, b), (x - y) as i64);
    assert_eq!(Op::Mul.eval(a, b), (x * y) as i64);
    assert_eq!(Op::And.eval(a, b), (x & y) as i64);
    assert_eq!(Op::Or.eval(a, b), (x | y) as i64);
    assert_eq!(Op::Xor.eval(a, b), (x ^ y) as i64);
}

// A leaf returning one numeric expression needs no local environment.
// All arguments have already been evaluated. Resolve the last binding for
// duplicate formal names, exactly as Env::bind would during frame setup.
pub(super) fn leaf(closure: &super::Closure, args: &[Value]) -> Option<Value> {
    if closure.variadic.is_some() {
        return None;
    }
    let [Stmt::Return(exprs)] = closure.body.as_slice() else {
        return None;
    };
    let [Expr::Binary(op, left, right, _)] = exprs.as_slice() else {
        return None;
    };
    if !matches!(
        *op,
        "+" | "-" | "*" | "/" | "//" | "%" | "^" | "&" | "|" | "~" | "<<" | ">>"
    ) {
        return None;
    }
    let operand = |e: &Expr| match e {
        Expr::Int(n) => Some(Value::Int(*n)),
        Expr::Float(n) => Some(Value::Float(*n)),
        Expr::Var(name) => {
            let index = closure.params.iter().rposition(|v| v == name)?;
            match args.get(index)? {
                v @ (Value::Int(_) | Value::Float(_)) => Some(v.clone()),
                _ => None,
            }
        }
        _ => None,
    };
    // Arithmetic errors require the ordinary path for source context.
    super::binary(op, operand(left)?, operand(right)?).ok()
}
