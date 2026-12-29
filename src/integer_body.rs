//! Resolve local integer assignments, pure leaf calls and plain indexed
//! table writes once for a counted loop.
//! All guards run before the first store. The selected operators are total
//! on integers and preserve the operand type. No guest allocation, calls,
//! hooks or visible intermediate observations can occur on this path.
use super::{Env, Expr, Key, Lua, Slot, Stmt, Value};
use crate::numeric_loop::Control;
use std::rc::Rc;

#[derive(Clone, Copy)]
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

impl Op {
    fn parse(op: &str) -> Option<Self> {
        Some(match op {
            "+" => Self::Add,
            "-" => Self::Sub,
            "*" => Self::Mul,
            "&" => Self::And,
            "|" => Self::Or,
            "~" => Self::Xor,
            _ => return None,
        })
    }
}

enum Source<'a> {
    Read(Input<'a>),
    Binary(Input<'a>, Op, Input<'a>),
}

impl<'a> Source<'a> {
    fn resolve(vm: &Lua, env: &'a Env, index: &str, expr: &Expr) -> Option<Self> {
        let input = |expr: &Expr| match expr {
            Expr::Var(var) if var == index => Some(Input::Index),
            Expr::Var(var) => Some(Input::Local(integer_slot(env, var)?)),
            Expr::Int(i) => Some(Input::Constant(*i)),
            _ => None,
        };
        match expr {
            Expr::Binary(op, left, right, _) => {
                Some(Self::Binary(input(left)?, Op::parse(op)?, input(right)?))
            }
            Expr::Call(target, args, _) => {
                // Resolve only stable local Lua functions. Validate even
                // discarded arguments so no side effects can be skipped.
                let Expr::Var(name) = target.as_ref() else {
                    return None;
                };
                if name == index {
                    return None;
                }
                let Value::Function(id) = *env.locals.get(name)?.borrow() else {
                    return None;
                };
                let f = vm.functions.get(id)?.as_ref()?;
                if f.variadic.is_some() {
                    return None;
                }
                let [Stmt::Return(values)] = f.body.as_slice() else {
                    return None;
                };
                let [result] = values.as_slice() else {
                    return None;
                };
                let args = args.iter().map(input).collect::<Option<Vec<_>>>()?;
                let operand = |expr: &Expr| match expr {
                    Expr::Int(i) => Some(Input::Constant(*i)),
                    Expr::Var(name) => args.get(f.params.iter().rposition(|p| p == name)?).copied(),
                    _ => None,
                };
                match result {
                    Expr::Binary(op, left, right, _) => Some(Self::Binary(
                        operand(left)?,
                        Op::parse(op)?,
                        operand(right)?,
                    )),
                    // Resolve returned parameters just like operands, retaining
                    // their slot so earlier loop stores remain observable.
                    _ => Some(Self::Read(operand(result)?)),
                }
            }
            _ => Some(Self::Read(input(expr)?)),
        }
    }

    #[inline]
    fn eval(&self, index: i64) -> i64 {
        match self {
            Self::Read(value) => value.read(index),
            Self::Binary(a, op, b) => op.eval(a.read(index), b.read(index)),
        }
    }
}

fn integer_slot<'a>(env: &'a Env, name: &str) -> Option<&'a Slot> {
    let slot = env.locals.get(name)?;
    matches!(*slot.borrow(), Value::Int(_)).then_some(slot)
}

enum Dest<'a> {
    Local(&'a Slot),
    Indexed(usize),
}

struct Store<'a> {
    dest: Dest<'a>,
    source: Source<'a>,
}

impl<'a> Store<'a> {
    fn resolve(vm: &Lua, env: &'a Env, index: &str, stmt: &Stmt) -> Option<Self> {
        let Stmt::Assign(targets, rhs) = stmt else {
            return None;
        };
        let ([target], [source]) = (targets.as_slice(), rhs.as_slice()) else {
            return None;
        };
        let dest = match target {
            Expr::Var(var) if var != index => Dest::Local(integer_slot(env, var)?),
            Expr::Index(base, key) if matches!(key.as_ref(), Expr::Var(var) if var == index) => {
                let Expr::Var(var) = base.as_ref() else {
                    return None;
                };
                if var == index {
                    return None;
                }
                let Value::Table(id) = *env.locals.get(var)?.borrow() else {
                    return None;
                };
                // A metatable can intercept the first missing key, or
                // change behavior part-way through the assignment series.
                if vm.metatables.contains_key(&id) {
                    return None;
                }
                Dest::Indexed(id)
            }
            _ => return None,
        };
        Some(Self {
            dest,
            source: Source::resolve(vm, env, index, source)?,
        })
    }

    #[inline]
    fn apply(&self, vm: &mut Lua, index: i64) -> super::Result<()> {
        let value = Value::Int(self.source.eval(index));
        match self.dest {
            Dest::Local(slot) => {
                slot.replace(value);
            }
            Dest::Indexed(id) => {
                let t = &mut vm.tables[id];
                t.prepare_insert(&Key::Int(index))?;
                t.insert(Key::Int(index), value);
            }
        }
        Ok(())
    }
}

pub(super) fn execute(
    vm: &mut Lua,
    env: &Env,
    name: &str,
    body: &[Stmt],
    control: &Control,
) -> super::Result<bool> {
    let (Value::Int(mut x), Value::Int(step), Value::Int(count)) =
        (control.index.clone(), &control.step, &control.counter)
    else {
        return Ok(false);
    };
    let mut remaining = *count as u64;
    if remaining < 8 || body.is_empty() {
        return Ok(false);
    }
    let Some(stores) = body
        .iter()
        .map(|s| Store::resolve(vm, env, name, s))
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(false);
    };
    // A single self-update has no other readers. Keep its running value
    // in a register and write back to the original (possibly captured) slot.
    if let [
        Store {
            dest: Dest::Local(dest),
            source: Source::Binary(Input::Local(lhs), op, rhs),
        },
    ] = stores.as_slice()
        && Rc::ptr_eq(dest, lhs)
        && !matches!(rhs, Input::Local(slot) if Rc::ptr_eq(dest, slot))
    {
        let Value::Int(mut acc) = *dest.borrow() else {
            return Ok(false);
        };
        // Only the induction variable advances. Constants and distinct
        // local slots keep the same value through this single assignment.
        let mut operand = rhs.read(x);
        let delta = if matches!(rhs, Input::Index) {
            *step
        } else {
            0
        };
        loop {
            // Publish completed iterations before polling so a protected
            // interrupt observes the same writes as the ordinary evaluator.
            let (value, next_operand, tail) = run_batch(op, acc, operand, delta, remaining);
            dest.replace(Value::Int(value));
            let Some(next) = tail else {
                return Ok(true);
            };
            (acc, operand, remaining) = (value, next_operand, next);
            vm.tick()?;
        }
    }
    loop {
        for store in &stores {
            store.apply(vm, x)?;
        }
        if remaining == 0 {
            return Ok(true);
        }
        remaining -= 1;
        if remaining.is_multiple_of(1024) {
            vm.tick()?;
        }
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

// FORPREP encodes the number of iterations *after* the current one.
// The full domain has 2^64 iterations and cannot be counted in a u64.
#[inline]
fn batch_bounds(remaining: u64) -> (u64, Option<u64>) {
    const BATCH: u64 = 1024;
    (remaining.min(BATCH - 1) + 1, remaining.checked_sub(BATCH))
}

#[inline]
fn run_batch(
    op: &Op,
    mut acc: i64,
    mut operand: i64,
    delta: i64,
    remaining: u64,
) -> (i64, i64, Option<u64>) {
    let (steps, tail) = batch_bounds(remaining);
    for _ in 0..steps {
        acc = op.eval(acc, operand);
        operand = operand.wrapping_add(delta);
    }
    (acc, operand, tail)
}

#[cfg(kani)]
#[kani::proof]
fn batch_conserves_all_iterations() {
    let remaining = kani::any::<u64>();
    let (steps, tail) = batch_bounds(remaining);
    assert!(steps > 0 && steps <= 1024);
    let total = u128::from(remaining) + 1;
    match tail {
        Some(next) => {
            assert!(next < remaining);
            assert_eq!(steps, 1024);
            assert_eq!(u128::from(steps) + u128::from(next) + 1, total);
        }
        None => assert_eq!(u128::from(steps), total),
    }
}

// A one-iteration tail with arbitrary register state. Together with the
// separate modular-operation harness, this checks both inputs, the output
// and the next operand, for induction-variable and invariant inputs.
#[cfg(kani)]
#[kani::proof]
#[kani::unwind(2)]
fn batch_single_step_matches_store() {
    let acc = kani::any::<i64>();
    let operand = kani::any::<i64>();
    let delta = kani::any::<i64>();
    let op = match kani::any::<u8>() {
        0 => Op::Add,
        1 => Op::Sub,
        2 => Op::Mul,
        3 => Op::And,
        4 => Op::Or,
        _ => Op::Xor,
    };
    let (value, next, tail) = run_batch(&op, acc, operand, delta, 0);
    let source = Source::Binary(Input::Constant(acc), op, Input::Index);
    assert_eq!(value, source.eval(operand));
    assert_eq!(next, (i128::from(operand) + i128::from(delta)) as i64);
    assert!(tail.is_none());
}

// The smallest loop admitted by execute runs nine iterations. Its widened
// arithmetic-series sum is also valid across signed wraparound after reduction.
#[cfg(kani)]
#[kani::proof]
#[kani::unwind(10)]
fn nine_additions_match_series() {
    let acc = kani::any::<i64>();
    let operand = kani::any::<i64>();
    let delta = kani::any::<i64>();
    let (value, next, tail) = run_batch(&Op::Add, acc, operand, delta, 8);
    // Sum in the wider domain without reducing any intermediate. Keep
    // additions in order so the bit-vector solver can share low bits.
    let mut expected = i128::from(acc);
    let mut term = i128::from(operand);
    for _ in 0..9 {
        expected += term;
        term += i128::from(delta);
    }
    assert_eq!(value, expected as i64);
    assert_eq!(next, term as i64);
    assert!(tail.is_none());
}

#[test]
fn publication_boundaries_match_immediate_execution() {
    assert_eq!(batch_bounds(u64::MAX), (1024, Some(u64::MAX - 1024)));
    for remaining in [0, 8, 1022, 1023, 1024, 2047, 2048] {
        for op in [Op::Add, Op::Sub, Op::Mul, Op::And, Op::Or, Op::Xor] {
            for delta in [0_i64, i64::MIN, i64::MAX, -3, 1] {
                let mut actual = (i64::MIN, i64::MAX, Some(remaining));
                let (mut acc, mut operand, mut done) = actual;
                while let Some(count) = actual.2 {
                    actual = run_batch(&op, actual.0, actual.1, delta, count);
                    for _ in 0..1024 {
                        let Some(left) = done else { break };
                        acc = op.eval(acc, operand);
                        operand = operand.wrapping_add(delta);
                        done = left.checked_sub(1);
                    }
                    assert_eq!(actual, (acc, operand, done));
                }
            }
        }
    }
}
