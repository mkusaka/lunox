//! Resolve local integer assignments, guarded leaf calls and plain indexed
//! table writes once for a counted loop.
//! All guards run before the first store. The selected operators are total
//! on integers and preserve the operand type. No guest allocation, calls,
//! hooks or visible intermediate observations can occur on this path.
use super::{Env, Expr, Lua, Slot, Stmt, Value};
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

#[derive(Clone, Copy)]
enum Op {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
}

impl Op {
    fn commutative(self) -> bool {
        matches!(self, Op::Add | Op::Mul | Op::And | Op::Or | Op::Xor)
    }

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

// A leaf can update one captured integer before returning a pure
// expression over its arguments. Resolve the captured slot in the
// declaring environment. A same-named local in the caller is unrelated.
struct Update {
    slot: Slot,
    op: Op,
    delta: i64,
}

impl Update {
    fn resolve(f: &super::Closure, targets: &[Expr], values: &[Expr]) -> Option<Self> {
        let ([Expr::Var(name)], [Expr::Binary(op, lhs, rhs, _)]) = (targets, values) else {
            return None;
        };
        if f.params.contains(name) || !matches!(&**lhs, Expr::Var(var) if var == name) {
            return None;
        }
        let Expr::Int(delta) = &**rhs else {
            return None;
        };
        let slot = f.locals.get(name.as_str())?;
        if !matches!(*slot.borrow(), Value::Int(_)) {
            return None;
        }
        Some(Self {
            slot: slot.clone(),
            op: Op::parse(op)?,
            delta: *delta,
        })
    }

    fn apply(&self) {
        let mut value = self.slot.borrow_mut();
        let Value::Int(n) = &mut *value else {
            unreachable!("preflight checked integer")
        };
        *n = self.op.eval(*n, self.delta);
    }
}

#[derive(Clone, Copy)]
enum Source<'a> {
    Read(Input<'a>),
    Binary(Input<'a>, Op, Input<'a>),
}

impl<'a> Source<'a> {
    fn input(self) -> Option<Input<'a>> {
        match self {
            Self::Read(input) => Some(input),
            Self::Binary(..) => None,
        }
    }

    // Return the invariant or induction operand and whether the
    // accumulator was on the right. A doubled accumulator is neither.
    fn accumulator(&self, dest: &Slot) -> Option<(Op, Input<'a>, bool)> {
        let Self::Binary(left, op, right) = *self else {
            return None;
        };
        let same = |input| matches!(input, Input::Local(slot) if Rc::ptr_eq(slot, dest));
        match (same(left), same(right)) {
            (true, false) => Some((op, right, false)),
            (false, true) if op.commutative() => Some((op, left, true)),
            _ => None,
        }
    }

    fn reads(&self, slot: &Slot) -> bool {
        let aliases = |input: &Input<'_>| matches!(input, Input::Local(s) if Rc::ptr_eq(s,slot));
        match self {
            Self::Read(input) => aliases(input),
            Self::Binary(left, _, right) => aliases(left) || aliases(right),
        }
    }

    fn resolve(
        vm: &Lua,
        env: &'a Env,
        index: &str,
        expr: &Expr,
        depth: u8,
    ) -> Option<(Self, Option<Update>)> {
        let input = |expr: &Expr| match expr {
            Expr::Var(var) if var == index => Some(Input::Index),
            Expr::Var(var) => Some(Input::Local(integer_slot(env, var)?)),
            Expr::Int(i) => Some(Input::Constant(*i)),
            _ => None,
        };
        match expr {
            Expr::Binary(op, left, right, _) => Some((
                Self::Binary(input(left)?, Op::parse(op)?, input(right)?),
                None,
            )),
            Expr::Call(target, args, _) if depth < 4 => {
                let Expr::Var(name) = target.as_ref() else {
                    return None;
                };
                if name == index {
                    return None;
                }
                let Value::Function(id) = *env.locals.get(name.as_str())?.borrow() else {
                    return None;
                };
                let f = vm.functions.get(id)?.as_ref()?;
                if f.variadic.is_some() {
                    return None;
                }
                let (values, update) = match f.body.as_slice() {
                    [Stmt::Return(values)] => (values, None),
                    [Stmt::Assign(targets, rhs), Stmt::Return(values)] if depth == 0 => {
                        (values, Some(Update::resolve(f, targets, rhs)?))
                    }
                    _ => return None,
                };
                let [result] = values.as_slice() else {
                    return None;
                };
                // Nested arguments must be pure and single-valued. Validate
                // all of them even if the function ignores an argument.
                let args = args
                    .iter()
                    .map(|arg| {
                        let (value, None) = Self::resolve(vm, env, index, arg, depth + 1)? else {
                            return None;
                        };
                        Some(value)
                    })
                    .collect::<Option<Vec<_>>>()?;
                let operand = |expr: &Expr| match expr {
                    Expr::Int(i) => Some(Self::Read(Input::Constant(*i))),
                    Expr::Var(name) => args.get(f.params.iter().rposition(|p| p == name)?).copied(),
                    _ => None,
                };
                let result = match result {
                    Expr::Binary(op, left, right, _) => Self::Binary(
                        operand(left)?.input()?,
                        Op::parse(op)?,
                        operand(right)?.input()?,
                    ),
                    _ => operand(result)?,
                };
                Some((result, update))
            }
            _ => Some((Self::Read(input(expr)?), None)),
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
    update: Option<Update>,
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
                let Value::Table(id) = *env.locals.get(var.as_str())?.borrow() else {
                    return None;
                };
                // A metatable can intercept the first missing key, or
                // change behavior part-way through the assignment series.
                if vm.table_metatable(id).is_some() {
                    return None;
                }
                Dest::Indexed(id)
            }
            _ => return None,
        };
        let (source, update) = Source::resolve(vm, env, index, source, 0)?;
        Some(Self {
            dest,
            source,
            update,
        })
    }

    #[inline]
    fn apply(&self, vm: &mut Lua, index: i64) -> super::Result<()> {
        // Arguments are snapshots from before the captured write, even
        // when the captured slot is itself an argument or the destination.
        let value = self.source.eval(index);
        if let Some(update) = &self.update {
            update.apply();
        }
        match self.dest {
            Dest::Local(slot) => {
                slot.replace(Value::Int(value));
            }
            Dest::Indexed(id) => {
                vm.loop_store(id, index, value)?;
            }
        }
        Ok(())
    }
}

#[cfg(feature = "c-host")]
fn resume_index(initial: i64, step: i64, total: u64, left: u64) -> i64 {
    initial.wrapping_add(step.wrapping_mul((total - left) as i64))
}

// When a host installs a hook mid-loop, return to the scalar path at
// the first unfinished visit. Reconstruct the induction variable from
// the residual count so invariant operands need no extra accumulator.
#[inline]
fn poll(vm: &mut Lua, _control: &mut Control, _left: u64) -> super::Result<bool> {
    vm.tick()?;
    #[cfg(feature = "c-host")]
    if vm.debug_state.hook_enabled {
        let (Value::Int(x), Value::Int(step), Value::Int(count)) =
            (&mut _control.index, &_control.step, &mut _control.counter)
        else {
            unreachable!("integer loop checked before first store")
        };
        *x = resume_index(*x, *step, *count as u64, _left);
        *count = _left as i64;
        return Ok(true);
    }
    Ok(false)
}

pub(super) fn execute(
    vm: &mut Lua,
    env: &Env,
    name: &str,
    body: &[Stmt],
    control: &mut Control,
) -> super::Result<bool> {
    let (Value::Int(initial), Value::Int(delta), Value::Int(count)) =
        (&control.index, &control.step, &control.counter)
    else {
        return Ok(false);
    };
    let (mut x, step, mut remaining) = (*initial, *delta, *count as u64);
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
    // A single unit-stride identity store can fill dense capacity in
    // runs. Match the generic loop's interrupt poll whenever the residual
    // count reaches a multiple of 1024, including before the last write.
    if let [
        Store {
            dest: Dest::Indexed(id),
            source: Source::Read(Input::Index),
            update: None,
        },
    ] = stores.as_slice()
        && step == 1
    {
        while let Some((n, next, tail)) = identity_batch(x, remaining) {
            vm.loop_store_run(*id, x, n)?;
            (x, remaining) = (next, tail);
            if poll(vm, control, remaining)? {
                return Ok(false);
            }
        }
        vm.loop_store(*id, x, x)?;
        return Ok(true);
    }
    // One projection has no intermediate observers. Even when the input
    // aliases the destination, repeated copies of that slot are idempotent.
    // Publish the last write of each batch before checking for interrupts.
    if let [
        Store {
            dest: Dest::Local(dest),
            source: Source::Read(input),
            update: None,
        },
    ] = stores.as_slice()
    {
        loop {
            let (steps, tail) = batch_bounds(remaining);
            // The residual count excludes the current visit. Do not form
            // the full trip count (which may be 2^64).
            let last = x.wrapping_add(step.wrapping_mul((steps - 1) as i64));
            dest.replace(Value::Int(input.read(last)));
            let Some(next) = tail else { return Ok(true) };
            x = last.wrapping_add(step);
            remaining = next;
            if poll(vm, control, remaining)? {
                return Ok(false);
            }
        }
    }
    // A computed projection may also update a separate captured counter.
    // Batch only when neither write can feed the expression or alias the
    // other write. Arguments observing the captured cell need snapshots.
    if let [store] = stores.as_slice()
        && let Dest::Local(dest) = store.dest
        && !store.source.reads(dest)
        && store
            .update
            .as_ref()
            .is_none_or(|u| !Rc::ptr_eq(&u.slot, dest) && !store.source.reads(&u.slot))
    {
        // Preserve the generic path's exact first partial batch, then
        // publish both writes at each multiple of 1024 remaining visits.
        while let Some((n, _, tail)) = identity_batch(x, remaining) {
            let last = x.wrapping_add(step.wrapping_mul(n as i64 - 1));
            let result = store.source.eval(last);
            if let Some(update) = &store.update {
                let Value::Int(acc) = *update.slot.borrow() else {
                    unreachable!("preflight checked integer")
                };
                let (value, _, _) = run_batch(&update.op, acc, update.delta, 0, n as u64 - 1);
                update.slot.replace(Value::Int(value));
            }
            dest.replace(Value::Int(result));
            x = last.wrapping_add(step);
            remaining = tail;
            if poll(vm, control, remaining)? {
                return Ok(false);
            }
        }
        store.apply(vm, x)?;
        return Ok(true);
    }
    // A single self-update has no other readers. Keep its running value
    // in a register and write back to the original (possibly captured) slot.
    if let [
        Store {
            dest: Dest::Local(dest),
            update: None,
            source,
        },
    ] = stores.as_slice()
        && let Some((op, rhs, swapped)) = source.accumulator(dest)
    {
        let Value::Int(mut acc) = *dest.borrow() else {
            return Ok(false);
        };
        // Only the induction variable advances. Constants and distinct
        // local slots keep the same value through this single assignment.
        let mut operand = rhs.read(x);
        let delta = if matches!(rhs, Input::Index) { step } else { 0 };
        loop {
            // Publish completed iterations before polling so a protected
            // interrupt observes the same writes as the ordinary evaluator.
            // Commuted expressions used the generic residual-count
            // polling schedule. Preserve its initial partial batch.
            let boundary = if swapped {
                identity_batch(0, remaining)
            } else {
                None
            };
            let count = boundary.map_or(remaining, |(n, _, _)| n as u64 - 1);
            let (value, next_operand, tail) = run_batch(&op, acc, operand, delta, count);
            dest.replace(Value::Int(value));
            let Some(next) = boundary.map(|(_, _, left)| left).or(tail) else {
                return Ok(true);
            };
            (acc, operand, remaining) = (value, next_operand, next);
            if poll(vm, control, remaining)? {
                return Ok(false);
            }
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
        if remaining.is_multiple_of(1024) && poll(vm, control, remaining)? {
            return Ok(false);
        }
        x = x.wrapping_add(step);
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

#[inline]
fn identity_batch(index: i64, remaining: u64) -> Option<(usize, i64, u64)> {
    let n = remaining.checked_sub(1)? % 1024 + 1;
    Some((n as usize, index.wrapping_add(n as i64), remaining - n))
}

#[cfg(kani)]
#[kani::proof]
fn identity_batch_preserves_every_interrupt_poll() {
    let index = kani::any::<i64>();
    let remaining = kani::any::<u64>();
    let batch = identity_batch(index, remaining);
    assert_eq!(batch.is_none(), remaining == 0);
    if let Some((n, next, tail)) = batch {
        assert!(n > 0 && n <= 1024);
        assert_eq!(remaining - n as u64, tail);
        assert!(tail.is_multiple_of(1024));
        assert_eq!(next, (i128::from(index) + n as i128) as i64);
        let prefix = kani::any::<u64>();
        if prefix > 0 && prefix < n as u64 {
            assert!(!(remaining - prefix).is_multiple_of(1024));
        }
    }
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
    // Complete batches have constant coefficients, including for
    // descending and invariant operands. A partial tail still uses
    // exactly the scalar steps determined by the residual counter.
    if steps == 1024 && matches!(op, Op::Add | Op::Sub) {
        let sum = super::bytevm::register_loop::sum_1024(operand, delta);
        let next = operand.wrapping_add(delta.wrapping_mul(1024));
        return (op.eval(acc, sum), next, tail);
    }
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

// Kani checks both actual results with operands in their execution
// order. Verus proves that this predicate implies direct equality.
#[cfg(kani)]
fn batch_products(x: i64, y: i64, forward: i64, reverse: i64) -> bool {
    forward == x.wrapping_mul(y) && reverse == y.wrapping_mul(x)
}

// A one-iteration tail with arbitrary register state. Together with the
// separate modular-operation harness, this checks both inputs, the output
// and the next operand, for induction-variable and invariant inputs.
// Specialize before bit-blasting so the solver never has to recover
// commutativity from a symbolic multiplexer over six different operations.
#[cfg(kani)]
fn check_single_step(op: Op) {
    let acc = kani::any::<i64>();
    let operand = kani::any::<i64>();
    let delta = kani::any::<i64>();
    let (value, next, tail) = run_batch(&op, acc, operand, delta, 0);
    let source = Source::Binary(Input::Constant(acc), op, Input::Index);
    assert_eq!(value, source.eval(operand));
    if matches!(op, Op::Mul) {
        assert!(op.commutative());
        assert!(batch_products(acc, operand, value, op.eval(operand, acc)));
    } else if op.commutative() {
        assert_eq!(value, op.eval(operand, acc));
    }
    assert_eq!(next, (i128::from(operand) + i128::from(delta)) as i64);
    assert!(tail.is_none());
}

#[cfg(kani)]
macro_rules! single_steps {
    ($($name:ident => $op:ident),+ $(,)?) => {
        $(
            #[kani::proof]
            #[kani::unwind(2)]
            fn $name() {
                check_single_step(Op::$op);
            }
        )+
    };
}

#[cfg(kani)]
single_steps! {
    batch_store_add => Add,
    batch_store_sub => Sub,
    batch_store_mul => Mul,
    batch_store_and => And,
    batch_store_or => Or,
    batch_store_xor => Xor,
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

#[cfg(kani)]
#[kani::proof]
fn complete_source_batches_match_widened_series() {
    let acc = kani::any::<i64>();
    let operand = kani::any::<i64>();
    let delta = kani::any::<i64>();
    let sum = 1024 * i128::from(operand) + 523776 * i128::from(delta);
    let next = (i128::from(operand) + 1024 * i128::from(delta)) as i64;
    let add = run_batch(&Op::Add, acc, operand, delta, 1023);
    let sub = run_batch(&Op::Sub, acc, operand, delta, 1024);
    assert_eq!(add, ((i128::from(acc) + sum) as i64, next, None));
    assert_eq!(sub, ((i128::from(acc) - sum) as i64, next, Some(0)));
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

#[test]
fn projection_preserves_captured_argument_snapshots_and_destination_aliases() -> super::Result<()> {
    let source = br#"local n,c=0,2
local function nextval(x) c=c+7 return x*3 end
for i=4099,1,-2 do n=nextval(i) end
print(n,c)
local function capture(x) c=c+1 return x end
for i=1,2050 do n=capture(c) end
print(n,c)
local function alias(x) n=n+2 return x+1 end
for i=1,1030 do n=alias(n) end
print(n,c)
local function sub(x) return x-200 end
for i=1,1024 do n=sub(i) end
print(n)
"#;
    let mut vm = Lua::new();
    vm.run(source)?;
    assert_eq!(
        vm.take_output(),
        b"3\t14352\n16401\t16402\n17431\t16402\n824\n"
    );
    Ok(())
}

#[test]
fn commuted_accumulators_preserve_wrapping_and_decline_reversed_subtraction() -> super::Result<()> {
    let source = br#"local n=math.maxinteger
for i=8193,1,-2 do n=i+n end
print(n)
for i=1,1030 do n=i-n end
print(n)
local a=1
for i=1,9 do a=a+a end
print(a)
local b=13
for i=1,2049 do b=i~b end
print(b)
local c=7
for i=1,1025 do c=3*c end
print(c)
"#;
    let mut vm = Lua::new();
    vm.run(source)?;
    assert_eq!(
        vm.take_output(),
        b"-9223372036837990400\n-9223372036837989885\n512\n12\n-1260677205412802539\n"
    );
    Ok(())
}
