//! Specialize short integer FORPREP bodies using the loaded instructions.
//! Leave the final iteration to dispatch. It sets CALL temporaries, top,
//! debug positions and the final index exactly as an ordinary last trip.
//! Never cross a checkpoint at which guest code could change an operand.
use super::{ByteFn, Frame, Instruction as I, Lua, Opcode::*, Rc, Result, Slot, Value};
use Value::Int;

enum Update {
    AddIndex,
    Add(i64),
    Index(i64),
    Constant(i64),
}

impl Update {
    fn offset(self, n: i64) -> Option<Self> {
        Some(match self {
            Self::Add(v) => Self::Add(v.wrapping_add(n)),
            Self::Index(v) => Self::Index(v.wrapping_add(n)),
            Self::Constant(v) => Self::Constant(v.wrapping_add(n)),
            Self::AddIndex => return None,
        })
    }

    fn batch(&self, value: i64, index: i64, step: i64, n: i64) -> i64 {
        match *self {
            Self::AddIndex => {
                // The triangle fits in i64 since batches contain at most
                // 1024 steps. Reduce modulo 2^64 after dividing by two.
                let triangle = n * (n - 1) / 2;
                value
                    .wrapping_add(index.wrapping_mul(n))
                    .wrapping_add(step.wrapping_mul(triangle))
            }
            Self::Add(delta) => value.wrapping_add(n.wrapping_mul(delta)),
            Self::Index(delta) => index
                .wrapping_add(step.wrapping_mul(n - 1))
                .wrapping_add(delta),
            Self::Constant(c) => c,
        }
    }
}

enum Plan {
    Write(usize, Update, Option<(Slot, i64)>),
    Store(usize, Update),
    Reverse,
}

fn integer(slot: &Slot) -> Option<i64> {
    if let Int(n) = *slot.borrow() {
        Some(n)
    } else {
        None
    }
}

fn leaf<'a>(vm: &'a Lua, r: &Frame, base: usize, load: I) -> Option<&'a ByteFn> {
    if load.opcode().ok()? != Move || load.b() >= base {
        return None;
    }
    let Value::Function(id) = r.read(load.b()).ok()? else {
        return None;
    };
    let f = vm.byte_functions.get(&id)?;
    (f.proto.flags & 3 == 0).then_some(f)
}

// Accept one-result straight-line functions only. Bind parameters to the
// actual MOVE sources, so shadowing and duplicate names need no special case.
fn call(vm: &Lua, r: &Frame, a: usize, body: &[u32]) -> Option<Plan> {
    let temp = a + 3;
    let (&last, prefix) = body.split_last()?;
    let (&call, moves) = prefix.split_last()?;
    let (last, call) = (I(last), I(call));
    let dst = last.a();
    if last.opcode().ok()? != Move
        || last.b() != temp
        || dst >= a
        || call.opcode().ok()? != Call
        || call.a() != temp
        || call.c() != 2
    {
        return None;
    }
    let (&head, args) = moves.split_first()?;
    if I(head).a() != temp {
        return None;
    }
    // SELF saves a copy of the receiver before fetching the method.
    // Both it and the CALL result live above the loop control registers.
    #[cfg(feature = "c-host")]
    if matches!(I(head).opcode().ok()?, SelfOp | Gettabup)
        && vm.peer.as_ref().is_some_and(|peer| peer.custom_allocator)
    {
        return None;
    }
    if args.is_empty() && I(head).opcode().ok()? == SelfOp && I(head).b() == dst && call.b() == 2 {
        let Value::Bytes(name) = r.constant(I(head).c()).ok()? else {
            return None;
        };
        return matches!(
            vm.raw_string_method(&r.read(dst).ok()?, &name),
            Some(Value::Native("string.reverse"))
        )
        .then_some(Plan::Reverse);
    }
    // A pair of raw hits resolving an actual native involution. An even
    // number of calls preserves the byte string, including embedded NULs.
    if let [field, arg] = args
        && I(head).opcode().ok()? == Gettabup
    {
        let (head, field, arg) = (I(head), I(*field), I(*arg));
        if field.opcode().ok()? != Getfield
            || field.a() != temp
            || field.b() != temp
            || arg.opcode().ok()? != Move
            || arg.a() != temp + 1
            || arg.b() != dst
            || call.b() != 2
            || !matches!(r.read(dst).ok()?, Value::Bytes(_))
        {
            return None;
        }
        let env = r.function.upvalues.get(head.b())?;
        if r.regs.get(temp..)?.iter().any(|s| Rc::ptr_eq(s, env)) {
            return None;
        }
        let Value::Table(env) = *env.borrow() else {
            return None;
        };
        let Value::Table(lib) = vm.get(env, r.constant(head.c()).ok()?) else {
            return None;
        };
        return matches!(
            vm.get(lib, r.constant(field.c()).ok()?),
            Value::Native("string.reverse")
        )
        .then_some(Plan::Reverse);
    }
    integer(r.regs.get(dst)?)?;
    let f = leaf(vm, r, a, I(head))?;
    // An open inner call can feed an outer call if both are exact
    // unary projections. No varargs, missing arguments or discarded values.
    if call.b() == 0
        && let [inner, arg, invoke] = args
    {
        let (inner, arg, invoke) = (I(*inner), I(*arg), I(*invoke));
        let g = leaf(vm, r, a, inner)?;
        if inner.a() != temp + 1
            || arg.opcode().ok()? != Move
            || arg.a() != temp + 2
            || arg.b() != a + 2
            || invoke.opcode().ok()? != Call
            || invoke.a() != temp + 1
            || invoke.b() != 2
            || invoke.c() != 0
        {
            return None;
        }
        for function in [f, g] {
            let ret = I(*function.proto.code.first()?);
            if function.proto.num_params != 1 || ret.opcode().ok()? != Return1 || ret.a() != 0 {
                return None;
            }
        }
        return Some(Plan::Write(dst, Update::Index(0), None));
    }
    if call.b() != args.len() + 1 || args.len() != usize::from(f.proto.num_params) {
        return None;
    }
    for (i, &word) in args.iter().enumerate() {
        let m = I(word);
        if m.opcode().ok()? != Move || m.a() != temp + 1 + i || !(m.b() < a || m.b() == a + 2) {
            return None;
        }
    }
    let input = |n: usize| match I(*args.get(n)?).b() {
        k if k == a + 2 => Some(Update::Index(0)),
        k if k == dst => Some(Update::Add(0)),
        k => Some(Update::Constant(integer(r.regs.get(k)?)?)),
    };
    let code = &f.proto.code;
    let ins = |n: usize| code.get(n).copied().map(I);
    let ret =
        |n: usize, reg: usize| ins(n).is_some_and(|w| w.opcode() == Ok(Return1) && w.a() == reg);
    let first = ins(0)?;
    let update = match first.opcode().ok()? {
        Return1 => input(first.a())?,
        Loadi if ret(1, first.a()) => Update::Constant(first.sbx()),
        Addi if ins(1)?.opcode().ok()? == Mmbini && ret(2, first.a()) => {
            input(first.b())?.offset(first.sc())?
        }
        Getupval => {
            let (add, set) = (ins(1)?, ins(3)?);
            let tmp = first.a();
            if add.opcode().ok()? != Addi
                || add.b() != tmp
                || add.a() != tmp
                || ins(2)?.opcode().ok()? != Mmbini
                || set.opcode().ok()? != Setupval
                || set.a() != tmp
                || set.b() != first.b()
                || !ret(4, 0)
                || tmp == 0
                || !matches!(input(0)?, Update::Index(0))
            {
                return None;
            }
            let cell = f.upvalues.get(first.b())?;
            integer(cell)?;
            // Require the counter to be a distinct live outer register.
            if !r.regs[..a]
                .iter()
                .enumerate()
                .any(|(i, s)| i != dst && Rc::ptr_eq(s, cell))
            {
                return None;
            }
            return Some(Plan::Write(
                dst,
                Update::Index(0),
                Some((cell.clone(), add.sc())),
            ));
        }
        _ => return None,
    };
    Some(Plan::Write(dst, update, None))
}

fn resolve(vm: &Lua, r: &Frame, a: usize, len: usize) -> Option<Plan> {
    let code = &r.function.proto.code;
    let end = r.pc.checked_add(len)?;
    let jump = I(*code.get(end)?);
    if jump.opcode().ok()? != Forloop || jump.a() != a || jump.bx() != len + 1 {
        return None;
    }
    let body = code.get(r.pc..end)?;
    let op = I(*body.first()?);
    let dst = op.a();
    if len == 1 && op.opcode().ok()? == Settable && op.b() == a + 2 && !op.k() && dst < a {
        let Value::Table(id) = r.read(dst).ok()? else {
            return None;
        };
        if vm.metatables.contains_key(&id) {
            return None;
        }
        let source = if op.c() == a + 2 {
            Update::Index(0)
        } else if op.c() < a {
            Update::Constant(integer(r.regs.get(op.c())?)?)
        } else {
            return None;
        };
        return Some(Plan::Store(id, source));
    }
    if let [_, helper] = body
        && dst < a
        && op.b() == dst
    {
        integer(r.regs.get(dst)?)?;
        let update = match (op.opcode().ok()?, I(*helper).opcode().ok()?) {
            (Add, Mmbin) if op.c() == a + 2 => Update::AddIndex,
            (Addi, Mmbini) => Update::Add(op.sc()),
            (Add, Mmbin) if op.c() < a && op.c() != dst => {
                Update::Add(integer(r.regs.get(op.c())?)?)
            }
            _ => return None,
        };
        return Some(Plan::Write(dst, update, None));
    }
    call(vm, r, a, body)
}

pub(super) fn accelerate(vm: &mut Lua, r: &Frame, a: usize, len: usize) -> Result<()> {
    if vm.budget.is_some()
        || vm.debug_state.hook_enabled
        || vm.collector.due()
        || vm.depth >= 16
        || vm.test_heap.is_some()
        || r.owner.is_some()
        || r.top.is_some()
    {
        return Ok(());
    }
    let (Some(rem), Some(step), Some(mut x)) = (
        integer(r.reg(a)?),
        integer(r.reg(a + 1)?),
        integer(r.reg(a + 2)?),
    ) else {
        return Ok(());
    };
    let mut count = rem as u64;
    if count < 8 {
        return Ok(());
    }
    let Some(plan) = resolve(vm, r, a, len) else {
        return Ok(());
    };
    while count != 0 {
        vm.tick()?;
        #[cfg(feature = "c-host")]
        if vm.debug_state.hook_enabled {
            break;
        }
        let mut n = count.min(1024) as i64;
        match &plan {
            Plan::Write(dst, op, effect) => {
                let slot = r.reg(*dst)?;
                let value = integer(slot).ok_or("invalid loop accumulator")?;
                slot.replace(Int(op.batch(value, x, step, n)));
                if let Some((slot, delta)) = effect {
                    let value = integer(slot).ok_or("invalid loop upvalue")?;
                    slot.replace(Int(value.wrapping_add(n.wrapping_mul(*delta))));
                }
            }
            Plan::Store(id, Update::Index(0)) if step == 1 => {
                vm.loop_store_run(*id, x, n as usize)?;
            }
            Plan::Store(id, source) => {
                for offset in 0..n {
                    let index = x.wrapping_add(offset.wrapping_mul(step));
                    vm.loop_store(*id, index, source.batch(0, index, 0, 1))?;
                }
            }
            Plan::Reverse => {
                n &= !1;
                if n == 0 {
                    break;
                }
            }
        }
        x = x.wrapping_add(step.wrapping_mul(n));
        count -= n as u64;
        r.write(a, Int(count as i64))?;
        r.write(a + 2, Int(x))?;
    }
    Ok(())
}

#[test]
fn closed_form_matches_every_partial_batch_length() {
    for (x, step, initial) in [
        (1_i64, 1_i64, 0_i64),
        (i64::MIN, 7, i64::MAX),
        (i64::MAX, -3, i64::MIN),
        (17, i64::MIN, 123),
        (-11, i64::MAX, -555),
    ] {
        let (mut sum, mut index) = (initial, x);
        for n in 1..=1024 {
            sum = sum.wrapping_add(index);
            assert_eq!(Update::AddIndex.batch(initial, x, step, n), sum);
            assert_eq!(Update::Index(0).batch(initial, x, step, n), index);
            index = index.wrapping_add(step);
        }
    }
}

// Check the concrete full-batch path with arbitrary 64-bit inputs against
// a widened sum. The scalar coefficients are sum(0..1024) and 1024,
// so both products and the final sum fit in i128.
#[cfg(kani)]
#[kani::proof]
fn complete_batch_matches_widened_sum() {
    let x: i64 = kani::any();
    let delta: i64 = kani::any();
    let value: i64 = kani::any();
    let expected = i128::from(value) + 1024 * i128::from(x) + 523776 * i128::from(delta);
    assert_eq!(
        Update::AddIndex.batch(value, x, delta, 1024),
        expected as i64
    );
    let last = i128::from(x) + 1023 * i128::from(delta);
    assert_eq!(Update::Index(0).batch(value, x, delta, 1024), last as i64);
}
