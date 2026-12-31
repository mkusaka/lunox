//! Kernels proved by verification/dispatch.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::kernels::metamethod_site::{concat_pair, metamethod_site};
#[cfg(not(verus_keep_ghost))]
use crate::numeric_loop::Control;
#[cfg(not(verus_keep_ghost))]
use crate::opcode::{Instruction, Opcode};
#[cfg(not(verus_keep_ghost))]
use crate::ops::truth;
#[cfg(not(verus_keep_ghost))]
use crate::vm::bytevm::{
    ByteExit, Destination, Frame, Operation, Pause, Step, arithmetic, numeric_primitive,
    primitive_math, register_loop::accelerate, whole_float,
};
#[cfg(not(verus_keep_ghost))]
use crate::vm::{Lua, Value};
#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, String>;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures completed(*old(r), *final(r), dest, value, out is Ok),
))]
pub(crate) fn complete(r: &mut Frame, dest: Destination, value: Value) -> Result<()> {
    match dest {
        Destination::Register(reg) => r.write(reg, value),
        Destination::Test(expected) if truth(&value) != expected => r.jump(1),
        Destination::Test(_) => r.next_jump(),
        Destination::Discard => Ok(()),
        Destination::Results(start, count) => r.store_results(start, count, &[value]),
    }
}

// Metamethods run above the caller frame, except CONCAT, whose pair is the
// current right edge of its shrinking run.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures finished(old(vm).log@, *final(vm), *old(r), *final(r), operation, dest, pair, out),
))]
#[inline(always)]
pub(crate) fn finish(
    vm: &mut Lua,
    r: &mut Frame,
    operation: Operation,
    dest: Destination,
    pair: Option<usize>,
) -> Result<Option<Step>> {
    match operation {
        Operation::Ready(value) => {
            complete(r, dest, value)?;
            Ok(None)
        }
        Operation::Call(f, args, event) => {
            let (pc, limit) = metamethod_site(r.pc, r.size(), pair);
            vm.expose(r, pc, limit);
            r.suspension.waiting = Some(dest);
            Ok(Some(Step::Call(f, args, Some((event, "metamethod")))))
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires lookups(name), ins_ok(ins),
    ensures read_post(*old(vm), *final(vm), *old(r), *final(r), name, ins, out),
))]
#[inline(always)]
fn read_index(vm: &mut Lua, r: &mut Frame, name: Opcode, ins: Instruction) -> Result<Option<Step>> {
    let (a, b, c) = (ins.a(), ins.b(), ins.c());
    let base = if name == Opcode::Gettabup {
        vm.upvalue(r, b)?
    } else {
        r.read(b)?
    };
    let found = match name {
        Opcode::Gettable => vm.lookup_op(base, r.read(c)?),
        Opcode::Geti => vm.lookup_op(base, Value::Int(c as i64)),
        _ => {
            if name == Opcode::SelfOp {
                r.write(a + 1, base.clone())?;
            }
            vm.lookup_constant(r, base, c)
        }
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost mid = *r; }
    let out = match found {
        Ok(operation) => finish(vm, r, operation, Destination::Register(a), None),
        Err(err) => Err(if name == Opcode::Gettabup {
            vm.upvalue_error(r, b, err)
        } else {
            vm.register_error(r, b, err)
        }),
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        if name == Opcode::SelfOp {
            assert(witness(mid));
            assert(self_call(*old(vm), *vm, *old(r), mid, *r, ins,
                got(old(r).regs@, b as int)->Ok_0, out));
        }
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures write_post(*old(vm), *final(vm), *old(r), *final(r), name, ins, out),
))]
#[inline(always)]
fn write_index(
    vm: &mut Lua,
    r: &mut Frame,
    name: Opcode,
    ins: Instruction,
) -> Result<Option<Step>> {
    let (a, b, c) = (ins.a(), ins.b(), ins.c());
    let base = if name == Opcode::Settabup {
        vm.upvalue(r, a)?
    } else {
        r.read(a)?
    };
    let key = match name {
        Opcode::Settable => r.read(b)?,
        Opcode::Seti => Value::Int(b as i64),
        _ => r.constant(b)?,
    };
    let value = if ins.k() { r.constant(c)? } else { r.read(c)? };
    match vm.assign_op(base, key, value) {
        Ok(operation) => finish(vm, r, operation, Destination::Discard, None),
        Err(err) => Err(vm.assignment_error(r, name == Opcode::Settabup, a, err)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures unary_post(*old(vm), *final(vm), *old(r), *final(r), name, ins, out),
))]
#[inline(always)]
fn unary(vm: &mut Lua, r: &mut Frame, name: Opcode, ins: Instruction) -> Result<Option<Step>> {
    let op = match name {
        Opcode::Unm => "-",
        Opcode::Bnot => "~",
        Opcode::Not => "not",
        _ => "#",
    };
    match vm.prepare_unary(op, r.read(ins.b())?) {
        Ok(operation) => finish(vm, r, operation, Destination::Register(ins.a()), None),
        Err(err) => Err(vm.register_error(r, ins.b(), err)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures compare_post(*old(vm), *final(vm), *old(r), *final(r), name, ins, out),
))]
#[inline(always)]
fn compare(vm: &mut Lua, r: &mut Frame, name: Opcode, ins: Instruction) -> Result<Option<Step>> {
    let op = match name {
        Opcode::Lt | Opcode::Lti => "<",
        Opcode::Le | Opcode::Lei => "<=",
        Opcode::Gti => ">",
        Opcode::Gei => ">=",
        _ => "==",
    };
    let rhs = match name {
        Opcode::Eqk => r.constant(ins.b())?,
        Opcode::Eq | Opcode::Lt | Opcode::Le => r.read(ins.b())?,
        _ if ins.c() != 0 => whole_float(ins.sb()),
        _ => Value::Int(ins.sb()),
    };
    let operation = vm.prepare_binary(op, r.read(ins.a())?, rhs)?;
    finish(vm, r, operation, Destination::Test(ins.k()), None)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(r).pc < usize::MAX,
    ensures math_post(*old(vm), *final(vm), *old(r), *final(r), name, ins, out),
))]
#[inline(always)]
fn calculate(vm: &mut Lua, r: &mut Frame, name: Opcode, ins: Instruction) -> Result<Option<Step>> {
    let Some(op) = arithmetic(name) else {
        return Err(vm.unsupported(name));
    };
    let lhs = r.read(ins.b())?;
    let rhs = match name {
        Opcode::Addk
        | Opcode::Subk
        | Opcode::Mulk
        | Opcode::Modk
        | Opcode::Powk
        | Opcode::Divk
        | Opcode::Idivk
        | Opcode::Bandk
        | Opcode::Bork
        | Opcode::Bxork => r.constant(ins.c())?,
        Opcode::Addi | Opcode::Shli | Opcode::Shri => Value::Int(ins.sc()),
        _ => r.read(ins.c())?,
    };
    let helper = r.helper()?;
    if let Some(value) = primitive_math(name, &lhs, &rhs) {
        r.write(ins.a(), value)?;
        return Ok(None);
    }
    // Lua skips MMBIN only if the primitive opcode succeeded.
    // A count hook can change the operands before the helper,
    // so read them from its register fields again afterwards.
    let primitive = numeric_primitive(op, &lhs, &rhs);
    let hooked = vm.hooked() && !primitive;
    if hooked && vm.helper_hook(r)? {
        return Ok(Some(
            r.suspension.pause_hook(Pause::Arithmetic(helper, ins.a())),
        ));
    }
    if !primitive && (hooked || vm.has_metatable(&lhs) || vm.has_metatable(&rhs)) {
        #[cfg(verus_keep_ghost)]
        proof! { assert(framed(moved(*old(r), old(r).pc + 1), *r)); }
        return retry_arithmetic(vm, r, helper, ins.a());
    }
    let (x, y) = if name == Opcode::Shli {
        (rhs, lhs)
    } else {
        (lhs, rhs)
    };
    match vm.prepare_binary(op, x, y) {
        Ok(operation) => finish(vm, r, operation, Destination::Register(ins.a()), None),
        Err(err) => Err(vm.arithmetic_error(r, helper, err)),
    }
}

// Also the continuation of a hook that yielded between an arithmetic
// instruction and its helper. The operands come from the live registers.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures selected(old(vm).log@.push(Ev::Helper(helper, old(r).regs@)), answer(*old(vm)), *final(vm),
        *old(r), *final(r), Destination::Register(target), None, None, out),
))]
#[inline]
pub(crate) fn retry_arithmetic(
    vm: &mut Lua,
    r: &mut Frame,
    helper: Instruction,
    target: usize,
) -> Result<Option<Step>> {
    let operation = vm.arithmetic_helper(r, helper)?;
    finish(vm, r, operation, Destination::Register(target), None)
}

// One reduction of the pending window [start, end). A longer primitive run
// goes first, then the rightmost pair.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires start + 2 <= end <= 511, run_ok(*old(vm), start, end),
    ensures concat_post(*old(vm), *final(vm), *old(r), *final(r), start, end, out),
))]
#[inline(always)]
pub(crate) fn concat_step(
    vm: &mut Lua,
    r: &mut Frame,
    start: usize,
    end: usize,
) -> Result<Option<Step>> {
    let run = if end - start > 2 {
        vm.concat_registers(r, start, end)?
    } else {
        None
    };
    if let Some((first, value)) = run {
        vm.charge_text(&value);
        r.write(first, value)?;
        if first > start {
            r.save_concat(start, first + 1)?;
        }
        return Ok(None);
    }
    let (left, right, more) = concat_pair(start, end);
    if more {
        r.save_concat(start, right)?;
    }
    let lhs = r.read(left)?;
    let bad = match lhs {
        Value::Int(_) | Value::Float(_) | Value::Bytes(_) => right,
        _ => left,
    };
    match vm.prepare_binary("..", lhs, r.read(right)?) {
        Ok(operation) => {
            // Temporary strings must advance incremental GC even if
            // this loop creates no tables or closures.
            if let Operation::Ready(value) = &operation {
                vm.charge_text(value);
            }
            finish(vm, r, operation, Destination::Register(left), Some(left))
        }
        Err(err) => Err(vm.concat_error(r, bad, err)),
    }
}

// CLOSE gives every register from A up a new cell with the same value, so
// closures keep the old one.
#[cfg_attr(verus_keep_ghost, verus_spec(    ensures *final(r) == (Frame { detached: final(r).detached, ..*old(r) }),
        forall |i: int| from <= i < old(r).regs.len() ==> #[trigger] final(r).detached@.contains(i),
))]
pub(crate) fn detach_registers(r: &mut Frame, from: usize) {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant from <= i,
            *r == (Frame { detached: r.detached, ..*old(r) }),
            forall |j: int| from <= j < i && j < old(r).regs.len() ==> #[trigger] r.detached@.contains(j),
        decreases r.regs.len() - i,
    ))]
    while i < r.width() {
        r.detach(i);
        i += 1;
    }
}

// Lua sets top to the end of the arguments before resolving __call.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires 0 < old(r).pc, a <= 255, b <= 255,
    ensures
        final(vm).log@ == old(vm).log@.push(Ev::Expose((old(r).pc - 1) as usize, a)),
        *final(r) == *old(r),
        match got(old(r).regs@, a as int) {
            Err(e) => out == Err::<(Value,usize),Error>(e),
            Ok(c) => if !(c is Native) && !(c is Function) && old(vm).unit is Err {
                out == Err::<(Value,usize),Error>(blamed(Blame::Uncallable(a), old(vm).unit->Err_0, old(r).pc))
            } else {
                out == Ok::<(Value,usize),Error>((c, if b == 0 { old(r).top } else { (a + b) as usize }))
            },
        },
))]
#[inline(always)]
pub(crate) fn begin_call(
    vm: &mut Lua,
    r: &mut Frame,
    a: usize,
    b: usize,
) -> Result<(Value, usize)> {
    vm.expose(r, r.pc - 1, a);
    let end = r.end(a + 1, b)?;
    let callee = r.read(a)?;
    let checked = if matches!(callee, Value::Native(_) | Value::Function(_)) {
        Ok(())
    } else {
        vm.check_callable(&callee)
    };
    if let Err(err) = checked {
        return Err(vm.uncallable(r, a, end, err));
    }
    Ok((callee, end))
}

// Every tag except SETLIST, CALL, TAILCALL, RETURN, VARARGPREP and VARARG.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires ins_ok(ins), 0 < old(r).pc < 1_000_000_000,
    ensures step_post(*old(vm), *final(vm), *old(r), *final(r), name, ins, out),
))]
#[inline(always)]
pub(crate) fn execute(
    vm: &mut Lua,
    r: &mut Frame,
    name: Opcode,
    ins: Instruction,
) -> Result<Option<Step>> {
    let (a, b, c) = (ins.a(), ins.b(), ins.c());
    match name {
        Opcode::Move => r.write(a, r.read(b)?)?,
        Opcode::Loadi => r.write(a, Value::Int(ins.sbx()))?,
        Opcode::Loadf => r.write(a, whole_float(ins.sbx()))?,
        Opcode::Loadk => r.write(a, r.constant(ins.bx())?)?,
        Opcode::Loadkx => {
            let idx = r.extra()?;
            r.write(a, r.constant(idx)?)?;
        }
        Opcode::Loadfalse | Opcode::Loadtrue | Opcode::Lfalseskip => {
            r.write(a, Value::Bool(name == Opcode::Loadtrue))?;
            if name == Opcode::Lfalseskip {
                r.jump(1)?;
            }
        }
        Opcode::Loadnil => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant ins_ok(ins), a == ins.ra, b == ins.rb, i <= b + 1,
                    name == Opcode::Loadnil, *vm == *old(vm),
                    framed(*old(r), *r), r.regs.len() == old(r).regs.len(),
                    i > 0 ==> a + i <= r.regs.len(),
                    forall |j: int| 0 <= j < r.regs.len() ==> #[trigger] r.regs@[j]
                        == if a <= j < a + i { Value::Nil } else { old(r).regs@[j] },
                decreases b + 1 - i,
            ))]
            while i <= b {
                r.write(a + i, Value::Nil)?;
                i += 1;
            }
        }
        Opcode::Getupval => r.write(a, vm.upvalue(r, b)?)?,
        Opcode::Setupval => vm.set_upvalue(r, b, r.read(a)?)?,
        Opcode::Gettabup | Opcode::Gettable | Opcode::Geti | Opcode::Getfield | Opcode::SelfOp => {
            return read_index(vm, r, name, ins);
        }
        Opcode::Settabup | Opcode::Settable | Opcode::Seti | Opcode::Setfield => {
            return write_index(vm, r, name, ins);
        }
        Opcode::Newtable => {
            let extra = r.extra()?;
            r.write(a, vm.new_table(ins, extra)?)?;
        }
        Opcode::Unm | Opcode::Bnot | Opcode::Not | Opcode::Len => return unary(vm, r, name, ins),
        Opcode::Concat => {
            if b < 2 {
                return Err(vm.unsupported(name));
            }
            r.save_concat(a, a + b)?;
        }
        Opcode::Close => {
            detach_registers(r, a);
            // Debugger writes now address the new register cells, as do
            // later closes.
            vm.start_close(r, a)?;
        }
        Opcode::Tbc => vm.track_local(r, a)?,
        Opcode::Jmp => r.jump(ins.sj())?,
        Opcode::Test | Opcode::Testset => {
            let value = r.read(if name == Opcode::Test { a } else { b })?;
            if truth(&value) != ins.k() {
                r.jump(1)?;
            } else {
                if name == Opcode::Testset {
                    r.write(a, value)?;
                }
                r.next_jump()?;
            }
        }
        Opcode::Eq
        | Opcode::Lt
        | Opcode::Le
        | Opcode::Eqk
        | Opcode::Eqi
        | Opcode::Lti
        | Opcode::Lei
        | Opcode::Gti
        | Opcode::Gei => return compare(vm, r, name, ins),
        Opcode::Return0 => return Ok(Some(Step::End(ByteExit::Return(Vec::new())))),
        Opcode::Return1 => {
            let value = r.read(a)?;
            return Ok(Some(Step::End(ByteExit::Return(vec![value]))));
        }
        Opcode::Forloop => {
            let mut control = Control::from_slots([r.read(a)?, r.read(a + 1)?, r.read(a + 2)?]);
            if control.advance()? {
                r.write(a, control.counter)?;
                r.write(a + 2, control.index)?;
                r.jump(-(ins.bx() as i64))?;
            }
        }
        Opcode::Forprep => match Control::prepare(r.read(a)?, r.read(a + 1)?, r.read(a + 2)?) {
            Ok(Some(control)) => {
                r.write(a, control.counter)?;
                r.write(a + 1, control.step)?;
                r.write(a + 2, control.index)?;
                accelerate(vm, r, a, ins.bx())?;
            }
            Ok(None) => r.jump(ins.bx() as i64 + 1)?,
            Err(err) => return Err(vm.loop_error(r, err)),
        },
        Opcode::Tforprep => {
            let close = r.read(a + 3)?;
            vm.track_iterator(r, a + 2, &close)?;
            r.write(a + 3, r.read(a + 2)?)?;
            r.write(a + 2, close)?;
            r.jump(ins.bx() as i64)?;
        }
        Opcode::Tforcall => {
            vm.expose(r, r.pc - 1, a);
            let callee = r.read(a)?;
            vm.check_iterator(&callee)?;
            let args = vec![r.read(a + 1)?, r.read(a + 3)?];
            r.suspension.waiting = Some(Destination::Results(a + 3, c + 1));
            let label = Some(("for iterator", "for iterator"));
            return Ok(Some(Step::Call(callee, args, label)));
        }
        Opcode::Tforloop if r.read(a + 3)? != Value::Nil => r.jump(-(ins.bx() as i64))?,
        Opcode::Tforloop => {}
        Opcode::Closure => r.write(a, vm.new_closure(r, ins.bx())?)?,
        Opcode::Getvarg => r.write(a, vm.hidden_argument(r, c)?)?,
        Opcode::Errnnil if r.read(a)? != Value::Nil => {
            return Err(vm.global_error(r, ins.bx()));
        }
        Opcode::Errnnil => {}
        _ => return calculate(vm, r, name, ins),
    }
    Ok(None)
}
