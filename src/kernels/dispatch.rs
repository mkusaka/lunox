//! Kernels proved by verification/dispatch.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::kernels::binary_fallback::{BinaryRoute, binary_fallback, binary_route};
#[cfg(not(verus_keep_ghost))]
use crate::kernels::detach::detach_from;
#[cfg(not(verus_keep_ghost))]
use crate::kernels::finalization::close_arguments;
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
    register_loop::accelerate, whole_float,
};
#[cfg(not(verus_keep_ghost))]
use crate::vm::{Lua, Value};
#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, String>;

// Keep each early exit in its arm: joining the results into a single
// Result<Option<Step>> in the running loop costs an extra dispatch.
macro_rules! dispatch_word {
    ($vm:expr, $r:expr, $name:expr, $ins:expr, ($a:expr, $b:expr, $c:expr), $step:ident => $leave:expr) => {
        match $name {
            Opcode::Setlist => set_list($vm, $r, $ins)?,
            Opcode::Call | Opcode::Tailcall => {
                if let Some($step) = call($vm, $r, $name, $a, $b, $c)? {
                    $leave
                }
            }
            Opcode::Return => {
                if let Some($step) = return_values($vm, $r, $a, $b)? {
                    $leave
                }
            }
            Opcode::Varargprep => vararg_prep($vm, $r)?,
            Opcode::Vararg => $vm.checked_vararg($r, $ins)?,
            _ => {
                if let Some($step) = execute($vm, $r, $name, $ins)? {
                    $leave
                }
            }
        }
    };
}
pub(crate) use dispatch_word;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures completed(*old(r), *final(r), dest, value, out is Ok),
        out is Ok ==> kept(*old(r), *final(r)),
))]
#[inline(always)]
pub(crate) fn complete(r: &mut Frame, dest: Destination, value: Value) -> Result<()> {
    match dest {
        Destination::Register(reg) => r.write(reg, value),
        Destination::Test(expected) if truth(&value) != expected => r.jump(1),
        Destination::Test(_) => r.next_jump(),
        Destination::Discard => Ok(()),
        Destination::Results(start, count) => r.store_results(start, count, &[value]),
        Destination::NativeTail(start) => r.store_results(start, 0, &[value]),
    }
}

// Metamethods run above the caller frame, except CONCAT, whose pair is the
// current right edge of its shrinking run.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures finished(old(vm).log@, *final(vm), *old(r), *final(r), operation, dest, pair, out),
        *final(vm) == (Lua { log: final(vm).log, ..*old(vm) }),
        parked(out, *final(r)),
        out is Ok ==> kept(*old(r), *final(r)),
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
        parked(out, *final(r)),
        out is Ok ==> kept(*old(r), *final(r)),
))]
#[inline(always)]
fn read_index(vm: &mut Lua, r: &mut Frame, name: Opcode, ins: Instruction) -> Result<Option<Step>> {
    let (a, b, c) = (ins.a(), ins.b(), ins.c());
    let base = if name == Opcode::Gettabup {
        vm.upvalue(r, b)?
    } else {
        r.read(b)?
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost receiver = base; }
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
        let reads_upvalue = name == Opcode::Gettabup;
        let log = if reads_upvalue { old(vm).log@.push(Ev::ReadUp(b)) } else { old(vm).log@ };
        let blame = if reads_upvalue { Blame::Upvalue(b) } else { Blame::Register(b) };
        let event = index_key(mid, name, ins, receiver)->0;
        let replies = index_answers(*old(vm));
        assert(index_request(replies, mid, event, found));
        assert(lookup_selected(replies, *vm, mid, *r, log, event, Destination::Register(a), blame, out)) by {
            assert(selected(log.push(event), found, *vm, mid, *r, Destination::Register(a), None, Some(blame), out));
        }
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
        parked(out, *final(r)),
        out is Ok ==> kept(*old(r), *final(r)),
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
        parked(out, *final(r)),
        out is Ok ==> kept(*old(r), *final(r)),
))]
#[inline(always)]
fn unary(vm: &mut Lua, r: &mut Frame, name: Opcode, ins: Instruction) -> Result<Option<Step>> {
    let op = match name {
        Opcode::Unm => "-",
        Opcode::Bnot => "~",
        Opcode::Not => "not",
        _ => "#",
    };
    match vm.prepare_register_unary(op, r.read(ins.b())?) {
        Ok(operation) => finish(vm, r, operation, Destination::Register(ins.a()), None),
        Err(err) => Err(vm.register_error(r, ins.b(), err)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures compare_post(*old(vm), *final(vm), *old(r), *final(r), name, ins, out),
        parked(out, *final(r)),
        out is Ok ==> kept(*old(r), *final(r)),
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
    let lhs = r.read(ins.a())?;
    let operation = if let Some(value) = vm.compare_numbers(
        name,
        &lhs,
        &rhs,
        #[cfg(verus_keep_ghost)]
        op,
    ) {
        Ok(Operation::Ready(Value::Bool(value)))
    } else {
        match binary_route(vm, op, &lhs, &rhs) {
            BinaryRoute::Primitive | BinaryRoute::Join => match vm.binary_primitive(op, lhs, rhs) {
                Ok(value) => Ok(Operation::Ready(value)),
                Err(error) => Err(error),
            },
            BinaryRoute::Fallback => binary_fallback(vm, op, lhs, rhs),
        }
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *r;
        let ghost vm_before = *vm;
        let ghost answer = operation;
    }
    let dest = Destination::Test(ins.k());
    let out = match operation {
        Ok(operation) => finish(vm, r, operation, dest, None),
        Err(error) => Err(error),
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(prepared_binary);
        assert(prepared_binary(binary_answers(vm_before), op, lhs, rhs, answer));
        assert(selected(vm_before.log@, answer, *vm, before, *r, dest, None, None, out));
        assert(compare_name(name) == op);
        assert(compare_rhs(before, name, ins) == Ok::<Value, Error>(rhs));
        assert(ins.ra < before.regs.len() && before.regs@[ins.ra as int] == lhs);
        assert(exists |ans: Result<Operation>| #[trigger] prepared_binary(binary_answers(vm_before), op, lhs, rhs, ans)
            && selected(vm_before.log@, ans, *vm, before, *r, dest, None, None, out));
        assert(compare_post(vm_before, *vm, before, *r, name, ins, out));
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) enum ArithmeticRhs {
    Register(usize),
    Constant(usize),
    Immediate(i64),
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(r).pc < usize::MAX,
    ensures math_post(*old(vm), *final(vm), *old(r), *final(r), name, ins, out),
        parked(out, *final(r)),
        out is Ok ==> kept(*old(r), *final(r)),
))]
#[inline(always)]
fn calculate(vm: &mut Lua, r: &mut Frame, name: Opcode, ins: Instruction) -> Result<Option<Step>> {
    let Some(op) = arithmetic(name) else {
        return Err(vm.unsupported(name));
    };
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
        | Opcode::Bxork => ArithmeticRhs::Constant(ins.c()),
        Opcode::Addi | Opcode::Shli | Opcode::Shri => ArithmeticRhs::Immediate(ins.sc()),
        _ => ArithmeticRhs::Register(ins.c()),
    };
    if let Some(value) = r.arithmetic_value(
        name,
        ins.b(),
        rhs,
        #[cfg(verus_keep_ghost)]
        vm.primary_math(),
    ) {
        r.helper()?;
        r.write(ins.a(), value)?;
        return Ok(None);
    }
    let lhs = r.read(ins.b())?;
    let rhs = match rhs {
        ArithmeticRhs::Constant(n) => r.constant(n)?,
        ArithmeticRhs::Register(n) => r.read(n)?,
        ArithmeticRhs::Immediate(n) => Value::Int(n),
    };
    let helper = r.helper()?;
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
    ensures helper_selected(*old(vm), *final(vm), *old(r), *final(r), old(vm).log@, helper,
        Destination::Register(target), out),
        parked(out, *final(r)),
        out is Ok ==> kept(*old(r), *final(r)),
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
        out is Ok ==> kept(*old(r), *final(r)), parked(out, *final(r)),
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

// A __close call discards its results. Delivering them resumes the same
// CLOSE or RETURN.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures close_request(*old(r), *final(r), handler, value, out),
))]
#[inline(always)]
pub(crate) fn close_call(r: &mut Frame, handler: Option<Value>, value: Value) -> Result<Step> {
    let Some(handler) = handler else {
        r.closing = None;
        return Err(Lua::missing_close_method());
    };
    r.suspension.waiting = Some(Destination::Discard);
    Ok(Step::Call(
        handler,
        close_arguments(value, None),
        Some(("close", "metamethod")),
    ))
}

// Lua sets top to the end of the arguments before resolving __call.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires 0 < old(r).pc, a <= 255, b <= 255,
    ensures call_post(*old(vm), *final(vm), *old(r), *final(r), a, b, out),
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

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires ins_ok(ins), 0 < old(r).pc < 1_000_000_000,
        name is Forloop || name is Forprep || name is Tforprep || name is Tforcall || name is Tforloop,
    ensures step_post(*old(vm), *final(vm), *old(r), *final(r), name, ins, out),
        parked(out, *final(r)), out is Ok ==> kept(*old(r), *final(r)),
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[inline(always)]
fn loop_step(vm: &mut Lua, r: &mut Frame, name: Opcode, ins: Instruction) -> Result<Option<Step>> {
    let (a, c) = (ins.a(), ins.c());
    match name {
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
            let base = a + 3;
            vm.expose(r, r.pc - 1, base);
            let callee = r.read(a)?;
            vm.check_iterator(&callee)?;
            let args = vec![r.read(a + 1)?, r.read(base)?];
            // The iterator call occupies the caller's control slot and
            // everything above it. Its arguments now live in the callee.
            r.clear_dead(base);
            r.suspension.waiting = Some(Destination::Results(base, c + 1));
            let label = Some(("for iterator", "for iterator"));
            return Ok(Some(Step::Call(callee, args, label)));
        }
        Opcode::Tforloop if r.read(a + 3)? != Value::Nil => r.jump(-(ins.bx() as i64))?,
        Opcode::Tforloop => {}
        _ => return Err(vm.unsupported(name)),
    }
    Ok(None)
}

// Every tag except SETLIST, CALL, TAILCALL, RETURN, VARARGPREP and VARARG.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires ins_ok(ins), 0 < old(r).pc < 1_000_000_000,
    ensures step_post(*old(vm), *final(vm), *old(r), *final(r), name, ins, out),
        parked(out, *final(r)),
        out is Ok ==> kept(*old(r), *final(r)),
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(60))]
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
            detach_from(r, a);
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
        Opcode::Forloop
        | Opcode::Forprep
        | Opcode::Tforprep
        | Opcode::Tforcall
        | Opcode::Tforloop => {
            return loop_step(vm, r, name, ins);
        }
        Opcode::Closure => vm.new_closure(r, a, ins.bx())?,
        Opcode::Getvarg => r.write(a, vm.hidden_argument(r, c)?)?,
        Opcode::Errnnil if r.read(a)? != Value::Nil => {
            return Err(vm.global_error(r, ins.bx()));
        }
        Opcode::Errnnil => {}
        _ => return calculate(vm, r, name, ins),
    }
    Ok(None)
}

// SETLIST stores the stack values above A into the table in it, in order.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires ins_ok(ins), 0 < old(r).pc < 1_000_000_000,
    ensures list_post(*old(vm), *final(vm), *old(r), *final(r), ins, out),
        out is Ok ==> kept(*old(r), *final(r)),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(100))]
#[inline(always)]
pub(crate) fn set_list(vm: &mut Lua, r: &mut Frame, ins: Instruction) -> Result<()> {
    let a = ins.a();
    let id = vm.list_target(r.read(a)?)?;
    let extra = if ins.k() { r.extra()? } else { 0 };
    let Some(base) = ins.table_offset(extra) else {
        return Err(vm.table_overflow());
    };
    let end = if ins.vb() == 0 {
        r.end(a + 1, 0)?
    } else {
        a + 1 + ins.vb()
    };
    let values = r.range(a + 1, end)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        let fetched_extra = if ins.flag { fetched(*old(r)) } else { *old(r) };
        assert(*r == if ins.uvb == 0 { consumed(fetched_extra, 0) } else { fetched_extra });
        assert(in_stack(*old(r), a + 1, end as int));
        assert(values@ == stack(*old(r)).subrange(a + 1, end as int));
    }
    if !values.is_empty() {
        let Some(size) = base.checked_add(values.len()) else {
            return Err(vm.table_overflow());
        };
        vm.reserve_list(id, size)?;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = vm.log@; let ghost held = *r; }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= values.len(), vm.log@ == stores(start, id, base, values@, i as int),
            *vm == (Lua { log: vm.log, ..*old(vm) }), *r == held,
            forall |j: int| 0 <= j < i ==> !stops(*old(vm), j),
        decreases values.len() - i,
    ))]
    while i < values.len() {
        vm.list_set(id, base, i, values[i].clone())?;
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if old(vm).list_stop is Some && old(vm).list_stop->0 < values.len() {
            assert(stops(*old(vm), old(vm).list_stop->0 as int));
        }
    }
    Ok(())
}

// CALL and TAILCALL: resolve the callee, hand it the arguments and park the
// destination. Ok(None) continues in this frame.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires 0 < old(r).pc < 1_000_000_000, a <= 255, b <= 255, c <= 255,
        name == Opcode::Call || name == Opcode::Tailcall,
    ensures transfer_post(*old(vm), *final(vm), *old(r), *final(r), name, a, b, c, out),
        out is Ok ==> kept(*old(r), *final(r)),
))]
// The kernels verify under edition 2021, which has no let chains.
#[allow(clippy::collapsible_if)]
#[inline(always)]
pub(crate) fn call(
    vm: &mut Lua,
    r: &mut Frame,
    name: Opcode,
    a: usize,
    b: usize,
    c: usize,
) -> Result<Option<Step>> {
    let (callee, end) = begin_call(vm, r, a, b)?;
    // An open scalar spill lies above every fixed register. A pure select
    // needs only its count or a borrowed suffix; leave the registers and
    // remaining spill visible to hooks.
    if name == Opcode::Call && b == 0 && vm.is_select(&callee) {
        if let Some(values) = r.select_open(vm, a, end)? {
            r.clip_spill(end);
            r.store_owned(a, c, values)?;
            r.refresh(vm);
            return Ok(None);
        }
    }
    let argv = r.transfer_range(a + 1, end, false)?;
    // CALL sets the stack top.
    r.clip_spill(end);
    if !vm.untouched(&callee, &argv) {
        r.clear_dead(end);
    }
    if name == Opcode::Tailcall {
        if !r.closers_empty() {
            return Err(vm.pending_tail_close());
        }
        if vm.tail_keeps_caller(&callee) {
            // A matching trailer already returns this exact result window.
            // Only an interrupted native call may execute any other trailer.
            r.suspension.waiting = Some(if r.tail_returns(a)? {
                Destination::Results(a, 0)
            } else {
                Destination::NativeTail(a)
            });
            return Ok(Some(Step::Call(callee, argv, None)));
        }
        // Drop this frame before the shared dispatcher enters its
        // successor. Captured registers retain their slots.
        return Ok(Some(Step::End(ByteExit::TailCall(callee, argv))));
    }
    r.suspension.waiting = Some(Destination::Results(a, c));
    Ok(Some(Step::Call(callee, argv, None)))
}

// RETURN. With pending close methods the frame stays and only records the
// result window; Ok(None) then runs them.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires a <= 255, b <= 255,
    ensures return_post(*old(vm), *final(vm), *old(r), *final(r), a, b, out),
        out is Ok ==> kept(*old(r), *final(r)),
))]
#[inline(always)]
pub(crate) fn return_values(
    vm: &mut Lua,
    r: &mut Frame,
    a: usize,
    b: usize,
) -> Result<Option<Step>> {
    let end = r.end(a, b)?;
    if r.closers_empty() {
        let values = r.transfer_range(a, end, true)?;
        return Ok(Some(Step::End(ByteExit::Return(values))));
    }
    let count = r.pending(a, end)?;
    // luaF_close closes upvalues before running the first handler.
    r.detach_captured()?;
    vm.start_return(r, count)?;
    Ok(None)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires ins_ok(ins),
    ensures vararg_post(*old(vm), *final(vm), *old(r), *final(r), ins, out),
        out is Ok ==> kept(*old(r), *final(r)),
))]
#[inline(always)]
pub(crate) fn vararg(vm: &mut Lua, r: &mut Frame, ins: Instruction) -> Result<()> {
    let (a, b, c) = (ins.a(), ins.b(), ins.c());
    if !ins.k() {
        if !r.variadic() {
            return Err(vm.missing_varargs());
        }
        r.store_varargs(a, c)?;
    } else {
        let table = r.read(b)?;
        let values = match vm.expand_varargs(table, c.checked_sub(1), r.size()) {
            Ok(values) => values,
            Err(err) => return Err(vm.instruction_error(r, err)),
        };
        r.store_owned(a, c, values)?;
    }
    if c == 0 {
        r.refresh(vm);
    }
    Ok(())
}

// A named vararg table takes over the extra arguments.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures prep_post(*old(vm), *final(vm), *old(r), *final(r), out),
        out is Ok ==> kept(*old(r), *final(r)),
))]
#[inline(always)]
pub(crate) fn vararg_prep(vm: &mut Lua, r: &mut Frame) -> Result<()> {
    if r.vatab() {
        let value = match vm.hook_vararg() {
            Some(value) => value,
            None => vm.pack_varargs(r)?,
        };
        r.write(r.fixed(), value)?;
        // Drop the original list only after packing succeeds.
        r.drop_varargs();
    }
    Ok(())
}
