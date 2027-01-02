//! Checked register execution for Lua 5.5 binary chunks.
#[path = "register_loop.rs"]
pub(crate) mod register_loop;

use super::locals::{extra_field, shared_extra, with_extra};
pub(crate) use super::meta::{AssignmentKey, Operation, integer_operand, numeric_primitive};
use super::{Key, Lua, Rc, RefCell, Result, Slot, Value, Values, at, table_id};
use crate::cells::Detach;
use crate::chunk::{Constant, Proto};
use crate::kernels::binary_fallback::arithmetic_helper_operation;
use crate::kernels::closing::{close_register_in_order, pop_close_register, push_close_register};
use crate::kernels::concat::concat_window;
use crate::kernels::constructor::list_key;
use crate::kernels::continuation::error_argument;
use crate::kernels::debug_indices::name_index_operand;
use crate::kernels::detach_listed::detach_listed;
use crate::kernels::dispatch::{
    ArithmeticRhs, call, close_call, concat_step, dispatch_word, execute, retry_arithmetic,
    return_values, set_list, vararg, vararg_prep,
};
use crate::kernels::fallback::arithmetic_operands;
use crate::kernels::fetch::fetch_word;
use crate::kernels::flow::{
    fetch_arithmetic, fetch_extra, jump_pc, native_tail_return, paired_jump,
};
use crate::kernels::live_close::rebind_closers;
#[cfg(kani)]
use crate::kernels::open_results::{adopt_prefix, return_len};
use crate::kernels::operands::{result_end, split_range};
pub(crate) use crate::kernels::pending::CloseAction;
use crate::kernels::pending::{advance_close, commit_return, pending_count};
use crate::kernels::register::primitive_integer;
use crate::kernels::stack::{self, Spill, clear_from};
use crate::kernels::stack_limit::{ERROR_STACK, MAX_STACK, stack_fits};
use crate::kernels::upvalues::bind_slots;
use crate::kernels::vararg_entry::bind_arguments;
use crate::kernels::writer::blame_register;
use crate::opcode::{Instruction, Opcode};

pub(crate) enum ByteExit {
    Return(Values),
    TailCall(Value, Values),
}

#[derive(Default)]
pub(crate) struct CloseStack {
    registers: Vec<usize>,
    values: Vec<Slot>,
}

pub(crate) type PendingClose = Option<(usize, Option<usize>)>;

pub(crate) fn live_result(cell: &Slot) -> Value {
    cell.borrow().clone()
}

// Clear the detached cell as the recovery stack transfers its target to
// the close call. A root registered for that cell may outlive the call.
pub(crate) fn take_close_target(cell: Slot) -> Value {
    cell.replace(Value::Nil)
}

impl CloseStack {
    fn add(&mut self, vm: &Lua, reg: usize, cell: &Slot, value: &Value, name: &str) -> Result<()> {
        if !close_register_in_order(&self.registers, reg) {
            return Err("out of order to-be-closed register".into());
        }
        if vm.needs_close(name, value)? {
            push_close_register(&mut self.registers, &mut self.values, reg, cell.clone());
        }
        Ok(())
    }

    pub(crate) fn pop_from(&mut self, reg: usize) -> Option<Slot> {
        pop_close_register(&mut self.registers, &mut self.values, reg)
    }
}

#[derive(Clone)]
pub(super) struct ByteFn {
    pub(super) origin: crate::codegen::Origin,
    pub(super) proto: Proto,
    pub(super) upvalues: Vec<Slot>,
}

impl ByteFn {
    // A label above the short limit is the first saved name. Every
    // reader of the prototype must share that one string.
    pub(super) fn long_source(&self) -> Option<&Rc<Vec<u8>>> {
        let source = self.proto.source.as_ref()?;
        let owner = self.origin.names.first()?;
        (source.len() > crate::chunk::MAX_SHORT_STRING && owner.as_ref() == source).then_some(owner)
    }

    pub(super) fn dump(&self, strip: bool) -> Result<Vec<u8>> {
        crate::chunk::dump_live(&self.proto, strip)
    }

    #[cfg(test)]
    pub(super) fn loaded(proto: Proto, env: Value) -> Self {
        Self::with_names(proto, env, &crate::chunk::NameOwners::new())
    }

    pub(super) fn with_names(proto: Proto, env: Value, names: &crate::chunk::NameOwners) -> Self {
        let origin = crate::codegen::Origin::decoded(&proto, names);
        Self::with_origin(proto, env, origin)
    }

    pub(super) fn with_origin(proto: Proto, env: Value, origin: crate::codegen::Origin) -> Self {
        let upvalues = (0..proto.upvalues.len())
            .map(|i| slot(if i == 0 { env.clone() } else { Value::Nil }))
            .collect();
        Self {
            origin,
            proto,
            upvalues,
        }
    }
}

fn slot(v: Value) -> Slot {
    Rc::new(RefCell::new(v))
}

pub(crate) enum Destination {
    Results(usize, usize),
    NativeTail(usize),
    Register(usize),
    Test(bool),
    Discard,
}

// The name of a metamethod or iterator call.
pub(crate) type CallName = Option<(&'static str, &'static str)>;

pub(crate) enum Step {
    HookYield,
    Call(Value, Values, Option<(&'static str, &'static str)>),
    End(ByteExit),
}

pub(crate) enum Pause {
    Instruction,
    Arithmetic(Instruction, usize),
}

// A hook runs before its instruction. A paired arithmetic helper has
// already consumed its first opcode and must retain the result slot.
// A hook yield first consumes the discarded call results, then resumes
// the paused instruction without fetching its opcode again.
#[derive(Default)]
pub(crate) struct Suspension {
    pub(crate) waiting: Option<Destination>,
    paused_hook: Option<Pause>,
}

impl Suspension {
    pub(crate) fn pause_hook(&mut self, point: Pause) -> Step {
        self.paused_hook = Some(point);
        self.waiting = Some(Destination::Discard);
        Step::HookYield
    }

    pub(crate) fn take_destination(&mut self) -> Result<Destination> {
        self.waiting
            .take()
            .ok_or_else(|| "no suspended call".into())
    }
}

/// A frame owns every value needed to continue after a CALL, including
/// open results, captured registers and pending scope-exit handlers.
pub(crate) struct Frame {
    function: Rc<ByteFn>,
    pub(super) owner: Option<usize>,
    #[cfg(feature = "c-host")]
    // Last committed API top, even while the peer borrows its stack.
    pub(super) exposed_error: Option<std::cell::Cell<usize>>,
    varargs: Option<super::locals::Extra>,
    pub(crate) suspension: Suspension,
    pub(crate) native_dispatch: bool,
    concat: Option<(u16, u16)>,
    closers: CloseStack,
    // A yielding __close may suspend either CLOSE or RETURN. The latter
    // keeps the original result count across all handler calls. The
    // final values are read back from the detached live registers.
    pub(crate) closing: PendingClose,
    mark: Option<super::gc::Mark>,
    regs: Rc<Vec<Slot>>,
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) inactive: Option<super::host_windows::Window>,
    pub(crate) pc: usize,
    // Physical Lua stack coordinates, even though Lunox owns registers per frame.
    function_slot: u32,
    register_base: u32,
    top: Option<usize>,
    // Values past maxstacksize cannot be operands of a regular instruction.
    // Plain scalars here need neither a GC root nor a separately shared slot.
    spill: Spill,
    // CALL clears everything above its arguments. Retain the logical
    // extent for debug hooks without rewriting an already-cleared tail.
    spill_extent: usize,
}

#[cfg(kani)]
#[path = "bytevm_proofs.rs"]
mod verification;

impl Detach for Frame {
    #[inline]
    fn width(&self) -> usize {
        self.regs.len()
    }

    #[inline(always)]
    fn detach(&mut self, n: usize) {
        self.regs.detach(n);
    }
}

impl Frame {
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) fn save_return_window(&self, vm: &mut Lua) {
        if self.function.proto.flags & 3 == 0
            && let Some(owner) = self.owner
        {
            vm.save_return_window(owner, &self.regs);
        }
    }

    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) fn reveal_inactive(&mut self) {
        if let Some(window) = self.inactive.take() {
            window.reveal(&self.regs);
        }
    }

    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) fn restore_caller(&self, owner: usize, caller: &super::locals::Locals) {
        let proto = &self.function.proto;
        let hidden = proto.flags & 1 != 0;
        let fixed = if hidden {
            usize::from(proto.num_params)
        } else {
            0
        };
        with_extra(self.varargs.as_ref(), |extra| {
            let extra = if hidden { extra } else { &[] };
            let window = std::iter::repeat_n(Value::Nil, fixed)
                .chain(extra.iter().cloned())
                .chain(hidden.then_some(Value::Function(owner)))
                .chain(self.regs.iter().map(|cell| cell.borrow().clone()));
            caller.restore_call_window(owner, window);
        });
    }

    #[cfg(feature = "c-host")]
    fn operand_label(&self) -> Option<String> {
        let pc = self.pc.checked_sub(1)?;
        let proto = &self.function.proto;
        let ins = Instruction(*proto.code.get(pc)?);
        let op = ins.opcode().ok()?;
        let reg = match op {
            Opcode::Mmbin => {
                if matches!(self.read(ins.a()).ok()?, Value::Int(_) | Value::Float(_)) {
                    ins.b()
                } else {
                    ins.a()
                }
            }
            Opcode::Mmbini
            | Opcode::Mmbink
            | Opcode::Settable
            | Opcode::Seti
            | Opcode::Setfield
            | Opcode::Call
            | Opcode::Tailcall => ins.a(),
            Opcode::Gettable
            | Opcode::Geti
            | Opcode::Getfield
            | Opcode::SelfOp
            | Opcode::Unm
            | Opcode::Bnot
            | Opcode::Len => ins.b(),
            Opcode::Concat if ins.b() == 2 => {
                if matches!(
                    self.read(ins.a()).ok()?,
                    Value::Int(_) | Value::Float(_) | Value::Bytes(_)
                ) {
                    ins.a() + 1
                } else {
                    ins.a()
                }
            }
            _ => return None,
        };
        let (key, kind) = super::symbols::register(proto, pc, reg)?;
        Some(format!(" ({kind} '{}')", String::from_utf8_lossy(key)))
    }

    // A failing instruction leaves the active registers below the error
    // object. luaG_typeerror can also leave the operand description on
    // that stack. Recover it only for an actual fault in this Lua frame.
    #[cfg(feature = "c-host")]
    pub(super) fn host_error_slots(
        &mut self,
        debug: &mut super::debug::DebugState,
        message: &mut String,
    ) -> Option<(Values, Option<Value>)> {
        if debug.stack.last()? != &Value::Function(self.owner?) {
            return None;
        }
        let pc = self.pc.checked_sub(1)?;
        let slots = stack::failed_register_values(&self.regs);
        let label = self.operand_label().and_then(|label| {
            if message.ends_with(" value") {
                message.push_str(&label);
            }
            message.ends_with(&label).then(|| super::bytes(&label))
        });
        if let Some(locals) = debug.locals.last_mut() {
            locals.registers(
                &self.function,
                pc,
                &self.regs,
                self.varargs.as_ref(),
                self.regs.len(),
            );
        }
        self.exposed_error = Some(std::cell::Cell::new(self.regs.len()));
        Some((slots, label))
    }

    #[cfg(feature = "c-host")]
    pub(super) fn host_local(&self, index: usize) -> (Vec<u8>, Option<Slot>) {
        let pc = self.pc.saturating_sub(1) as u32;
        let label = self
            .function
            .proto
            .debug
            .active_locals(pc)
            .nth(index)
            .and_then(|local| local.name.as_deref())
            .unwrap_or(b"(temporary)");
        (label.to_vec(), self.regs.get(index).cloned())
    }

    #[cfg(feature = "c-host")]
    pub(super) fn load_error_slots(&self, slots: &mut [Value]) -> Values {
        // A closure on another thread may have changed an open upvalue.
        let count = self.regs.len().min(slots.len());
        for (cell, value) in self.regs.iter().zip(&mut slots[..count]) {
            *value = cell.borrow().clone();
        }
        slots[..count].to_vec()
    }

    #[cfg(feature = "c-host")]
    pub(super) fn sync_error_slots(&self, slots: &mut [Value], loaded: &[Value]) {
        if let Some(top) = &self.exposed_error {
            top.set(slots.len());
        }
        // A call or setupvalue on the failed thread itself can update
        // an open cell while the API prefix still holds its old image.
        // Import new or edited slots and leave untouched aliases live.
        for (i, (cell, value)) in self.regs.iter().zip(slots).enumerate() {
            let next = std::mem::replace(value, Value::Nil);
            if loaded
                .get(i)
                .is_none_or(|old| !super::host_api::unchanged(old, &next))
            {
                cell.replace(next);
            }
        }
    }

    #[cfg(feature = "c-host")]
    pub(super) fn clear_error_tail(&self) {
        // lua_settop can leave open upvalues above top until the next
        // atomic traversal. Clear the actual cells shared by closures.
        if let Some(top) = &self.exposed_error {
            for cell in self.regs.iter().skip(top.get()) {
                cell.replace(Value::Nil);
            }
        }
    }

    // Non-yieldable heap recursion shares a single active debug slot.
    // Reconstruct the same register view as CALL for a failed caller.
    pub(super) fn failed_locals(&self, pc: usize) -> super::locals::Locals {
        let mut locals = super::locals::Locals::default();
        self.publish_locals(pc, &mut locals);
        locals
    }

    pub(super) fn publish_locals(&self, pc: usize, locals: &mut super::locals::Locals) {
        let limit = self
            .function
            .proto
            .code
            .get(pc)
            .copied()
            .map(Instruction)
            .filter(|ins| matches!(ins.opcode(), Ok(Opcode::Call | Opcode::Tailcall)))
            .map_or(self.regs.len(), Instruction::a);
        locals.registers(&self.function, pc, &self.regs, self.varargs.as_ref(), limit);
    }

    pub(super) fn last_instruction(&self) -> Option<(Rc<ByteFn>, usize)> {
        Some((self.function.clone(), self.pc.checked_sub(1)?))
    }

    #[cfg(any(test, kani))]
    pub(super) fn new(function: Rc<ByteFn>, args: Values) -> Result<Self> {
        Self::new_at(function, args, (0, 1))
    }

    pub(super) fn new_at(function: Rc<ByteFn>, args: Values, slots: (u32, u32)) -> Result<Self> {
        let fixed = usize::from(function.proto.num_params);
        let size = usize::from(function.proto.max_stack);
        if fixed > size {
            return Err("function arguments exceed frame".into());
        }
        let mut regs = Vec::with_capacity(size);
        let variadic = function.proto.flags & 3 != 0;
        let extra = bind_arguments(args, fixed, variadic, &mut regs, slot);
        regs.resize_with(size, || slot(Value::Nil));
        Ok(Self {
            function,
            owner: None,
            #[cfg(feature = "c-host")]
            exposed_error: None,
            // The prototype flags distinguish an empty list from a fixed
            // frame, even when no mutable vararg cells need to be shared.
            varargs: shared_extra(extra),
            suspension: Suspension::default(),
            native_dispatch: false,
            concat: None,
            closers: CloseStack::default(),
            closing: None,
            mark: None,
            regs: Rc::new(regs),
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            inactive: None,
            pc: 0,
            function_slot: slots.0,
            register_base: slots.1,
            top: None,
            spill: Spill::default(),
            spill_extent: 0,
        })
    }

    // The mark lives only for a single activation. A coroutine that resumes
    // in a new dynamic context must push a fresh set of roots.
    pub(super) fn activate(&mut self, vm: &mut Lua) {
        self.mark = None;
        self.refresh(vm);
    }

    // An owner traces the live closure and its current upvalues.
    // Tracing its original snapshot too would retain detached values
    // after upvaluejoin, including while the frame is suspended.
    fn direct_captures(&self) -> &[Slot] {
        if self.owner.is_some() {
            &[]
        } else {
            &self.function.upvalues
        }
    }

    pub(crate) fn refresh(&mut self, vm: &mut Lua) {
        self.mark = Some(
            vm.roots
                .frame(self.mark, &self.regs, self.direct_captures()),
        );
        if let Some(id) = self.owner {
            vm.roots.value(&Value::Function(id));
        }
        if let Some(extra) = &self.varargs {
            vm.roots.extra(extra);
        }
        for cell in &self.closers.values {
            vm.roots.slot(cell);
        }
    }

    pub(super) fn trace(&self, visit: &mut impl FnMut(&Value)) {
        // A new field must be classified before this pattern compiles again.
        let Self {
            // Upvalues are read by direct_captures or by the owner's scan.
            // Constants hold no arena object.
            function: _,
            owner: _,
            #[cfg(feature = "c-host")]
                exposed_error: _,
            varargs: _,
            // Register indices and pause points only.
            suspension: _,
            native_dispatch: _,
            concat: _,
            closers:
                CloseStack {
                    registers: _,
                    values: _,
                },
            closing: _,
            mark: _,
            regs: _,
            // Inactive slots are roots only after the failed frame exposes them.
            #[cfg(all(feature = "c-host", target_os = "linux"))]
                inactive: _,
            pc: _,
            function_slot: _,
            register_base: _,
            top: _,
            // Scalars only.
            spill: _,
            spill_extent: _,
        } = self;
        if let Some(id) = self.owner {
            visit(&Value::Function(id));
        }
        for cell in self.regs.iter().chain(self.direct_captures()) {
            visit(&cell.borrow());
        }
        if let Some(extra) = &self.varargs {
            extra.borrow().iter().for_each(&mut *visit);
        }
        for cell in &self.closers.values {
            visit(&cell.borrow());
        }
    }

    // CALL moves its temporary operands into the Lua callee. Its
    // caller exposes only registers below A to the debugger. Preserve
    // cells with any other owner, including a captured register.
    pub(super) fn release_arguments(&self, vm: &Lua, target: &Value, args: &[Value]) -> bool {
        match target {
            Value::Function(_)
            | Value::Native(
                "string.gsub" | "string.format" | "print" | "tostring" | "pairs" | "ipairsaux"
                | "math.min" | "math.max" | "table.concat",
            ) => {}
            Value::Native(name @ ("pcall" | "xpcall")) if Lua::valid_protection(name, args) => {}
            Value::Native("coroutine.resume") if matches!(args.first(), Some(Value::Thread(_))) => {
            }
            _ => return false,
        }
        let (Some(mark), Some(Destination::Results(a, _) | Destination::NativeTail(a))) =
            (self.mark, &self.suspension.waiting)
        else {
            return false;
        };
        let mut moved = false;
        let first = *a + 1;
        for (i, cell) in self.regs.iter().enumerate().skip(first).take(args.len()) {
            let retire = match &*cell.borrow() {
                Value::Table(_) | Value::Function(_) | Value::Thread(_) | Value::Userdata(_) => {
                    true
                }
                // These callbacks move strings into editable native cells.
                // An overwritten string must disappear from the frame census.
                Value::Bytes(_) => {
                    matches!(
                        target,
                        Value::Native("pairs" | "ipairsaux" | "math.min" | "math.max")
                    ) && vm.standalone_library_callbacks()
                }
                _ => false,
            };
            if !retire || !vm.roots.temporary(mark, i, cell) {
                continue;
            }
            // Calls without transferable arguments skip the function
            // lookup and instruction decode. Validate before the first write.
            if !moved && !self.direct_lua_call(vm, *a, target) {
                return false;
            }
            cell.replace(Value::Nil);
            moved = true;
        }
        moved
    }

    fn direct_lua_call(&self, vm: &Lua, a: usize, target: &Value) -> bool {
        let eligible = match target {
            Value::Function(id) => {
                vm.byte_functions.contains_key(id) || vm.threads.wrapper(*id).is_some()
            }
            Value::Native(
                "pcall" | "xpcall" | "coroutine.resume" | "string.gsub" | "string.format" | "print"
                | "tostring" | "pairs" | "ipairsaux" | "math.min" | "math.max" | "table.concat",
            ) => true,
            _ => false,
        };
        #[cfg(feature = "c-host")]
        let eligible = eligible || matches!(target, Value::Function(id) if vm.is_host_wrapper(*id));
        eligible
            && self
                .regs
                .get(a)
                .is_some_and(|cell| &*cell.borrow() == target)
            && self
                .pc
                .checked_sub(1)
                .and_then(|pc| self.function.proto.code.get(pc))
                .is_some_and(|word| {
                    let ins = Instruction(*word);
                    // A native TAILCALL can suspend only when its open
                    // trailing RETURN receives the results at this A.
                    ins.a() == a
                        && match ins.opcode() {
                            Ok(Opcode::Call) => true,
                            Ok(Opcode::Tailcall) => {
                                native_tail_return(&self.function.proto.code, self.pc, a)
                                    == Ok(true)
                            }
                            _ => false,
                        }
                })
    }

    // lua_error transfers the thrown object out of the argument slot.
    // A suspended CALL must not keep a second reference after the message
    // handler has replaced its parameter. A tail transfer may have removed
    // the frame that actually called error, so check the callee as well.
    pub(super) fn release_error_argument(&self) {
        let Some(&word) = self
            .pc
            .checked_sub(1)
            .and_then(|pc| self.function.proto.code.get(pc))
        else {
            return;
        };
        let ins = Instruction(word);
        if matches!(ins.opcode(), Ok(Opcode::Call | Opcode::Tailcall))
            && let Some(arg) =
                error_argument(&self.suspension.waiting, ins.a(), ins.b(), self.regs.len())
            && matches!(*self.regs[arg - 1].borrow(), Value::Native("error"))
        {
            self.regs[arg].replace(Value::Nil);
        }
    }

    pub(crate) fn normal_close(&self) -> bool {
        self.closing.is_some()
    }

    pub(super) fn paused_hook(&self) -> bool {
        self.suspension.paused_hook.is_some()
    }

    #[cfg(test)]
    pub(super) fn accept(&mut self, results: Values) -> Result<()> {
        crate::kernels::continuation::accept_return(self, results)
    }

    // A protected failure or coroutine reset closes all open upvalues
    // across the affected frames before invoking any method. A closer
    // that yields may revisit these frames, so detach each marker once.
    pub(super) fn detach_failed_closers(&mut self) -> bool {
        let mut changed = false;
        for (&reg, marker) in self.closers.registers.iter().zip(&mut self.closers.values) {
            if self
                .regs
                .get(reg)
                .is_some_and(|cell| Rc::ptr_eq(cell, marker))
            {
                let value = marker.borrow().clone();
                *marker = slot(value);
                changed = true;
            }
        }
        changed
    }

    pub(crate) fn next_closer(&mut self) -> Option<Value> {
        self.closers.pop_from(0).map(|cell| cell.borrow().clone())
    }

    pub(super) fn close<T>(&mut self, vm: &mut Lua, outcome: Result<T>) -> Result<T> {
        let result = if self.closers.values.is_empty() {
            outcome
        } else {
            vm.unwind(std::mem::take(&mut self.closers.values), outcome)
        };
        if let Some(mark) = self.mark {
            vm.roots.restore(mark);
        }
        result
    }

    fn fetch(&mut self) -> Result<Instruction> {
        fetch_word(&self.function.proto.code, &mut self.pc)
            .ok_or_else(|| "missing instruction".into())
    }

    pub(crate) fn extra(&mut self) -> Result<usize> {
        fetch_extra(&self.function.proto.code, &mut self.pc)
    }

    // Lua executes the jump paired with a test in the same dispatch,
    // including when resuming a comparison metamethod. It has no hook event.
    pub(crate) fn next_jump(&mut self) -> Result<()> {
        paired_jump(&self.function.proto.code, &mut self.pc)
    }

    pub(crate) fn jump(&mut self, offset: i64) -> Result<()> {
        jump_pc(&mut self.pc, self.function.proto.code.len(), offset)
    }

    #[inline(always)]
    pub(crate) fn helper(&mut self) -> Result<Instruction> {
        fetch_arithmetic(&self.function.proto.code, &mut self.pc)
    }

    pub(crate) fn size(&self) -> usize {
        usize::from(self.function.proto.max_stack)
    }

    #[inline]
    pub(super) fn function_slot(&self) -> usize {
        self.function_slot as usize
    }

    #[inline]
    pub(crate) fn register_base(&self) -> usize {
        self.register_base as usize
    }

    #[inline]
    pub(super) fn call_slot(&self) -> usize {
        self.register_base()
            + match self.suspension.waiting {
                Some(Destination::Results(a, _) | Destination::NativeTail(a)) => a,
                _ => self.size(),
            }
    }

    pub(super) fn tail_slot(&self, target: &Value) -> usize {
        if matches!(target, Value::Native(_)) {
            self.register_base() + Instruction(self.function.proto.code[self.pc - 1]).a()
        } else {
            self.function_slot()
        }
    }

    fn reg(&self, n: usize) -> Result<&Slot> {
        self.regs.get(n).ok_or_else(|| "invalid register".into())
    }

    pub(crate) fn read(&self, n: usize) -> Result<Value> {
        Ok(self.reg(n)?.borrow().clone())
    }

    #[inline]
    pub(crate) fn write(&self, n: usize, v: Value) -> Result<()> {
        self.write_register(n, v)
    }

    #[inline(always)]
    pub(crate) fn move_register(&self, to: usize, from: usize) -> Result<()> {
        let value = self.reg(from)?.borrow().clone();
        self.write_register(to, value)
    }

    #[inline(always)]
    fn write_register(&self, n: usize, v: Value) -> Result<()> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if let Some(window) = &self.inactive {
            window.overwrite(n, 1);
        }
        self.reg(n)?.replace(v);
        Ok(())
    }

    #[inline(always)]
    pub(crate) fn arithmetic_value(
        &self,
        name: Opcode,
        left: usize,
        right: ArithmeticRhs,
    ) -> Option<Value> {
        let lhs = self.regs.get(left)?.borrow();
        let rhs = match right {
            ArithmeticRhs::Register(n) => {
                return primitive_math(name, &lhs, &self.regs.get(n)?.borrow());
            }
            ArithmeticRhs::Constant(n) => match self.function.proto.constants.get(n)? {
                Constant::Int(n) => Value::Int(*n),
                Constant::Float(n) => Value::Float(*n),
                _ => return None,
            },
            ArithmeticRhs::Immediate(n) => Value::Int(n),
        };
        primitive_math(name, &lhs, &rhs)
    }

    pub(crate) fn constant(&self, n: usize) -> Result<Value> {
        Ok(
            match self
                .function
                .proto
                .constants
                .get(n)
                .ok_or("invalid constant index")?
            {
                Constant::Nil => Value::Nil,
                Constant::Bool(b) => Value::Bool(*b),
                Constant::Int(i) => Value::Int(*i),
                Constant::Float(f) => Value::Float(*f),
                Constant::Bytes(s) => Value::Bytes(s.clone()),
            },
        )
    }

    pub(crate) fn range(&self, begin: usize, end: usize) -> Result<Values> {
        Ok(stack::range(&self.regs, &self.spill, begin, end)?)
    }

    pub(crate) fn transfer_range(
        &mut self,
        begin: usize,
        end: usize,
        returning: bool,
    ) -> Result<Values> {
        let (regs, spill, extent) = (&self.regs, &mut self.spill, &mut self.spill_extent);
        Ok(stack::transfer_range(
            regs, spill, extent, begin, end, returning,
        )?)
    }

    // Debug hooks can read and replace even temporary values. Materialize
    // before exposing the frame, or if a later open list needs GC roots.
    fn materialize_spill(&mut self) {
        stack::materialize(&mut self.regs, &mut self.spill, &mut self.spill_extent);
    }

    pub(crate) fn clip_spill(&mut self, end: usize) {
        self.spill.truncate(split_range(end, self.regs.len()).1);
    }

    pub(crate) fn clear_dead(&mut self, from: usize) {
        clear_from(&mut self.regs, from);
    }

    // The count or suffix of an open scalar spill, for a select that needs
    // no argument list.
    pub(crate) fn select_open(&mut self, vm: &Lua, a: usize, end: usize) -> Result<Option<Values>> {
        let width = self.regs.len();
        if a + 1 >= width || end <= width {
            return Ok(None);
        }
        let index = self.read(a + 1)?;
        Ok(stack::select_open(
            &mut self.spill,
            vm,
            &index,
            end - a - 2,
            end - width,
        ))
    }

    pub(crate) fn closers_empty(&self) -> bool {
        self.closers.values.is_empty()
    }

    pub(crate) fn pending(&self, begin: usize, end: usize) -> Result<usize> {
        pending_count(begin, end, self.regs.len(), self.spill.len())
            .ok_or_else(|| "invalid return registers".into())
    }

    // Only registers captured by direct children need a new cell. Aliases
    // in the closures keep the old one.
    pub(crate) fn detach_captured(&mut self) -> Result<()> {
        for child in &self.function.proto.protos {
            detach_listed(&mut self.regs, &child.upvalues).ok_or("invalid captured register")?;
        }
        Ok(())
    }

    pub(crate) fn tail_returns(&self, a: usize) -> Result<bool> {
        native_tail_return(&self.function.proto.code, self.pc, a)
    }

    pub(crate) fn variadic(&self) -> bool {
        self.function.proto.flags & 1 != 0
    }

    pub(crate) fn vatab(&self) -> bool {
        const PF_VATAB: u8 = 2;
        self.function.proto.flags & PF_VATAB != 0
    }

    pub(crate) fn fixed(&self) -> usize {
        usize::from(self.function.proto.num_params)
    }

    pub(crate) fn drop_varargs(&mut self) {
        // Clearing the list also drops it from the active root snapshot.
        if let Some(args) = self.varargs.take() {
            *args.borrow_mut() = Vec::new();
        }
    }

    pub(crate) fn store_varargs(&mut self, a: usize, c: usize) -> Result<()> {
        let extra = self.varargs.clone();
        with_extra(extra.as_ref(), |args| self.store_results(a, c, args))
    }

    pub(crate) fn save_concat(&mut self, start: usize, end: usize) -> Result<()> {
        self.concat = Some(concat_window(start, end).ok_or("invalid concat window")?);
        Ok(())
    }

    pub(crate) fn end(&mut self, start: usize, count: usize) -> Result<usize> {
        result_end(&mut self.top, start, count).ok_or_else(|| "missing open result list".into())
    }

    pub(crate) fn store_owned(&mut self, start: usize, count: usize, vals: Values) -> Result<()> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if let Some(window) = &self.inactive {
            window.overwrite(start, count.checked_sub(1).unwrap_or(vals.len()));
        }
        Ok(stack::store_owned(
            &mut self.regs,
            &mut self.spill,
            &mut self.spill_extent,
            &mut self.top,
            start,
            count,
            vals,
        )?)
    }

    pub(crate) fn store_results(
        &mut self,
        start: usize,
        count: usize,
        vals: &[Value],
    ) -> Result<()> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if let Some(window) = &self.inactive {
            window.overwrite(start, count.checked_sub(1).unwrap_or(vals.len()));
        }
        Ok(stack::store_results(
            &mut self.regs,
            &mut self.spill,
            &mut self.spill_extent,
            &mut self.top,
            start,
            count,
            vals,
        )?)
    }
}

pub(crate) fn whole_float(n: i64) -> Value {
    Value::Float(n as f64)
}

// Primitive +, -, * and / never consult metatables for two numbers.
// Preserve wrapping integer arithmetic; division always produces a float.
#[inline(always)]
pub(crate) fn primitive_math(op: Opcode, lhs: &Value, rhs: &Value) -> Option<Value> {
    if matches!(op, Opcode::Div | Opcode::Divk) {
        return crate::ops::binary64(
            "/",
            crate::stdlib::promote_number(lhs)?,
            crate::stdlib::promote_number(rhs)?,
            <f64 as std::ops::Mul>::mul,
        )
        .map(Value::Float);
    }
    primitive_math_with_mul(op, lhs, rhs, <f64 as std::ops::Mul>::mul)
}

// Keep the multiplication primitive separate so the verifier can check
// the VM's operand and result transport for an arbitrary binary64 product.
#[inline]
fn primitive_math_with_mul(
    op: Opcode,
    lhs: &Value,
    rhs: &Value,
    multiply: impl FnOnce(f64, f64) -> f64,
) -> Option<Value> {
    use Opcode::{Add, Addi, Addk, Mul, Mulk, Sub, Subk};
    use Value::{Float, Int};
    if let (Int(x), Int(y)) = (lhs, rhs) {
        return primitive_integer(op, *x, *y).map(Int);
    }
    let x = crate::stdlib::promote_number(lhs)?;
    let y = crate::stdlib::promote_number(rhs)?;
    let operator = match op {
        Add | Addi | Addk => "+",
        Sub | Subk => "-",
        Mul | Mulk => "*",
        _ => return None,
    };
    crate::ops::binary64(operator, x, y, multiply).map(Float)
}

#[inline]
pub(crate) fn arithmetic(op: Opcode) -> Option<&'static str> {
    Some(match op {
        Opcode::Add | Opcode::Addi | Opcode::Addk => "+",
        Opcode::Sub | Opcode::Subk => "-",
        Opcode::Mul | Opcode::Mulk => "*",
        Opcode::Mod | Opcode::Modk => "%",
        Opcode::Pow | Opcode::Powk => "^",
        Opcode::Div | Opcode::Divk => "/",
        Opcode::Idiv | Opcode::Idivk => "//",
        Opcode::Band | Opcode::Bandk => "&",
        Opcode::Bor | Opcode::Bork => "|",
        Opcode::Bxor | Opcode::Bxork => "~",
        Opcode::Shl | Opcode::Shli => "<<",
        Opcode::Shr | Opcode::Shri => ">>",
        _ => return None,
    })
}

impl Lua {
    /// Load a binary chunk and execute its top-level function with no arguments.
    /// Unsupported operations fail explicitly. Set a budget to bound VM steps.
    pub fn run_bytecode(&mut self, data: &[u8]) -> Result<Values> {
        self.run_bytecode_with_args(data, &[])
    }

    pub fn run_bytecode_with_args(&mut self, data: &[u8], args: &[Vec<u8>]) -> Result<Values> {
        self.run_bytecode_values(data, args.iter().cloned().map(Value::bytes).collect())
    }

    // Keep binary loading and validation out of the text entry frame.
    #[inline(never)]
    pub(super) fn run_bytecode_values(&mut self, data: &[u8], args: Values) -> Result<Values> {
        let (proto, names) = crate::chunk::executable(data, None)?;
        crate::validate::validate(&proto)?;
        let function = ByteFn::with_names(proto, Value::Table(0), &names);
        self.run_register_main(function, args)
    }

    pub(super) fn run_register_main(&mut self, function: ByteFn, args: Values) -> Result<Values> {
        let previous_slot = self.debug_state.stack_func;
        let had_trace = self.debug_state.failed.is_some();
        if self.command_diagnostics {
            // Standalone Lua calls the chunk above pmain's arguments and message handler.
            self.debug_state.stack_func = 5;
        }
        let function = Rc::new(function);
        let main = self.alloc_function();
        self.byte_functions.insert(main, function.clone());
        self.debug_state.push(Value::Function(main));
        let result = self
            .run_proto(function, args, Some(main))
            .and_then(|exit| match exit {
                ByteExit::Return(values) => Ok(values),
                ByteExit::TailCall(target, args) => self.call(target, args),
            });
        let result = result.map_err(|err| {
            let error = self.command_error(err);
            if self.command_diagnostics && super::coroutine::is_stack_overflow(&error) {
                let previous = self
                    .debug_state
                    .failed_at
                    .replace(self.debug_state.stack.len());
                let trace = self.traceback(&[super::bytes(&error), Value::Int(0)]);
                self.debug_state.failed_at = previous;
                if let Ok(Value::Bytes(trace)) = trace {
                    return String::from_utf8_lossy(&trace).into_owned();
                }
            }
            error
        });
        if !had_trace {
            self.debug_state.failed = None;
        }
        self.debug_state.stack_func = previous_slot;
        self.debug_state.stack_error_top = None;
        self.debug_state.pop();
        self.collect_after_chunk(result.as_deref().unwrap_or_default());
        self.check_exit()?;
        result
    }

    #[inline]
    pub(super) fn lua_stack_limit(&self) -> usize {
        if self.threads.overflow_handler == Some(self.threads.current) {
            // luaD_checkstack also grows at equality. The emergency stack
            // cannot grow again, so its last slot is not admissible.
            ERROR_STACK - 1
        } else {
            MAX_STACK
        }
    }

    // luaD_precall reserves maxstacksize at the argument top. Hidden varargs
    // copy the function and fixed parameters above the entire original span.
    #[inline]
    pub(super) fn check_call_stack(&mut self, f: &ByteFn, nargs: usize) -> Result<(u32, u32)> {
        let function = self.debug_state.stack_func.max(1);
        let width = usize::from(f.proto.max_stack);
        let hidden = f.proto.flags & 1 != 0;
        let arg_top = function.saturating_add(nargs).saturating_add(1);
        let register_base = if hidden {
            function
                .saturating_add(nargs.max(usize::from(f.proto.num_params)))
                .saturating_add(2)
        } else {
            function + 1
        };
        let top = if hidden { register_base } else { arg_top };
        if !stack_fits(top, width, MAX_STACK) {
            self.check_stack_reserve(top, width, usize::from(hidden))?;
        }
        Ok((function as u32, register_base as u32))
    }

    #[inline]
    fn native_argument_top(&self, nargs: usize) -> usize {
        self.debug_state
            .stack_func
            .max(1)
            .saturating_add(nargs)
            .saturating_add(1)
    }

    pub(super) fn native_results_fit(&self, nargs: usize, results: usize) -> bool {
        stack_fits(
            self.native_argument_top(nargs),
            results,
            self.lua_stack_limit(),
        )
    }

    #[inline]
    pub(super) fn check_native_stack(&mut self, nargs: usize) -> Result<()> {
        let top = self.native_argument_top(nargs);
        // luaD_precallC guarantees LUA_MINSTACK slots beyond the argument top.
        if !stack_fits(top, 20, MAX_STACK) {
            self.check_stack_reserve(top, 20, 0)?;
        }
        Ok(())
    }

    #[cold]
    fn check_stack_reserve(&mut self, top: usize, needed: usize, relocation: usize) -> Result<()> {
        if stack_fits(top, needed, self.lua_stack_limit()) {
            Ok(())
        } else {
            Err(self.stack_limit_error(top - relocation))
        }
    }

    #[cold]
    pub(super) fn stack_limit_error(&mut self, top: usize) -> String {
        if self.threads.overflow_handler == Some(self.threads.current) {
            "error in error handling".into()
        } else {
            self.debug_state.stack_error_top = Some(top);
            if self.command_reader() && self.debug_state.failed.is_none() {
                self.debug_state.failed = Some(Vec::new());
            }
            super::coroutine::STACK_OVERFLOW.into()
        }
    }

    #[inline]
    fn checked_vararg(&mut self, frame: &mut Frame, ins: Instruction) -> Result<()> {
        if ins.c() != 0 {
            return vararg(self, frame, ins);
        }
        let base = frame.register_base();
        if ins.k() {
            // The named-vararg adapter uses the current register base to
            // check space before allocating its open results.
            let caller = std::mem::replace(&mut self.debug_state.stack_func, base);
            let result = vararg(self, frame, ins);
            self.debug_state.stack_func = caller;
            return result;
        }
        let count = with_extra(frame.varargs.as_ref(), |args| args.len());
        if !stack_fits(base + frame.size(), count, self.lua_stack_limit()) {
            let error = self.stack_limit_error(base + frame.size());
            return Err(if super::coroutine::is_stack_overflow(&error) {
                self.instruction_error(frame, error)
            } else {
                error
            });
        }
        vararg(self, frame, ins)
    }

    pub(super) fn run_proto(
        &mut self,
        f: Rc<ByteFn>,
        args: Values,
        owner: Option<usize>,
    ) -> Result<ByteExit> {
        let slots = self.check_call_stack(&f, args.len()).map_err(|err| {
            if super::coroutine::is_stack_overflow(&err) {
                self.caller_location(err)
            } else {
                err
            }
        })?;
        let mut frame = Frame::new_at(f, args, slots)?;
        frame.owner = owner;
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        {
            frame.inactive = self.enter_call_window(owner);
        }
        let rows = self.debug_state.stack.len();
        let result = self.run_frame(&mut frame);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if matches!(result, Ok(ByteExit::Return(_)))
            && self.shares_call_window()
            && let Some(owner) = owner
            && let [.., caller, _] = self.debug_state.locals.as_slice()
        {
            frame.restore_caller(owner, caller);
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if matches!(result, Ok(ByteExit::Return(_))) && self.shares_call_window() {
            frame.save_return_window(self);
        }
        if result.is_err() && self.unrecoverable() {
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            frame.reveal_inactive();
            if self.debug_state.stack.len() == rows {
                // A previous CALL may have published just the argument
                // prefix. Show the live cells of the failing instruction.
                self.debug_state.publish_frame(rows - 1, &frame);
            }
            if self.pending_error.is_some() {
                frame.release_error_argument();
            }
            if let Some(mark) = frame.mark.take() {
                self.roots.restore(mark);
            }
            self.retain_frame(frame);
            return result;
        }
        if let Err(message) = &result
            && frame.normal_close()
        {
            self.failed_normal_close(message);
        }
        frame.close(self, result)
    }

    fn invoke_register(
        &mut self,
        frame: &Frame,
        callee: Value,
        args: Values,
        name: Option<(&'static str, &'static str)>,
    ) -> Result<Values> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if name == Some(("__index", "metamethod"))
            && let Some(peer) = &mut self.peer
        {
            // Calling an index metamethod can write above the fixed
            // caller's registers, where the physical suffix was saved.
            peer.windows
                .discard_pending_api_suffix(self.threads.current);
        }
        let previous = std::mem::replace(&mut self.debug_state.stack_func, frame.call_slot());
        let result = if name.is_some() || !frame.release_arguments(self, &callee, &args) {
            self.invoke_named(callee, args, name)
        } else {
            self.invoke_transferred(callee, args)
        };
        self.debug_state.stack_func = previous;
        result
    }

    pub(super) fn invoke_transferred(&mut self, callee: Value, args: Values) -> Result<Values> {
        // No callback or collection between clearing the caller's
        // private cells and rooting the transfer.
        let caller = self.roots.mark();
        self.roots.value(&callee);
        self.roots.values(&args);
        let result = self.invoke_evaluated(callee, args, None, caller);
        self.roots.restore(caller);
        result
    }

    fn run_frame(&mut self, frame: &mut Frame) -> Result<ByteExit> {
        loop {
            match self.step_frame(frame)? {
                Step::Call(callee, args, name) => {
                    // accept cannot call guest code or collect. The next
                    // step refreshes all frame roots before its first poll.
                    // Keep the ordinary result roots if a close handler
                    // could run during an error while accepting results.
                    let values = if frame.closers.values.is_empty() {
                        self.invoke_register(frame, callee, args, name)?
                    } else {
                        self.roots.park(
                            &frame.closers.values,
                            self.threads.current,
                            self.native_depth,
                        );
                        let result = self.invoke_register(frame, callee, args, name);
                        if let Ok(values) = &result {
                            self.roots.values(values);
                        }
                        self.roots
                            .unpark(&mut frame.closers.values, result.is_err());
                        result?
                    };
                    self.collector.charge_result(&values);
                    if let Some(values) = crate::kernels::continuation::accept_call(frame, values)?
                    {
                        return Ok(ByteExit::Return(values));
                    }
                }
                Step::HookYield => return Err("attempt to yield across a C-call boundary".into()),
                Step::End(exit) => {
                    if let ByteExit::TailCall(target, _) = &exit {
                        self.debug_state.stack_func = frame.tail_slot(target);
                    }
                    return Ok(exit);
                }
            }
        }
    }

    pub(super) fn step_frame(&mut self, r: &mut Frame) -> Result<Step> {
        self.step_frame_inner(r).map_err(|err| {
            if err.starts_with("attempt to ")
                || matches!(
                    err.as_str(),
                    "'__index' chain too long; possible loop"
                        | "'__newindex' chain too long; possible loop"
                )
            {
                self.instruction_error(r, err)
            } else {
                err
            }
        })
    }

    #[cold]
    fn instruction_prefix(&mut self, r: &Frame) -> Option<Vec<u8>> {
        if self.pending_error.is_some() || r.pc == 0 {
            return None;
        }
        self.debug_state.byte_line(r.function.clone(), r.pc - 1);
        // Lua still marks a runtime error when the prototype has no source.
        if r.function.proto.source.is_none() {
            Some(b"?:?: ".to_vec())
        } else {
            self.error_location(0)
        }
    }

    // Zero means the name does not fit Bx. The name is a constant, so it
    // survives stripping.
    #[cold]
    pub(crate) fn global_error(&mut self, r: &Frame, index: usize) -> String {
        let prefix = self.instruction_prefix(r);
        let name = match index
            .checked_sub(1)
            .map(|k| r.function.proto.constants.get(k))
        {
            Some(Some(Constant::Bytes(name))) => String::from_utf8_lossy(name),
            _ => "?".into(),
        };
        self.operand_error(prefix, format!("global '{name}' already defined"), None)
    }

    #[cold]
    pub(crate) fn instruction_error(&mut self, r: &Frame, err: String) -> String {
        let prefix = self.instruction_prefix(r);
        self.operand_error(prefix, err, None)
    }

    // An index type error is returned before running guest code. A
    // handler on the initial receiver means the failing value was reached
    // by redirection, not read from the instruction's register or upvalue.
    fn index_error_names_operand(
        &self,
        r: &Frame,
        err: &str,
        original: impl FnOnce() -> Result<Value>,
    ) -> bool {
        let type_error = err.starts_with(super::meta::INDEX_ERROR_PREFIX);
        let redirected = type_error && {
            let op = Instruction(r.function.proto.code[r.pc - 1]).opcode();
            let event = match op {
                Ok(Opcode::Settabup | Opcode::Settable | Opcode::Seti | Opcode::Setfield) => {
                    "__newindex"
                }
                _ => "__index",
            };
            original().is_ok_and(|value| self.metamethod(&value, event).is_some())
        };
        name_index_operand(type_error, redirected)
    }

    #[cold]
    pub(crate) fn register_error(&mut self, r: &Frame, reg: usize, err: String) -> String {
        if !self.index_error_names_operand(r, &err, || r.read(reg)) {
            return self.instruction_error(r, err);
        }
        let prefix = self.instruction_prefix(r);
        let label = super::symbols::register(&r.function.proto, r.pc - 1, reg);
        self.operand_error(prefix, err, label)
    }

    #[cold]
    pub(crate) fn upvalue_error(&mut self, r: &Frame, index: usize, err: String) -> String {
        if !self.index_error_names_operand(r, &err, || self.upvalue(r, index)) {
            return self.instruction_error(r, err);
        }
        let prefix = self.instruction_prefix(r);
        let name = super::symbols::upvalue(&r.function.proto, index);
        self.operand_error(prefix, err, Some((name, "upvalue")))
    }

    #[cold]
    pub(crate) fn arithmetic_error(
        &mut self,
        r: &Frame,
        helper: Instruction,
        err: String,
    ) -> String {
        let conversion = err == "number has no integer representation";
        if !(conversion || err.starts_with("attempt to perform ") && err.ends_with(" value")) {
            return err;
        }
        // The helper describes the guest expression before any immediate
        // negation, operand exchange or writes made by a count hook.
        let Ok((left, _)) = arithmetic_operands(r, helper) else {
            return err;
        };
        let second = match left {
            Value::Int(_) => true,
            Value::Float(x) => !conversion || crate::stdlib::exact_int(x).is_some(),
            _ => false,
        };
        let registers = helper.opcode() == Ok(Opcode::Mmbin);
        match blame_register(helper.a(), helper.b(), registers, helper.k(), second) {
            Some(reg) => self.register_error(r, reg, err),
            None => self.instruction_error(r, err),
        }
    }

    pub(crate) fn prepare_register_unary(&mut self, op: &str, value: Value) -> Result<Operation> {
        crate::kernels::unary_fallback::register_unary(self, op, value)
    }

    pub(crate) fn unary_rejected(&mut self, err: String, event: &str) -> String {
        if !err.ends_with(" value") {
            return err;
        }
        let suffix = format!(" (metamethod '{event}')");
        if let Some(raw) = self.debug_state.operand_bytes(&err) {
            self.debug_state
                .argument_text([raw.as_ref(), suffix.as_bytes()].concat())
        } else {
            err + &suffix
        }
    }

    pub(crate) fn arithmetic_helper(
        &mut self,
        r: &Frame,
        helper: Instruction,
    ) -> Result<Operation> {
        arithmetic_helper_operation(self, r, helper)
    }

    pub(crate) fn invalid_arithmetic_helper(&self) -> String {
        "invalid binary metamethod".into()
    }

    fn live_upvalues<'a>(&'a self, frame: &'a Frame) -> &'a [Slot] {
        if self.upvalue_ids.joined.is_empty() {
            return &frame.function.upvalues;
        }
        let Some(id) = frame.owner else {
            return &frame.function.upvalues;
        };
        if let Some(cells) = self.upvalue_ids.joined.get(&id) {
            return cells;
        }
        &frame.function.upvalues
    }

    fn live_upvalue<'a>(&'a self, frame: &'a Frame, index: usize) -> Result<&'a Slot> {
        self.live_upvalues(frame)
            .get(index)
            .ok_or_else(|| "invalid upvalue".into())
    }

    pub(crate) fn list_target(&self, value: Value) -> Result<usize> {
        table_id(value)
    }

    #[cold]
    pub(crate) fn table_overflow(&self) -> String {
        "table overflow".into()
    }

    pub(crate) fn list_set(
        &mut self,
        id: usize,
        base: usize,
        i: usize,
        value: Value,
    ) -> Result<()> {
        self.checked_set(id, Key::Int(list_key(base as i64, i)), value)
    }

    pub(crate) fn is_select(&self, callee: &Value) -> bool {
        matches!(callee, Value::Native("select"))
    }

    // A direct setmetatable on a plain table neither reenters Lua nor uses
    // stack slots beyond its two arguments. On return the caller's full
    // register window is live again.
    pub(crate) fn untouched(&self, callee: &Value, argv: &[Value]) -> bool {
        matches!(callee, Value::Native("setmetatable"))
            && !self.debug_state.hook_enabled
            && matches!(argv, [Value::Table(id), Value::Table(_) | Value::Nil]
                if self.table_metatable(*id).is_none())
    }

    #[cold]
    pub(crate) fn missing_close_method() -> String {
        "attempt to call a nil value (metamethod 'close')".into()
    }

    #[cold]
    pub(crate) fn pending_tail_close(&self) -> String {
        "tail call with a pending close".into()
    }

    pub(crate) fn start_return(&mut self, r: &mut Frame, count: usize) -> Result<()> {
        rebind_closers(&r.closers.registers, &mut r.closers.values, &r.regs, 0)
            .ok_or("invalid close register")?;
        r.closing = Some((0, Some(count)));
        r.refresh(self);
        Ok(())
    }

    #[cold]
    pub(crate) fn missing_varargs(&self) -> String {
        "missing varargs".into()
    }

    pub(crate) fn hook_vararg(&mut self) -> Option<Value> {
        self.debug_state.take_hook_vararg()
    }

    pub(crate) fn pack_varargs(&mut self, r: &Frame) -> Result<Value> {
        let args = with_extra(r.varargs.as_ref(), <[Value]>::to_vec);
        Ok(at(&self.table_lib("table.pack", args, None)?, 0))
    }

    pub(crate) fn upvalue(&self, r: &Frame, index: usize) -> Result<Value> {
        Ok(self.live_upvalue(r, index)?.borrow().clone())
    }

    pub(crate) fn set_upvalue(&self, r: &Frame, index: usize, value: Value) -> Result<()> {
        self.live_upvalue(r, index)?.replace(value);
        Ok(())
    }

    // Publish the frame's registers and position for the debugger.
    pub(crate) fn expose(&mut self, r: &Frame, pc: usize, limit: usize) {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self
            .debug_state
            .locals
            .last()
            .is_some_and(|caller| caller.retired_window.is_some())
            && self.shares_call_window()
            && let Some(&word) = r.function.proto.code.get(pc)
        {
            let ins = Instruction(word);
            if ins.opcode() == Ok(Opcode::Call)
                && let Ok(Value::Function(owner)) = r.read(limit)
            {
                let base = limit + 1;
                let nargs = ins
                    .b()
                    .checked_sub(1)
                    .unwrap_or_else(|| r.top.unwrap_or(base).saturating_sub(base));
                self.prepare_call_window(owner, base, nargs, &r.regs);
            }
        }
        if let Some(locals) = self.debug_state.locals.last_mut() {
            locals.registers(&r.function, pc, &r.regs, r.varargs.as_ref(), limit);
        }
        self.debug_state.byte_line(r.function.clone(), pc);
    }

    pub(crate) fn hooked(&self) -> bool {
        self.debug_state.hook_enabled
    }

    pub(crate) fn has_metatable(&self, value: &Value) -> bool {
        self.raw_metatable(value).is_some()
    }

    // Run the count and line hooks of an arithmetic helper. The result
    // tells whether a hook yielded.
    pub(crate) fn helper_hook(&mut self, r: &Frame) -> Result<bool> {
        if let Some(locals) = self.debug_state.locals.last_mut() {
            let extra = r.varargs.as_ref();
            locals.registers(&r.function, r.pc - 1, &r.regs, extra, r.regs.len());
        }
        self.frame_line_hook(r, r.pc - 1)?;
        Ok(std::mem::take(&mut self.debug_state.hook_yield))
    }

    #[inline(always)]
    pub(crate) fn compare_numbers(&self, op: Opcode, lhs: &Value, rhs: &Value) -> Option<bool> {
        #[inline(always)]
        fn compare<T: PartialOrd>(op: Opcode, a: &T, b: &T) -> bool {
            match op {
                Opcode::Lt | Opcode::Lti => a < b,
                Opcode::Le | Opcode::Lei => a <= b,
                Opcode::Gti => a > b,
                Opcode::Gei => a >= b,
                _ => a == b,
            }
        }
        match (lhs, rhs) {
            (Value::Int(a), Value::Int(b)) => Some(compare(op, a, b)),
            (Value::Float(a), Value::Float(b)) => Some(compare(op, a, b)),
            _ => None,
        }
    }

    pub(crate) fn lookup_constant(&self, r: &Frame, base: Value, n: usize) -> Result<Operation> {
        match r.function.proto.constants.get(n) {
            Some(Constant::Bytes(key)) => self.lookup_text(base, key),
            _ => Err("expected short string field name".into()),
        }
    }

    pub(crate) fn concat_registers(
        &mut self,
        r: &Frame,
        start: usize,
        end: usize,
    ) -> Result<Option<(usize, Value)>> {
        self.concat_run(start, end, |i| r.read(i))
    }

    pub(crate) fn charge_text(&mut self, value: &Value) {
        if let Value::Bytes(data) = value {
            self.collector.charge(data.len().saturating_add(24));
        }
    }

    pub(crate) fn new_table(&mut self, ins: Instruction, extra: usize) -> Result<Value> {
        let hash = ins.hash_slots().ok_or("table overflow")?;
        let array = ins.table_offset(extra).ok_or("table overflow")?;
        let id = self.guest_table()?;
        self.test_alloc(array.saturating_mul(size_of::<Value>()))?;
        self.test_alloc(hash.saturating_mul(size_of::<(Key, Value)>()))?;
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            self.host_new_table(id, array, hash)?;
        }
        self.tables[id].reserve(array, hash)?;
        Ok(Value::Table(id))
    }

    pub(crate) fn new_closure(
        &mut self,
        r: &Frame,
        destination: usize,
        index: usize,
    ) -> Result<()> {
        let f = &r.function;
        let proto = f
            .proto
            .protos
            .get(index)
            .ok_or("invalid prototype")?
            .clone();
        let upvalues = bind_slots(&proto.upvalues, &r.regs, self.live_upvalues(r))?;
        let id = self.guest_function()?;
        let origin = f.origin.children()[index].clone();
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            self.host_new_closure(id, upvalues.len(), r.owner.zip(origin.parser_child_index))?;
        }
        let child = ByteFn {
            origin,
            proto,
            upvalues,
        };
        let child = Rc::new(child);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let host_child = self.peer.is_some().then(|| child.clone());
        self.byte_functions.insert(id, child);
        // Lua anchors the child before a capture allocation can collect.
        r.write(destination, Value::Function(id))?;
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if let Some(child) = host_child {
            self.host_open_cells(&child)?;
        }
        Ok(())
    }

    pub(crate) fn hidden_argument(&self, r: &Frame, c: usize) -> Result<Value> {
        if r.function.proto.flags & 1 == 0 {
            return Err("missing varargs".into());
        }
        Ok(extra_field(r.varargs.as_ref(), Key::new(r.read(c)?)))
    }

    pub(crate) fn start_close(&mut self, r: &mut Frame, a: usize) -> Result<()> {
        rebind_closers(&r.closers.registers, &mut r.closers.values, &r.regs, a)
            .ok_or("invalid close register")?;
        r.closing = Some((a, None));
        r.refresh(self);
        Ok(())
    }

    fn track_close(&mut self, r: &mut Frame, reg: usize, value: Option<&Value>) -> Result<()> {
        let pc = (r.pc - 1) as u32;
        let debug = &r.function.proto.debug;
        let name = debug
            .active_locals(pc)
            .nth(reg)
            .and_then(|v| v.name.as_deref())
            // Source lowering omits the synthetic iterator locals.
            .unwrap_or(if value.is_some() && !debug.line_deltas.is_empty() {
                b"(for state)"
            } else {
                b"(temporary)"
            });
        let cell = r.regs.get(reg).ok_or("invalid register")?;
        let local;
        let value = match value {
            Some(value) => value,
            None => {
                local = cell.borrow();
                &local
            }
        };
        r.closers
            .add(self, reg, cell, value, &String::from_utf8_lossy(name))
            .map_err(|err| self.instruction_error(r, err))
    }

    pub(crate) fn track_local(&mut self, r: &mut Frame, reg: usize) -> Result<()> {
        self.track_close(r, reg, None)
    }

    pub(crate) fn track_iterator(
        &mut self,
        r: &mut Frame,
        reg: usize,
        value: &Value,
    ) -> Result<()> {
        self.track_close(r, reg, Some(value))
    }

    #[cold]
    pub(crate) fn unsupported(&self, name: Opcode) -> String {
        format!("unsupported opcode {name:?}")
    }

    #[cold]
    pub(crate) fn loop_error(&mut self, r: &Frame, err: crate::ops::ForError) -> String {
        let prefix = self.instruction_prefix(r);
        self.for_error(prefix, err)
    }

    #[cold]
    pub(crate) fn assignment_error(
        &mut self,
        r: &Frame,
        upvalue: bool,
        index: usize,
        err: String,
    ) -> String {
        match err.as_str() {
            "table index is nil" | "table index is NaN" => self.instruction_error(r, err),
            // A table resize can fail before any metamethod runs.
            // Adding a source location here changes the protected
            // call status from a memory error to a runtime error.
            "not enough memory" => err,
            _ if upvalue => self.upvalue_error(r, index, err),
            _ => self.register_error(r, index, err),
        }
    }

    // Allocation failures carry the original error object.
    // Only operand errors need a register name and location.
    #[cold]
    pub(crate) fn concat_error(&mut self, r: &Frame, reg: usize, err: String) -> String {
        if err.starts_with("attempt to concatenate ") {
            self.register_error(r, reg, err)
        } else {
            err
        }
    }

    // Lua appends the operand description and diagnostic at the end of the
    // arguments.
    #[cold]
    pub(crate) fn uncallable(
        &mut self,
        r: &mut Frame,
        a: usize,
        _end: usize,
        err: String,
    ) -> String {
        #[cfg(feature = "c-host")]
        if self.peer.is_some() && self.unrecoverable() {
            stack::materialize_failed(&mut r.regs, &mut r.spill, &mut r.spill_extent, _end);
        }
        self.register_error(r, a, err)
    }

    #[inline]
    fn frame_line_hook(&mut self, frame: &Frame, pc: usize) -> Result<()> {
        let top = frame.register_base() + frame.size();
        let caller = std::mem::replace(&mut self.debug_state.stack_func, top);
        let result = self.line_hook(&frame.function, pc);
        self.debug_state.stack_func = caller;
        result
    }

    fn step_frame_inner(&mut self, r: &mut Frame) -> Result<Step> {
        r.refresh(self);
        let f = r.function.clone();
        let p = &f.proto;
        let varargs = r.varargs.clone();
        let extra = varargs.as_ref();
        let mut skip_hook = match r.suspension.paused_hook.take() {
            Some(Pause::Arithmetic(helper, target)) => {
                if let Some(step) = retry_arithmetic(self, r, helper, target)? {
                    return Ok(step);
                }
                false
            }
            Some(Pause::Instruction) => true,
            None => false,
        };
        loop {
            // Read the asynchronous latch without consuming it: tick still
            // owns error precedence, including a pending exit or C hook poll.
            let tick = self.exit_request.is_some()
                | self.budget.is_some()
                | (self.command_diagnostics & crate::interrupt_requested());
            #[cfg(feature = "c-host")]
            let tick = tick | self.peer.is_some();
            let gc = self.gc_checkpoint_due();
            let slow = tick
                | gc
                | skip_hook
                | self.debug_state.hook_enabled
                | r.closing.is_some()
                | r.concat.is_some();
            if slow {
                if !skip_hook {
                    if tick {
                        self.tick()?;
                    }
                    if gc || tick {
                        self.gc_checkpoint();
                    }
                }
                match advance_close(&mut r.closers, &mut r.closing) {
                    CloseAction::Call(cell) => {
                        let value = cell.borrow().clone();
                        if r.spill_extent != 0 {
                            r.materialize_spill();
                            r.refresh(self);
                            self.roots.value(&value);
                        }
                        // A close method can inspect the locals live at CLOSE
                        // or RETURN, which need not match the preceding CALL.
                        let pc = r.pc - 1;
                        if let Some(locals) = self.debug_state.locals.last_mut() {
                            locals.registers(&f, pc, &r.regs, extra, r.regs.len());
                        }
                        self.debug_state.byte_line(f.clone(), pc);
                        return close_call(r, self.close_metamethod(&value), value);
                    }
                    CloseAction::Return(count) => {
                        let mut values = vec![Value::Nil; count];
                        // A closer can update both locals and temporary results
                        // through debug.setlocal, including across a suspension.
                        let start = Instruction(p.code[r.pc - 1]).a();
                        commit_return(start, &r.regs, &mut values)
                            .ok_or("invalid return registers")?;
                        // The return hook reports these values, not the locals
                        // published for the last close method.
                        if self.debug_state.hook_enabled
                            && let Some(locals) = self.debug_state.locals.last_mut()
                        {
                            locals.registers(&f, r.pc - 1, &r.regs, extra, start);
                        }
                        return Ok(Step::End(ByteExit::Return(values)));
                    }
                    CloseAction::Continue => {}
                }
                if let Some((start, end)) = r.concat.take() {
                    let (start, end) = (usize::from(start), usize::from(end));
                    if let Some(step) = concat_step(self, r, start, end)? {
                        return Ok(step);
                    }
                    continue;
                }
                let skip = std::mem::take(&mut skip_hook);
                if self.debug_state.hook_enabled {
                    if r.spill_extent != 0 {
                        r.materialize_spill();
                        r.refresh(self);
                    }
                    if let Some(l) = self.debug_state.locals.last_mut() {
                        l.registers(&f, r.pc, &r.regs, extra, r.regs.len());
                    }
                    // Already counted and inspected before a hook suspension.
                    if !skip {
                        self.frame_line_hook(r, r.pc)?;
                        if std::mem::take(&mut self.debug_state.hook_yield) {
                            return Ok(r.suspension.pause_hook(Pause::Instruction));
                        }
                    }
                }
            }
            let ins = r.fetch()?;
            let name = ins.opcode()?;
            let (a, b, c) = (ins.a(), ins.b(), ins.c());
            if matches!(name, Opcode::Return | Opcode::Return0 | Opcode::Return1)
                && self.debug_state.hook_enabled
                && let Some(locals) = self.debug_state.locals.last_mut()
            {
                // The returned values begin at A, not at maxstacksize.
                locals.registers(&f, r.pc - 1, &r.regs, extra, a);
            }
            dispatch_word!(self, r, name, ins, (a, b, c), step => return Ok(step));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chunk::{Upvalue, dump};
    use crate::kernels::metamethod_site::concat_pair;

    // Failed-close recovery snapshots the live markers and keeps detached
    // markers across retries. Each of two nonadjacent registers has no marker
    // (0), a live alias (1) or a detached slot (2).
    #[test]
    fn failed_close_detachment_keeps_markers_across_retries() {
        for (low, high) in (0..3).flat_map(|low| (0..3).map(move |high| (low, high))) {
            check_failed_close_detachment(low, high);
        }
    }

    fn check_failed_close_detachment(low: u8, high: u8) {
        use crate::chunk::NameOwners;

        let proto = Proto {
            max_stack: 3,
            ..Proto::default()
        };
        let function = ByteFn::with_names(proto, Value::Nil, &NameOwners::new());
        let mut frame = Frame::new(Rc::new(function), vec![]).unwrap();

        let registers = [0, 2];
        let targets = [Value::Table(1), Value::Table(2)];
        let states = [low, high];
        let mut originals = [None, None];
        for (i, reg) in registers.into_iter().enumerate() {
            frame.regs[reg].replace(targets[i].clone());
            if states[i] != 0 {
                let marker = if states[i] == 1 {
                    frame.regs[reg].clone()
                } else {
                    // Equal payload, different slot. Only identity ties a
                    // marker to its live register.
                    slot(targets[i].clone())
                };
                originals[i] = Some(marker.clone());
                frame.closers.registers.push(reg);
                frame.closers.values.push(marker);
            }
        }

        assert_eq!(frame.detach_failed_closers(), low == 1 || high == 1);
        let mut detached = [None, None];
        let mut marker_index = 0;
        for (i, reg) in registers.into_iter().enumerate() {
            assert!(*frame.regs[reg].borrow() == targets[i]);
            if let Some(original) = &originals[i] {
                let marker = &frame.closers.values[marker_index];
                assert_eq!(frame.closers.registers[marker_index], reg);
                assert!(!Rc::ptr_eq(&frame.regs[reg], marker));
                assert_eq!(Rc::ptr_eq(original, marker), states[i] == 2);
                detached[marker_index] = Some(marker.clone());
                marker_index += 1;
            }
            frame.regs[reg].replace(Value::Nil);
        }
        assert_eq!(frame.closers.registers.len(), marker_index);
        assert_eq!(frame.closers.values.len(), marker_index);

        assert!(!frame.detach_failed_closers());
        for (marker, saved) in frame.closers.values.iter().zip(detached) {
            assert!(Rc::ptr_eq(marker, &saved.unwrap()));
        }
        if high != 0 {
            assert!(matches!(frame.next_closer(), Some(Value::Table(2))));
        }
        assert!(!frame.detach_failed_closers());
        if low != 0 {
            assert!(matches!(frame.next_closer(), Some(Value::Table(1))));
        }
        assert!(frame.closers.registers.is_empty());
        assert!(frame.closers_empty());
        assert!(frame.next_closer().is_none());
        assert!(!frame.detach_failed_closers());
        assert!(frame.next_closer().is_none());
    }

    #[test]
    fn metamethod_yields_commit_only_on_return_and_keep_the_error_site() -> Result<()> {
        let source = br#"
local log, calls = {}, 0
local err = 'attempt to concatenate sentinel'
local t, origin
local mt = {
    __add = function(a,b)
        coroutine.yield('arith', a==t, b==t)
        return 7, 99
    end,
    __mul = function(a,b)
        coroutine.yield('mul', a==t, b)
        return 8
    end,
    __index = function(_,k)
        coroutine.yield(k)
    end,
    __newindex = function(_,k,v)
        coroutine.yield(k)
        log[k] = v
        return 99
    end,
    __lt = function()
        coroutine.yield('lt')
        return 0, false
    end,
    __concat = function(a,b)
        assert(debug.getinfo(2,'l').currentline==origin)
        calls = calls+1
        coroutine.yield('concat', a==t, b==t)
        if a==t then
            coroutine.yield('again')
            return t, 99
        end
        assert(a=='prefix')
        error(err,0)
    end,
}
t = setmetatable({}, mt)
local function body(u)
    local a, b, c = t+u, t+3, t*4
    assert(a==7 and b==7 and c==8)
    t.key = 42
    assert(log.key==42 and t.missing==nil)
    if u<t then
        origin = debug.getinfo(1,'l').currentline+1
        return 'prefix'..t..u
    end
    error('comparison chose the wrong edge')
end
local function handler(e)
    assert(e==err)
    return debug.getinfo(4,'l').currentline
end
local co = coroutine.wrap(function() return xpcall(body, handler, t) end)
local function check(event, a, b)
    local label, x, y = co(123)
    assert(label==event and x==a and y==b)
end
check('arith', true, true)
check('arith', true, false)
check('mul', true, 4)
check('key')
check('missing')
check('lt')
check('concat', true, true)
check('again')
check('concat', false, true)
local ok, line = co(123)
assert(ok==false and line==origin and calls==2)
"#;
        let proto = crate::codegen::compile_chunk(source, b"=metamethod-dispatch")?;
        let body = proto
            .protos
            .iter()
            .find(|p| {
                p.code
                    .iter()
                    .any(|&w| Instruction(w).opcode() == Ok(Opcode::Mmbink))
            })
            .expect("body must exercise the constant helper");
        for tag in [Opcode::Mmbin, Opcode::Mmbini, Opcode::Mmbink] {
            assert!(
                body.code
                    .iter()
                    .any(|&w| Instruction(w).opcode() == Ok(tag))
            );
        }
        Lua::new().run_bytecode(&dump(&proto, false)?)?;
        Ok(())
    }

    #[test]
    fn only_call_arguments_with_exclusive_slots_are_retired() -> Result<()> {
        let mut vm = Lua::new();
        let callee = vm.run(b"return function(a, b) return b end")?.remove(0);
        let proto = Proto {
            max_stack: 4,
            code: vec![Opcode::Call as u32],
            ..Proto::default()
        };
        let mut frame = Frame::new(Rc::new(ByteFn::loaded(proto, Value::Nil)), vec![])?;
        frame.pc = 1;
        frame.suspension.waiting = Some(Destination::Results(0, 1));
        frame.write(0, callee.clone())?;
        frame.write(1, Value::Table(1))?;
        frame.write(2, Value::Table(2))?;
        frame.write(3, Value::Table(3))?;
        frame.activate(&mut vm);
        let captured = frame.regs[2].clone();
        let args = [Value::Table(1), Value::Table(2)];
        assert!(!frame.release_arguments(&vm, &Value::Native("print"), &args));
        let active = frame.mark.replace(vm.roots.mark());
        assert!(!frame.release_arguments(&vm, &callee, &args));
        frame.mark = active;
        frame.write(0, Value::Nil)?;
        assert!(!frame.release_arguments(&vm, &callee, &args));
        assert_eq!(frame.read(1)?, Value::Table(1));
        frame.write(0, callee.clone())?;
        assert!(frame.release_arguments(&vm, &callee, &args));
        assert_eq!(frame.read(1)?, Value::Nil);
        assert_eq!(*captured.borrow(), Value::Table(2));
        assert_eq!(frame.read(3)?, Value::Table(3));
        Ok(())
    }

    #[test]
    fn fixed_frames_discard_surplus_roots_but_both_vararg_forms_keep_them() -> Result<()> {
        for flags in [0, 1, 2] {
            let proto = Proto {
                flags,
                max_stack: 3,
                num_params: 1,
                ..Proto::default()
            };
            let function = Rc::new(ByteFn::loaded(proto, Value::Nil));
            let empty = Frame::new(function.clone(), vec![Value::Int(1)])?;
            assert!(empty.varargs.is_none());
            let args = vec![Value::Int(1), Value::Nil, Value::Table(7)];
            let frame = Frame::new(function, args)?;
            assert_eq!(frame.varargs.is_some(), flags != 0);
            assert_eq!(frame.read(0)?, Value::Int(1));
            let mut retained = false;
            frame.trace(&mut |value| retained |= *value == Value::Table(7));
            assert_eq!(retained, flags != 0);
        }
        Ok(())
    }

    #[test]
    fn open_scalar_tail_is_bounded_and_materializes_before_collectables() -> Result<()> {
        let proto = Proto {
            max_stack: 3,
            ..Proto::default()
        };
        let mut frame = Frame::new(Rc::new(ByteFn::loaded(proto, Value::Nil)), vec![])?;
        let mut values = vec![Value::Int(9); 1024];
        frame.store_results(1, 0, &values)?;
        assert_eq!(frame.regs.len(), 3);
        assert_eq!(frame.end(1, 0)?, 1025);
        assert!(frame.end(1, 0).is_err());
        assert_eq!(frame.range(1, 1025)?, values);
        assert!(frame.range(1, 1026).is_err());
        assert!(frame.range(3, 2).is_err());
        assert!(frame.store_results(4, 0, &values).is_err());
        frame.spill.truncate(20);
        frame.materialize_spill();
        assert_eq!(frame.regs.len(), 1025);
        assert_eq!(frame.read(22)?, Value::Int(9));
        assert_eq!(frame.read(23)?, Value::Nil);
        let proto = Proto {
            max_stack: 3,
            ..Proto::default()
        };
        let mut frame = Frame::new(Rc::new(ByteFn::loaded(proto, Value::Nil)), vec![])?;
        frame.store_results(1, 0, &values)?;
        values[900] = Value::Table(1);
        frame.store_results(1, 0, &values)?;
        assert!(frame.spill.tail().is_empty());
        let mut traced = false;
        frame.trace(&mut |v| traced |= *v == Value::Table(1));
        assert!(traced);
        assert_eq!(frame.range(1, 1025)?, values);
        Ok(())
    }

    #[test]
    fn binding_arguments_keeps_exact_sparse_tails_and_fixed_values() {
        for fixed in [0, 1, 4, 255] {
            for holes in [0, 1, 3, 4, 5, 255, 256, 2048] {
                let mut args = vec![Value::bytes(vec![1, 2]); fixed];
                args.resize(fixed + holes, Value::Nil);
                let mut cases = vec![args.clone()];
                args.extend([Value::Bool(false), Value::Table(2), Value::Nil]);
                args.resize(args.len() + 256, Value::Nil);
                cases.push(args);
                cases.push(vec![Value::Int(9)]);
                for input in cases {
                    for variadic in [false, true] {
                        let mut bound = Vec::new();
                        let tail =
                            bind_arguments(input.clone(), fixed, variadic, &mut bound, |v| v);
                        let expected: Vec<_> = (0..fixed).map(|i| at(&input, i)).collect();
                        assert_eq!(bound, expected);
                        if variadic {
                            assert_eq!(tail, &input[fixed.min(input.len())..]);
                        } else {
                            assert!(tail.is_empty());
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn owned_results_reuse_the_buffer_and_read_live_registers_on_return() -> Result<()> {
        let proto = Proto {
            max_stack: 3,
            ..Proto::default()
        };
        let mut frame = Frame::new(Rc::new(ByteFn::loaded(proto, Value::Nil)), vec![])?;
        let mut values = vec![Value::Nil; 16384];
        values[0] = Value::Table(7);
        values[1] = Value::bytes(b"fixed".to_vec());
        values[2] = Value::Bool(false);
        values[16383] = Value::Int(33);
        let original = values.as_ptr();
        frame.suspension.waiting = Some(Destination::Results(1, 0));
        frame.accept(values)?;
        assert_eq!(frame.spill.buffer.as_ptr(), original);
        assert_eq!(frame.spill.buffer[..2], [Value::Nil, Value::Nil]);
        let mut traced = false;
        frame.trace(&mut |v| traced |= *v == Value::Table(7));
        assert!(traced);
        frame.write(1, Value::Int(55))?;
        let end = frame.end(1, 0)?;
        let expected = frame.range(1, end)?;
        let results = frame.transfer_range(1, end, true)?;
        assert_eq!(results.as_ptr(), original);
        assert_eq!(results, expected);
        Ok(())
    }

    #[test]
    fn shorter_open_writes_preserve_slots_until_truncated_or_materialized() -> Result<()> {
        let proto = Proto {
            max_stack: 3,
            ..Proto::default()
        };
        let mut frame = Frame::new(Rc::new(ByteFn::loaded(proto, Value::Nil)), vec![])?;
        frame.store_owned(1, 0, (1..=10).map(Value::Int).collect())?;
        frame.store_owned(2, 0, vec![Value::Bool(true), Value::Int(-1)])?;
        assert_eq!(frame.range(3, 5)?, [Value::Int(-1), Value::Int(4)]);
        frame.spill.truncate(3);
        frame.store_results(2, 0, &[Value::Nil, Value::Bool(false)])?;
        frame.materialize_spill();
        assert_eq!(frame.regs.len(), 11);
        assert_eq!(frame.read(3)?, Value::Bool(false));
        assert_eq!(frame.read(5)?, Value::Int(5));
        assert_eq!(frame.read(6)?, Value::Nil);
        frame.store_owned(10, 0, vec![Value::Nil, Value::Table(9)])?;
        assert!(frame.spill.tail().is_empty());
        assert_eq!(frame.read(11)?, Value::Table(9));
        Ok(())
    }

    #[test]
    fn pending_concat_fits_every_instruction_and_its_reductions() {
        const {
            // The pending range and the sparse nil hint together take no
            // more frame space than the former full-width range alone.
            assert!(
                size_of::<Option<(u16, u16)>>() + size_of::<usize>()
                    <= size_of::<Option<(usize, usize)>>()
            );
        }
        for a in 0..=u8::MAX {
            for b in 2..=u8::MAX {
                let start = usize::from(a);
                let end = start + usize::from(b);
                let (lo, hi) = concat_window(start, end).unwrap();
                assert_eq!((usize::from(lo), usize::from(hi)), (start, end));
                let (_, right, more) = concat_pair(start, end);
                assert_eq!(concat_window(start, right).is_some(), more);
            }
        }
        assert_eq!(concat_window(4, 3), None);
        assert_eq!(concat_window(0, usize::MAX), None);
    }

    #[test]
    fn adopted_nil_runs_survive_clipping_but_not_overwrites() -> Result<()> {
        let proto = Proto {
            max_stack: 3,
            ..Proto::default()
        };
        let mut frame = Frame::new(Rc::new(ByteFn::loaded(proto, Value::Nil)), vec![])?;
        let mut values = vec![Value::Nil; 1024];
        values[1023] = Value::Int(90);
        frame.store_owned(1, 0, values.clone())?;
        assert_eq!(frame.spill.known_nils, 1021);
        frame.spill.truncate(300);
        let clipped = frame.transfer_range(1, 303, false)?;
        assert_eq!(clipped, values[..302]);
        assert_eq!(frame.spill.holes, 300);

        frame.store_owned(1, 0, values)?;
        frame.store_results(1, 0, &[Value::Nil, Value::Nil, Value::Bool(false)])?;
        assert_eq!(frame.spill.known_nils, 0);
        let expected = frame.range(1, 1025)?;
        assert_eq!(expected[2], Value::Bool(false));
        assert_eq!(frame.transfer_range(1, 1025, false)?, expected);
        assert_eq!(frame.range(1, 1025)?, expected);

        let mut rooted = vec![Value::Nil; 1024];
        rooted[1023] = Value::Table(8);
        assert_eq!(crate::kernels::stack::scalar_prefix(&rooted), None);
        Ok(())
    }

    #[test]
    fn sparse_call_transfers_ownership_but_keeps_an_independent_snapshot() -> Result<()> {
        let proto = Proto {
            max_stack: 3,
            ..Proto::default()
        };
        let mut frame = Frame::new(Rc::new(ByteFn::loaded(proto, Value::Nil)), vec![])?;
        let mut values = vec![Value::Nil; 4096];
        values[0] = Value::Int(42);
        values[4095] = Value::Bool(false);
        let original = values.as_ptr();
        frame.store_owned(1, 0, values)?;
        let mut args = frame.transfer_range(1, 4097, false)?;
        assert_eq!(args.as_ptr(), original);
        assert_eq!(frame.spill.holes, 4093);
        assert_eq!(frame.range(1, 4097)?, args);
        args[4095] = Value::Int(1);
        let vm = Lua::new();
        let selected = stack::select_open(&mut frame.spill, &vm, &Value::Int(-2), 4094, 4094);
        assert_eq!(selected, Some(vec![Value::Nil, Value::Bool(false)]));
        frame.store_results(1, 0, &args)?;
        assert_eq!(frame.spill.holes, 4093);
        frame.spill.truncate(256);
        assert_eq!(frame.spill.len(), 256);
        frame.store_results(2, 0, &[Value::Nil, Value::Int(11)])?;
        frame.materialize_spill();
        assert_eq!(frame.read(3)?, Value::Int(11));
        assert_eq!(frame.read(4096)?, Value::Nil);
        Ok(())
    }

    #[test]
    fn invalid_infinite_operations_produce_nan() {
        use Opcode::{Add, Addi, Addk, Mul, Mulk, Sub, Subk};
        let check = |op, x, y| {
            let result = primitive_math(op, &Value::Float(x), &Value::Float(y));
            assert!(matches!(result, Some(Value::Float(n)) if n.is_nan()));
        };
        for inf in [f64::INFINITY, f64::NEG_INFINITY] {
            for op in [Add, Addi, Addk] {
                check(op, inf, -inf);
            }
            for op in [Sub, Subk] {
                check(op, inf, inf);
            }
            for zero in [0.0, -0.0] {
                for op in [Mul, Mulk] {
                    check(op, inf, zero);
                    check(op, zero, inf);
                }
            }
        }
    }

    #[test]
    fn register_math_matches_general_numeric_path() -> Result<()> {
        let numbers = [
            Value::Int(i64::MIN),
            Value::Int(-1),
            Value::Int(i64::MAX),
            Value::Float(-0.0),
            Value::Float(0.5),
            Value::Float(f64::INFINITY),
        ];
        for op in [
            Opcode::Add,
            Opcode::Addi,
            Opcode::Addk,
            Opcode::Sub,
            Opcode::Subk,
            Opcode::Mul,
            Opcode::Mulk,
            Opcode::Div,
            Opcode::Divk,
        ] {
            let symbol = arithmetic(op).unwrap();
            for lhs in &numbers {
                for rhs in &numbers {
                    let actual = primitive_math(op, lhs, rhs).unwrap();
                    let expected = crate::ops::binary(symbol, lhs.clone(), rhs.clone())?;
                    match (actual, expected) {
                        (Value::Float(x), Value::Float(y)) => assert_eq!(x.to_bits(), y.to_bits()),
                        (x, y) => assert_eq!(x, y),
                    }
                }
            }
            assert!(primitive_math(op, &Value::Table(1), &numbers[0]).is_none());
        }
        Ok(())
    }

    fn abc(op: &str, a: u8, b: u8, c: u8) -> Result<u32> {
        Ok(Instruction::abc(op, a, b, c, false)?.0)
    }

    #[test]
    fn move_preserves_string_owner_even_when_registers_alias() -> Result<()> {
        let proto = Proto {
            max_stack: 2,
            ..Proto::default()
        };
        let frame = Frame::new(Rc::new(ByteFn::loaded(proto, Value::Nil)), vec![])?;
        let text = Rc::new(b"move".to_vec());
        frame.write(0, Value::Bytes(text.clone()))?;
        frame.move_register(0, 0)?;
        frame.move_register(1, 0)?;
        assert!(frame.move_register(1, 2).is_err());
        assert!(matches!(frame.read(1)?, Value::Bytes(value) if Rc::ptr_eq(&value, &text)));
        Ok(())
    }

    #[test]
    fn same_tag_comparisons_match_generic_ordering() -> Result<()> {
        let vm = Lua::new();
        let pairs = [
            (Value::Int(i64::MIN), Value::Int(i64::MAX)),
            (Value::Int(i64::MAX), Value::Int(i64::MAX)),
            (Value::Float(f64::NAN), Value::Float(f64::NAN)),
            (Value::Float(-0.0), Value::Float(0.0)),
            (Value::Float(f64::INFINITY), Value::Float(f64::NEG_INFINITY)),
        ];
        for (name, op) in [
            (Opcode::Eq, "=="),
            (Opcode::Lt, "<"),
            (Opcode::Le, "<="),
            (Opcode::Gti, ">"),
            (Opcode::Gei, ">="),
        ] {
            for (a, b) in &pairs {
                let actual = vm.compare_numbers(name, a, b).map(Value::Bool);
                assert_eq!(actual, Some(crate::ops::binary(op, a.clone(), b.clone())?));
                let actual = vm.compare_numbers(name, b, a).map(Value::Bool);
                assert_eq!(actual, Some(crate::ops::binary(op, b.clone(), a.clone())?));
            }
        }
        assert!(
            vm.compare_numbers(
                Opcode::Eq,
                &Value::Int(i64::MAX),
                &Value::Float(i64::MAX as f64)
            )
            .is_none()
        );
        Ok(())
    }

    #[test]
    fn borrowed_arithmetic_releases_both_operands_before_writing() -> Result<()> {
        for helper in ["MMBIN", "MOVE"] {
            let proto = Proto {
                max_stack: 2,
                code: vec![
                    abc("ADD", 0, 0, 0)?,
                    abc(helper, 0, 0, 0)?,
                    abc("RETURN1", 0, 0, 0)?,
                ],
                ..Proto::default()
            };
            let mut frame = Frame::new(Rc::new(ByteFn::loaded(proto, Value::Nil)), vec![])?;
            frame.write(0, Value::Int(12))?;
            let result = Lua::new().step_frame_inner(&mut frame);
            if helper == "MMBIN" {
                assert!(matches!(result?, Step::End(ByteExit::Return(v)) if v == [Value::Int(24)]));
            } else {
                assert_eq!(
                    result.err().as_deref(),
                    Some("arithmetic opcode missing metamethod instruction")
                );
                assert_eq!(frame.pc, 2);
                assert_eq!(frame.read(0)?, Value::Int(12));
            }
        }
        Ok(())
    }

    #[test]
    fn extraarg_fetch_checks_tag_and_consumes_only_present_words() {
        let mut pc = 1;
        let code = [0, 84 | (33_554_431 << 7), 83, 85];
        assert_eq!(fetch_extra(&code, &mut pc), Ok(33_554_431));
        assert_eq!(pc, 2);
        assert_eq!(
            fetch_extra(&code, &mut pc).unwrap_err(),
            "expected EXTRAARG"
        );
        assert_eq!(pc, 3);
        assert_eq!(fetch_extra(&code, &mut pc).unwrap_err(), "invalid opcode");
        assert_eq!(pc, 4);
        assert_eq!(
            fetch_extra(&code, &mut pc).unwrap_err(),
            "missing instruction"
        );
        assert_eq!(pc, 4);
    }

    #[test]
    fn paired_test_jumps_over_a_complete_extended_load() -> Result<()> {
        for condition in [false, true] {
            let mut p = Proto {
                max_stack: 2,
                constants: vec![Constant::Int(42)],
                code: vec![
                    abc(if condition { "LOADTRUE" } else { "LOADFALSE" }, 0, 0, 0)?,
                    Instruction::abc("TEST", 0, 0, 0, true)?.0,
                    abc("JMP", 0, 0, 0)? | ((16_777_215 + 2) << 7),
                    abc("LOADKX", 1, 0, 0)?,
                    abc("EXTRAARG", 0, 0, 0)?,
                    abc("RETURN1", 1, 0, 0)?,
                ],
                ..Proto::default()
            };
            let result = Lua::new().run_bytecode(&dump(&p, true)?)?;
            assert_eq!(
                result,
                [if condition {
                    Value::Nil
                } else {
                    Value::Int(42)
                }]
            );
            p.code[2] -= 1 << 7;
            assert!(crate::validate::validate(&p).is_err());
        }
        Ok(())
    }

    #[test]
    fn open_call_replaces_the_incoming_top_even_with_zero_results() -> Result<()> {
        let p = Proto {
            flags: 1,
            max_stack: 3,
            upvalues: vec![Upvalue::default()],
            constants: vec![Constant::Bytes(b"relay".to_vec().into())],
            code: vec![
                abc("VARARGPREP", 0, 0, 0)?,
                abc("GETTABUP", 0, 0, 0)?,
                abc("LOADTRUE", 1, 0, 0)?,
                abc("VARARG", 2, 0, 0)?,
                abc("CALL", 0, 0, 0)?,
                abc("RETURN", 0, 0, 1)?,
            ],
            ..Proto::default()
        };
        let chunk = dump(&p, true)?;
        let mut vm = Lua::new();
        vm.set_function("relay", |args| {
            assert_eq!(args.first(), Some(&Value::Bool(true)));
            Ok(args[1..].to_vec())
        });
        for count in [0, 1, 2, 513] {
            let args: Vec<_> = (0..count).map(|i| vec![i as u8]).collect();
            let output = vm.run_bytecode_with_args(&chunk, &args)?;
            assert_eq!(
                output,
                args.into_iter().map(Value::bytes).collect::<Vec<_>>()
            );
        }
        Ok(())
    }

    #[test]
    fn unnamed_open_varargs_feed_the_exact_return_window() -> Result<()> {
        let proto = Proto {
            flags: 1,
            max_stack: 4,
            num_params: 2,
            code: vec![
                abc("VARARGPREP", 2, 0, 0)?,
                // The hidden bulk read ignores B, even outside the window.
                abc("VARARG", 2, 255, 0)?,
                abc("RETURN", 1, 0, 3)?,
            ],
            ..Proto::default()
        };
        crate::validate::validate(&proto)?;
        let function = Rc::new(ByteFn::loaded(proto, Value::Nil));
        let mut vm = Lua::new();
        let mut scalar = vec![Value::Nil; 260];
        scalar[0] = Value::Int(17);
        scalar[259] = Value::Int(19);
        let mut collectable = scalar.clone();
        collectable[259] = Value::Table(vm.guest_table()?);

        for (extra, physical, spill) in [
            (vec![], 4, 0),
            (vec![Value::Nil, Value::Bool(false)], 4, 0),
            (scalar, 4, 258),
            (collectable, 262, 0),
        ] {
            let mut expected = vec![Value::Bool(true)];
            expected.extend_from_slice(&extra);
            let args = std::iter::once(Value::Int(7))
                .chain(expected.iter().cloned())
                .collect();
            let mut frame = Frame::new(function.clone(), args)?;

            // Stop immediately before RETURN to inspect the live producer.
            vm.set_budget(Some(2));
            assert_eq!(
                vm.step_frame_inner(&mut frame).err().as_deref(),
                Some("execution budget exceeded")
            );
            assert_eq!(frame.pc, 2);
            assert_eq!(frame.top, Some(2 + extra.len()));
            assert_eq!(frame.regs.len(), physical);
            assert_eq!(frame.spill_extent, spill);
            assert_eq!(frame.read(0)?, Value::Int(7));
            assert_eq!(frame.range(1, 2 + extra.len())?, expected);

            vm.set_budget(Some(1));
            let Step::End(ByteExit::Return(actual)) = vm.step_frame_inner(&mut frame)? else {
                panic!("expected the open return");
            };
            assert_eq!(actual, expected);
            assert_eq!(frame.pc, 3);
            assert_eq!(frame.top, None);
        }
        Ok(())
    }

    #[test]
    fn open_setlist_writes_the_live_vararg_window() -> Result<()> {
        const BASE: i64 = 1027;
        let proto = Proto {
            flags: 1,
            max_stack: 4,
            num_params: 2,
            code: vec![
                abc("VARARGPREP", 2, 0, 0)?,
                abc("VARARG", 2, 0, 0)?,
                // The high bits of B encode the low offset, leaving the count open.
                Instruction::abc("SETLIST", 0, 192, 0, true)?.0,
                abc("EXTRAARG", 1, 0, 0)?,
                abc("RETURN", 0, 2, 3)?,
            ],
            ..Proto::default()
        };
        crate::validate::validate(&proto)?;
        let function = Rc::new(ByteFn::loaded(proto, Value::Nil));
        let mut scalar = vec![Value::Nil; 260];
        scalar[1] = Value::Int(17);
        scalar[259] = Value::Int(19);

        for (mut extra, has_table, physical, spill) in [
            (vec![], false, 4, 0),
            (vec![Value::Nil, Value::Bool(false)], false, 4, 0),
            (scalar.clone(), false, 4, 258),
            (scalar, true, 262, 0),
        ] {
            let mut vm = Lua::new();
            let id = vm.guest_table()?;
            if has_table {
                extra[259] = Value::Table(vm.guest_table()?);
            }
            let table = Value::Table(id);
            let mut expected = vec![Value::Bool(true)];
            expected.extend(extra);
            let after = BASE + expected.len() as i64 + 1;
            vm.set(id, Key::Int(BASE), Value::Int(31));
            vm.set(id, Key::Int(after), Value::Int(37));
            if expected.len() > 1 {
                vm.set(id, Key::Int(BASE + 2), Value::Int(41));
            }
            let args = std::iter::once(table.clone())
                .chain(expected.iter().cloned())
                .collect();
            let mut frame = Frame::new(function.clone(), args)?;
            let top = 1 + expected.len();

            vm.set_budget(Some(2));
            assert_eq!(
                vm.step_frame_inner(&mut frame).err().as_deref(),
                Some("execution budget exceeded")
            );
            assert_eq!(frame.pc, 2);
            assert_eq!(frame.top, Some(top));
            assert_eq!(frame.regs.len(), physical);
            assert_eq!(frame.spill_extent, spill);
            assert_eq!(frame.read(0)?, table);
            assert_eq!(frame.range(1, top)?, expected);

            vm.set_budget(Some(1));
            assert_eq!(
                vm.step_frame_inner(&mut frame).err().as_deref(),
                Some("execution budget exceeded")
            );
            assert_eq!(frame.pc, 4);
            assert_eq!(frame.top, None);
            assert_eq!(frame.regs.len(), physical);
            assert_eq!(frame.spill_extent, spill);
            assert_eq!(frame.range(1, top)?, expected);
            assert_eq!(vm.get(id, Value::Int(BASE)), Value::Int(31));
            for (offset, value) in expected.iter().enumerate() {
                let key = BASE + offset as i64 + 1;
                assert_eq!(&vm.get(id, Value::Int(key)), value, "table key {key}");
            }
            assert_eq!(vm.get(id, Value::Int(after)), Value::Int(37));

            vm.set_budget(Some(1));
            let Step::End(ByteExit::Return(actual)) = vm.step_frame_inner(&mut frame)? else {
                panic!("expected to return the SETLIST table");
            };
            assert_eq!(actual, [table]);
            assert_eq!(frame.pc, 5);
            assert_eq!(frame.top, None);
        }
        Ok(())
    }

    #[test]
    fn final_results_require_the_complete_live_range() {
        let regs = [slot(Value::Nil), slot(Value::Int(7)), slot(Value::Int(9))];
        let mut values = [Value::Bool(false), Value::Nil];
        for start in [2, 3, usize::MAX] {
            assert_eq!(commit_return(start, &regs, &mut values), None);
            assert_eq!(values, [Value::Bool(false), Value::Nil]);
        }
        assert_eq!(commit_return(3, &regs, &mut []), Some(()));
        assert_eq!(commit_return(1, &regs, &mut values), Some(()));
        assert_eq!(values, [Value::Int(7), Value::Int(9)]);
    }

    #[test]
    fn return_closes_upvalues_before_live_slot_edits() -> Result<()> {
        let source = br#"local function direct()
 local x=1
 local guard <close> = setmetatable({},{__close=function()
    x=11
    print(debug.getlocal(2,1))
    print(debug.setlocal(2,1,42))
    print('cap',x)
 end})
 return x
end
print(direct())
local function temps()
 local x=1
 local guard <close> = setmetatable({},{__close=function()
    print(debug.getlocal(2,3))
    print(debug.setlocal(2,3,42))
 end})
 return x,2
end
print(temps())
local function f()
 local x=5
 local save=function() return x end
 local guard <close> = setmetatable({},{__close=function()
   coroutine.yield('paused')
   print(debug.setlocal(2,1,51))
   collectgarbage()
   print(save())
 end})
 return (x)
end
local co=coroutine.create(f)
print(coroutine.resume(co))
print(coroutine.resume(co))
"#;
        let p = crate::codegen::compile_chunk(source, b"=pending-return")?;
        crate::validate::validate(&p)?;
        let mut vm = Lua::new();
        vm.run_bytecode(&dump(&p, false)?)?;
        assert_eq!(
            vm.take_output(),
            b"x\t1\nx\ncap\t11\n42\n(temporary)\t1\n(temporary)\n42\t2\ntrue\tpaused\nx\n5\ntrue\t51\n"
        );
        Ok(())
    }

    #[test]
    fn pending_return_traces_only_live_temporaries_after_a_spill() -> Result<()> {
        let mut vm = Lua::new();
        let resources = vm.run(
            b"local mt={__close=function() end}; return setmetatable({},mt),setmetatable({},mt)",
        )?;
        let proto = Proto {
            max_stack: 3,
            code: vec![
                abc("TBC", 0, 0, 0)?,
                abc("TBC", 1, 0, 0)?,
                Instruction::abc("RETURN", 2, 0, 0, true)?.0,
            ],
            ..Proto::default()
        };
        let mut frame = Frame::new(Rc::new(ByteFn::loaded(proto, Value::Nil)), vec![])?;
        frame.write(0, resources[0].clone())?;
        frame.write(1, resources[1].clone())?;
        let id = vm.alloc();
        vm.set(id, Key::Int(1), Value::Int(42));
        let original = vec![Value::Table(id), Value::Nil, Value::Int(7)];
        frame.store_results(2, 0, &original)?;
        assert!(frame.spill_extent > 0);
        assert!(
            matches!(vm.step_frame(&mut frame)?, Step::Call(_, args, _) if args.first() == Some(&resources[1]))
        );
        assert_eq!(frame.spill_extent, 0);
        vm.emergency_collection();
        assert_eq!(vm.get(id, Value::Int(1)), Value::Int(42));
        // Callbacks can replace temporaries while the methods run.
        frame.write(1, Value::Nil)?;
        frame.write(2, Value::Nil)?;
        // R(4) was a spill slot before the first closer was called.
        frame.write(4, Value::Int(11))?;
        assert_eq!(frame.closing, Some((0, Some(original.len()))));
        vm.emergency_collection();
        assert!(vm.free_tables.contains(&id));
        frame.accept(vec![Value::Bool(true)])?;
        assert!(
            matches!(vm.step_frame(&mut frame)?, Step::Call(_, args, _) if args.first() == Some(&resources[0]))
        );
        assert_eq!(frame.read(4)?, Value::Int(11));
        frame.write(4, Value::Int(12))?;
        frame.accept(vec![Value::Bool(false)])?;
        let mut expected = original;
        expected[0] = Value::Nil;
        expected[2] = Value::Int(12);
        assert!(matches!(vm.step_frame(&mut frame)?,Step::End(ByteExit::Return(v)) if v==expected));
        Ok(())
    }

    #[test]
    fn close_registers_unwind_once_on_explicit_close_return_and_error() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            log=''
            local mt={__close=function(self,e) log=log..self.tag..(e and '!' or '.') end}
            outer=setmetatable({tag='a'},mt)
            inner=setmetatable({tag='b'},mt)
        "#,
        )?;
        let mut p = Proto {
            max_stack: 3,
            upvalues: vec![Upvalue::default()],
            constants: vec![
                Constant::Bytes(b"outer".to_vec().into()),
                Constant::Bytes(b"inner".to_vec().into()),
            ],
            code: vec![
                abc("GETTABUP", 0, 0, 0)?,
                abc("TBC", 0, 0, 0)?,
                abc("GETTABUP", 1, 0, 1)?,
                abc("TBC", 1, 0, 0)?,
                abc("CLOSE", 1, 0, 0)?,
                Instruction::abc("RETURN", 0, 1, 0, true)?.0,
            ],
            ..Proto::default()
        };
        vm.run_bytecode(&dump(&p, true)?)?;
        assert_eq!(vm.run(b"return log")?, [Value::bytes(b"b.a.".to_vec())]);
        p.code.insert(5, abc("CALL", 2, 1, 1)?);
        assert!(vm.run_bytecode(&dump(&p, true)?).is_err());
        assert_eq!(vm.run(b"return log")?, [Value::bytes(b"b.a.b.a!".to_vec())]);
        Ok(())
    }

    #[test]
    fn globals_and_arithmetic() -> Result<()> {
        let p = Proto {
            max_stack: 3,
            upvalues: vec![Upvalue::default()],
            constants: vec![Constant::Bytes(b"print".to_vec().into()), Constant::Int(40)],
            code: vec![
                abc("GETTABUP", 0, 0, 0)?,
                abc("LOADK", 1, 0, 0)? | (1 << 15),
                abc("ADDI", 1, 1, 129)?,
                abc("MMBINI", 1, 129, 6)?,
                abc("CALL", 0, 2, 1)?,
                abc("RETURN1", 1, 0, 0)?,
            ],
            ..Proto::default()
        };
        let mut vm = Lua::default();
        assert_eq!(vm.run_bytecode(&dump(&p, true)?)?, [Value::Int(42)]);
        assert_eq!(vm.take_output(), b"42\n");
        Ok(())
    }

    #[test]
    fn closure_slots_preserve_identity_and_report_the_first_bad_source() {
        let slot = || Rc::new(RefCell::new(Value::Nil));
        let regs = [slot(), slot()];
        let inherited = [regs[1].clone(), slot()];
        let local = |index| Upvalue {
            in_stack: true,
            index,
            kind: 0,
        };
        let outer = |index| Upvalue {
            in_stack: false,
            index,
            kind: 0,
        };
        let items = [outer(0), local(1), outer(1), local(0), local(1)];
        let slots = bind_slots(&items, &regs, &inherited).unwrap();
        assert_eq!(slots.len(), items.len());
        for (slot, expected) in
            slots
                .iter()
                .zip([&regs[1], &regs[1], &inherited[1], &regs[0], &regs[1]])
        {
            assert!(Rc::ptr_eq(slot, expected));
        }
        *slots[0].borrow_mut() = Value::Int(42);
        assert!(matches!(*slots[4].borrow(), Value::Int(42)));
        assert!(matches!(*slots[2].borrow(), Value::Nil));
        assert!(matches!(
            bind_slots(&[local(1), outer(2), local(2)], &regs, &inherited),
            Err("invalid upvalue")
        ));
        assert!(matches!(
            bind_slots(&[outer(0), local(2), outer(2)], &regs, &inherited),
            Err("invalid register")
        ));
    }

    #[test]
    fn captured_registers_close_and_survive_collection() -> Result<()> {
        let nested = Proto {
            max_stack: 2,
            upvalues: vec![Upvalue {
                in_stack: true,
                index: 0,
                kind: 0,
            }],
            code: vec![abc("GETUPVAL", 0, 0, 0)?, abc("RETURN1", 0, 0, 0)?],
            ..Proto::default()
        };
        let p = Proto {
            max_stack: 2,
            upvalues: vec![Upvalue::default()],
            constants: vec![Constant::Bytes(b"saved".to_vec().into())],
            protos: vec![nested],
            code: vec![
                abc("LOADTRUE", 0, 0, 0)?,
                abc("CLOSURE", 1, 0, 0)?,
                abc("SETTABUP", 0, 0, 1)?,
                abc("CLOSE", 0, 0, 0)?,
                abc("LOADFALSE", 0, 0, 0)?,
                abc("RETURN0", 0, 0, 0)?,
            ],
            ..Proto::default()
        };
        let mut vm = Lua::new();
        vm.run_bytecode(&dump(&p, true)?)?;
        assert_eq!(vm.run(b"return saved()")?, [Value::Bool(true)]);
        Ok(())
    }

    #[test]
    fn call_roots_follow_transfer_hooks_and_open_results() -> Result<()> {
        let source = br#"
            local function receive(v)
                collectgarbage()
                return v.mark
            end
            debug.sethook(function()
                if debug.getinfo(2,'f').func==receive then
                    debug.setlocal(2,1,{mark=42})
                    debug.sethook()
                end
            end,'c')
            assert(receive({mark=0})==42)
            local function producer()
                return table.unpack({[1]={a=1},[513]={a=2}},1,513)
            end
            local function consume(first,...)
                collectgarbage()
                assert(select('#',...)==512)
                assert(first.a==1 and select(-1,...).a==2)
            end
            local proxy=setmetatable({}, {__call=function(_,...) return consume(...) end})
            proxy(producer())
        "#;
        Lua::new().run(source)?;
        let proto = crate::codegen::compile_chunk(source, b"=call-roots")?;
        Lua::new().run_bytecode(&dump(&proto, false)?)?;
        Ok(())
    }

    #[test]
    fn named_varargs_read_the_mutated_table() -> Result<()> {
        let p = Proto {
            flags: 2,
            max_stack: 3,
            code: vec![
                abc("VARARGPREP", 0, 0, 0)?,
                abc("LOADTRUE", 1, 0, 0)?,
                abc("SETI", 0, 1, 1)?,
                Instruction::abc("VARARG", 1, 0, 0, true)?.0,
                abc("RETURN", 1, 0, 0)?,
            ],
            ..Proto::default()
        };
        let vals = Lua::default().run_bytecode_with_args(&dump(&p, true)?, &[vec![1], vec![2]])?;
        assert_eq!(vals, [Value::Bool(true), Value::bytes(vec![2])]);
        Ok(())
    }

    #[test]
    fn resuming_an_instruction_hook_uses_the_already_charged_step() -> Result<()> {
        let proto = Proto {
            max_stack: 2,
            code: vec![abc("LOADTRUE", 0, 0, 0)?, abc("RETURN0", 0, 0, 0)?],
            ..Proto::default()
        };
        let mut frame = Frame::new(Rc::new(ByteFn::loaded(proto, Value::Nil)), vec![])?;
        let mut vm = Lua::new();
        vm.debug_state.hook_enabled = true;
        // Inject the result of a yielding hook so only register VM steps
        // contribute to the budget in this test.
        vm.debug_state.hook_yield = true;
        vm.set_budget(Some(0));

        assert_eq!(
            vm.step_frame_inner(&mut frame).err().as_deref(),
            Some("execution budget exceeded")
        );
        assert!(vm.debug_state.hook_yield);
        assert_eq!(frame.pc, 0);

        vm.set_budget(Some(1));
        assert!(matches!(vm.step_frame_inner(&mut frame)?, Step::HookYield));
        assert_eq!(vm.budget, Some(0));
        assert_eq!(frame.pc, 0);

        assert_eq!(
            vm.step_frame_inner(&mut frame).err().as_deref(),
            Some("execution budget exceeded")
        );
        assert_eq!(frame.pc, 1);
        assert_eq!(frame.read(0)?, Value::Bool(true));
        assert!(!frame.paused_hook());
        Ok(())
    }

    #[test]
    fn resuming_an_arithmetic_hook_uses_live_operands_before_the_next_tick() -> Result<()> {
        let helper = Instruction(abc("MMBINI", 2, 129, 6)?);
        let proto = Proto {
            max_stack: 3,
            code: vec![abc("ADDI", 1, 2, 129)?, helper.0, abc("RETURN1", 1, 0, 0)?],
            ..Proto::default()
        };
        let function = Rc::new(ByteFn::loaded(proto, Value::Nil));
        for (results, expected) in [
            (vec![], Value::Nil),
            (vec![Value::Int(42)], Value::Int(42)),
            (vec![Value::Int(42), Value::Int(99)], Value::Int(42)),
        ] {
            let mut vm = Lua::new();
            let mut values = vm.run(
                br#"
                local handler = function() return 42 end
                return setmetatable({}, {__add = handler}), handler
            "#,
            )?;
            let handler = values.pop().unwrap();
            let operand = values.pop().unwrap();
            let mut frame = Frame::new(function.clone(), vec![])?;
            frame.pc = 2;
            frame.write(0, Value::Int(11))?;
            frame.write(1, Value::Int(22))?;
            // The first opcode and hook have run. The suspended hook can
            // change the operand before the helper looks up the metamethod.
            assert!(matches!(
                frame.suspension.pause_hook(Pause::Arithmetic(helper, 1)),
                Step::HookYield
            ));
            frame.write(2, operand.clone())?;
            frame.accept(vec![Value::Bool(false)])?;
            vm.set_budget(Some(0));
            match vm.step_frame_inner(&mut frame)? {
                Step::Call(callee, args, _) => {
                    assert_eq!(callee, handler);
                    assert_eq!(args, [operand.clone(), Value::Int(2)]);
                }
                _ => panic!("expected the arithmetic metamethod call"),
            }
            assert!(!frame.paused_hook());
            assert_eq!(frame.pc, 2);
            assert_eq!(frame.read(1)?, Value::Int(22));

            frame.accept(results)?;
            assert_eq!(
                frame.accept(vec![Value::Int(100)]).err().as_deref(),
                Some("no suspended call")
            );
            assert_eq!(frame.read(0)?, Value::Int(11));
            assert_eq!(frame.read(1)?, expected);
            assert_eq!(frame.read(2)?, operand);
            assert_eq!(
                vm.step_frame_inner(&mut frame).err().as_deref(),
                Some("execution budget exceeded")
            );
            assert_eq!(frame.pc, 2);

            vm.set_budget(Some(1));
            assert!(matches!(
                vm.step_frame_inner(&mut frame)?,
                Step::End(ByteExit::Return(values)) if values == [expected]
            ));
            assert_eq!(frame.pc, 3);
        }
        Ok(())
    }

    #[test]
    fn instruction_boundary_services_gc_without_hooks_or_budget() -> Result<()> {
        let mut vm = Lua::new();
        let proto = Proto {
            max_stack: 2,
            code: vec![abc("RETURN0", 0, 0, 0)?],
            ..Proto::default()
        };
        let mut frame = Frame::new(Rc::new(ByteFn::loaded(proto, Value::Nil)), vec![])?;
        vm.collector.charge(usize::MAX);
        assert!(vm.gc_checkpoint_due());
        assert!(matches!(vm.step_frame_inner(&mut frame)?, Step::End(_)));
        assert!(!vm.gc_checkpoint_due());
        Ok(())
    }

    #[test]
    fn invalid_operands_and_budget() -> Result<()> {
        let mut vm = Lua::new();
        for word in [
            abc("MOVE", 0, 5, 0)?,
            abc("JMP", 0, 0, 0)?,
            abc("LOADK", 1, 0, 0)?,
        ] {
            let p = Proto {
                max_stack: 2,
                code: vec![word],
                ..Proto::default()
            };
            assert!(vm.run_bytecode(&dump(&p, true)?).is_err());
        }
        let p = Proto {
            max_stack: 2,
            code: vec![abc("JMP", 0, 0, 0)? | (16_777_214 << 7)],
            ..Proto::default()
        };
        vm.set_budget(Some(10));
        assert_eq!(
            vm.run_bytecode(&dump(&p, true)?),
            Err("execution budget exceeded".into())
        );
        Ok(())
    }

    // A binary chunk equivalent to "return step(...)". Use a hand-built
    // instruction stream so the test does not rely on compiler optimizations.
    fn relay_chunk() -> Result<Vec<u8>> {
        dump(
            &Proto {
                flags: 1,
                max_stack: 2,
                constants: vec![Constant::Bytes(b"step".to_vec().into())],
                upvalues: vec![Upvalue::default()],
                code: vec![
                    abc("VARARGPREP", 0, 0, 0)?,
                    abc("GETTABUP", 0, 0, 0)?,
                    abc("VARARG", 1, 0, 0)?,
                    abc("TAILCALL", 0, 0, 1)?,
                ],
                ..Proto::default()
            },
            true,
        )
    }

    #[test]
    fn binary_and_source_tail_calls_share_a_trampoline() -> Result<()> {
        let mut vm = Lua::new();
        vm.set_budget(Some(100_000));
        let data = relay_chunk()?;
        vm.set_function("chunk", move |_| Ok(vec![Value::bytes(data.clone())]));
        let result = vm.run(
            br#"
            relay = assert(load(chunk(), nil, "b"))
            function step(n, ...)
                if n == 0 then return ... end
                return relay(n - 1, ...)
            end
            return relay(2000, 99, nil, 7)
        "#,
        )?;
        assert_eq!(result, [Value::Int(99), Value::Nil, Value::Int(7)]);
        Ok(())
    }

    #[test]
    fn binary_tail_calls_charge_every_frame_and_recover() -> Result<()> {
        let mut vm = Lua::new();
        let chunk = relay_chunk()?;
        let data = chunk.clone();
        vm.set_function("chunk", move |_| Ok(vec![Value::bytes(data.clone())]));
        vm.run(b"step = assert(load(chunk(), nil, 'b'))")?;
        vm.set_budget(Some(10_000));
        assert_eq!(
            vm.run_bytecode(&chunk),
            Err("execution budget exceeded".into())
        );
        vm.set_budget(Some(100));
        vm.set_function("step", |args| Ok(args.to_vec()));
        let args = [b"a".to_vec(), b"b".to_vec()];
        let result = vm.run_bytecode_with_args(&chunk, &args)?;
        assert_eq!(result, args.map(Value::bytes));
        Ok(())
    }
}

#[test]
fn concatenation_drives_weak_table_collection() -> Result<()> {
    let src = br#"
        local weak = setmetatable({{}}, {__mode='v'})
        local n = 0
        while weak[1] and n < 30000 do
            local s = n..n..n..n
            n = n+1
        end
        assert(not weak[1])
    "#;
    let proto = crate::codegen::compile_chunk(src, b"=weak")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&proto, true)?)?;
    Ok(())
}

#[test]
fn close_handler_sees_repeat_locals() -> Result<()> {
    let src = br#"
        local names = {}
        local function test(done)
            repeat
                local first
                local last <close> = setmetatable({}, {__close=function()
                    names[#names+1] = debug.getlocal(2,2)
                    names[#names+1] = debug.getlocal(2,3)
                    done = true
                end})
            until done
        end
        test(false)
        assert(table.concat(names, ',')=='first,last,first,last')
    "#;
    let proto = crate::codegen::compile_chunk(src, b"=repeat")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}

#[test]
fn pending_count_validates_partial_spills_and_empty_results() {
    assert_eq!(pending_count(0, 0, 0, 0), Some(0));
    assert_eq!(pending_count(2, 1, 3, 0), None);
    assert_eq!(pending_count(3, 4, 2, 2), None);
    assert_eq!(pending_count(1, 5, 2, 3), Some(4));
    assert_eq!(pending_count(1, 6, 2, 3), None);
    assert_eq!(
        pending_count(1, usize::MAX, 2, usize::MAX),
        Some(usize::MAX - 1)
    );
}

#[test]
fn a_deeper_failure_detaches_outer_close_markers_before_unwinding() -> Result<()> {
    let source = br#"
local mt={__close=function(s,e) print(s.tag,e) end}
local function test(which)
 local first <close> = setmetatable({tag='old'},mt)
 local function capture() return first end
 local guard={__close=function(t,e)
    debug.setupvalue(capture,1,setmetatable({tag='new'},mt))
    collectgarbage()
 end}
 if which==1 then
   local second <close> = setmetatable({},guard)
   error('oops',0)
 else
   local function nested()
      local third <close> = setmetatable({},guard)
      error('oops',0)
   end
   nested()
 end
end
for i=1,2 do
 print(pcall(test,i))
 coroutine.wrap(function() print(pcall(test,i)) end)()
end
"#;
    let mut vm = Lua::new();
    vm.run(source)?;
    let expected = b"old\toops\nfalse\toops\n".repeat(4);
    assert_eq!(vm.take_output(), expected);
    let p = crate::codegen::compile_chunk(source, b"=nested-error")?;
    vm.run_bytecode(&crate::chunk::dump(&p, false)?)?;
    assert_eq!(vm.take_output(), expected);
    Ok(())
}
