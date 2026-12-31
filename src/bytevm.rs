//! Checked register execution for Lua 5.5 binary chunks.
#[path = "register_loop.rs"]
pub(super) mod register_loop;

use super::locals::{extra_field, shared_extra, with_extra};
use super::meta::Operation;
use super::{Key, Lua, Rc, RefCell, Result, Slot, Value, Values, at, table_id, truth};
use crate::chunk::{Constant, Proto, Upvalue};
use crate::opcode::{Instruction, Opcode};

pub(super) enum ByteExit {
    Return(Values),
    TailCall(Value, Values),
}

#[derive(Default)]
struct CloseStack {
    registers: Vec<usize>,
    values: Vec<Slot>,
}

type PendingClose = Option<(usize, Option<usize>)>;

enum CloseAction {
    Continue,
    Call(Slot),
    Return(usize),
}

// The live registers hold the results throughout closing. Store only
// their count, so debugger writes can release overwritten objects.
#[inline]
fn advance_close(closers: &mut CloseStack, pending: &mut PendingClose) -> CloseAction {
    let Some((level, _)) = pending.as_ref() else {
        return CloseAction::Continue;
    };
    if let Some(value) = closers.pop_from(*level) {
        return CloseAction::Call(value);
    }
    match pending.take() {
        Some((_, Some(values))) => CloseAction::Return(values),
        _ => CloseAction::Continue,
    }
}

fn pending_count(begin: usize, end: usize, regs: usize, spill: usize) -> Option<usize> {
    if begin > regs || end < begin || (end > regs && end - regs > spill) {
        return None;
    }
    Some(end - begin)
}

fn live_result(cell: &Slot) -> Value {
    cell.borrow().clone()
}

// Validate the entire saved interval before replacing any pending value.
fn commit_return(start: usize, regs: &[Slot], values: &mut [Value]) -> Option<()> {
    let end = start.checked_add(values.len())?;
    if end > regs.len() {
        return None;
    }
    let mut i = 0;
    while i < values.len() {
        values[i] = live_result(&regs[start + i]);
        i += 1;
    }
    Some(())
}

fn rebind_closers(
    registers: &[usize],
    cells: &mut [Slot],
    current: &[Slot],
    base: usize,
) -> Option<()> {
    let mut i = registers.len();
    while i != 0 {
        i -= 1;
        let reg = registers[i];
        if reg < base {
            return Some(());
        }
        *cells.get_mut(i)? = current.get(reg)?.clone();
    }
    Some(())
}

impl CloseStack {
    fn add(&mut self, vm: &Lua, reg: usize, cell: &Slot, value: &Value, name: &str) -> Result<()> {
        if matches!(self.registers.last(), Some(&last) if last >= reg) {
            return Err("out of order to-be-closed register".into());
        }
        if vm.needs_close(name, value)? {
            self.values.push(cell.clone());
            self.registers.push(reg);
        }
        Ok(())
    }

    fn pop_from(&mut self, reg: usize) -> Option<Slot> {
        if *self.registers.last()? < reg {
            return None;
        }
        self.registers.pop();
        self.values.pop()
    }
}

#[derive(Clone)]
pub(super) struct ByteFn {
    pub(super) origin: crate::codegen::Origin,
    pub(super) proto: Proto,
    pub(super) upvalues: Vec<Slot>,
}

fn bind_slots(
    items: &[Upvalue],
    registers: &[Slot],
    inherited: &[Slot],
) -> std::result::Result<Vec<Slot>, &'static str> {
    let mut slots = Vec::with_capacity(items.len());
    while slots.len() < items.len() {
        let item = &items[slots.len()];
        let i = usize::from(item.index);
        let slot = if item.in_stack {
            registers.get(i).ok_or("invalid register")?
        } else {
            inherited.get(i).ok_or("invalid upvalue")?
        };
        slots.push(slot.clone());
    }
    Ok(slots)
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

enum Destination {
    Results(usize, usize),
    Register(usize),
    Test(bool),
    Discard,
}

fn error_argument(
    waiting: &Option<Destination>,
    callee: usize,
    operands: usize,
    len: usize,
) -> Option<usize> {
    let Some(Destination::Results(start, _)) = waiting else {
        return None;
    };
    if *start != callee || operands == 1 {
        return None;
    }
    let arg = start.checked_add(1)?;
    if arg < len { Some(arg) } else { None }
}

pub(super) enum Step {
    HookYield,
    Call(Value, Values, Option<(&'static str, &'static str)>),
    End(ByteExit),
}

enum Pause {
    Instruction,
    Arithmetic(Instruction, usize),
}

// A hook runs before its instruction. A paired arithmetic helper has
// already consumed its first opcode and must retain the result slot.
// A hook yield first consumes the discarded call results, then resumes
// the paused instruction without fetching its opcode again.
#[derive(Default)]
struct Suspension {
    waiting: Option<Destination>,
    paused_hook: Option<Pause>,
}

impl Suspension {
    fn pause_hook(&mut self, point: Pause) -> Step {
        self.paused_hook = Some(point);
        self.waiting = Some(Destination::Discard);
        Step::HookYield
    }

    fn take_destination(&mut self) -> Result<Destination> {
        self.waiting
            .take()
            .ok_or_else(|| "no suspended call".into())
    }
}

/// A frame owns every value needed to continue after a CALL, including
/// open results, captured registers and pending scope-exit handlers.
pub(super) struct Frame {
    function: Rc<ByteFn>,
    pub(super) owner: Option<usize>,
    #[cfg(feature = "c-host")]
    // Last committed API top, even while the peer borrows its stack.
    pub(super) exposed_error: Option<std::cell::Cell<usize>>,
    varargs: Option<super::locals::Extra>,
    suspension: Suspension,
    pub(super) native_dispatch: bool,
    concat: Option<(u16, u16)>,
    closers: CloseStack,
    // A yielding __close may suspend either CLOSE or RETURN. The latter
    // keeps the original result count across all handler calls. The
    // final values are read back from the detached live registers.
    closing: PendingClose,
    mark: Option<super::gc::Mark>,
    regs: Rc<Vec<Slot>>,
    pc: usize,
    top: Option<usize>,
    // Values past maxstacksize cannot be operands of a regular instruction.
    // Plain scalars here need neither a GC root nor a separately shared slot.
    spill: Spill,
    // CALL clears everything above its arguments. Retain the logical
    // extent for debug hooks without rewriting an already-cleared tail.
    spill_extent: usize,
}

// Owned results can stay in their original allocation. The prefix is
// moved into ordinary register cells and its vacant slots hold only nil.
// The remaining values are always scalars with no GC edges.
#[derive(Default)]
struct Spill {
    buffer: Values,
    prefix: usize,
    // A borrowed vararg list or a caller's temporary snapshot may have
    // a long run of nil slots before its first actual value.
    holes: usize,
    // Unlike holes, these nils are physically present in an adopted
    // tail. Truncation can shorten the known run. Any overwrite drops it.
    known_nils: usize,
}

fn split_holes(len: usize, holes: usize) -> (usize, usize) {
    (len.min(holes), len.saturating_sub(holes))
}

fn hole_prefix(tail: &[Value]) -> usize {
    if tail.len() < 256 {
        return 0;
    }
    let mut n = 0;
    while n < tail.len() && matches!(tail[n], Value::Nil) {
        n += 1;
    }
    n
}

fn snapshot_holes(tail: &[Value], known: usize) -> usize {
    if known == 0 {
        hole_prefix(tail)
    } else if tail.len() < 256 {
        0
    } else {
        known.min(tail.len())
    }
}

fn scalar_prefix(tail: &[Value]) -> Option<usize> {
    let holes = hole_prefix(tail);
    tail[holes..].iter().all(scalar).then_some(holes)
}

// Both lengths partition one existing argument slice.
fn argument_gap(fixed: usize, holes: usize) -> std::ops::Range<usize> {
    holes..holes + fixed
}

// Binding fixed parameters consumes a prefix of the argument vector.
// Where the varargs start with nils, keep them in the vacated slots and
// shift only the suffix after the run. No register or debug view aliases
// this owned buffer until after binding.
pub(super) fn bind_arguments(
    mut args: Values,
    fixed: usize,
    variadic: bool,
    mut bind: impl FnMut(usize, Value),
) -> Values {
    if variadic && fixed != 0 && fixed < args.len() {
        let holes = hole_prefix(&args[fixed..]);
        if holes != 0 {
            for (i, value) in args[..fixed].iter_mut().enumerate() {
                bind(i, std::mem::replace(value, Value::Nil));
            }
            // The first fixed + holes elements are now all nil. Removing
            // the last fixed of them leaves exactly holes before the suffix.
            args.drain(argument_gap(fixed, holes));
            return args;
        }
    }
    let mut args = args.into_iter();
    for i in 0..fixed {
        bind(i, args.next().unwrap_or(Value::Nil));
    }
    if !variadic {
        return Vec::new();
    }
    args.collect()
}

impl Spill {
    fn tail(&self) -> &[Value] {
        &self.buffer[self.prefix..]
    }

    fn len(&self) -> usize {
        self.holes + self.tail().len()
    }

    fn truncate(&mut self, len: usize) {
        let (holes, keep) = split_holes(len, self.holes);
        self.holes = holes;
        if keep < self.tail().len() {
            self.buffer.truncate(self.prefix + keep);
        }
    }

    fn expand(&mut self) {
        if self.holes != 0 {
            let len = self.len();
            self.buffer.resize(len, Value::Nil);
            self.buffer.rotate_right(self.holes);
            self.holes = 0;
        }
    }

    fn overwrite(&mut self, tail: &[Value], holes: usize) {
        self.known_nils = 0;
        if self.len() > tail.len() {
            self.expand();
            self.buffer[self.prefix..][..tail.len()].clone_from_slice(tail);
        } else {
            self.prefix = 0;
            self.holes = holes;
            self.buffer.clear();
            self.buffer.extend_from_slice(&tail[holes..]);
        }
    }

    // Try the visible suffix first. A selection starting in the nil run
    // needs all its holes, even when the result list consists solely of nil.
    fn select(&mut self, vm: &Lua, index: &Value, len: usize, used: usize) -> Option<Values> {
        let (_, keep) = split_holes(used, self.holes);
        let tail = self.tail().get(..keep)?;
        let values = vm.select_tail(index, len, tail);
        if values.is_some() || self.holes == 0 {
            return values;
        }
        self.expand();
        vm.select_tail(index, len, self.tail().get(..used)?)
    }
}

fn scalar(v: &Value) -> bool {
    matches!(
        v,
        Value::Nil | Value::Bool(_) | Value::Int(_) | Value::Float(_)
    )
}

// Reuse the incoming allocation only when it overwrites every live spill
// value. Otherwise the untouched suffix must remain observable to hooks.
fn adopt_prefix(start: usize, count: usize, registers: usize, old: usize) -> Option<usize> {
    let fixed = registers.checked_sub(start)?;
    let tail = count.checked_sub(fixed)?;
    (tail != 0 && tail >= old).then_some(fixed)
}

fn return_len(range: (usize, usize), registers: usize, spill: (usize, usize)) -> Option<usize> {
    let (begin, end) = range;
    let (prefix, tail) = spill;
    let aligned = registers.checked_sub(begin) == Some(prefix);
    if aligned && end > registers && end - registers <= tail {
        Some(end - begin)
    } else {
        None
    }
}

// Fixed results encode their arity plus one. Only an open consumer
// consumes the top established by the preceding producer.
fn result_end(top: &mut Option<usize>, start: usize, count: usize) -> Option<usize> {
    if count == 0 {
        top.take()
    } else {
        start.checked_add(count - 1)
    }
}

fn split_range(end: usize, registers: usize) -> (usize, usize) {
    (end.min(registers), end.saturating_sub(registers))
}

// These transitions are shared with the control-flow harnesses. A jump's
// offset is relative to the next word, including the JMP in a test pair.
fn fetch_word(code: &[u32], pc: &mut usize) -> Option<Instruction> {
    let word = *code.get(*pc)?;
    *pc += 1;
    Some(Instruction(word))
}

fn fetch_arithmetic(code: &[u32], pc: &mut usize) -> Result<Instruction> {
    let helper = fetch_word(code, pc).ok_or("missing instruction")?;
    if !matches!(
        helper.opcode()?,
        Opcode::Mmbin | Opcode::Mmbini | Opcode::Mmbink
    ) {
        return Err("arithmetic opcode missing metamethod instruction".into());
    }
    Ok(helper)
}

fn arithmetic_operands(r: &Frame, helper: Instruction) -> Result<(Value, Value)> {
    let x = r.read(helper.a())?;
    let opcode = helper.opcode()?;
    let y = match opcode {
        Opcode::Mmbini => Value::Int(helper.sb()),
        Opcode::Mmbink => r.constant(helper.b())?,
        _ => r.read(helper.b())?,
    };
    if helper.k() && opcode != Opcode::Mmbin {
        Ok((y, x))
    } else {
        Ok((x, y))
    }
}

// MMBIN has two registers and ignores k. For MMBINI/K the flip
// exchanges the sole register with an unnameable immediate or constant.
fn blame_register(a: usize, b: usize, registers: bool, flip: bool, second: bool) -> Option<usize> {
    if registers {
        Some(if second { b } else { a })
    } else if flip == second {
        Some(a)
    } else {
        None
    }
}

fn fetch_extra(code: &[u32], pc: &mut usize) -> Result<usize> {
    let word = fetch_word(code, pc).ok_or("missing instruction")?;
    if word.opcode()? != Opcode::Extraarg {
        return Err("expected EXTRAARG".into());
    }
    Ok(word.ax())
}

fn jump_pc(pc: &mut usize, len: usize, offset: i64) -> Result<()> {
    *pc = crate::validate::branch_target(*pc, offset, len).ok_or("invalid jump target")?;
    Ok(())
}

fn native_tail_return(code: &[u32], pc: usize, base: usize) -> Result<bool> {
    let Some(&word) = code.get(pc) else {
        return Ok(false);
    };
    let ret = Instruction(word);
    Ok(ret.opcode()? == Opcode::Return && ret.a() == base && ret.b() == 0)
}

fn paired_jump(code: &[u32], pc: &mut usize) -> Result<()> {
    let branch = fetch_word(code, pc).ok_or("missing instruction")?;
    if branch.opcode()? != Opcode::Jmp {
        return Err("expected conditional jump".into());
    }
    jump_pc(pc, code.len(), branch.sj())
}

fn open_top(start: usize, results: usize) -> Option<usize> {
    start.checked_add(results)
}

#[cfg(kani)]
#[path = "bytevm_proofs.rs"]
mod verification;

impl Frame {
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

    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) fn bridge_error_slots(&self, error: Option<&Value>) -> Values {
        let mut slots: Values = self.regs.iter().map(|slot| slot.borrow().clone()).collect();
        if let Some(Value::Bytes(message)) = error
            && let Some(label) = self.operand_label()
            && message.ends_with(label.as_bytes())
        {
            slots.push(super::bytes(&label));
        }
        slots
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
    ) -> Option<Values> {
        if debug.stack.last()? != &Value::Function(self.owner?) {
            return None;
        }
        let pc = self.pc.checked_sub(1)?;
        let mut slots: Values = self.regs.iter().map(|cell| cell.borrow().clone()).collect();
        if let Some(label) = self.operand_label() {
            if message.ends_with(" value") {
                message.push_str(&label);
            }
            if message.ends_with(&label) {
                slots.push(super::bytes(&label));
            }
        }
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
        Some(slots)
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
        locals
    }

    pub(super) fn last_instruction(&self) -> Option<(Rc<ByteFn>, usize)> {
        Some((self.function.clone(), self.pc.checked_sub(1)?))
    }

    pub(super) fn new(function: Rc<ByteFn>, args: Values) -> Result<Self> {
        let fixed = usize::from(function.proto.num_params);
        let size = usize::from(function.proto.max_stack);
        if fixed > size {
            return Err("function arguments exceed frame".into());
        }
        let mut regs = Vec::with_capacity(size);
        let variadic = function.proto.flags & 3 != 0;
        let extra = bind_arguments(args, fixed, variadic, |_, v| regs.push(slot(v)));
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
            pc: 0,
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

    fn refresh(&mut self, vm: &mut Lua) {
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
                | "math.min" | "math.max",
            ) => {}
            Value::Native(name @ ("pcall" | "xpcall")) if Lua::valid_protection(name, args) => {}
            Value::Native("coroutine.resume") if matches!(args.first(), Some(Value::Thread(_))) => {
            }
            _ => return false,
        }
        let (Some(mark), Some(Destination::Results(a, _))) = (self.mark, &self.suspension.waiting)
        else {
            return false;
        };
        let mut moved = false;
        let first = *a + 1;
        for (i, cell) in self.regs.iter().enumerate().skip(first).take(args.len()) {
            if !matches!(
                *cell.borrow(),
                Value::Table(_) | Value::Function(_) | Value::Thread(_) | Value::Userdata(_)
            ) || !vm.roots.temporary(mark, i, cell)
            {
                continue;
            }
            // Scalar-only calls never need a second function lookup or
            // instruction decode. Validate once, before the first write.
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
                vm.byte_functions.contains_key(id)
                    || vm.functions.get(*id).is_some_and(Option::is_some)
                    || vm.threads.wrapper(*id).is_some()
            }
            Value::Native(
                "pcall" | "xpcall" | "coroutine.resume" | "string.gsub" | "string.format" | "print"
                | "tostring" | "pairs" | "ipairsaux" | "math.min" | "math.max",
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

    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) fn park_bridge(&mut self, roots: &mut super::gc::Roots, leaf: bool) {
        if let Some(mark) = self.mark.take() {
            roots.restore(mark);
        }
        if leaf {
            self.exposed_error = Some(std::cell::Cell::new(self.regs.len()));
        }
    }

    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) fn retain_throw_closers(&mut self, vm: &mut Lua) {
        vm.retain_loader_closers(&mut self.closers.values);
    }

    pub(super) fn normal_close(&self) -> bool {
        self.closing.is_some()
    }

    pub(super) fn paused_hook(&self) -> bool {
        self.suspension.paused_hook.is_some()
    }

    pub(super) fn accept(&mut self, results: Values) -> Result<()> {
        match self.suspension.take_destination()? {
            Destination::Results(start, count) => self.store_owned(start, count, results),
            dest => self.complete(dest, at(&results, 0)),
        }
    }

    fn complete(&mut self, dest: Destination, value: Value) -> Result<()> {
        match dest {
            Destination::Register(reg) => self.write(reg, value),
            Destination::Test(expected) if truth(&value) != expected => self.jump(1),
            Destination::Test(_) => self.next_jump(),
            Destination::Discard => Ok(()),
            Destination::Results(start, count) => self.store_results(start, count, &[value]),
        }
    }

    fn evaluate_visible(
        &mut self,
        op: Operation,
        dest: Destination,
        debug: &mut super::debug::DebugState,
    ) -> Result<Option<Step>> {
        if let Operation::Call(_, _, event) = &op {
            // Metamethods run above the caller frame, except CONCAT
            // which uses the current right edge of its shrinking run.
            let pair = match (&dest, *event) {
                (Destination::Register(left), "concat") => Some(*left),
                _ => None,
            };
            let (pc, limit) =
                metamethod_site(self.pc, usize::from(self.function.proto.max_stack), pair);
            if let Some(locals) = debug.locals.last_mut() {
                locals.registers(&self.function, pc, &self.regs, self.varargs.as_ref(), limit);
            }
            debug.byte_line(self.function.clone(), pc);
        }
        self.evaluate(op, dest)
    }

    fn evaluate(&mut self, op: Operation, dest: Destination) -> Result<Option<Step>> {
        match op {
            Operation::Ready(v) => {
                self.complete(dest, v)?;
                Ok(None)
            }
            Operation::Call(f, args, event) => {
                self.suspension.waiting = Some(dest);
                Ok(Some(Step::Call(f, args, Some((event, "metamethod")))))
            }
        }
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

    pub(super) fn next_closer(&mut self) -> Option<Value> {
        self.closers.pop_from(0).map(|cell| cell.borrow().clone())
    }

    pub(super) fn close<T>(self, vm: &mut Lua, outcome: Result<T>) -> Result<T> {
        let result = vm.unwind(self.closers.values, outcome);
        if let Some(mark) = self.mark {
            vm.roots.restore(mark);
        }
        result
    }

    fn fetch(&mut self) -> Result<Instruction> {
        fetch_word(&self.function.proto.code, &mut self.pc)
            .ok_or_else(|| "missing instruction".into())
    }

    fn extra(&mut self) -> Result<usize> {
        fetch_extra(&self.function.proto.code, &mut self.pc)
    }

    // Lua executes the jump paired with a test in the same dispatch,
    // including when resuming a comparison metamethod. It has no hook event.
    fn next_jump(&mut self) -> Result<()> {
        paired_jump(&self.function.proto.code, &mut self.pc)
    }

    fn jump(&mut self, offset: i64) -> Result<()> {
        jump_pc(&mut self.pc, self.function.proto.code.len(), offset)
    }

    fn reg(&self, n: usize) -> Result<&Slot> {
        self.regs.get(n).ok_or_else(|| "invalid register".into())
    }

    fn read(&self, n: usize) -> Result<Value> {
        Ok(self.reg(n)?.borrow().clone())
    }

    fn write(&self, n: usize, v: Value) -> Result<()> {
        self.reg(n)?.replace(v);
        Ok(())
    }

    fn constant(&self, n: usize) -> Result<Value> {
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

    fn range(&self, begin: usize, end: usize) -> Result<Values> {
        let (fixed_end, spill_end) = split_range(end, self.regs.len());
        let fixed = self
            .regs
            .get(begin..fixed_end)
            .ok_or("invalid register range")?;
        let (holes, keep) = split_holes(spill_end, self.spill.holes);
        let tail = self
            .spill
            .tail()
            .get(..keep)
            .ok_or("invalid open result range")?;
        let mut values = Vec::with_capacity(fixed.len() + spill_end);
        values.extend(fixed.iter().map(|v| v.borrow().clone()));
        values.resize(values.len() + holes, Value::Nil);
        values.extend_from_slice(tail);
        Ok(values)
    }

    // For RETURN the frame is leaving without any pending close method.
    // For CALL the caller stays live. Keep a compact independent snapshot
    // of a sparse tail for later hooks and pass the original allocation
    // to the callee. In both cases re-read the shared fixed cells.
    fn transfer_range(&mut self, begin: usize, end: usize, returning: bool) -> Result<Values> {
        let layout = (self.spill.prefix, self.spill.tail().len());
        if self.spill.holes == 0
            && let Some(len) = return_len((begin, end), self.regs.len(), layout)
        {
            let saved = if returning {
                self.spill_extent = 0;
                Spill::default()
            } else {
                let tail = &self.spill.tail()[..end - self.regs.len()];
                let holes = snapshot_holes(tail, self.spill.known_nils);
                if holes <= tail.len() / 2 {
                    return self.range(begin, end);
                }
                Spill {
                    buffer: tail[holes..].to_vec(),
                    prefix: 0,
                    holes,
                    known_nils: 0,
                }
            };
            let mut values = std::mem::replace(&mut self.spill, saved).buffer;
            values.truncate(len);
            for (dst, cell) in values.iter_mut().zip(&self.regs[begin..]) {
                *dst = cell.borrow().clone();
            }
            return Ok(values);
        }
        self.range(begin, end)
    }

    // Debug hooks can read and replace even temporary values. Materialize
    // before exposing the frame, or if a later open list needs GC roots.
    fn materialize_spill(&mut self) {
        if self.spill_extent != 0 {
            let regs = Rc::make_mut(&mut self.regs);
            let end = regs.len() + self.spill_extent;
            let spill = std::mem::take(&mut self.spill);
            regs.resize_with(regs.len() + spill.holes, || slot(Value::Nil));
            regs.extend(spill.buffer.into_iter().skip(spill.prefix).map(slot));
            regs.resize_with(end, || slot(Value::Nil));
            self.spill_extent = 0;
        }
    }

    fn save_concat(&mut self, start: usize, end: usize) -> Result<()> {
        self.concat = Some(concat_window(start, end).ok_or("invalid concat window")?);
        Ok(())
    }

    fn end(&mut self, start: usize, count: usize) -> Result<usize> {
        result_end(&mut self.top, start, count).ok_or_else(|| "missing open result list".into())
    }

    fn store_owned(&mut self, start: usize, count: usize, mut vals: Values) -> Result<()> {
        let old = self.spill.len();
        if count == 0
            && let Some(fixed) = adopt_prefix(start, vals.len(), self.regs.len(), old)
            && let Some(known_nils) = scalar_prefix(&vals[fixed..])
        {
            let end = open_top(start, vals.len()).ok_or("open result overflow")?;
            for (cell, value) in self.regs[start..].iter().zip(&mut vals) {
                cell.replace(std::mem::replace(value, Value::Nil));
            }
            self.top = Some(end);
            self.spill_extent = self.spill_extent.max(vals.len() - fixed);
            self.spill = Spill {
                buffer: vals,
                prefix: fixed,
                holes: 0,
                known_nils,
            };
            return Ok(());
        }
        self.store_results(start, count, &vals)
    }

    fn store_results(&mut self, start: usize, count: usize, vals: &[Value]) -> Result<()> {
        let n = if count == 0 {
            if start > self.regs.len() {
                return Err("invalid result register".into());
            }
            let end = open_top(start, vals.len()).ok_or("open result overflow")?;
            self.top = Some(end);
            if end > self.regs.len() {
                let fixed = self.regs.len() - start;
                let tail = &vals[fixed..];
                let holes = hole_prefix(tail);
                if tail[holes..].iter().all(scalar) {
                    // Keep any slots above the new top until CALL clears
                    // them. A shorter result list does not write those slots.
                    self.spill_extent = self.spill_extent.max(tail.len());
                    self.spill.overwrite(tail, holes);
                    fixed
                } else {
                    self.materialize_spill();
                    if end > self.regs.len() {
                        Rc::make_mut(&mut self.regs).resize_with(end, || slot(Value::Nil));
                    }
                    vals.len()
                }
            } else {
                vals.len()
            }
        } else {
            self.top = None;
            count - 1
        };
        for i in 0..n {
            self.write(start + i, at(vals, i))?;
        }
        Ok(())
    }
}

// Both operands are byte-sized. Even before checking maxstacksize
// the initial end is at most 510. Every continuation shrinks the window.
fn concat_window(start: usize, end: usize) -> Option<(u16, u16)> {
    if start < end && end - start >= 2 && end <= u16::MAX as usize {
        Some((start as u16, end as u16))
    } else {
        None
    }
}

// Reduce the rightmost remaining pair. Its left slot becomes the
// right operand on the next visit, including after a yielding __concat.
fn concat_pair(start: usize, end: usize) -> (usize, usize, bool) {
    (end - 2, end - 1, end > start + 2)
}

fn metamethod_site(pc: usize, frame: usize, pair: Option<usize>) -> (usize, usize) {
    let limit = match pair {
        Some(left) => left.saturating_add(2).min(frame),
        None => frame,
    };
    (pc.saturating_sub(1), limit)
}

// SETLIST always writes from the first slot after its encoded base.
fn list_key(base: i64, i: usize) -> i64 {
    base + i as i64 + 1
}

fn primitive_integer(op: Opcode, x: i64, y: i64) -> Option<i64> {
    match op {
        Opcode::Add | Opcode::Addi | Opcode::Addk => Some(x.wrapping_add(y)),
        Opcode::Sub | Opcode::Subk => Some(x.wrapping_sub(y)),
        Opcode::Mul | Opcode::Mulk => Some(x.wrapping_mul(y)),
        _ => None,
    }
}

// Primitive +, - and * never consult metatables for two numbers. Preserve
// modulo-2^64 integer arithmetic and promote mixed pairs to Lua floats.
fn primitive_math(op: Opcode, lhs: &Value, rhs: &Value) -> Option<Value> {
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
    let (x, y) = match (lhs, rhs) {
        (Int(x), Int(y)) => return primitive_integer(op, *x, *y).map(Int),
        (Int(x), Float(y)) => (*x as f64, *y),
        (Float(x), Int(y)) => (*x, *y as f64),
        (Float(x), Float(y)) => (*x, *y),
        _ => return None,
    };
    Some(Float(match op {
        Add | Addi | Addk => x + y,
        Sub | Subk => x - y,
        Mul | Mulk => multiply(x, y),
        _ => return None,
    }))
}

fn arithmetic(op: Opcode) -> Option<&'static str> {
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
        // Bytecode frames have a function handle from entry. Debug
        // lookups read its prototype directly. Keep root_source for a
        // surrounding source frame whose handle is still lazy.
        let function = Rc::new(function);
        let main = self.alloc_function(None);
        self.byte_functions.insert(main, function.clone());
        self.debug_state.push(Value::Function(main));
        let result = self
            .run_proto(function, args, Some(main))
            .and_then(|exit| match exit {
                ByteExit::Return(values) => Ok(values),
                ByteExit::TailCall(target, args) => self.call(target, args),
            });
        let result = result.map_err(|err| self.command_error(err));
        self.debug_state.pop();
        self.collect_after_chunk(result.as_deref().unwrap_or_default());
        self.check_exit()?;
        result
    }

    pub(super) fn run_proto(
        &mut self,
        f: Rc<ByteFn>,
        args: Values,
        owner: Option<usize>,
    ) -> Result<ByteExit> {
        let mut frame = Frame::new(f, args)?;
        frame.owner = owner;
        let result = self.run_frame(&mut frame);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if matches!(result, Ok(ByteExit::Return(_)))
            && self.bridge_entry()
            && let Some(owner) = owner
            && let [.., caller, _] = self.debug_state.locals.as_slice()
        {
            frame.restore_caller(owner, caller);
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if result.is_err()
            && self.bridge_entry()
            && self.pending_error.is_none()
            && owner.is_some()
            && !frame.normal_close()
            && !self.threads.closing_self()
            && let Some(failure) = &mut self.threads.peer_failure
            && failure.id == self.threads.current
            && failure.deferred.is_empty()
        {
            frame.park_bridge(&mut self.roots, failure.bridge_frames.is_empty());
            failure.bridge_frames.push(frame);
            return result;
        }
        #[cfg(feature = "c-host")]
        if result.is_err()
            && self.direct_loader_frame()
            && owner.is_some()
            && ((self.pending_error.is_none()
                && self.debug_state.failed.as_ref().is_some_and(Vec::is_empty))
                || (self.pending_error.is_some()
                    && !frame.closers.values.is_empty()
                    && self.debug_state.sole_base_throw()))
            && !frame.normal_close()
            && !self.threads.closing_self()
            && let Some(failure) = &mut self.threads.peer_failure
            && failure.id == self.threads.current
            && failure.deferred.is_empty()
        {
            // The error belongs to this Lua frame. Transfer the registers
            // without carrying a root mark into another activation.
            if self.pending_error.is_some() {
                frame.release_error_argument();
            }
            if let Some(mark) = frame.mark.take() {
                self.roots.restore(mark);
            }
            failure.require_frame = Some(Box::new(frame));
            return result;
        }
        if let Err(message) = &result
            && frame.normal_close()
        {
            self.failed_normal_close(message);
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if result.is_err() && !frame.normal_close() {
            // A previous CALL may have published just the argument prefix.
            // Capture the failing instruction's live cells before unwinding.
            if self.debug_state.require_base.is_some()
                && self.debug_state.retry_depth == Some(self.native_depth)
                && self.debug_state.failed.is_some()
                && let Some((function, pc)) = frame.last_instruction()
                && let Some(locals) = self.debug_state.locals.last_mut()
            {
                *locals = frame.failed_locals(pc);
                self.debug_state.byte_line(function, pc);
            }
            self.retain_loader_closers(&mut frame.closers.values);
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
        if name.is_some() || !frame.release_arguments(self, &callee, &args) {
            return self.invoke_named(callee, args, name);
        }
        self.invoke_transferred(callee, args)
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
                    frame.accept(values)?
                }
                Step::HookYield => return Err("attempt to yield across a C-call boundary".into()),
                Step::End(exit) => return Ok(exit),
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
        self.error_location(0)
    }

    // Lua still marks a runtime error when the prototype has no source.
    #[cold]
    fn stripped_prefix(&mut self, r: &Frame) -> Option<Vec<u8>> {
        let prefix = self.instruction_prefix(r);
        if prefix.is_none() && r.function.proto.source.is_none() {
            return Some(b"?:?: ".to_vec());
        }
        prefix
    }

    // Zero means the name does not fit Bx. The name is a constant, so it
    // survives stripping.
    #[cold]
    fn global_error(&mut self, r: &Frame, index: usize) -> String {
        let prefix = self.stripped_prefix(r);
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
    fn instruction_error(&mut self, r: &Frame, err: String) -> String {
        let prefix = self.instruction_prefix(r);
        self.operand_error(prefix, err, None)
    }

    #[cold]
    fn register_error(&mut self, r: &Frame, reg: usize, err: String) -> String {
        let prefix = self.instruction_prefix(r);
        let label = super::symbols::register(&r.function.proto, r.pc - 1, reg);
        self.operand_error(prefix, err, label)
    }

    #[cold]
    fn upvalue_error(&mut self, r: &Frame, index: usize, err: String) -> String {
        let prefix = self.instruction_prefix(r);
        let name = super::symbols::upvalue(&r.function.proto, index);
        self.operand_error(prefix, err, Some((name, "upvalue")))
    }

    #[cold]
    fn arithmetic_error(&mut self, r: &Frame, helper: Instruction, err: String) -> String {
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

    fn arithmetic_helper(&mut self, r: &Frame, helper: Instruction) -> Result<Operation> {
        // The compiler can flip operands or replace subtraction
        // with addition of the negated immediate. The helper
        // carries the original operation and operand order.
        let original = [
            "+", "-", "*", "%", "^", "/", "//", "&", "|", "~", "<<", ">>",
        ];
        let event = helper
            .c()
            .checked_sub(6)
            .and_then(|i| original.get(i))
            .ok_or("invalid binary metamethod")?;
        let (left, right) = arithmetic_operands(r, helper)?;
        self.prepare_binary_fallback(event, left, right)
            .map_err(|err| self.arithmetic_error(r, helper, err))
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

    fn step_frame_inner(&mut self, r: &mut Frame) -> Result<Step> {
        r.refresh(self);
        let f = r.function.clone();
        let p = &f.proto;
        let fixed = usize::from(p.num_params);
        let varargs = r.varargs.clone();
        let extra = varargs.as_ref();
        let mut skip_hook = match r.suspension.paused_hook.take() {
            Some(Pause::Arithmetic(helper, target)) => {
                let op = self.arithmetic_helper(r, helper)?;
                if let Some(step) =
                    r.evaluate_visible(op, Destination::Register(target), &mut self.debug_state)?
                {
                    return Ok(step);
                }
                false
            }
            Some(Pause::Instruction) => true,
            None => false,
        };
        loop {
            if !skip_hook {
                self.tick()?;
                self.gc_checkpoint();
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
                    let Some(handler) = self.close_metamethod(&value) else {
                        r.closing = None;
                        return Err("attempt to call a nil value (metamethod 'close')".into());
                    };
                    r.suspension.waiting = Some(Destination::Discard);
                    return Ok(Step::Call(
                        handler,
                        super::close_arguments(value, None),
                        Some(("close", "metamethod")),
                    ));
                }
                CloseAction::Return(count) => {
                    let mut values = vec![Value::Nil; count];
                    // A closer can update both locals and temporary results
                    // through debug.setlocal, including across a suspension.
                    let start = Instruction(p.code[r.pc - 1]).a();
                    commit_return(start, &r.regs, &mut values).ok_or("invalid return registers")?;
                    return Ok(Step::End(ByteExit::Return(values)));
                }
                CloseAction::Continue => {}
            }
            if let Some((start, end)) = r.concat.take() {
                let (start, end) = (usize::from(start), usize::from(end));
                if end - start > 2
                    && let Some((first, value)) = self.concat_run(start, end, |i| r.read(i))?
                {
                    if let Value::Bytes(data) = &value {
                        self.collector.charge(data.len().saturating_add(24));
                    }
                    r.write(first, value)?;
                    if first > start {
                        r.save_concat(start, first + 1)?;
                    }
                    continue;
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
                let operation = self
                    .prepare_binary("..", lhs, r.read(right)?)
                    .map_err(|err| {
                        // Allocation failures carry the original error object.
                        // Only operand errors need a register name and location.
                        if err.starts_with("attempt to concatenate ") {
                            self.register_error(r, bad, err)
                        } else {
                            err
                        }
                    })?;
                // Temporary strings must advance incremental GC even if
                // this loop creates no tables or closures.
                if let Operation::Ready(Value::Bytes(data)) = &operation {
                    self.collector.charge(data.len().saturating_add(24));
                }
                if let Some(step) = r.evaluate_visible(
                    operation,
                    Destination::Register(left),
                    &mut self.debug_state,
                )? {
                    return Ok(step);
                }
                continue;
            }
            if self.debug_state.hook_enabled && r.spill_extent != 0 {
                r.materialize_spill();
                r.refresh(self);
            }
            if self.debug_state.hook_enabled
                && let Some(l) = self.debug_state.locals.last_mut()
            {
                l.registers(&f, r.pc, &r.regs, extra, r.regs.len());
            }
            if std::mem::take(&mut skip_hook) {
                // Already counted and inspected before the hook suspended.
            } else if self.debug_state.hook_enabled {
                self.line_hook(&f, r.pc)?;
                if std::mem::take(&mut self.debug_state.hook_yield) {
                    return Ok(r.suspension.pause_hook(Pause::Instruction));
                }
            }
            let ins = r.fetch()?;
            let name = ins.opcode()?;
            let (a, b, c) = (ins.a(), ins.b(), ins.c());
            if self.debug_state.hook_enabled
                && matches!(name, Opcode::Return | Opcode::Return0 | Opcode::Return1)
                && let Some(locals) = self.debug_state.locals.last_mut()
            {
                // The returned values begin at A, not at maxstacksize.
                locals.registers(&f, r.pc - 1, &r.regs, extra, a);
            }
            match name {
                Opcode::Move => r.write(a, r.read(b)?)?,
                Opcode::Loadi => r.write(a, Value::Int(ins.sbx()))?,
                Opcode::Loadf => r.write(a, Value::Float(ins.sbx() as f64))?,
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
                    for i in a..=a + b {
                        r.write(i, Value::Nil)?;
                    }
                }
                Opcode::Getupval => {
                    let value = self.live_upvalue(r, b)?.borrow().clone();
                    r.write(a, value)?;
                }
                Opcode::Setupval => {
                    self.live_upvalue(r, b)?.replace(r.read(a)?);
                }
                Opcode::Gettabup
                | Opcode::Gettable
                | Opcode::Geti
                | Opcode::Getfield
                | Opcode::SelfOp => {
                    let base = if name == Opcode::Gettabup {
                        self.live_upvalue(r, b)?.borrow().clone()
                    } else {
                        r.read(b)?
                    };
                    let operation = match name {
                        Opcode::Gettable => self.lookup_op(base, r.read(c)?),
                        Opcode::Geti => self.lookup_op(base, Value::Int(c as i64)),
                        _ => {
                            let Some(Constant::Bytes(key)) = r.function.proto.constants.get(c)
                            else {
                                return Err("expected short string field name".into());
                            };
                            if name == Opcode::SelfOp {
                                r.write(a + 1, base.clone())?;
                            }
                            self.lookup_text(base, key)
                        }
                    }
                    .map_err(|err| {
                        if name == Opcode::Gettabup {
                            self.upvalue_error(r, b, err)
                        } else {
                            self.register_error(r, b, err)
                        }
                    })?;
                    if let Some(step) = r.evaluate_visible(
                        operation,
                        Destination::Register(a),
                        &mut self.debug_state,
                    )? {
                        return Ok(step);
                    }
                }
                Opcode::Settabup | Opcode::Settable | Opcode::Seti | Opcode::Setfield => {
                    let base = if name == Opcode::Settabup {
                        self.live_upvalue(r, a)?.borrow().clone()
                    } else {
                        r.read(a)?
                    };
                    let key = match name {
                        Opcode::Settable => r.read(b)?,
                        Opcode::Seti => Value::Int(b as i64),
                        _ => r.constant(b)?,
                    };
                    let val = if ins.k() { r.constant(c)? } else { r.read(c)? };
                    let operation = self.assign_op(base, key, val).map_err(|err| {
                        if matches!(err.as_str(), "table index is nil" | "table index is NaN") {
                            return self.instruction_error(r, err);
                        }
                        // A table resize can fail before any metamethod runs.
                        // Adding a source location here changes the protected
                        // call status from a memory error to a runtime error.
                        if err == "not enough memory" {
                            err
                        } else if name == Opcode::Settabup {
                            self.upvalue_error(r, a, err)
                        } else {
                            self.register_error(r, a, err)
                        }
                    })?;
                    if let Some(step) =
                        r.evaluate_visible(operation, Destination::Discard, &mut self.debug_state)?
                    {
                        return Ok(step);
                    }
                }
                Opcode::Newtable => {
                    let extra = r.extra()?;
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
                    r.write(a, Value::Table(id))?;
                }
                Opcode::Setlist => {
                    let id = table_id(r.read(a)?)?;
                    let extra = if ins.k() { r.extra()? } else { 0 };
                    let base = ins.table_offset(extra).ok_or("table overflow")? as i64;
                    let end = if ins.vb() == 0 {
                        r.end(a + 1, 0)?
                    } else {
                        a + 1 + ins.vb()
                    };
                    let values = r.range(a + 1, end)?;
                    if !values.is_empty() {
                        let size = usize::try_from(base + values.len() as i64)
                            .map_err(|_| "table overflow")?;
                        self.reserve_list(id, size)?;
                    }
                    for (i, v) in values.into_iter().enumerate() {
                        self.checked_set(id, Key::Int(list_key(base, i)), v)?;
                    }
                }
                Opcode::Unm | Opcode::Bnot | Opcode::Not | Opcode::Len => {
                    let op = match name {
                        Opcode::Unm => "-",
                        Opcode::Bnot => "~",
                        Opcode::Not => "not",
                        _ => "#",
                    };
                    let operation = self
                        .prepare_unary(op, r.read(b)?)
                        .map_err(|err| self.register_error(r, b, err))?;
                    if let Some(step) = r.evaluate_visible(
                        operation,
                        Destination::Register(a),
                        &mut self.debug_state,
                    )? {
                        return Ok(step);
                    }
                }
                Opcode::Concat => {
                    if b < 2 {
                        return Err("missing concat operands".into());
                    }
                    r.save_concat(a, a + b)?;
                }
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
                | Opcode::Gei => {
                    let op = match name {
                        Opcode::Lt | Opcode::Lti => "<",
                        Opcode::Le | Opcode::Lei => "<=",
                        Opcode::Gti => ">",
                        Opcode::Gei => ">=",
                        _ => "==",
                    };
                    let rhs = match name {
                        Opcode::Eqk => r.constant(b)?,
                        Opcode::Eq | Opcode::Lt | Opcode::Le => r.read(b)?,
                        _ if c != 0 => Value::Float(ins.sb() as f64),
                        _ => Value::Int(ins.sb()),
                    };
                    let operation = self.prepare_binary(op, r.read(a)?, rhs)?;
                    if let Some(step) = r.evaluate_visible(
                        operation,
                        Destination::Test(ins.k()),
                        &mut self.debug_state,
                    )? {
                        return Ok(step);
                    }
                }
                Opcode::Call | Opcode::Tailcall => {
                    if let Some(l) = self.debug_state.locals.last_mut() {
                        l.registers(&f, r.pc - 1, &r.regs, extra, a);
                    }
                    self.debug_state.byte_line(f.clone(), r.pc - 1);
                    let end = r.end(a + 1, b)?;
                    let callee = r.read(a)?;
                    if !matches!(callee, Value::Native(_) | Value::Function(_)) {
                        self.check_callable(&callee).map_err(|err| {
                            // Lua sets top to the end of the arguments before
                            // resolving __call. An error appends the operand
                            // description and diagnostic at that exact top.
                            #[cfg(feature = "c-host")]
                            if self.bridge_entry() || self.direct_loader_frame() {
                                r.materialize_spill();
                                Rc::make_mut(&mut r.regs).truncate(end);
                            }
                            self.register_error(r, a, err)
                        })?;
                    }
                    // An open scalar spill lies above every fixed register.
                    // A pure select needs only its count or a borrowed suffix;
                    // leave the registers and remaining spill visible to hooks.
                    if name == Opcode::Call
                        && b == 0
                        && matches!(callee, Value::Native("select"))
                        && a + 1 < r.regs.len()
                        && end > r.regs.len()
                        && let Some(values) =
                            r.spill
                                .select(self, &r.read(a + 1)?, end - a - 2, end - r.regs.len())
                    {
                        r.spill.truncate(end - r.regs.len());
                        r.store_owned(a, c, values)?;
                        r.refresh(self);
                        continue;
                    }
                    let argv = r.transfer_range(a + 1, end, false)?;
                    // CALL sets the stack top. Dead temporaries above it must
                    // not retain weak keys through a collection in the callee.
                    r.spill.truncate(split_range(end, r.regs.len()).1);
                    // A direct setmetatable on a plain table neither reenters
                    // Lua nor uses stack slots beyond its two arguments. On
                    // return the caller's full register window is live again.
                    let untouched = matches!(callee, Value::Native("setmetatable"))
                        && !self.debug_state.hook_enabled
                        && matches!(argv.as_slice(), [Value::Table(id), Value::Table(_) | Value::Nil]
                            if self.table_metatable(*id).is_none());
                    if !untouched {
                        for dead in &r.regs[end.min(r.regs.len())..] {
                            dead.replace(Value::Nil);
                        }
                    }
                    if name == Opcode::Tailcall {
                        if !r.closers.values.is_empty() {
                            return Err("tail call with a pending close".into());
                        }
                        // A native tail callee returns through the trailing
                        // open RETURN. Its caller stays inspectable across
                        // a yield and receives a normal return hook.
                        if self.tail_keeps_caller(&callee) && native_tail_return(&p.code, r.pc, a)?
                        {
                            r.suspension.waiting = Some(Destination::Results(a, 0));
                            return Ok(Step::Call(callee, argv, None));
                        }
                        // Drop this frame before the shared dispatcher enters
                        // its successor. Captured registers retain their slots.
                        return Ok(Step::End(ByteExit::TailCall(callee, argv)));
                    }
                    r.suspension.waiting = Some(Destination::Results(a, c));
                    return Ok(Step::Call(callee, argv, None));
                }
                Opcode::Return => {
                    let end = r.end(a, b)?;
                    if r.closers.values.is_empty() {
                        return Ok(Step::End(ByteExit::Return(r.transfer_range(a, end, true)?)));
                    }
                    let count = pending_count(a, end, r.regs.len(), r.spill.len())
                        .ok_or("invalid return registers")?;
                    // luaF_close closes upvalues before running the first
                    // handler. Only registers captured by direct children
                    // need a new cell. Aliases in the closures keep the old one.
                    for child in &p.protos {
                        for upvalue in child.upvalues.iter().filter(|u| u.in_stack) {
                            let cell = Rc::make_mut(&mut r.regs)
                                .get_mut(usize::from(upvalue.index))
                                .ok_or("invalid captured register")?;
                            let value = cell.borrow().clone();
                            *cell = slot(value);
                        }
                    }
                    rebind_closers(&r.closers.registers, &mut r.closers.values, &r.regs, 0)
                        .ok_or("invalid close register")?;
                    r.closing = Some((0, Some(count)));
                    r.refresh(self);
                }
                Opcode::Return0 => return Ok(Step::End(ByteExit::Return(Vec::new()))),
                Opcode::Return1 => return Ok(Step::End(ByteExit::Return(vec![r.read(a)?]))),
                Opcode::Varargprep => {
                    const PF_VATAB: u8 = 2;
                    if p.flags & PF_VATAB != 0 {
                        let value = match self.debug_state.take_hook_vararg() {
                            Some(value) => value,
                            None => {
                                let args = with_extra(extra, <[Value]>::to_vec);
                                at(&self.table_lib("table.pack", args)?, 0)
                            }
                        };
                        r.write(fixed, value)?;
                        // The named table now owns these arguments. Drop
                        // the original list only after packing succeeds,
                        // including references in the active root snapshot.
                        if let Some(args) = r.varargs.take() {
                            *args.borrow_mut() = Vec::new();
                        }
                    }
                }
                Opcode::Getvarg => {
                    if p.flags & 1 == 0 {
                        return Err("missing varargs".into());
                    }
                    let value = extra_field(extra, Key::new(r.read(c)?));
                    r.write(a, value)?;
                }
                Opcode::Vararg if !ins.k() => {
                    if p.flags & 1 == 0 {
                        return Err("missing varargs".into());
                    }
                    with_extra(extra, |args| r.store_results(a, c, args))?;
                    if c == 0 {
                        r.refresh(self);
                    }
                }
                Opcode::Vararg => {
                    let vals = self
                        .expand_varargs(r.read(b)?, c.checked_sub(1), usize::from(p.max_stack))
                        .map_err(|err| self.instruction_error(r, err))?;
                    r.store_owned(a, c, vals)?;
                    if c == 0 {
                        r.refresh(self);
                    }
                }
                Opcode::Closure => {
                    let proto = p.protos.get(ins.bx()).ok_or("invalid prototype")?.clone();
                    let upvalues = bind_slots(&proto.upvalues, &r.regs, self.live_upvalues(r))?;
                    let id = self.guest_function(None)?;
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    if self.peer.is_some() {
                        self.host_new_closure(id, upvalues.len())?;
                    }
                    let child = ByteFn {
                        origin: f.origin.children()[ins.bx()].clone(),
                        proto,
                        upvalues,
                    };
                    self.byte_functions.insert(id, Rc::new(child));
                    r.write(a, Value::Function(id))?;
                }
                Opcode::Tbc => {
                    let pc = (r.pc - 1) as u32;
                    let name = p
                        .debug
                        .active_locals(pc)
                        .nth(a)
                        .and_then(|v| v.name.as_deref())
                        .unwrap_or(b"?");
                    let cell = r.regs.get(a).ok_or("invalid register")?;
                    r.closers.add(
                        self,
                        a,
                        cell,
                        &cell.borrow(),
                        &String::from_utf8_lossy(name),
                    )?;
                }
                Opcode::Close => {
                    for cell in Rc::make_mut(&mut r.regs)
                        .get_mut(a..)
                        .ok_or("invalid close register")?
                    {
                        let v = cell.borrow().clone();
                        *cell = slot(v);
                    }
                    // CLOSE detached the captured cells. Debugger writes
                    // now address the new register cells, as do later closes.
                    rebind_closers(&r.closers.registers, &mut r.closers.values, &r.regs, a)
                        .ok_or("invalid close register")?;
                    r.closing = Some((a, None));
                    r.refresh(self);
                }
                Opcode::Errnnil if r.read(a)? != Value::Nil => {
                    return Err(self.global_error(r, ins.bx()));
                }
                Opcode::Errnnil => {}
                Opcode::Forprep => {
                    if let Some(control) = crate::numeric_loop::Control::prepare(
                        r.read(a)?,
                        r.read(a + 1)?,
                        r.read(a + 2)?,
                    )
                    .map_err(|err| {
                        let prefix = self.stripped_prefix(r);
                        self.for_error(prefix, err)
                    })? {
                        r.write(a, control.counter)?;
                        r.write(a + 1, control.step)?;
                        r.write(a + 2, control.index)?;
                        register_loop::accelerate(self, r, a, ins.bx())?;
                    } else {
                        r.jump(ins.bx() as i64 + 1)?;
                    }
                }
                Opcode::Forloop => {
                    let mut control = crate::numeric_loop::Control::from_slots([
                        r.read(a)?,
                        r.read(a + 1)?,
                        r.read(a + 2)?,
                    ]);
                    if control.advance()? {
                        r.write(a, control.counter)?;
                        r.write(a + 2, control.index)?;
                        r.jump(-(ins.bx() as i64))?;
                    }
                }
                Opcode::Tforprep => {
                    let close = r.read(a + 3)?;
                    r.closers
                        .add(self, a + 2, &r.regs[a + 2], &close, "(for state)")?;
                    r.write(a + 3, r.read(a + 2)?)?;
                    r.write(a + 2, close)?;
                    r.jump(ins.bx() as i64)?;
                }
                Opcode::Tforcall => {
                    if let Some(l) = self.debug_state.locals.last_mut() {
                        l.registers(&f, r.pc - 1, &r.regs, extra, a);
                    }
                    self.debug_state.byte_line(f.clone(), r.pc - 1);
                    let callee = r.read(a)?;
                    self.check_iterator(&callee)?;
                    r.suspension.waiting = Some(Destination::Results(a + 3, c + 1));
                    return Ok(Step::Call(
                        callee,
                        vec![r.read(a + 1)?, r.read(a + 3)?],
                        Some(("for iterator", "for iterator")),
                    ));
                }
                Opcode::Tforloop if r.read(a + 3)? != Value::Nil => r.jump(-(ins.bx() as i64))?,
                Opcode::Tforloop => {}
                _ => {
                    let op =
                        arithmetic(name).ok_or_else(|| format!("unsupported opcode {name:?}"))?;
                    let lhs = r.read(b)?;
                    let rhs = if matches!(
                        name,
                        Opcode::Addk
                            | Opcode::Subk
                            | Opcode::Mulk
                            | Opcode::Modk
                            | Opcode::Powk
                            | Opcode::Divk
                            | Opcode::Idivk
                            | Opcode::Bandk
                            | Opcode::Bork
                            | Opcode::Bxork
                    ) {
                        r.constant(c)?
                    } else if matches!(name, Opcode::Addi | Opcode::Shli | Opcode::Shri) {
                        Value::Int(ins.sc())
                    } else {
                        r.read(c)?
                    };
                    let helper = fetch_arithmetic(&p.code, &mut r.pc)?;
                    if let Some(value) = primitive_math(name, &lhs, &rhs) {
                        r.write(a, value)?;
                        continue;
                    }
                    // Lua skips MMBIN only if the primitive opcode succeeded.
                    // A count hook can change the operands before the helper,
                    // so read them from its register fields again afterwards.
                    let primitive = super::meta::numeric_primitive(op, &lhs, &rhs);
                    let helper_hook = self.debug_state.hook_enabled && !primitive;
                    if helper_hook {
                        if let Some(locals) = self.debug_state.locals.last_mut() {
                            locals.registers(&f, r.pc - 1, &r.regs, extra, r.regs.len());
                        }
                        self.line_hook(&f, r.pc - 1)?;
                        if std::mem::take(&mut self.debug_state.hook_yield) {
                            return Ok(r.suspension.pause_hook(Pause::Arithmetic(helper, a)));
                        }
                    }
                    let value = if !primitive
                        && (helper_hook
                            || self.raw_metatable(&lhs).is_some()
                            || self.raw_metatable(&rhs).is_some())
                    {
                        self.arithmetic_helper(r, helper)?
                    } else if name == Opcode::Shli {
                        self.prepare_binary(op, rhs, lhs)
                            .map_err(|err| self.arithmetic_error(r, helper, err))?
                    } else {
                        self.prepare_binary(op, lhs, rhs)
                            .map_err(|err| self.arithmetic_error(r, helper, err))?
                    };
                    if let Some(step) =
                        r.evaluate_visible(value, Destination::Register(a), &mut self.debug_state)?
                    {
                        return Ok(step);
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chunk::dump;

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
    fn bytecode_entry_preserves_a_surrounding_source_label() -> Result<()> {
        let mut vm = Lua::new();
        vm.debug_state.root_source = Some(Rc::new(b"=outer".to_vec()));
        vm.debug_state.push(Value::Nil);
        let p = crate::codegen::compile_chunk(
            b"print(debug.getinfo(1,'S').source,debug.getinfo(2,'S').source)",
            b"=inner",
        )?;
        vm.run_bytecode(&dump(&p, false)?)?;
        vm.debug_state.pop();
        assert_eq!(vm.take_output(), b"=inner\t=outer\n");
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
                        let tail = bind_arguments(input.clone(), fixed, variadic, |i, v| {
                            assert_eq!(i, bound.len());
                            bound.push(v);
                        });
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
        assert_eq!(scalar_prefix(&rooted), None);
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
        let selected = frame.spill.select(&vm, &Value::Int(-2), 4094, 4094);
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
        let resource = vm
            .run(b"return setmetatable({},{__close=function() end})")?
            .remove(0);
        let proto = Proto {
            max_stack: 2,
            code: vec![
                abc("TBC", 0, 0, 0)?,
                Instruction::abc("RETURN", 1, 0, 0, true)?.0,
            ],
            ..Proto::default()
        };
        let mut frame = Frame::new(Rc::new(ByteFn::loaded(proto, Value::Nil)), vec![])?;
        frame.write(0, resource)?;
        let id = vm.alloc();
        vm.set(id, Key::Int(1), Value::Int(42));
        let original = vec![Value::Table(id), Value::Nil, Value::Int(7)];
        frame.store_results(1, 0, &original)?;
        assert!(frame.spill_extent > 0);
        assert!(matches!(vm.step_frame(&mut frame)?, Step::Call(..)));
        assert_eq!(frame.spill_extent, 0);
        vm.emergency_collection();
        assert_eq!(vm.get(id, Value::Int(1)), Value::Int(42));
        // A debug callback can replace a temporary while the method runs.
        frame.write(1, Value::Nil)?;
        assert_eq!(frame.closing, Some((0, Some(original.len()))));
        vm.emergency_collection();
        assert!(vm.free_tables.contains(&id));
        frame.accept(vec![Value::Bool(true)])?;
        let mut expected = original;
        expected[0] = Value::Nil;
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
