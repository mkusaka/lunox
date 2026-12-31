//! One register instruction against a logged interpreter interface.
//! The kernel is the code the runtime calls. Frame and VM methods below
//! are MODELS of the runtime methods: they record each effect in a log
//! and return an arbitrary answer held in the initial state, so the
//! theorems hold for every answer. They do not prove that the runtime
//! methods (lookup, arithmetic, hooks, GC, error text) do what the
//! model says, or that the frame refines these vectors.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/metamethod_site.rs"]
mod site_kernel;
pub(crate) use site_kernel::*;
#[path = "../src/kernels/dispatch.rs"]
mod dispatch_kernel;
pub(crate) use dispatch_kernel::*;

verus! {
type Result<T> = core::result::Result<T, Error>;

#[derive(Clone,Copy,PartialEq,Eq,Structural)]
enum Value { Nil, Bool(bool), Int(i64), Float(u64), Bytes(u64), Table(u64), Native(u64), Function(u64) }

#[derive(Clone,Copy,PartialEq,Eq,Structural)]
enum Opcode { Move, Loadi, Loadf, Loadk, Loadkx, Loadfalse, Lfalseskip, Loadtrue, Loadnil,
    Getupval, Setupval, Gettabup, Gettable, Geti, Getfield, Settabup, Settable, Seti, Setfield,
    Newtable, SelfOp, Addi, Addk, Subk, Mulk, Modk, Powk, Divk, Idivk, Bandk, Bork, Bxork,
    Shli, Shri, Add, Sub, Mul, Mod, Pow, Div, Idiv, Band, Bor, Bxor, Shl, Shr,
    Unm, Bnot, Not, Len, Concat, Close, Tbc, Jmp, Eq, Lt, Le, Eqk, Eqi, Lti, Lei, Gti, Gei,
    Test, Testset, Return0, Return1, Forloop, Forprep, Tforprep, Tforcall, Tforloop, Closure,
    Getvarg, Errnnil }

// Decoded operands. The decoder itself is proved in instruction.rs.
#[derive(Clone,Copy,PartialEq,Eq,Structural)]
struct Instruction { ra: usize, rb: usize, rc: usize, flag: bool, ubx: usize, ssbx: i64, ssj: i64, ssb: i64, ssc: i64 }

spec fn ins_ok(i: Instruction) -> bool {
    i.ra <= 255 && i.rb <= 255 && i.rc <= 255 && i.ubx < 131072
}

impl Instruction {
    fn a(self) -> (n: usize) ensures n == self.ra { self.ra }
    fn b(self) -> (n: usize) ensures n == self.rb { self.rb }
    fn c(self) -> (n: usize) ensures n == self.rc { self.rc }
    fn k(self) -> (n: bool) ensures n == self.flag { self.flag }
    fn bx(self) -> (n: usize) ensures n == self.ubx { self.ubx }
    fn sbx(self) -> (n: i64) ensures n == self.ssbx { self.ssbx }
    fn sj(self) -> (n: i64) ensures n == self.ssj { self.ssj }
    fn sb(self) -> (n: i64) ensures n == self.ssb { self.ssb }
    fn sc(self) -> (n: i64) ensures n == self.ssc { self.ssc }
}

// Where a failure was blamed. cause keeps the original error object and
// pc the position after the words the instruction consumed.
#[derive(Clone,Copy,PartialEq,Eq,Structural)]
enum Blame { Raw, Register(usize), Upvalue(usize), Assignment(bool,usize), Arithmetic(Instruction),
    Uncallable(usize), Global(usize), Loop, Unsupported }

#[derive(Clone,Copy,PartialEq,Eq,Structural)]
struct Error { blame: Blame, cause: u64, pc: usize }

spec fn raw() -> Error { Error { blame: Blame::Raw, cause: 0, pc: 0 } }
fn fail<T>() -> (out: Result<T>) ensures out == Err::<T,Error>(raw()) {
    Err(Error { blame: Blame::Raw, cause: 0, pc: 0 })
}

#[derive(Clone,Copy)]
enum Destination { Register(usize), Test(bool), Discard, Results(usize,usize) }
enum Operation { Ready(Value), Call(Value, Vec<Value>, &'static str) }
type Values = Vec<Value>;
#[derive(Clone,Copy)]
enum Pause { Instruction, Arithmetic(Instruction, usize) }
enum ByteExit { Return(Vec<Value>) }
enum Step { HookYield, Call(Value, Values, Option<(&'static str, &'static str)>), End(ByteExit) }

#[derive(Clone,Copy)]
struct Suspension { waiting: Option<Destination>, paused_hook: Option<Pause> }
impl Suspension {
    fn pause_hook(&mut self, point: Pause) -> (out: Step)
        ensures out == Step::HookYield, final(self).paused_hook == Some(point),
            final(self).waiting == Some(Destination::Discard),
    {
        self.paused_hook = Some(point);
        self.waiting = Some(Destination::Discard);
        Step::HookYield
    }
}

struct Frame {
    regs: Vec<Value>, consts: Vec<Value>, pc: usize, codelen: usize, max_stack: usize,
    top: usize, suspension: Suspension, concat: Option<(usize,usize)>,
    paired: Option<usize>, extra_word: Option<usize>, helper_word: Option<Instruction>,
    stored: Option<(usize,usize,Value)>, detached: Ghost<Set<int>>,
}

spec fn got(s: Seq<Value>, n: int) -> Result<Value> {
    if 0 <= n < s.len() { Ok(s[n]) } else { Err(raw()) }
}
spec fn target(r: Frame, off: int) -> bool { 0 <= r.pc + off < r.codelen }
spec fn moved(r: Frame, pc: int) -> Frame { Frame { pc: pc as usize, ..r } }
// The register window is the only difference.
spec fn framed(r0: Frame, r1: Frame) -> bool { r1 == Frame { regs: r1.regs, ..r0 } }
spec fn written(r0: Frame, r1: Frame, n: int, v: Value, ok: bool) -> bool {
    &&& ok == (0 <= n < r0.regs.len())
    &&& framed(r0, r1)
    &&& r1.regs@ == if ok { r0.regs@.update(n, v) } else { r0.regs@ }
}

impl Frame {
    fn read(&self, n: usize) -> (out: Result<Value>) ensures out == got(self.regs@, n as int) {
        if n < self.regs.len() { Ok(self.regs[n]) } else { fail() }
    }
    fn constant(&self, n: usize) -> (out: Result<Value>) ensures out == got(self.consts@, n as int) {
        if n < self.consts.len() { Ok(self.consts[n]) } else { fail() }
    }
    fn write(&mut self, n: usize, v: Value) -> (out: Result<()>)
        ensures written(*old(self), *final(self), n as int, v, out is Ok),
            out is Err ==> *final(self) == *old(self) && out->Err_0 == raw(),
    {
        if n < self.regs.len() { self.regs.set(n, v); Ok(()) } else { fail() }
    }
    fn jump(&mut self, offset: i64) -> (out: Result<()>)
        ensures (out is Ok) == target(*old(self), offset as int),
            *final(self) == if out is Ok { moved(*old(self), old(self).pc + offset) } else { *old(self) },
    {
        let next = self.pc as i128 + offset as i128;
        if 0 <= next && next < self.codelen as i128 { self.pc = next as usize; Ok(()) } else { fail() }
    }
    fn next_jump(&mut self) -> (out: Result<()>)
        ensures (out is Ok) == old(self).paired is Some,
            *final(self) == if out is Ok { moved(*old(self), old(self).paired->0 as int) } else { *old(self) },
    {
        match self.paired { Some(t) => { self.pc = t; Ok(()) }, None => fail() }
    }
    fn extra(&mut self) -> (out: Result<usize>)
        requires old(self).pc < usize::MAX,
        ensures match old(self).extra_word {
            Some(w) => out == Ok::<usize,Error>(w) && *final(self) == moved(*old(self), old(self).pc + 1),
            None => out == Err::<usize,Error>(raw()) && *final(self) == *old(self),
        },
    {
        match self.extra_word { Some(w) => { self.pc = self.pc + 1; Ok(w) }, None => fail() }
    }
    fn helper(&mut self) -> (out: Result<Instruction>)
        requires old(self).pc < usize::MAX,
        ensures match old(self).helper_word {
            Some(w) => out == Ok::<Instruction,Error>(w) && *final(self) == moved(*old(self), old(self).pc + 1),
            None => out == Err::<Instruction,Error>(raw()) && *final(self) == *old(self),
        },
    {
        match self.helper_word { Some(w) => { self.pc = self.pc + 1; Ok(w) }, None => fail() }
    }
    fn size(&self) -> (n: usize) ensures n == self.max_stack { self.max_stack }
    fn width(&self) -> (n: usize) ensures n == self.regs.len() { self.regs.len() }
    fn detach(&mut self, n: usize)
        ensures *final(self) == (Frame { detached: final(self).detached, ..*old(self) }),
            final(self).detached@ == old(self).detached@.insert(n as int),
    {
        self.detached = Ghost(self.detached@.insert(n as int));
    }
    fn save_concat(&mut self, start: usize, end: usize) -> (out: Result<()>)
        ensures (out is Ok) == (start <= end),
            *final(self) == if start <= end { Frame { concat: Some((start,end)), ..*old(self) } } else { *old(self) },
    {
        if start <= end { self.concat = Some((start,end)); Ok(()) } else { fail() }
    }
    fn end(&mut self, start: usize, count: usize) -> (out: Result<usize>)
        requires start + count <= usize::MAX,
        ensures *final(self) == *old(self),
            out == Ok::<usize,Error>(if count == 0 { old(self).top } else { (start + count - 1) as usize }),
    {
        Ok(if count == 0 { self.top } else { start + count - 1 })
    }
    fn store_results(&mut self, start: usize, count: usize, vals: &[Value]) -> (out: Result<()>)
        ensures (out is Ok) == (vals.len() == 1 && start < old(self).regs.len()),
            *final(self) == if out is Ok { Frame { stored: Some((start,count,vals@[0])), ..*old(self) } } else { *old(self) },
    {
        if vals.len() == 1 && start < self.regs.len() {
            self.stored = Some((start,count,vals[0]));
            Ok(())
        } else { fail() }
    }
}

enum Ev {
    ReadUp(usize), WriteUp(usize,Value), Lookup(Value,Value), LookupConstant(Value,usize),
    Assign(Value,Value,Value), Unary(&'static str,Value), Binary(&'static str,Value,Value),
    Helper(Instruction,Seq<Value>), Hook, Expose(usize,usize), Table(Instruction,usize),
    Closure(usize), Hidden(usize), Close(usize), Track(usize), Iterator(usize,Value),
    ConcatRun(usize,usize), Charge(Value), CheckIterator(Value), Accelerate(usize,usize),
}

struct Lua {
    log: Ghost<Seq<Ev>>,
    // Answers, arbitrary in the initial state.
    up: Result<Value>, unit: Result<()>, made: Result<Value>, answer: Option<Result<Operation>>,
    run: Result<Option<(usize,Value)>>, hook_on: bool, yielded: Result<bool>, edited: Vec<Value>,
}

spec fn logged(v0: Lua, v1: Lua, e: Ev) -> bool { v1.log@ == v0.log@.push(e) }
spec fn answer(v: Lua) -> Result<Operation> {
    match v.answer { Some(a) => a, None => Err(raw()) }
}
spec fn has_meta(v: Value) -> bool { match v { Value::Table(id) => id % 2 == 1, _ => false } }
spec fn blamed(b: Blame, e: Error, pc: usize) -> Error { Error { blame: b, cause: e.cause, pc } }

impl Lua {
    fn record(&mut self, e: Ghost<Ev>)
        ensures *final(self) == (Lua { log: final(self).log, ..*old(self) }), logged(*old(self), *final(self), e@),
    {
        self.log = Ghost(self.log@.push(e@));
    }
    fn take(&mut self, e: Ghost<Ev>) -> (out: Result<Operation>)
        ensures out == answer(*old(self)), logged(*old(self), *final(self), e@),
    {
        self.record(e);
        match self.answer.take() { Some(a) => a, None => fail() }
    }
    fn upvalue(&mut self, r: &Frame, index: usize) -> (out: Result<Value>)
        ensures out == old(self).up, logged(*old(self), *final(self), Ev::ReadUp(index)),
            *final(self) == (Lua { log: final(self).log, ..*old(self) }),
    { self.record(Ghost(Ev::ReadUp(index))); self.up }
    fn set_upvalue(&mut self, r: &Frame, index: usize, value: Value) -> (out: Result<()>)
        ensures out == old(self).unit, logged(*old(self), *final(self), Ev::WriteUp(index, value)),
    { self.record(Ghost(Ev::WriteUp(index, value))); self.unit }
    fn lookup_op(&mut self, base: Value, key: Value) -> (out: Result<Operation>)
        ensures out == answer(*old(self)), logged(*old(self), *final(self), Ev::Lookup(base, key)),
    { self.take(Ghost(Ev::Lookup(base, key))) }
    fn lookup_constant(&mut self, r: &Frame, base: Value, n: usize) -> (out: Result<Operation>)
        ensures out == answer(*old(self)), logged(*old(self), *final(self), Ev::LookupConstant(base, n)),
    { self.take(Ghost(Ev::LookupConstant(base, n))) }
    fn assign_op(&mut self, base: Value, key: Value, value: Value) -> (out: Result<Operation>)
        ensures out == answer(*old(self)), logged(*old(self), *final(self), Ev::Assign(base, key, value)),
    { self.take(Ghost(Ev::Assign(base, key, value))) }
    fn prepare_unary(&mut self, op: &'static str, value: Value) -> (out: Result<Operation>)
        ensures out == answer(*old(self)), logged(*old(self), *final(self), Ev::Unary(op, value)),
    { self.take(Ghost(Ev::Unary(op, value))) }
    fn prepare_binary(&mut self, op: &'static str, a: Value, b: Value) -> (out: Result<Operation>)
        ensures out == answer(*old(self)), logged(*old(self), *final(self), Ev::Binary(op, a, b)),
    { self.take(Ghost(Ev::Binary(op, a, b))) }
    fn arithmetic_helper(&mut self, r: &Frame, helper: Instruction) -> (out: Result<Operation>)
        ensures out == answer(*old(self)), logged(*old(self), *final(self), Ev::Helper(helper, r.regs@)),
    { self.take(Ghost(Ev::Helper(helper, r.regs@))) }
    fn register_error(&mut self, r: &Frame, reg: usize, err: Error) -> (out: Error)
        ensures out == blamed(Blame::Register(reg), err, r.pc), *final(self) == *old(self),
    { Error { blame: Blame::Register(reg), cause: err.cause, pc: r.pc } }
    fn concat_error(&mut self, r: &Frame, reg: usize, err: Error) -> (out: Error)
        ensures out == blamed(Blame::Register(reg), err, r.pc), *final(self) == *old(self),
    { self.register_error(r, reg, err) }
    fn upvalue_error(&mut self, r: &Frame, index: usize, err: Error) -> (out: Error)
        ensures out == blamed(Blame::Upvalue(index), err, r.pc), *final(self) == *old(self),
    { Error { blame: Blame::Upvalue(index), cause: err.cause, pc: r.pc } }
    fn assignment_error(&mut self, r: &Frame, upvalue: bool, index: usize, err: Error) -> (out: Error)
        ensures out == blamed(Blame::Assignment(upvalue, index), err, r.pc), *final(self) == *old(self),
    { Error { blame: Blame::Assignment(upvalue, index), cause: err.cause, pc: r.pc } }
    fn arithmetic_error(&mut self, r: &Frame, helper: Instruction, err: Error) -> (out: Error)
        ensures out == blamed(Blame::Arithmetic(helper), err, r.pc), *final(self) == *old(self),
    { Error { blame: Blame::Arithmetic(helper), cause: err.cause, pc: r.pc } }
    fn uncallable(&mut self, r: &mut Frame, a: usize, end: usize, err: Error) -> (out: Error)
        ensures out == blamed(Blame::Uncallable(a), err, old(r).pc), *final(self) == *old(self),
            *final(r) == *old(r),
    { Error { blame: Blame::Uncallable(a), cause: err.cause, pc: r.pc } }
    fn global_error(&mut self, r: &Frame, index: usize) -> (out: Error)
        ensures out == blamed(Blame::Global(index), raw(), r.pc), *final(self) == *old(self),
    { Error { blame: Blame::Global(index), cause: 0, pc: r.pc } }
    fn loop_error(&mut self, r: &Frame, err: Error) -> (out: Error)
        ensures out == blamed(Blame::Loop, err, r.pc), *final(self) == *old(self),
    { Error { blame: Blame::Loop, cause: err.cause, pc: r.pc } }
    fn unsupported(&self, name: Opcode) -> (out: Error)
        ensures out == (Error { blame: Blame::Unsupported, cause: 0, pc: 0 }),
    { Error { blame: Blame::Unsupported, cause: 0, pc: 0 } }
    fn new_table(&mut self, ins: Instruction, extra: usize) -> (out: Result<Value>)
        ensures out == old(self).made, logged(*old(self), *final(self), Ev::Table(ins, extra)),
    { self.record(Ghost(Ev::Table(ins, extra))); self.made }
    fn new_closure(&mut self, r: &Frame, index: usize) -> (out: Result<Value>)
        ensures out == old(self).made, logged(*old(self), *final(self), Ev::Closure(index)),
    { self.record(Ghost(Ev::Closure(index))); self.made }
    fn hidden_argument(&mut self, r: &Frame, c: usize) -> (out: Result<Value>)
        ensures out == old(self).made, logged(*old(self), *final(self), Ev::Hidden(c)),
    { self.record(Ghost(Ev::Hidden(c))); self.made }
    fn start_close(&mut self, r: &mut Frame, a: usize) -> (out: Result<()>)
        ensures out == old(self).unit, logged(*old(self), *final(self), Ev::Close(a)), *final(r) == *old(r),
    { self.record(Ghost(Ev::Close(a))); self.unit }
    fn track_local(&mut self, r: &mut Frame, a: usize) -> (out: Result<()>)
        ensures out == old(self).unit, logged(*old(self), *final(self), Ev::Track(a)), *final(r) == *old(r),
    { self.record(Ghost(Ev::Track(a))); self.unit }
    fn track_iterator(&mut self, r: &mut Frame, reg: usize, value: &Value) -> (out: Result<()>)
        ensures out == old(self).unit, logged(*old(self), *final(self), Ev::Iterator(reg, *value)), *final(r) == *old(r),
    { self.record(Ghost(Ev::Iterator(reg, *value))); self.unit }
    fn expose(&mut self, r: &Frame, pc: usize, limit: usize)
        ensures logged(*old(self), *final(self), Ev::Expose(pc, limit)),
            *final(self) == (Lua { log: final(self).log, ..*old(self) }),
    { self.record(Ghost(Ev::Expose(pc, limit))) }
    fn hooked(&self) -> (out: bool) ensures out == self.hook_on { self.hook_on }
    fn has_metatable(&self, v: &Value) -> (out: bool) ensures out == has_meta(*v) {
        match v { Value::Table(id) => *id % 2 == 1, _ => false }
    }
    // A hook may edit registers, which the helper must then observe.
    fn helper_hook(&mut self, r: &mut Frame) -> (out: Result<bool>)
        ensures out == old(self).yielded, logged(*old(self), *final(self), Ev::Hook),
            final(r).regs@ == old(self).edited@, framed(*old(r), *final(r)),
            final(self).answer == old(self).answer,
    {
        self.record(Ghost(Ev::Hook));
        std::mem::swap(&mut r.regs, &mut self.edited);
        self.yielded
    }
    fn concat_registers(&mut self, r: &Frame, start: usize, end: usize) -> (out: Result<Option<(usize,Value)>>)
        ensures out == old(self).run, logged(*old(self), *final(self), Ev::ConcatRun(start, end)),
            final(self).answer == old(self).answer,
    { self.record(Ghost(Ev::ConcatRun(start, end))); self.run }
    fn charge_text(&mut self, value: &Value)
        ensures logged(*old(self), *final(self), Ev::Charge(*value)),
            *final(self) == (Lua { log: final(self).log, ..*old(self) }),
    { self.record(Ghost(Ev::Charge(*value))) }
    fn check_iterator(&mut self, callee: &Value) -> (out: Result<()>)
        ensures out == old(self).unit, logged(*old(self), *final(self), Ev::CheckIterator(*callee)),
    { self.record(Ghost(Ev::CheckIterator(*callee))); self.unit }
    fn check_callable(&self, callee: &Value) -> (out: Result<()>) ensures out == self.unit { self.unit }
}

fn accelerate(vm: &mut Lua, r: &Frame, a: usize, len: usize) -> (out: Result<()>)
    ensures out is Ok, logged(*old(vm), *final(vm), Ev::Accelerate(a, len)),
{
    vm.record(Ghost(Ev::Accelerate(a, len)));
    Ok(())
}

// Primitive arithmetic is proved in the numeric kernels. Here only its
// success or fallback matters.
struct Control { counter: Value, step: Value, index: Value }
impl Control {
    fn from_slots(s: [Value; 3]) -> (c: Control) ensures c.counter == s[0], c.step == s[1], c.index == s[2] {
        Control { counter: s[0], step: s[1], index: s[2] }
    }
    fn advance(&mut self) -> (out: Result<bool>)
        ensures final(self).step == old(self).step, final(self).index == old(self).index,
    {
        match self.counter {
            Value::Int(n) => if n > 0 { self.counter = Value::Int(n - 1); Ok(true) } else { Ok(false) },
            _ => fail(),
        }
    }
    fn prepare(a: Value, b: Value, c: Value) -> (out: Result<Option<Control>>) {
        match a {
            Value::Nil => fail(),
            Value::Bool(_) => Ok(None),
            _ => Ok(Some(Control { counter: b, step: c, index: a })),
        }
    }
}

spec fn truthy(v: Value) -> bool { v != Value::Nil && v != Value::Bool(false) }
fn truth(v: &Value) -> (b: bool) ensures b == truthy(*v) { !matches!(v, Value::Nil | Value::Bool(false)) }
spec fn float(n: i64) -> Value { Value::Float(if n < 0 { 0 } else { n as u64 }) }
fn whole_float(n: i64) -> (v: Value) ensures v == float(n) { Value::Float(if n < 0 { 0 } else { n as u64 }) }

spec fn arith_name(n: Opcode) -> Option<&'static str> {
    match n {
        Opcode::Add | Opcode::Addi | Opcode::Addk => Some("+"),
        Opcode::Sub | Opcode::Subk => Some("-"),
        Opcode::Mul | Opcode::Mulk => Some("*"),
        Opcode::Mod | Opcode::Modk => Some("%"),
        Opcode::Pow | Opcode::Powk => Some("^"),
        Opcode::Div | Opcode::Divk => Some("/"),
        Opcode::Idiv | Opcode::Idivk => Some("//"),
        Opcode::Band | Opcode::Bandk => Some("&"),
        Opcode::Bor | Opcode::Bork => Some("|"),
        Opcode::Bxor | Opcode::Bxork => Some("~"),
        Opcode::Shl | Opcode::Shli => Some("<<"),
        Opcode::Shr | Opcode::Shri => Some(">>"),
        _ => None,
    }
}
fn arithmetic(n: Opcode) -> (out: Option<&'static str>) ensures out == arith_name(n) {
    match n {
        Opcode::Add | Opcode::Addi | Opcode::Addk => Some("+"),
        Opcode::Sub | Opcode::Subk => Some("-"),
        Opcode::Mul | Opcode::Mulk => Some("*"),
        Opcode::Mod | Opcode::Modk => Some("%"),
        Opcode::Pow | Opcode::Powk => Some("^"),
        Opcode::Div | Opcode::Divk => Some("/"),
        Opcode::Idiv | Opcode::Idivk => Some("//"),
        Opcode::Band | Opcode::Bandk => Some("&"),
        Opcode::Bor | Opcode::Bork => Some("|"),
        Opcode::Bxor | Opcode::Bxork => Some("~"),
        Opcode::Shl | Opcode::Shli => Some("<<"),
        Opcode::Shr | Opcode::Shri => Some(">>"),
        _ => None,
    }
}
spec fn prim(n: Opcode, l: Value, r: Value) -> Option<Value> {
    match (l, r) {
        (Value::Int(x), Value::Int(y)) if n == Opcode::Add => Some(Value::Int(vstd::wrapping::i64_specs::wrapping_add(x, y))),
        _ => None,
    }
}
fn primitive_math(n: Opcode, l: &Value, r: &Value) -> (out: Option<Value>) ensures out == prim(n, *l, *r) {
    match (*l, *r) {
        (Value::Int(x), Value::Int(y)) if n == Opcode::Add => Some(Value::Int(x.wrapping_add(y))),
        _ => None,
    }
}
spec fn numeric(v: Value) -> bool { v is Int || v is Float }
fn numeric_primitive(op: &'static str, l: &Value, r: &Value) -> (out: bool)
    ensures out == (numeric(*l) && numeric(*r)),
{
    matches!(l, Value::Int(_) | Value::Float(_)) && matches!(r, Value::Int(_) | Value::Float(_))
}

// ---- Theorem statements ----

// Delivering one value. A rejected destination changes nothing.
spec fn completed(r0: Frame, r1: Frame, dest: Destination, v: Value, ok: bool) -> bool {
    match dest {
        Destination::Register(n) => written(r0, r1, n as int, v, ok),
        Destination::Test(expected) => if truthy(v) != expected {
            ok == target(r0, 1) && r1 == if ok { moved(r0, r0.pc + 1) } else { r0 }
        } else {
            ok == r0.paired is Some && r1 == if ok { moved(r0, r0.paired->0 as int) } else { r0 }
        },
        Destination::Discard => ok && r1 == r0,
        Destination::Results(start, count) => ok == (start < r0.regs.len())
            && r1 == if ok { Frame { stored: Some((start, count, v)), ..r0 } } else { r0 },
    }
}

spec fn site(r: Frame, pair: Option<usize>) -> Ev {
    Ev::Expose(
        if r.pc == 0 { 0 } else { (r.pc - 1) as usize },
        match pair {
            Some(left) if left + 2 <= r.max_stack => (left + 2) as usize,
            _ => r.max_stack,
        })
}

// A selected operation. A ready value completes at once. A metamethod
// call publishes the caller site, parks the destination and leaves every
// register untouched.
spec fn finished(log: Seq<Ev>, v1: Lua, r0: Frame, r1: Frame, op: Operation, dest: Destination,
                 pair: Option<usize>, out: Result<Option<Step>>) -> bool {
    match op {
        Operation::Ready(v) => v1.log@ == log && completed(r0, r1, dest, v, out is Ok)
            && (out is Ok ==> out->Ok_0 is None),
        Operation::Call(f, args, event) => v1.log@ == log.push(site(r0, pair))
            && out == Ok::<Option<Step>,Error>(Some(Step::Call(f, args, Some((event, "metamethod")))))
            && r1 == (Frame { suspension: Suspension { waiting: Some(dest), ..r0.suspension }, ..r0 }),
    }
}

// An operation chosen by the VM after the logged events, or its failure
// decorated by blame. A failure delivers nothing.
spec fn selected(log: Seq<Ev>, ans: Result<Operation>, v1: Lua, r0: Frame, r1: Frame, dest: Destination,
                 pair: Option<usize>, blame: Option<Blame>, out: Result<Option<Step>>) -> bool {
    match ans {
        Ok(op) => finished(log, v1, r0, r1, op, dest, pair, out),
        Err(e) => r1 == r0 && v1.log@ == log
            && out == Err::<Option<Step>,Error>(match blame { Some(b) => blamed(b, e, r0.pc), None => e }),
    }
}

spec fn upfront(r0: Frame, r1: Frame, v1: Lua, out: Result<Option<Step>>) -> bool {
    out is Err && r1 == r0
}

// Names the frame between the two effects of SELF for the solver.
spec fn witness(r: Frame) -> bool { true }

// SELF: the receiver is copied to A+1, then looked up.
spec fn self_call(v0: Lua, v1: Lua, r0: Frame, rm: Frame, r1: Frame, ins: Instruction, b: Value,
                  out: Result<Option<Step>>) -> bool {
    written(r0, rm, ins.ra + 1, b, true)
        && selected(v0.log@.push(Ev::LookupConstant(b, ins.rc)), answer(v0), v1, rm, r1,
                    Destination::Register(ins.ra), None, Some(Blame::Register(ins.rb)), out)
}

spec fn lookups(n: Opcode) -> bool {
    matches!(n, Opcode::Gettabup | Opcode::Gettable | Opcode::Geti | Opcode::Getfield | Opcode::SelfOp)
}

spec fn read_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, name: Opcode, ins: Instruction,
                  out: Result<Option<Step>>) -> bool {
    let up = name == Opcode::Gettabup;
    let base = if up { v0.up } else { got(r0.regs@, ins.rb as int) };
    let blame = if up { Blame::Upvalue(ins.rb) } else { Blame::Register(ins.rb) };
    let read = if up { v0.log@.push(Ev::ReadUp(ins.rb)) } else { v0.log@ };
    // SELF copies the receiver before the lookup, so a failing or calling
    // lookup still observes the copy and nothing else.
    match base {
        Err(_) => upfront(r0, r1, v1, out),
        Ok(b) => if name == Opcode::SelfOp {
            if ins.ra + 1 < r0.regs.len() {
                exists |rm: Frame| #![trigger witness(rm)]
                    witness(rm) && self_call(v0, v1, r0, rm, r1, ins, b, out)
            } else {
                upfront(r0, r1, v1, out)
            }
        } else {
            match index_key(r0, name, ins, b) {
                None => upfront(r0, r1, v1, out),
                Some(event) => selected(read.push(event), answer(v0), v1, r0, r1,
                                        Destination::Register(ins.ra), None, Some(blame), out),
            }
        },
    }
}

spec fn index_key(r: Frame, name: Opcode, ins: Instruction, base: Value) -> Option<Ev> {
    match name {
        Opcode::Gettable => if ins.rc < r.regs.len() { Some(Ev::Lookup(base, r.regs@[ins.rc as int])) } else { None },
        Opcode::Geti => Some(Ev::Lookup(base, Value::Int(ins.rc as i64))),
        _ => Some(Ev::LookupConstant(base, ins.rc)),
    }
}

spec fn assign_key(r: Frame, name: Opcode, ins: Instruction) -> Result<Value> {
    match name {
        Opcode::Settable => got(r.regs@, ins.rb as int),
        Opcode::Seti => Ok(Value::Int(ins.rb as i64)),
        _ => got(r.consts@, ins.rb as int),
    }
}

spec fn write_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, name: Opcode, ins: Instruction,
                   out: Result<Option<Step>>) -> bool {
    let up = name == Opcode::Settabup;
    let base = if up { v0.up } else { got(r0.regs@, ins.ra as int) };
    let key = assign_key(r0, name, ins);
    let value = if ins.flag { got(r0.consts@, ins.rc as int) } else { got(r0.regs@, ins.rc as int) };
    let read = if up { v0.log@.push(Ev::ReadUp(ins.ra)) } else { v0.log@ };
    if base is Ok && key is Ok && value is Ok {
        selected(read.push(Ev::Assign(base->Ok_0, key->Ok_0, value->Ok_0)), answer(v0), v1, r0, r1,
                 Destination::Discard, None, Some(Blame::Assignment(up, ins.ra)), out)
    } else {
        upfront(r0, r1, v1, out)
    }
}

spec fn unary_name(n: Opcode) -> &'static str {
    match n { Opcode::Unm => "-", Opcode::Bnot => "~", Opcode::Not => "not", _ => "#" }
}

spec fn unary_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, name: Opcode, ins: Instruction,
                   out: Result<Option<Step>>) -> bool {
    if ins.rb < r0.regs.len() {
        selected(v0.log@.push(Ev::Unary(unary_name(name), r0.regs@[ins.rb as int])), answer(v0),
                 v1, r0, r1, Destination::Register(ins.ra), None, Some(Blame::Register(ins.rb)), out)
    } else {
        upfront(r0, r1, v1, out)
    }
}

spec fn compare_name(n: Opcode) -> &'static str {
    match n {
        Opcode::Lt | Opcode::Lti => "<", Opcode::Le | Opcode::Lei => "<=",
        Opcode::Gti => ">", Opcode::Gei => ">=", _ => "==",
    }
}
spec fn compare_rhs(r: Frame, name: Opcode, ins: Instruction) -> Result<Value> {
    match name {
        Opcode::Eqk => got(r.consts@, ins.rb as int),
        Opcode::Eq | Opcode::Lt | Opcode::Le => got(r.regs@, ins.rb as int),
        _ => if ins.rc != 0 { Ok(float(ins.ssb)) } else { Ok(Value::Int(ins.ssb)) },
    }
}

spec fn compare_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, name: Opcode, ins: Instruction,
                     out: Result<Option<Step>>) -> bool {
    let rhs = compare_rhs(r0, name, ins);
    if rhs is Ok && ins.ra < r0.regs.len() {
        selected(v0.log@.push(Ev::Binary(compare_name(name), r0.regs@[ins.ra as int], rhs->Ok_0)),
                 answer(v0), v1, r0, r1, Destination::Test(ins.flag), None, None, out)
    } else {
        upfront(r0, r1, v1, out)
    }
}

spec fn constant_form(n: Opcode) -> bool {
    matches!(n, Opcode::Addk | Opcode::Subk | Opcode::Mulk | Opcode::Modk | Opcode::Powk
        | Opcode::Divk | Opcode::Idivk | Opcode::Bandk | Opcode::Bork | Opcode::Bxork)
}
spec fn immediate_form(n: Opcode) -> bool { matches!(n, Opcode::Addi | Opcode::Shli | Opcode::Shri) }
spec fn math_rhs(r: Frame, name: Opcode, ins: Instruction) -> Result<Value> {
    if constant_form(name) { got(r.consts@, ins.rc as int) }
    else if immediate_form(name) { Ok(Value::Int(ins.ssc)) }
    else { got(r.regs@, ins.rc as int) }
}

// The primary, then its helper. Order: operands, helper word, primitive,
// hook, metamethod check, selection.
spec fn math_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, name: Opcode, ins: Instruction,
                  out: Result<Option<Step>>) -> bool {
    let op = arith_name(name);
    let lhs = got(r0.regs@, ins.rb as int);
    let rhs = math_rhs(r0, name, ins);
    if op is None || lhs is Err || rhs is Err || r0.helper_word is None {
        upfront(r0, r1, v1, out) && v1.log@ == v0.log@
    } else {
        let h = r0.helper_word->0;
        let rh = moved(r0, r0.pc + 1);
        let l = lhs->Ok_0;
        let x = rhs->Ok_0;
        let dest = Destination::Register(ins.ra);
        let log = if v0.hook_on && !(numeric(l) && numeric(x)) { v0.log@.push(Ev::Hook) } else { v0.log@ };
        match prim(name, l, x) {
            Some(v) => v1.log@ == v0.log@ && completed(rh, r1, dest, v, out is Ok)
                && (out is Ok ==> out->Ok_0 is None),
            None => {
                let primitive = numeric(l) && numeric(x);
                let hooked = v0.hook_on && !primitive;
                let after = Frame { regs: r1.regs, ..rh };
                if hooked && v0.yielded is Err {
                    out == Err::<Option<Step>,Error>(v0.yielded->Err_0) && v1.log@ == v0.log@.push(Ev::Hook)
                        && r1.regs@ == v0.edited@ && r1.pc == rh.pc
                } else if hooked && v0.yielded->Ok_0 {
                    out == Ok::<Option<Step>,Error>(Some(Step::HookYield)) && v1.log@ == v0.log@.push(Ev::Hook)
                        && r1.regs@ == v0.edited@ && r1.pc == rh.pc
                        && r1.suspension.paused_hook == Some(Pause::Arithmetic(h, ins.ra))
                } else if !primitive && (hooked || has_meta(l) || has_meta(x)) {
                    // The helper reads the registers as the hook left them.
                    exists |rm: Frame| #![trigger framed(rh, rm)] framed(rh, rm)
                        && rm.regs@ == (if hooked { v0.edited@ } else { r0.regs@ })
                        && selected(log.push(Ev::Helper(h, rm.regs@)), answer(v0), v1, rm, r1, dest, None, None, out)
                } else {
                    let (p, q) = if name == Opcode::Shli { (x, l) } else { (l, x) };
                    selected(log.push(Ev::Binary(op->0, p, q)), answer(v0), v1, rh, r1, dest, None,
                             Some(Blame::Arithmetic(h)), out)
                }
            },
        }
    }
}

spec fn run_ok(v: Lua, start: usize, end: usize) -> bool {
    v.run is Ok && v.run->Ok_0 is Some ==> start <= (v.run->Ok_0->0).0 < end - 1
}

spec fn concat_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, start: usize, end: usize,
                    out: Result<Option<Step>>) -> bool {
    if end - start > 2 && v0.run is Err {
        out == Err::<Option<Step>,Error>(v0.run->Err_0) && r1 == r0
    } else if end - start > 2 && v0.run->Ok_0 is Some {
        let (first, v) = v0.run->Ok_0->0;
        &&& v1.log@ == v0.log@.push(Ev::ConcatRun(start, end)).push(Ev::Charge(v))
        &&& if first < r0.regs.len() {
                &&& out == Ok::<Option<Step>,Error>(None)
                &&& r1.regs@ == r0.regs@.update(first as int, v)
                &&& r1.concat == if first > start { Some((start, (first + 1) as usize)) } else { r0.concat }
                &&& r1.pc == r0.pc && r1.suspension == r0.suspension
            } else { out is Err && r1 == r0 }
    } else {
        let left = (end - 2) as usize;
        let right = (end - 1) as usize;
        // The shrunk window is saved before the pair is tried.
        let rm = if left > start { Frame { concat: Some((start, right)), ..r0 } } else { r0 };
        if right < r0.regs.len() {
            let l = r0.regs@[left as int];
            let x = r0.regs@[right as int];
            let bad = if l is Int || l is Float || l is Bytes { right } else { left };
            let ran = if end - start > 2 { v0.log@.push(Ev::ConcatRun(start, end)) } else { v0.log@ };
            let log = ran.push(Ev::Binary("..", l, x));
            match answer(v0) {
                Err(e) => out == Err::<Option<Step>,Error>(blamed(Blame::Register(bad), e, r0.pc))
                    && r1 == rm && v1.log@ == log,
                Ok(op) => finished(match op { Operation::Ready(v) => log.push(Ev::Charge(v)), _ => log },
                                   v1, rm, r1, op, Destination::Register(left), Some(left), out),
            }
        } else {
            out is Err && r1 == rm
        }
    }
}

spec fn returns(out: Result<Option<Step>>, values: Seq<Value>) -> bool {
    match out { Ok(Some(Step::End(ByteExit::Return(v)))) => v@ =~= values, _ => false }
}
spec fn iterates(out: Result<Option<Step>>, callee: Value, values: Seq<Value>) -> bool {
    match out {
        Ok(Some(Step::Call(f, args, label))) => f == callee && args@ =~= values
            && label == Some(("for iterator", "for iterator")),
        _ => false,
    }
}

// Every tag of the kernel: CALL, TAILCALL, RETURN, SETLIST and the two
// variadic setups stay in the dispatcher.
spec fn step_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, name: Opcode, ins: Instruction,
                  out: Result<Option<Step>>) -> bool {
    let a = ins.ra as int;
    let b = ins.rb as int;
    let done = out is Ok ==> out->Ok_0 is None;
    let silent = v1.log@ == v0.log@;
    let put = |v: Value| done && written(r0, r1, a, v, out is Ok);
    let load = |v: Result<Value>| match v { Ok(v) => put(v), Err(e) => out is Err && r1 == r0 };
    match name {
        Opcode::Move => silent && load(got(r0.regs@, b)),
        Opcode::Loadi => silent && put(Value::Int(ins.ssbx)),
        Opcode::Loadf => silent && put(float(ins.ssbx)),
        Opcode::Loadk => silent && load(got(r0.consts@, ins.ubx as int)),
        Opcode::Loadkx => silent && done && match r0.extra_word {
            None => out is Err && r1 == r0,
            Some(i) => match got(r0.consts@, i as int) {
                Ok(v) => written(moved(r0, r0.pc + 1), r1, a, v, out is Ok),
                Err(_) => out is Err && r1.regs == r0.regs,
            },
        },
        Opcode::Loadfalse | Opcode::Loadtrue => silent && put(Value::Bool(name == Opcode::Loadtrue)),
        Opcode::Lfalseskip => silent && done && (out is Ok ==>
            r1.regs@ == r0.regs@.update(a, Value::Bool(false)) && r1.pc == r0.pc + 1),
        Opcode::Loadnil => silent && done && framed(r0, r1) && r1.regs.len() == r0.regs.len()
            && ((out is Ok) == (a + b < r0.regs.len()))
            && (forall |i: int| 0 <= i < r0.regs.len() ==> #[trigger] r1.regs@[i]
                    == if a <= i <= a + b { Value::Nil } else { r0.regs@[i] }),
        Opcode::Getupval => logged(v0, v1, Ev::ReadUp(ins.rb)) && load(v0.up),
        Opcode::Setupval => done && r1 == r0 && (a < r0.regs.len() ==>
            logged(v0, v1, Ev::WriteUp(ins.rb, r0.regs@[a]))),
        Opcode::Gettabup | Opcode::Gettable | Opcode::Geti | Opcode::Getfield | Opcode::SelfOp =>
            read_post(v0, v1, r0, r1, name, ins, out),
        Opcode::Settabup | Opcode::Settable | Opcode::Seti | Opcode::Setfield =>
            write_post(v0, v1, r0, r1, name, ins, out),
        Opcode::Newtable => done && (out is Err && v0.made is Err ==> r1.regs == r0.regs)
            && (out is Ok ==> v0.made is Ok && r1.regs@ == r0.regs@.update(a, v0.made->Ok_0) && r1.pc == r0.pc + 1),
        Opcode::Unm | Opcode::Bnot | Opcode::Not | Opcode::Len => unary_post(v0, v1, r0, r1, name, ins, out),
        Opcode::Concat => silent && done && ((out is Ok) == (b >= 2))
            && r1 == if b >= 2 { Frame { concat: Some((ins.ra, (a + b) as usize)), ..r0 } } else { r0 },
        Opcode::Close => logged(v0, v1, Ev::Close(ins.ra)) && done && r1.regs == r0.regs && r1.pc == r0.pc
            && (forall |i: int| a <= i < r0.regs.len() ==> #[trigger] r1.detached@.contains(i))
            && ((out is Ok) == (v0.unit is Ok)),
        Opcode::Tbc => logged(v0, v1, Ev::Track(ins.ra)) && done && r1 == r0 && ((out is Ok) == (v0.unit is Ok)),
        Opcode::Jmp => silent && done && ((out is Ok) == target(r0, ins.ssj as int))
            && r1 == if out is Ok { moved(r0, r0.pc + ins.ssj) } else { r0 },
        Opcode::Test | Opcode::Testset => silent && done && match got(r0.regs@, if name == Opcode::Test { a } else { b }) {
            Err(_) => out is Err && r1 == r0,
            Ok(v) => if truthy(v) != ins.flag {
                r1.regs == r0.regs && (out is Ok ==> r1.pc == r0.pc + 1)
            } else {
                (out is Ok ==> r1.pc == r0.paired->0
                    && r1.regs@ == if name == Opcode::Testset { r0.regs@.update(a, v) } else { r0.regs@ })
            },
        },
        Opcode::Eq | Opcode::Lt | Opcode::Le | Opcode::Eqk | Opcode::Eqi | Opcode::Lti | Opcode::Lei
        | Opcode::Gti | Opcode::Gei => compare_post(v0, v1, r0, r1, name, ins, out),
        Opcode::Return0 => silent && r1 == r0 && out is Ok && returns(out, Seq::<Value>::empty()),
        Opcode::Return1 => silent && r1 == r0 && (out is Ok) == (a < r0.regs.len())
            && (out is Ok ==> returns(out, seq![r0.regs@[a]])),
        Opcode::Forloop => silent && done && r1.regs.len() == r0.regs.len(),
        Opcode::Forprep => done && r1.regs.len() == r0.regs.len(),
        Opcode::Tforprep => done && (out is Ok ==> a + 3 < r0.regs.len()
            && logged(v0, v1, Ev::Iterator((a + 2) as usize, r0.regs@[a + 3]))
            && r1.regs@ == r0.regs@.update(a + 3, r0.regs@[a + 2]).update(a + 2, r0.regs@[a + 3])
            && r1.pc == r0.pc + ins.ubx),
        // A generic for call publishes the call site and parks C results at
        // A+3 without writing any register.
        Opcode::Tforcall => r1.regs == r0.regs && r1.pc == r0.pc && (out is Ok ==>
            a + 3 < r0.regs.len()
            && v1.log@ == v0.log@.push(Ev::Expose((r0.pc - 1) as usize, ins.ra)).push(Ev::CheckIterator(r0.regs@[a]))
            && r1.suspension.waiting == Some(Destination::Results((a + 3) as usize, (ins.rc + 1) as usize))
            && iterates(out, r0.regs@[a], seq![r0.regs@[a + 1], r0.regs@[a + 3]])),
        Opcode::Tforloop => silent && done && r1.regs == r0.regs && (out is Ok ==> a + 3 < r0.regs.len()
            && r1.pc == if r0.regs@[a + 3] != Value::Nil { r0.pc - ins.ubx } else { r0.pc as int }),
        Opcode::Closure => logged(v0, v1, Ev::Closure(ins.ubx)) && load(v0.made),
        Opcode::Getvarg => logged(v0, v1, Ev::Hidden(ins.rc)) && load(v0.made),
        Opcode::Errnnil => done && r1 == r0 && silent && match got(r0.regs@, a) {
            Err(_) => out is Err,
            Ok(v) => ((out is Ok) == (v == Value::Nil))
                && (v != Value::Nil ==> out == Err::<Option<Step>,Error>(blamed(Blame::Global(ins.ubx), raw(), r0.pc))),
        },
        _ => math_post(v0, v1, r0, r1, name, ins, out),
    }
}
}

fn main() {}
