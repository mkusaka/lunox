//! One register instruction against a logged interpreter interface.
//! The kernel is the code the runtime calls. Frame and VM methods below
//! are MODELS of the runtime methods: they record each effect and return
//! an arbitrary answer held in the initial state, or follow a stated
//! contract, so the theorems hold for every answer. Nothing here proves
//! the runtime methods against these models. The assumed ones are:
//!
//! Frame, by contract: read, write, constant, jump (flow::jump_pc),
//! next_jump (flow::paired_jump), extra and helper (flow::fetch_extra and
//! fetch_arithmetic: a wrong word is still consumed), size, width, detach
//! (same value in a new cell), save_concat (concat::concat_window), end
//! (operands::result_end: an open list consumes top) and pause_hook.
//! Registers are a vector, so no two indexes share a cell and nothing else
//! writes them. The model uses the shared result store on this vector and
//! a logical spill; the runtime's physical cells and extent are adapters.
//!
//! range, transfer_range, clip_spill, clear_dead, store_owned and
//! store_results are not assumed of the kernels: transfer_refines shows that
//! the kernels, over any Cells, leave a window their contracts allow, given
//! regs + extent + stored values <= usize::MAX. What remains assumed there
//! is Cells (src/cells.rs) and that each runtime Frame method is the call
//! transfer_refines makes.
//!
//! VM, arbitrary answers that leave the frame's registers, pc, top and
//! spill alone except where said: upvalue, set_upvalue (successful cell
//! resolution updates exactly its alias if that cell is in this frame),
//! new_table, new_closure, hidden_argument,
//! start_close, track_local, track_iterator,
//! expose, hooked, has_metatable, concat_registers (a run it returns
//! starts inside the window, an assumption of concat_step), charge_text,
//! check_iterator, check_callable and the error decorators (the error is
//! tagged with the decorator that received it; no text). helper_hook may
//! rewrite every register. uncallable cuts the registers at the argument
//! end when the c-host state cannot recover. accelerate rewrites any
//! register and may fail. numeric_primitive is exact except that a float's
//! integrality is a free flag.
//!
//! The binary path uses binary_route, binary_fallback and
//! arithmetic_helper_operation. Its VM answers are metatable presence,
//! raw field values, callable admission, primitive/concat/miss results
//! and diagnostics; no arbitrary Operation::Call answer is supplied.
//! A helper probe models the raw fields as they are after any hook edits.
//! Index reads use lookup_chain, with storage normalization, raw probes,
//! constant-key materialization and error formatting supplied by the VM.
//! Index writes use assign_chain, with normalized keys, cached handler
//! replies, capacity, and committing storage effects supplied by the VM.
//! The unary path uses register_unary, with primitive results, raw method
//! lookup, and rejection diagnostics supplied by the VM.
//!
//! The primary arithmetic answer is supplied in Lua. Control::prepare
//! and Control::advance are arbitrary functions of their arguments.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "fragments/stack_unit.rs"]
mod stacks;
#[path = "../src/kernels/metamethod_site.rs"]
mod site_kernel;
pub(crate) use site_kernel::*;
#[path = "../src/kernels/detach.rs"]
mod detach_kernel;
pub(crate) use detach_kernel::*;
#[path = "../src/kernels/dispatch.rs"]
mod dispatch_kernel;
pub(crate) use dispatch_kernel::*;
#[path = "../src/kernels/binary_fallback.rs"]
mod binary_fallback_kernel;
use binary_fallback_kernel::{BinaryRoute, arithmetic_helper_operation, binary_fallback, binary_route};
#[path = "../src/kernels/fallback.rs"]
mod fallback_kernel;
use fallback_kernel::{arithmetic_event_index, arithmetic_operands};
#[path = "../src/kernels/index_chain.rs"]
mod index_chain_kernel;
use index_chain_kernel::lookup_chain;
#[path = "../src/kernels/index_assign.rs"]
mod index_assign_kernel;
use index_assign_kernel::assign_chain;
#[path = "../src/kernels/at.rs"]
mod at_kernel;
pub(crate) use at_kernel::*;
#[path = "../src/kernels/continuation.rs"]
mod continuation_kernel;
#[path = "../src/kernels/fetch_at.rs"]
mod fetch_kernel;
use fetch_kernel::fetch_at;
#[path = "../src/kernels/suffix.rs"]
mod suffix_kernel;
use suffix_kernel::{SuffixKind, extra_payload, list_offset, next_suffix, suffix_kind};
#[path = "../src/kernels/operands.rs"]
mod operands_kernel;
use operands_kernel::{branch_target, result_end};
#[path = "../src/kernels/concat.rs"]
mod concat_window_kernel;
use concat_window_kernel::concat_window;
#[path = "../src/kernels/handler_frames.rs"]
mod handler_limits;
use handler_limits::{native_call_full, native_call_error_at};
#[path = "../src/kernels/step_follow.rs"]
mod step_action;
use step_action::{Follow, follow, native_reply};
#[path = "../src/kernels/close_registers.rs"]
mod register_closers;
use register_closers::pop_close_register;
#[path = "../src/kernels/pending.rs"]
mod pending_close;
use pending_close::{CloseAction, advance_close, commit_return, pending_count};
#[path = "../src/kernels/finalization.rs"]
mod finalization;
use finalization::close_arguments;
#[path = "../src/kernels/unary_fallback.rs"]
mod unary_fallback_kernel;
use unary_fallback_kernel::register_unary;
#[path = "../src/kernels/return_route.rs"]
mod return_route;
use return_route::{FrameKind, ReturnTo, pop_frame, return_to};
#[path = "../src/kernels/thread_state.rs"]
mod thread_state;
use thread_state::{State, begin_resume, publish};

pub(crate) use continuation_kernel::*;

#[path = "fragments/tail_delivery.rs"]
mod tail_delivery;

verus! {
type Result<T> = core::result::Result<T, Error>;

const NATIVE_LIMIT: usize = 200;

// Contract of the unused library-entry adapter in handler_limits.
spec fn library_heap_admitted(library: usize, protected: usize, active: bool) -> bool {
    library == protected || !active
}

#[derive(Clone,Copy,PartialEq,Eq,Structural)]
pub struct Number { pub bits: i64, pub exact: bool }
// Float carries an abstract payload and whether it has an exact integer
// value, which is all numeric_primitive reads of it.
#[derive(Clone,Copy,PartialEq,Eq,Structural)]
pub enum Value { Nil, Bool(bool), Int(i64), Float(Number), Bytes(u64), Table(usize),
    Userdata(u64), Native(u64), Function(u64), Thread(usize), UpvalueId(u64) }

#[derive(Clone,Copy,PartialEq,Eq,Structural)]
#[repr(u8)]
enum Opcode { Move, Loadi, Loadf, Loadk, Loadkx, Loadfalse, Lfalseskip, Loadtrue, Loadnil,
    Getupval, Setupval, Gettabup, Gettable, Geti, Getfield, Settabup, Settable, Seti, Setfield,
    Newtable, SelfOp, Addi, Addk, Subk, Mulk, Modk, Powk, Divk, Idivk, Bandk, Bork, Bxork,
    Shli, Shri, Add, Sub, Mul, Mod, Pow, Div, Idiv, Band, Bor, Bxor, Shl, Shr, Mmbin, Mmbini, Mmbink,
    Unm, Bnot, Not, Len, Concat, Close, Tbc, Jmp, Eq, Lt, Le, Eqk, Eqi, Lti, Lei, Gti, Gei,
    Test, Testset, Call, Tailcall, Return, Return0, Return1, Forloop, Forprep, Tforprep, Tforcall,
    Tforloop, Setlist, Closure, Vararg, Getvarg, Errnnil, Varargprep, Extraarg }

// Decoded operands. The decoder itself is proved in instruction.rs.
#[derive(Clone,Copy,PartialEq,Eq,Structural)]
struct Instruction { raw: u32, ra: usize, rb: usize, rc: usize, flag: bool, ubx: usize, ssbx: i64, ssj: i64, ssb: i64, ssc: i64,
    uvb: usize, tag: Option<Opcode> }
type Word = (Opcode, Instruction);

// The values the spill may hold.
pub open spec fn scalar_value(v: Value) -> bool { v is Nil || v is Bool || v is Int || v is Float }

spec fn ins_ok(i: Instruction) -> bool {
    i.ra <= 255 && i.rb <= 255 && i.rc <= 255 && i.ubx < 131072 && i.uvb < 64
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
    fn vb(self) -> (n: usize) ensures n == self.uvb { self.uvb }
    fn opcode(self) -> (op: Result<Opcode>)
        ensures op == if self.tag is Some { Ok(self.tag->0) } else { Err(raw()) },
    { if let Some(op) = self.tag { Ok(op) } else { fail() } }
    fn table_offset(self, extra: usize) -> (n: Option<usize>) ensures n == list_base(self, extra) {
        list_offset(self.flag, extra, ((self.raw >> 22) & 1023) as usize)
    }
}

// Where a failure was blamed. cause keeps the original error object and
// pc the position after the words the instruction consumed.
#[derive(Clone,Copy)]
enum Blame { Raw, Register(usize), Upvalue(usize), Assignment(bool,usize), Arithmetic(Instruction),
    Uncallable(usize), Global(usize), Loop, Unsupported, Instruction, Metamethod(&'static str), MalformedHelper,
    IndexType(Value), IndexLimit, FieldKey, MissingClose, AssignmentLimit, OrderedTypes(Value, Value) }

#[derive(Clone,Copy)]
struct Error { blame: Blame, cause: u64, pc: usize }

spec fn raw() -> Error { Error { blame: Blame::Raw, cause: 0, pc: 0 } }
fn fail<T>() -> (out: Result<T>) ensures out == Err::<T,Error>(raw()) {
    Err(Error { blame: Blame::Raw, cause: 0, pc: 0 })
}

#[derive(Clone,Copy)]
enum Destination { Register(usize), Test(bool), Discard, Results(usize,usize), NativeTail(usize) }
enum Operation { Ready(Value), Call(Value, Vec<Value>, &'static str) }
type Values = Vec<Value>;
type Slot = Value;
type PendingClose = Option<(usize, Option<usize>)>;

struct CloseStack { registers: Vec<usize>, values: Vec<Slot> }

impl CloseStack {
    fn pop_from(&mut self, level: usize) -> (out: Option<Slot>)
        requires old(self).registers.len() == old(self).values.len(),
        ensures if old(self).registers.len() > 0 && old(self).registers@.last() >= level {
            out == Some(old(self).values@.last()) && final(self).registers@ == old(self).registers@.drop_last()
                && final(self).values@ == old(self).values@.drop_last()
        } else { out is None && final(self).registers@ == old(self).registers@
            && final(self).values@ == old(self).values@ },
    { pop_close_register(&mut self.registers, &mut self.values, level) }
}

spec fn done(count: Option<usize>) -> CloseAction {
    match count { Some(n) => CloseAction::Return(n), None => CloseAction::Continue }
}

fn live_result(slot: &Slot) -> (out: Value) ensures out == *slot { *slot }

#[derive(Clone,Copy)]
enum Pause { Instruction, Arithmetic(Instruction, usize) }
enum ByteExit { Return(Vec<Value>), TailCall(Value, Vec<Value>) }
type CallName = Option<(&'static str, &'static str)>;
enum Step { HookYield, Call(Value, Values, CallName), End(ByteExit) }

#[derive(Clone,Copy)]
struct Suspension { waiting: Option<Destination>, paused_hook: Option<Pause> }
impl Suspension {
    fn take_destination(&mut self) -> (out: Result<Destination>)
        ensures final(self).waiting is None, final(self).paused_hook == old(self).paused_hook,
            out == match old(self).waiting { Some(dest) => Ok(dest), None => Err(raw()) },
    {
        match self.waiting.take() { Some(dest) => Ok(dest), None => fail() }
    }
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
    regs: Vec<Value>, consts: Vec<Value>, pc: usize, code: Vec<Word>, max_stack: usize,
    top: Option<usize>, suspension: Suspension, concat: Option<(usize,usize)>, closing: PendingClose,
    stored: Ghost<Option<(usize,usize,Seq<Value>)>>, detached: Ghost<Set<int>>,
    // Open results past the registers that are not yet cells, and what a
    // result store may leave behind.
    spill: Vec<Value>,
    // Prototype flags, fixed parameters, pending closers and the answers
    // about them.
    is_variadic: bool, is_vatab: bool, params: usize, no_closers: bool,
    captured: Result<()>, dropped: Ghost<bool>,
    varargs: Values,
}

// Only the protected prefix and the Lua register frame participate here.
enum ParkedActivation { Protected(Option<Value>), Lua(Frame) }
type Stack = Vec<ParkedActivation>;
spec fn stored_as(r: Frame, start: usize, count: usize, vals: Seq<Value>) -> bool {
    r.stored@ is Some && (r.stored@->0).0 == start && (r.stored@->0).1 == count && (r.stored@->0).2 =~= vals
}
// A result store may change registers, top and spill and nothing else.
spec fn stored_frame(r0: Frame, r1: Frame) -> bool {
    r1 == Frame { stored: r1.stored, regs: r1.regs, top: r1.top, spill: r1.spill, ..r0 }
}
spec fn selects(v: Lua, r: Frame, a: usize, end: usize) -> bool {
    a + 1 < r.regs@.len() && end > r.regs@.len() && v.selected is Some
}
fn copy(v: &Vec<Value>) -> (w: Vec<Value>) ensures w@ == v@ {
    let mut w = Vec::new();
    let mut i = 0;
    while i < v.len()
        invariant i <= v.len(), w@ == v@.take(i as int),
        decreases v.len() - i,
    {
        w.push(v[i]);
        i += 1;
        assert(w@ =~= v@.take(i as int));
    }
    assert(w@ =~= v@);
    w
}

// The stack the transfer kernel speaks about: registers, then open results.
spec fn stack(r: Frame) -> Seq<Value> { r.regs@ + r.spill@ }
// A physical spill extent can materialize additional nil cells. The
// logical range that was readable before materialization keeps its values.
spec fn materialized_prefix(r0: Frame, r1: Frame) -> bool {
    &&& r1 == Frame { regs: r1.regs, spill: r1.spill, ..r0 }
    &&& r1.spill.len() == 0 && stack(r0).len() <= r1.regs.len()
    &&& r1.regs@.take(stack(r0).len() as int) == stack(r0)
}
spec fn in_stack(r: Frame, begin: int, end: int) -> bool {
    begin <= r.regs@.len() && begin <= end && (end <= r.regs@.len() || end <= stack(r).len())
}
spec fn cut(s: Seq<Value>, n: int) -> Seq<Value> {
    if n <= 0 { Seq::empty() } else if n < s.len() { s.take(n) } else { s }
}
spec fn cleared(s: Seq<Value>, from: int) -> Seq<Value> {
    Seq::new(s.len(), |i: int| if from <= i { Value::Nil } else { s[i] })
}

spec fn got(s: Seq<Value>, n: int) -> Result<Value> {
    if 0 <= n < s.len() { Ok(s[n]) } else { Err(raw()) }
}
spec fn target(r: Frame, off: int) -> bool { 0 <= r.pc + off < r.code.len() }
spec fn moved(r: Frame, pc: int) -> Frame { Frame { pc: pc as usize, ..r } }
// A fetched word is consumed even when it has the wrong opcode.
spec fn fetched(r: Frame) -> Frame { if r.pc < r.code.len() { moved(r, r.pc + 1) } else { r } }
spec fn suffix_at(r: Frame, kind: SuffixKind) -> Option<Instruction> {
    if r.pc < r.code.len() && suffix_kind(r.code@[r.pc as int].1.raw) == kind {
        Some(r.code@[r.pc as int].1)
    } else { None }
}
spec fn extra_at(r: Frame) -> Option<usize> {
    match suffix_at(r, SuffixKind::Extra) {
        Some(w) => Some(((w.raw >> 7) & 33554431u32) as usize),
        None => None,
    }
}
spec fn helper_at(r: Frame) -> Option<Instruction> { suffix_at(r, SuffixKind::Arithmetic) }
spec fn pair_target(r: Frame) -> int {
    r.pc + 1 + ((((suffix_at(r, SuffixKind::Jump)->0).raw >> 7) & 33554431u32) as int) - 16777215
}
spec fn pairs(r: Frame) -> bool {
    suffix_at(r, SuffixKind::Jump) is Some && 0 <= pair_target(r) < r.code.len()
}
spec fn paired(r: Frame) -> Frame {
    if pairs(r) { moved(r, pair_target(r)) } else { fetched(r) }
}
spec fn list_base(i: Instruction, extra: usize) -> Option<usize> {
    let low = ((i.raw >> 22) & 1023u32) as int;
    if !i.flag { Some(low as usize) }
    else if extra * 1024 + low <= usize::MAX { Some((extra * 1024 + low) as usize) }
    else { None }
}
spec fn raw_words(code: Seq<Word>) -> Seq<u32> {
    Seq::new(code.len(), |i: int| code[i].1.raw)
}
spec fn consumed(r: Frame, count: usize) -> Frame {
    if count == 0 { Frame { top: None, ..r } } else { r }
}
// The register window is the only difference.
spec fn framed(r0: Frame, r1: Frame) -> bool { r1 == Frame { regs: r1.regs, ..r0 } }
spec fn closure_made(v: Lua, r0: Frame, r1: Frame, n: int, out: Result<()>) -> bool {
    match v.made {
        Err(e) => out == Err::<(), Error>(e) && r1 == r0,
        Ok(child) => written(r0, r1, n, child, n < r0.regs.len())
            && out == if n < r0.regs.len() { v.unit } else { Err::<(), Error>(raw()) },
    }
}

spec fn written(r0: Frame, r1: Frame, n: int, v: Value, ok: bool) -> bool {
    &&& ok == (0 <= n < r0.regs.len())
    &&& framed(r0, r1)
    &&& r1.regs@ == if ok { r0.regs@.update(n, v) } else { r0.regs@ }
}

// What the model methods of the register window promise. transfer_refines
// shows that the kernels over Cells stay inside these.
spec fn range_allowed(r: Frame, begin: usize, end: usize, ok: bool, values: Seq<Value>) -> bool {
    ok == in_stack(r, begin as int, end as int)
        && (ok ==> values == stack(r).subrange(begin as int, end as int))
}
spec fn transfer_allowed(r0: Frame, r1: Frame, begin: usize, end: usize, returning: bool,
                         ok: bool, values: Seq<Value>) -> bool {
    &&& range_allowed(r0, begin, end, ok, values)
    &&& r1 == Frame { spill: r1.spill, ..r0 }
    &&& !returning && ok ==> cut(r1.spill@, end - r0.regs@.len()) == cut(r0.spill@, end - r0.regs@.len())
}
spec fn clip_allowed(r0: Frame, r1: Frame, end: usize) -> bool {
    r1.spill@ == cut(r0.spill@, end - r0.regs@.len()) && r1 == Frame { spill: r1.spill, ..r0 }
}
spec fn clear_allowed(r0: Frame, r1: Frame, from: usize) -> bool {
    r1.regs@ == cleared(r0.regs@, from as int) && framed(r0, r1)
}
spec fn store_valid(r: Frame, start: usize, count: usize, vals: Seq<Value>) -> bool {
    &&& stack(r).len() + vals.len() <= usize::MAX
    &&& if count == 0 { start <= r.regs.len() } else { count == 1 || start + count - 1 <= r.regs.len() }
}
#[verifier::opaque]
spec fn result_contents(regs: Seq<Value>, spill: Seq<Value>, r: Frame, start: usize, count: usize,
                        vals: Seq<Value>) -> bool {
    if count == 0 {
        &&& r.top == Some((start + vals.len()) as usize)
        &&& start + vals.len() <= stack(r).len()
        &&& stack(r).subrange(start as int, start + vals.len()) == vals
        &&& stack(r).take(start as int) == (regs + spill).take(start as int)
    } else {
        &&& r.regs.len() == regs.len() && r.spill@ == spill
        &&& forall |j: int| 0 <= j < regs.len() ==> #[trigger] r.regs@[j]
            == if start <= j < start + count - 1 { stacks::value_at(vals, j - start) } else { regs[j] }
    }
}
spec fn store_allowed(r0: Frame, r1: Frame, start: usize, count: usize, vals: Seq<Value>, ok: bool) -> bool {
    &&& ok == store_valid(r0, start, count, vals)
    &&& r1.stored@ == Some((start, count, vals))
    &&& r1.regs@.len() >= r0.regs@.len()
    &&& stored_frame(r0, r1)
    &&& ok ==> result_contents(r0.regs@, r0.spill@, r1, start, count, vals)
}

pub struct ModelCells(pub Vec<Value>);
impl stacks::Cells for ModelCells {
    open spec fn view(&self) -> Seq<Value> { self.0@ }
    open spec fn ids(&self) -> Seq<int> { Seq::new(self.0@.len(), |i: int| i) }
    fn width(&self) -> usize { self.0.len() }
    fn get(&self, n: usize) -> Value { self.0[n] }
    fn set(&mut self, n: usize, value: Value) {
        self.0.set(n, value);
        assert(stacks::Cells::distinct(self));
    }
    fn push(&mut self, value: Value) {
        self.0.push(value);
        assert(stacks::Cells::distinct(self));
    }
    fn resize(&mut self, len: usize) {
        self.0.resize(len, Value::Nil);
        assert(self.0@ =~= stacks::padded(old(self).0@, len as int));
        assert(stacks::Cells::distinct(self));
    }
    fn truncate(&mut self, end: usize) { self.0.truncate(end); }
}

fn into_spill(spill: Vec<Value>) -> (out: stacks::Spill)
    ensures stacks::wf(out), stacks::over(out) == spill@,
{
    let s = stacks::Spill { buffer: spill, prefix: 0, holes: 0, known_nils: 0 };
    let n = s.buffer.len();
    assert(s.buffer@.len() == n);
    assert(s.buffer@.skip(0) =~= s.buffer@);
    assert(stacks::over(s) =~= s.buffer@);
    s
}

impl Frame {
    fn range(&self, begin: usize, end: usize) -> (out: Result<Vec<Value>>)
        ensures range_allowed(*self, begin, end, out is Ok, out->Ok_0@),
            out is Err ==> out->Err_0 == raw(),
    {
        let width = self.regs.len();
        if begin > width || begin > end || (end > width && end - width > self.spill.len()) {
            return fail();
        }
        let mut values = Vec::new();
        let mut i = begin;
        while i < end
            invariant begin <= i <= end, width == self.regs.len(), end <= stack(*self).len(),
                values@ == stack(*self).subrange(begin as int, i as int),
            decreases end - i,
        {
            if i < width { values.push(self.regs[i]); } else { values.push(self.spill[i - width]); }
            i += 1;
            assert(values@ =~= stack(*self).subrange(begin as int, i as int));
        }
        Ok(values)
    }
    fn transfer_range(&mut self, begin: usize, end: usize, returning: bool) -> (out: Result<Vec<Value>>)
        ensures transfer_allowed(*old(self), *final(self), begin, end, returning, out is Ok, out->Ok_0@),
    {
        let values = self.range(begin, end);
        if returning { self.spill.clear(); }
        values
    }
    fn clip_spill(&mut self, end: usize)
        ensures clip_allowed(*old(self), *final(self), end),
    {
        let keep = if end > self.regs.len() { end - self.regs.len() } else { 0 };
        self.spill.truncate(keep);
        assert(self.spill@ =~= cut(old(self).spill@, end - old(self).regs@.len()));
    }
    fn clear_dead(&mut self, from: usize)
        ensures clear_allowed(*old(self), *final(self), from),
    {
        let mut i = if from < self.regs.len() { from } else { self.regs.len() };
        while i < self.regs.len()
            invariant framed(*old(self), *self), self.regs.len() == old(self).regs.len(),
                i <= self.regs.len(), from >= self.regs.len() ==> i == self.regs.len(),
                from < self.regs.len() ==> from <= i,
                forall |j: int| 0 <= j < self.regs.len() ==> #[trigger] self.regs@[j]
                    == if from <= j < i { Value::Nil } else { old(self).regs@[j] },
            decreases self.regs.len() - i,
        {
            self.regs.set(i, Value::Nil);
            i += 1;
        }
        assert(self.regs@ =~= cleared(old(self).regs@, from as int));
    }
    // The suffix of an open scalar spill that answers a select, if it does.
    // Making its holes physical changes no value.
    fn select_open(&mut self, vm: &Lua, a: usize, end: usize) -> (out: Result<Option<Vec<Value>>>)
        requires a <= 255,
        ensures *final(self) == *old(self), out is Ok,
            match out->Ok_0 {
                Some(v) => selects(*vm, *old(self), a, end) && v@ == vm.selected->0@,
                None => !selects(*vm, *old(self), a, end),
            },
    {
        if a + 1 >= self.regs.len() || end <= self.regs.len() { return Ok(None); }
        match &vm.selected {
            Some(v) => {
                let w = copy(v);
                Ok(Some(w))
            },
            None => Ok(None),
        }
    }
    fn closers_empty(&self) -> (out: bool) ensures out == self.no_closers { self.no_closers }
    fn pending(&self, begin: usize, end: usize) -> (out: Result<usize>)
        ensures (out is Ok) == in_stack(*self, begin as int, end as int),
            out is Ok ==> out->Ok_0 == end - begin,
    {
        match pending_count(begin, end, self.regs.len(), self.spill.len()) {
            Some(count) => Ok(count),
            None => fail(),
        }
    }
    fn detach_captured(&mut self) -> (out: Result<()>)
        ensures out == old(self).captured, *final(self) == *old(self),
    { self.captured }
    fn variadic(&self) -> (out: bool) ensures out == self.is_variadic { self.is_variadic }
    fn vatab(&self) -> (out: bool) ensures out == self.is_vatab { self.is_vatab }
    fn fixed(&self) -> (out: usize) ensures out == self.params { self.params }
    fn drop_varargs(&mut self)
        ensures final(self).dropped@, final(self).varargs.len() == 0,
            *final(self) == (Frame { dropped: final(self).dropped, varargs: final(self).varargs, ..*old(self) }),
    { self.dropped = Ghost(true); self.varargs.clear(); }
    fn refresh(&mut self, vm: &mut Lua)
        ensures *final(self) == *old(self), logged(*old(vm), *final(vm), Ev::Refresh),
            *final(vm) == (Lua { log: final(vm).log, ..*old(vm) }),
    { vm.record(Ghost(Ev::Refresh)) }
    // The borrowed and owned production paths have the same logical
    // result-store contract (`transfer_refines`).
    fn store_owned(&mut self, start: usize, count: usize, vals: Vec<Value>) -> (out: Result<()>)
        ensures store_allowed(*old(self), *final(self), start, count, vals@, out is Ok),
            stored_as(*final(self), start, count, vals@),
    {
        self.store_results(start, count, vals.as_slice())
    }
    fn store_varargs(&mut self, a: usize, c: usize) -> (out: Result<()>)
        ensures store_allowed(*old(self), *final(self), a, c, old(self).varargs@, out is Ok),
    {
        let values = copy(&self.varargs);
        self.store_results(a, c, values.as_slice())
    }
    fn read(&self, n: usize) -> (out: Result<Value>) ensures out == got(self.regs@, n as int) {
        if n < self.regs.len() { Ok(self.regs[n]) } else { fail() }
    }
    fn move_register(&mut self, to: usize, from: usize) -> (out: Result<()>)
        ensures match got(old(self).regs@, from as int) {
            Ok(v) => written(*old(self), *final(self), to as int, v, out is Ok),
            Err(_) => out is Err,
        }, out is Err ==> *final(self) == *old(self) && out->Err_0 == raw(),
    {
        let value = self.read(from)?;
        self.write(to, value)
    }
    fn constant(&self, n: usize) -> (out: Result<Value>) ensures out == got(self.consts@, n as int) {
        if n < self.consts.len() { Ok(self.consts[n]) } else { fail() }
    }
    fn arithmetic_value(&self, _name: Opcode, left: usize, right: ArithmeticRhs, primary: Option<Value>)
        -> (out: Option<Value>)
        ensures out == if got(self.regs@, left as int) is Ok && arithmetic_rhs_value(*self, right) is Ok {
            primary
        } else { None },
    {
        let valid = left < self.regs.len() && match right {
            ArithmeticRhs::Register(n) => n < self.regs.len(),
            ArithmeticRhs::Constant(n) => n < self.consts.len(),
            ArithmeticRhs::Immediate(_) => true,
        };
        if valid { primary } else { None }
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
        let Some(next) = branch_target(self.pc, offset, self.code.len()) else { return fail(); };
        self.pc = next;
        Ok(())
    }
    fn fetch_suffix(&mut self, expected: SuffixKind) -> (out: Result<Instruction>)
        requires expected != SuffixKind::Invalid,
        ensures *final(self) == fetched(*old(self)),
            out == match suffix_at(*old(self), expected) { Some(i) => Ok(i), None => Err(raw()) },
    {
        let word_bits = |w: Word| -> (bits: u32) ensures bits == w.1.raw { w.1.raw };
        match next_suffix(self.code.as_slice(), &mut self.pc, expected, word_bits, Ghost(raw_words(self.code@))) {
            Ok((_, word)) => Ok(word),
            Err(_) => fail(),
        }
    }
    fn next_jump(&mut self) -> (out: Result<()>)
        ensures (out is Ok) == pairs(*old(self)), *final(self) == paired(*old(self)),
    {
        let w = self.fetch_suffix(SuffixKind::Jump)?;
        let ax = extra_payload(w.raw);
        self.jump(ax as i64 - 16777215)
    }
    fn extra(&mut self) -> (out: Result<usize>)
        ensures *final(self) == fetched(*old(self)),
            out == match extra_at(*old(self)) { Some(n) => Ok(n), None => Err(raw()) },
    {
        let w = self.fetch_suffix(SuffixKind::Extra)?;
        Ok(extra_payload(w.raw))
    }
    fn helper(&mut self) -> (out: Result<Instruction>)
        ensures *final(self) == fetched(*old(self)),
            out == match helper_at(*old(self)) { Some(i) => Ok(i), None => Err(raw()) },
    { self.fetch_suffix(SuffixKind::Arithmetic) }
    fn size(&self) -> (n: usize) ensures n == self.max_stack { self.max_stack }
    fn width(&self) -> (n: usize) ensures n == self.regs.len() { self.regs.len() }
    fn save_concat(&mut self, start: usize, end: usize) -> (out: Result<()>)
        ensures (out is Ok) == (start + 2 <= end <= u16::MAX),
            *final(self) == if out is Ok { Frame { concat: Some((start,end)), ..*old(self) } } else { *old(self) },
    {
        let Some((a, b)) = concat_window(start, end) else { return fail(); };
        self.concat = Some((a as usize, b as usize));
        Ok(())
    }
    fn end(&mut self, start: usize, count: usize) -> (out: Result<usize>)
        requires start + count <= usize::MAX,
        ensures *final(self) == consumed(*old(self), count),
            out == if count != 0 { Ok::<usize,Error>((start + count - 1) as usize) }
                else if old(self).top is Some { Ok(old(self).top->0) } else { Err(raw()) },
    {
        match result_end(&mut self.top, start, count) { Some(t) => Ok(t), None => fail() }
    }
    fn store_results(&mut self, start: usize, count: usize, vals: &[Value]) -> (out: Result<()>)
        ensures store_allowed(*old(self), *final(self), start, count, vals@, out is Ok),
    {
        reveal(result_contents);
        self.stored = Ghost(Some((start, count, vals@)));
        let mut extent = self.spill.len();
        let Some(width) = self.regs.len().checked_add(extent) else { return fail(); };
        if width.checked_add(vals.len()).is_none() { return fail(); }
        let mut tail = Vec::new();
        let mut regs = ModelCells(Vec::new());
        std::mem::swap(&mut self.spill, &mut tail);
        std::mem::swap(&mut self.regs, &mut regs.0);
        let mut spill = into_spill(tail);
        let ok = stacks::store_results(&mut regs, &mut spill, &mut extent, &mut self.top,
            start, count, vals).is_ok();
        self.regs = regs.0;
        self.spill = spill_view(&spill);
        if ok { Ok(()) } else { fail() }
    }
}

// ---- The register window is refined by Cells and the transfer kernels ----

// A runtime frame's registers, spill, extent and top as this model sees them.
spec fn refines<C: stacks::Cells>(c: C, s: stacks::Spill, extent: usize, top: Option<usize>, r: Frame) -> bool {
    &&& r.regs@ == c.view()
    &&& r.spill@ == stacks::over(s)
    &&& r.top == top
    &&& stacks::wf(s)
    &&& stacks::over(s).len() <= extent
}

// The operations the runtime's Frame methods forward to a kernel.
enum Transfer {
    Range(usize, usize), Arguments(usize, usize, bool), Clip(usize), Clear(usize), Materialize,
    Store(usize, usize, Vec<Value>), Owned(usize, usize, Vec<Value>),
}
spec fn stored_len(op: Transfer) -> int {
    match op { Transfer::Store(_, _, v) | Transfer::Owned(_, _, v) => v@.len() as int, _ => 0 }
}
spec fn allowed(r0: Frame, r1: Frame, op: Transfer, ok: bool, values: Seq<Value>) -> bool {
    match op {
        Transfer::Range(b, e) => r1 == r0 && range_allowed(r0, b, e, ok, values),
        Transfer::Arguments(b, e, returning) => transfer_allowed(r0, r1, b, e, returning, ok, values),
        Transfer::Clip(e) => ok && clip_allowed(r0, r1, e),
        Transfer::Clear(from) => ok && clear_allowed(r0, r1, from),
        Transfer::Materialize => ok && materialized_prefix(r0, r1),
        Transfer::Store(start, count, v) | Transfer::Owned(start, count, v) =>
            store_allowed(r0, r1, start, count, v@, ok),
    }
}

// The two parts of the abstraction of a concrete window, as model vectors.
fn cells_view<C: stacks::Cells>(c: &C) -> (out: Vec<Value>)
    ensures out@ == c.view(),
{
    let mut regs = Vec::new();
    let width = c.width();
    let mut i = 0;
    while i < width
        invariant i <= width, width == c.view().len(), regs@ == c.view().take(i as int),
        decreases width - i,
    {
        regs.push(c.get(i));
        i += 1;
        assert(regs@ =~= c.view().take(i as int));
    }
    assert(regs@ =~= c.view());
    regs
}
fn spill_view(s: &stacks::Spill) -> (out: Vec<Value>)
    requires stacks::wf(*s),
    ensures out@ == stacks::over(*s),
{
    let mut spill = Vec::new();
    let mut j = 0;
    while j < s.holes
        invariant j <= s.holes, spill@ == stacks::nils(j as int),
        decreases s.holes - j,
    {
        spill.push(Value::Nil);
        j += 1;
        assert(spill@ =~= stacks::nils(j as int));
    }
    let tail = s.tail();
    let mut k = 0;
    while k < tail.len()
        invariant k <= tail@.len(), spill@ == stacks::nils(s.holes as int) + tail@.take(k as int),
        decreases tail@.len() - k,
    {
        spill.push(tail[k]);
        k += 1;
        assert(spill@ =~= stacks::nils(s.holes as int) + tail@.take(k as int));
    }
    assert(spill@ =~= stacks::over(*s));
    spill
}

// Every transfer the kernels make over any Cells, from any window the model
// frame abstracts, ends in a window the model's contract allows. The store
// oracle is the real outcome. A store also has the effect stored states.
fn transfer_refines<C: stacks::Cells>(c: &mut C, s: &mut stacks::Spill, extent: &mut usize,
    top: &mut Option<usize>, r: &mut Frame, op: Transfer) -> (out: (bool, Vec<Value>))
    requires refines(*old(c), *old(s), *old(extent), *old(top), *old(r)),
        old(c).view().len() + *old(extent) + stored_len(op) <= usize::MAX,
    ensures refines(*final(c), *final(s), *final(extent), *final(top), *final(r)),
        allowed(*old(r), *final(r), op, out.0, out.1@),
        match op {
            Transfer::Store(start, count, v) | Transfer::Owned(start, count, v) =>
                stacks::stored(old(c).view(), *old(s), final(c).view(), *final(s), *final(top),
                    start as int, count as int, v@, out.0),
            Transfer::Materialize => *final(extent) == 0
                && (forall |j: int| 0 <= j < old(c).view().len()
                    ==> #[trigger] final(c).ids()[j] == old(c).ids()[j]),
            _ => true,
        },
{
    reveal(result_contents);
    let mut ok = true;
    let mut values = Vec::new();
    match op {
        Transfer::Range(begin, end) => match stacks::range(c, s, begin, end) {
            Ok(v) => values = v,
            Err(_) => ok = false,
        },
        Transfer::Arguments(begin, end, returning) =>
            {
                match stacks::transfer_range(c, s, extent, begin, end, returning) {
                    Ok(v) => values = v,
                    Err(_) => ok = false,
                }
                r.spill = spill_view(s);
            }
        // Frame::clip_spill and Frame::clear_dead.
        Transfer::Clip(end) => {
            let keep = stacks::operands::split_range(end, c.width()).1;
            s.truncate(keep);
            r.spill = spill_view(s);
            assert(r.spill@ =~= cut(old(r).spill@, end - old(r).regs@.len()));
        }
        Transfer::Clear(from) => {
            stacks::clear_from(c, from);
            r.regs = cells_view(c);
            assert(r.regs@ =~= cleared(old(r).regs@, from as int));
        }
        Transfer::Materialize => {
            stacks::materialize(c, s, extent);
            r.regs = cells_view(c);
            r.spill = spill_view(s);
            assert(r.regs@.take(stack(*old(r)).len() as int) =~= stack(*old(r)));
        }
        Transfer::Store(start, count, vals) => {
            r.stored = Ghost(Some((start, count, vals@)));
            ok = stacks::store_results(c, s, extent, top, start, count, vals.as_slice()).is_ok();
            r.regs = cells_view(c);
            r.spill = spill_view(s);
            r.top = *top;
        }
        Transfer::Owned(start, count, vals) => {
            r.stored = Ghost(Some((start, count, vals@)));
            ok = stacks::store_owned(c, s, extent, top, start, count, vals).is_ok();
            r.regs = cells_view(c);
            r.spill = spill_view(s);
            r.top = *top;
        }
    }
    (ok, values)
}

// What detach_from asks of a frame. Here only the request is recorded. What
// a new cell means is aliasing.rs.
trait Detach: Sized {
    spec fn view(&self) -> Frame;
    fn width(&self) -> (n: usize)
        ensures n == self.view().regs@.len();
    fn detach(&mut self, n: usize)
        ensures final(self).view() == (Frame { detached: final(self).view().detached, ..old(self).view() }),
            final(self).view().detached@ == old(self).view().detached@.insert(n as int);
}
spec fn valid<R: Detach>(r: R) -> bool { true }
spec fn width_of<R: Detach>(r: R) -> int { r.view().regs@.len() as int }
spec fn released<R: Detach>(r0: R, r1: R, lo: int, hi: int) -> bool {
    &&& r1.view() == (Frame { detached: r1.view().detached, ..r0.view() })
    &&& forall |i: int| lo <= i < hi && i < r0.view().regs@.len()
            ==> #[trigger] r1.view().detached@.contains(i)
}
proof fn lemma_released<R: Detach>(r0: R, a: R, b: R, from: int, i: int)
    requires released(r0, a, from, i), b.view() == (Frame { detached: b.view().detached, ..a.view() }),
        b.view().detached@ == a.view().detached@.insert(i),
    ensures released(r0, b, from, i + 1),
{
}
impl Detach for Frame {
    spec fn view(&self) -> Frame { *self }
    fn width(&self) -> (n: usize) { self.regs.len() }
    fn detach(&mut self, n: usize) {
        self.detached = Ghost(self.detached@.insert(n as int));
    }
}

type AssignmentKey = Value;
enum WriteEffect { Overwrite, Missing(Option<usize>), FastInsert }

enum Ev {
    IndexWrite(usize, Value, Value, WriteEffect),
    ReadUp(usize), WriteUp(usize,Value), Lookup(Value,Value), LookupConstant(Value,usize),
    Assign(Value,Value,Value), Unary(&'static str,Value), Binary(&'static str,Value,Value),
    Helper(Instruction,Seq<Value>), Hook, Expose(usize,usize), Table(Instruction,usize),
    Closure(usize), Hidden(usize), Close(usize), Track(usize), Iterator(usize,Value),
    ConcatRun(usize,usize), Charge(Value), CheckIterator(Value), Accelerate(usize,usize),
    Reserve(usize,usize), ListSet(usize,usize,int,Value), Refresh, StartReturn(usize),
    Expand(Value,Option<usize>,usize), Pack,
}

struct Lua {
    // The register set_upvalue's cell is, if it is one of this frame.
    alias: Option<usize>,
    log: Ghost<Seq<Ev>>,
    // Answers, arbitrary in the initial state.
    up: Result<Value>, unit: Result<()>, made: Result<Value>,
    run: Result<Option<(usize,Value)>>, primary: Option<Value>, hook_on: bool, yielded: Result<bool>, edited: Vec<Value>,
    // The values that have a metatable, and whether this is a c-host
    // state that can no longer recover (false without the feature).
    meta: Vec<Value>, unrecoverable: bool,
    // Raw fields and outcomes of primitive computation after a missing method.
    methods: Vec<(Value, &'static str, Value)>, miss: Result<Value>,
    index_hits: Vec<(usize, Value, Value)>,
    assignment_meta: Option<usize>, assignment_vacant: bool,
    // What the loop accelerator leaves in the registers and returns.
    accelerated: Vec<Value>, accelerate_result: Result<()>,
    // SETLIST, CALL, RETURN and the variadic setups.
    target: Result<usize>, list_stop: Option<usize>, list_error: Error,
    select_name: bool, selected: Option<Vec<Value>>, plain: bool, keeps_caller: bool,
    expanded: Option<Result<Vec<Value>>>, from_hook: Option<Value>,
}

spec fn logged(v0: Lua, v1: Lua, e: Ev) -> bool { v1.log@ == v0.log@.push(e) }
// `alias` projects the remapped cell of the requested upvalue index.
// On successful resolution, every view of that cell sees the write.
spec fn upvalue_write(vm: Lua, r0: Frame, r1: Frame, v: Value) -> bool {
    match vm.alias {
        Some(k) if vm.unit is Ok && k < r0.regs.len() => written(r0, r1, k as int, v, true),
        _ => r1 == r0,
    }
}
spec fn setupval_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, ins: Instruction, out: Result<Option<Step>>) -> bool {
    match got(r0.regs@, ins.ra as int) {
        Ok(v) => logged(v0, v1, Ev::WriteUp(ins.rb, v)) && upvalue_write(v0, r0, r1, v)
            && out == match v0.unit { Ok(()) => Ok::<Option<Step>, Error>(None), Err(e) => Err(e) },
        Err(e) => v1.log@ == v0.log@ && r1 == r0 && out == Err::<Option<Step>, Error>(e),
    }
}
spec fn blamed(b: Blame, e: Error, pc: usize) -> Error { Error { blame: b, cause: e.cause, pc } }

impl Lua {
    fn record(&mut self, e: Ghost<Ev>)
        ensures *final(self) == (Lua { log: final(self).log, ..*old(self) }), logged(*old(self), *final(self), e@),
    {
        self.log = Ghost(self.log@.push(e@));
    }
    fn upvalue(&mut self, r: &Frame, index: usize) -> (out: Result<Value>)
        ensures out == old(self).up, logged(*old(self), *final(self), Ev::ReadUp(index)),
            *final(self) == (Lua { log: final(self).log, ..*old(self) }),
    { self.record(Ghost(Ev::ReadUp(index))); self.up }
    // The upvalue may be open on a register of this frame (aliasing.rs), so
    // the write can reach one register.
    fn set_upvalue(&mut self, r: &mut Frame, index: usize, value: Value) -> (out: Result<()>)
        ensures out == old(self).unit, logged(*old(self), *final(self), Ev::WriteUp(index, value)),
            upvalue_write(*old(self), *old(r), *final(r), value),
    {
        self.record(Ghost(Ev::WriteUp(index, value)));
        self.unit?;
        if let Some(k) = self.alias {
            if k < r.regs.len() { r.regs.set(k, value); }
        }
        Ok(())
    }
    fn lookup_op(&mut self, base: Value, key: Value) -> (out: Result<Operation>)
        ensures lookup_answer(index_answers(*old(self)), base, key, out),
            logged(*old(self), *final(self), Ev::Lookup(base, key)),
    {
        self.record(Ghost(Ev::Lookup(base, key)));
        self.read_index_answer(base, key)
    }
    fn lookup_constant(&mut self, r: &Frame, base: Value, n: usize) -> (out: Result<Operation>)
        ensures field_lookup(index_answers(*old(self)), *r, base, n, out),
            logged(*old(self), *final(self), Ev::LookupConstant(base, n)),
    {
        self.record(Ghost(Ev::LookupConstant(base, n)));
        match r.constant(n) {
            Ok(key @ Value::Bytes(_)) => self.read_index_answer(base, key),
            _ => Err(Error { blame: Blame::FieldKey, cause: 0, pc: 0 }),
        }
    }
    fn read_index_answer(&self, base: Value, key: Value) -> (out: Result<Operation>)
        ensures lookup_answer(index_answers(*self), base, key, out),
    {
        let raw_at = |id: usize| -> (v: Option<Value>)
            ensures v == index_raw(index_answers(*self), id, key),
        { self.index_probe(id, key) };
        let key_at = || -> (v: Value) ensures v == key { key };
        lookup_chain(self, base, raw_at, key_at, Ghost(key))
    }
    fn index_probe(&self, id: usize, key: Value) -> (out: Option<Value>)
        ensures out == raw_field(self.index_hits@, id, key),
    {
        let mut i = 0;
        assert(self.index_hits@.skip(0) =~= self.index_hits@);
        while i < self.index_hits.len()
            invariant i <= self.index_hits.len(),
                raw_field(self.index_hits@.skip(i as int), id, key) == raw_field(self.index_hits@, id, key),
            decreases self.index_hits.len() - i,
        {
            let (table, k, value) = self.index_hits[i];
            assert(self.index_hits@.skip(i as int).first() == (table, k, value));
            if table == id && k == key { return Some(value); }
            assert(self.index_hits@.skip(i as int).skip(1) =~= self.index_hits@.skip(i as int + 1));
            i += 1;
        }
        assert(self.index_hits@.skip(i as int).len() == 0);
        None
    }
    fn index_error(&self, base: &Value) -> (out: Error)
        ensures out == blamed(Blame::IndexType(*base), raw(), 0),
    { Error { blame: Blame::IndexType(*base), cause: 0, pc: 0 } }
    fn index_chain_error(&self) -> (out: Error)
        ensures out == blamed(Blame::IndexLimit, raw(), 0),
    { Error { blame: Blame::IndexLimit, cause: 0, pc: 0 } }
    fn assign_op(&mut self, base: Value, key: Value, value: Value) -> (out: Result<Operation>)
        ensures selected_assignment(assignment_answers(*old(self)), old(self).log@.push(Ev::Assign(base, key, value)),
            final(self).log@, base, key, value, out),
    {
        self.record(Ghost(Ev::Assign(base, key, value)));
        assign_chain(self, base, key, value)
    }
    fn assignment_replace_live(&mut self, id: usize, key: &AssignmentKey, value: &mut Value) -> (out: bool)
        ensures if out {
            index_raw(index_answers(*old(self)), id, *key) is Some
                && *final(value) == Value::Nil
                && logged(*old(self), *final(self), Ev::IndexWrite(id, *key, *old(value), WriteEffect::Overwrite))
        } else { *final(self) == *old(self) && *final(value) == *old(value) },
    {
        if *value == Value::Nil || !self.assignment_existing(id, key) {
            return false;
        }
        let _ = self.assignment_overwrite(id, *key, *value);
        *value = Value::Nil;
        true
    }
    fn assignment_existing(&self, id: usize, key: &AssignmentKey) -> (out: bool)
        ensures out == (index_raw(index_answers(*self), id, *key) is Some),
    { self.index_probe(id, *key).is_some() }
    fn assignment_method(&self, base: &Value) -> (out: (Option<usize>, Option<Value>))
        ensures out == (self.assignment_meta, probe(self.methods@, *base, "__newindex")),
    { (self.assignment_meta, self.metamethod(base, "__newindex")) }
    fn assignment_callback_key(&self, key: &AssignmentKey) -> (out: Value)
        ensures out == *key,
    { *key }
    fn assignment_overwrite(&mut self, id: usize, key: AssignmentKey, value: Value) -> (out: Result<()>)
        ensures out == Ok::<(), Error>(()), logged(*old(self), *final(self), Ev::IndexWrite(id, key, value, WriteEffect::Overwrite)),
    { self.record(Ghost(Ev::IndexWrite(id, key, value, WriteEffect::Overwrite))); Ok(()) }
    fn assignment_missing(&mut self, id: usize, meta: Option<usize>, key: AssignmentKey, value: Value) -> (out: Result<()>)
        ensures out == old(self).unit, logged(*old(self), *final(self), Ev::IndexWrite(id, key, value, WriteEffect::Missing(meta))),
    { self.record(Ghost(Ev::IndexWrite(id, key, value, WriteEffect::Missing(meta)))); self.unit }
    fn assignment_vacancy(&self, id: usize, key: &AssignmentKey, value: &Value) -> (out: bool)
        ensures out == self.assignment_vacant,
    { self.assignment_vacant }
    fn assignment_fast_insert(&mut self, id: usize, key: AssignmentKey, value: Value) -> (out: Result<()>)
        ensures out == old(self).unit, logged(*old(self), *final(self), Ev::IndexWrite(id, key, value, WriteEffect::FastInsert)),
    { self.record(Ghost(Ev::IndexWrite(id, key, value, WriteEffect::FastInsert))); self.unit }
    fn assignment_chain_error(&self) -> (out: Error)
        ensures out == blamed(Blame::AssignmentLimit, raw(), 0),
    { Error { blame: Blame::AssignmentLimit, cause: 0, pc: 0 } }
    fn prepare_register_unary(&mut self, op: &'static str, value: Value) -> (out: Result<Operation>)
        ensures unary_admitted(binary_answers(*old(self)), op, value, out),
            logged(*old(self), *final(self), Ev::Unary(op, value)),
    {
        self.record(Ghost(Ev::Unary(op, value)));
        register_unary(self, op, value)
    }
    fn unary_primitive(&self, op: &str, value: Value) -> (out: Result<Value>)
        ensures out == self.made,
    { self.made }
    fn unary_missing(&self, op: &str, value: Value) -> (out: Result<Value>)
        ensures out == self.miss,
    { self.miss }
    fn unary_rejected(&mut self, err: Error, event: &'static str) -> (out: Error)
        ensures *final(self) == *old(self), out == blamed(Blame::Metamethod(event), err, err.pc),
    { Error { blame: Blame::Metamethod(event), ..err } }
    fn prepare_binary(&mut self, op: &'static str, a: Value, b: Value) -> (out: Result<Operation>)
        ensures prepared_binary(binary_answers(*old(self)), op, a, b, out), logged(*old(self), *final(self), Ev::Binary(op, a, b)),
            *final(self) == (Lua { log: final(self).log, ..*old(self) }),
    {
        reveal(prepared_binary);
        self.record(Ghost(Ev::Binary(op, a, b)));
        match binary_route(self, op, &a, &b) {
            BinaryRoute::Join | BinaryRoute::Primitive => Ok(Operation::Ready(self.made?)),
            BinaryRoute::Fallback => binary_fallback(self, op, a, b),
        }
    }
    fn arithmetic_helper(&mut self, r: &Frame, helper: Instruction) -> (out: Result<Operation>)
        ensures prepared_helper(binary_answers(*old(self)), *r, helper, out),
            logged(*old(self), *final(self), Ev::Helper(helper, r.regs@)),
    {
        self.record(Ghost(Ev::Helper(helper, r.regs@)));
        arithmetic_helper_operation(self, r, helper)
    }
    fn invalid_arithmetic_helper(&self) -> (out: Error)
        ensures out == blamed(Blame::MalformedHelper, raw(), 0),
    { Error { blame: Blame::MalformedHelper, cause: 0, pc: 0 } }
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
            !old(self).unrecoverable ==> *final(r) == *old(r),
            old(self).unrecoverable ==> truncated(*old(r), *final(r), end),
    {
        if self.unrecoverable {
            r.regs.append(&mut r.spill);
            r.regs.truncate(end);
            proof {
                let all = old(r).regs@ + old(r).spill@;
                assert(r.regs@ =~= if end < all.len() { all.take(end as int) } else { all });
            }
        }
        Error { blame: Blame::Uncallable(a), cause: err.cause, pc: r.pc }
    }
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
    // The child is written before its captures can fail to allocate.
    fn new_closure(&mut self, r: &mut Frame, destination: usize, index: usize) -> (out: Result<()>)
        ensures logged(*old(self), *final(self), Ev::Closure(index)),
            closure_made(*old(self), *old(r), *final(r), destination as int, out),
    {
        self.record(Ghost(Ev::Closure(index)));
        let child = self.made?;
        r.write(destination, child)?;
        self.unit
    }
    fn hidden_argument(&mut self, r: &Frame, c: usize) -> (out: Result<Value>)
        ensures out == old(self).made, logged(*old(self), *final(self), Ev::Hidden(c)),
    { self.record(Ghost(Ev::Hidden(c))); self.made }
    fn start_close(&mut self, r: &mut Frame, a: usize) -> (out: Result<()>)
        ensures out == old(self).unit, logged(*old(self), *final(self), Ev::Close(a)),
            *final(self) == (Lua { log: final(self).log, ..*old(self) }),
            *final(r) == if out is Ok { Frame { closing: Some((a, None)), ..*old(r) } } else { *old(r) },
    {
        self.record(Ghost(Ev::Close(a)));
        if self.unit.is_ok() { r.closing = Some((a, None)); }
        self.unit
    }
    fn missing_close_method() -> (e: Error)
        ensures e == blamed(Blame::MissingClose, raw(), 0),
    { Error { blame: Blame::MissingClose, cause: 0, pc: 0 } }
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
    fn has_metatable(&self, v: &Value) -> (out: bool) ensures out == self.meta@.contains(*v) {
        let mut i = 0;
        while i < self.meta.len()
            invariant i <= self.meta.len(), forall |j: int| 0 <= j < i ==> self.meta@[j] != *v,
            decreases self.meta.len() - i,
        {
            if self.meta[i] == *v { return true; }
            i += 1;
        }
        false
    }
    // A hook may edit registers, which the helper must then observe.
    fn helper_hook(&mut self, r: &mut Frame) -> (out: Result<bool>)
        ensures out == old(self).yielded, logged(*old(self), *final(self), Ev::Hook),
            final(r).regs@ == overlay(old(r).regs@, old(self).edited@), framed(*old(r), *final(r)),
            *final(self) == (Lua { log: final(self).log, ..*old(self) }),
    {
        self.record(Ghost(Ev::Hook));
        write_over(&mut r.regs, &self.edited);
        self.yielded
    }
    fn concat_registers(&mut self, r: &Frame, start: usize, end: usize) -> (out: Result<Option<(usize,Value)>>)
        ensures out == old(self).run, logged(*old(self), *final(self), Ev::ConcatRun(start, end)),
            *final(self) == (Lua { log: final(self).log, ..*old(self) }),
    { self.record(Ghost(Ev::ConcatRun(start, end))); self.run }
    fn charge_text(&mut self, value: &Value)
        ensures logged(*old(self), *final(self), Ev::Charge(*value)),
            *final(self) == (Lua { log: final(self).log, ..*old(self) }),
    { self.record(Ghost(Ev::Charge(*value))) }
    fn check_iterator(&mut self, callee: &Value) -> (out: Result<()>)
        ensures out == old(self).unit, logged(*old(self), *final(self), Ev::CheckIterator(*callee)),
    { self.record(Ghost(Ev::CheckIterator(*callee))); self.unit }
    fn check_callable(&self, callee: &Value) -> (out: Result<()>) ensures out == self.unit { self.unit }
    fn metamethod(&self, value: &Value, field: &'static str) -> (out: Option<Value>)
        ensures out == probe(self.methods@, *value, field),
    {
        let mut i = 0;
        assert(self.methods@.skip(0) =~= self.methods@);
        while i < self.methods.len()
            invariant i <= self.methods.len(),
                probe(self.methods@.skip(i as int), *value, field) == probe(self.methods@, *value, field),
            decreases self.methods.len() - i,
        {
            let (key, name, answer) = self.methods[i];
            assert(self.methods@.skip(i as int).first() == (key, name, answer));
            if key == *value && name == field { return Some(answer); }
            assert(self.methods@.skip(i as int).skip(1) =~= self.methods@.skip(i as int + 1));
            i += 1;
        }
        assert(self.methods@.skip(i as int).len() == 0);
        None
    }
    fn binary_primitive(&self, op: &str, a: Value, b: Value) -> (out: Result<Value>)
        ensures out == self.made,
    { self.made }
    fn compare_numbers(&self, name: Opcode, lhs: &Value, rhs: &Value, op: &str) -> (out: Option<bool>)
        requires op == compare_name(name),
        ensures out is Some ==> prepared_binary(binary_answers(*self), op, *lhs, *rhs,
            Ok(Operation::Ready(Value::Bool(out->0)))),
    {
        if !matches!((*lhs, *rhs), (Value::Int(_), Value::Int(_)) | (Value::Float(_), Value::Float(_))) {
            return None;
        }
        if let Ok(Value::Bool(value)) = self.made {
            proof {
                reveal(prepared_binary);
                reveal_strlit("..");
                reveal_strlit("<"); reveal_strlit("<="); reveal_strlit(">");
                reveal_strlit(">="); reveal_strlit("==");
                reveal_strlit("&"); reveal_strlit("|"); reveal_strlit("~");
                reveal_strlit("<<"); reveal_strlit(">>");
            }
            Some(value)
        } else {
            None
        }
    }
    fn ordered_comparison_error(&self, left: &Value, right: &Value) -> (out: Error)
        ensures out == ordered_types(*left, *right),
    { Error { blame: Blame::OrderedTypes(*left, *right), cause: 0, pc: 0 } }
    fn binary_fallback_miss(&self, op: &str, a: Value, b: Value) -> (out: Result<Value>)
        ensures out == self.miss,
    { self.miss }
    fn binary_fallback_reject(&self, err: Error, event: &'static str) -> (out: Error)
        ensures out == blamed(Blame::Metamethod(event), err, err.pc),
    { Error { blame: Blame::Metamethod(event), ..err } }
}

spec fn fallback_operands_ok(helper: Instruction) -> bool { true }

spec fn helper_args(r: Frame, h: Instruction) -> Result<(Value, Value)> {
    let a = got(r.regs@, h.ra as int);
    let b = match h.tag {
        None => Err(raw()),
        Some(Opcode::Mmbini) => Ok(Value::Int(h.ssb)),
        Some(Opcode::Mmbink) => got(r.consts@, h.rb as int),
        _ => got(r.regs@, h.rb as int),
    };
    if a is Ok && b is Ok {
        if h.flag && h.tag != Some(Opcode::Mmbin) { Ok((b->Ok_0, a->Ok_0)) }
        else { Ok((a->Ok_0, b->Ok_0)) }
    } else { Err(raw()) }
}

spec fn fallback_operands_post(r: Frame, helper: Instruction, out: Result<(Value, Value)>) -> bool {
    out == helper_args(r, helper)
}

spec fn helper_names() -> Seq<&'static str> { seq!["+", "-", "*", "%", "^", "/", "//", "&", "|", "~", "<<", ">>"] }

spec fn prepared_helper(vm: BinaryAnswers, r: Frame, helper: Instruction, out: Result<Operation>) -> bool {
    if !(6 <= helper.rc <= 17) {
        out == Err::<Operation, Error>(blamed(Blame::MalformedHelper, raw(), 0))
    } else {
        match helper_args(r, helper) {
            Err(e) => out == Err::<Operation, Error>(e),
            Ok((a, b)) => {
                let op = helper_names()[helper.rc - 6];
                exists |ans: Result<Operation>| #[trigger] binary_fallback_post(vm, op, a, b, ans)
                    && out == (match ans {
                        Err(e) => Err::<Operation, Error>(blamed(Blame::Arithmetic(helper), e, r.pc)),
                        Ok(_) => ans,
                    })
            },
        }
    }
}

spec fn probe(fields: Seq<(Value, &'static str, Value)>, value: Value, field: &str) -> Option<Value>
    decreases fields.len()
{
    if fields.len() == 0 { None } else {
        let (key, name, answer) = fields.first();
        if key == value && name@ == field@ { Some(answer) } else { probe(fields.skip(1), value, field) }
    }
}

struct IndexAnswers {
    hits: Seq<(usize, Value, Value)>,
    methods: Seq<(Value, &'static str, Value)>,
}

spec fn index_answers(vm: Lua) -> IndexAnswers {
    IndexAnswers { hits: vm.index_hits@, methods: vm.methods@ }
}

spec fn raw_field(hits: Seq<(usize, Value, Value)>, table: usize, key: Value) -> Option<Value>
    decreases hits.len(),
{
    if hits.len() == 0 { None } else {
        let (t, k, v) = hits.first();
        if table == t && key == k { Some(v) } else { raw_field(hits.skip(1), table, key) }
    }
}

spec fn index_raw(s: IndexAnswers, table: usize, key: Value) -> Option<Value> {
    raw_field(s.hits, table, key)
}

spec fn index_value(s: IndexAnswers, base: Value, key: Value) -> Option<Value> {
    if let Value::Table(id) = base { index_raw(s, id, key) } else { None }
}

spec fn reached(s: IndexAnswers, root: Value, key: Value, hops: nat, field: &'static str) -> Option<Value>
    decreases hops,
{
    if hops == 0 { Some(root) } else {
        match reached(s, root, key, (hops - 1) as nat, field) {
            Some(base) if index_value(s, base, key) is None =>
                match probe(s.methods, base, field) {
                    Some(v) if !(v is Function || v is Native) => Some(v),
                    _ => None,
                },
            _ => None,
        }
    }
}

spec fn index_reached(s: IndexAnswers, root: Value, key: Value, hops: nat) -> Option<Value> {
    reached(s, root, key, hops, "__index")
}

spec fn assignment_reached(s: IndexAnswers, root: Value, key: Value, hops: nat) -> Option<Value> {
    reached(s, root, key, hops, "__newindex")
}

struct AssignmentAnswers {
    index: IndexAnswers, meta: Option<usize>, vacant: bool, write: Result<()>,
}

spec fn assignment_answers(vm: Lua) -> AssignmentAnswers {
    AssignmentAnswers { index: index_answers(vm), meta: vm.assignment_meta, vacant: vm.assignment_vacant, write: vm.unit }
}

spec fn assignment_terminal(s: AssignmentAnswers, before: Seq<Ev>, after: Seq<Ev>, base: Value, key: Value,
                            value: Value, hops: nat, out: Result<Operation>) -> bool {
    let write = |id: usize, how: WriteEffect, result: Result<()>| {
        after == before.push(Ev::IndexWrite(id, key, value, how))
            && out == match result {
                Ok(()) => Ok::<Operation, Error>(Operation::Ready(Value::Nil)),
                Err(e) => Err::<Operation, Error>(e),
            }
    };
    if base is Table && index_value(s.index, base, key) is Some {
        write(base->Table_0, WriteEffect::Overwrite, Ok(()))
    } else if hops == 2000 {
        if base is Table && s.vacant { write(base->Table_0, WriteEffect::FastInsert, s.write) }
        else { after == before && out == Err::<Operation, Error>(blamed(Blame::AssignmentLimit, raw(), 0)) }
    } else {
        match probe(s.index.methods, base, "__newindex") {
            None if base is Table => write(base->Table_0, WriteEffect::Missing(s.meta), s.write),
            None => after == before && out == Err::<Operation, Error>(blamed(Blame::IndexType(base), raw(), 0)),
            Some(f) if f is Native || f is Function => after == before && (out matches Ok(Operation::Call(callee, args, event))
                && callee == f && args@ == seq![base, key, value] && event == "newindex"),
            _ => false,
        }
    }
}

spec fn selected_assignment(s: AssignmentAnswers, before: Seq<Ev>, after: Seq<Ev>, root: Value,
                            key: Value, value: Value, out: Result<Operation>) -> bool {
    exists |hops: nat| hops <= 2000 && match #[trigger] assignment_reached(s.index, root, key, hops) {
        Some(base) => assignment_terminal(s, before, after, base, key, value, hops, out),
        None => false,
    }
}

spec fn assignment_answer(v0: Lua, v1: Lua, base: Value, key: Value, value: Value, out: Result<Operation>) -> bool {
    selected_assignment(assignment_answers(v0), v0.log@, v1.log@, base, key, value, out)
}

proof fn assignment_exit(v0: Lua, v1: Lua, root: Value, base: Value, key: Value,
                         value: Value, hops: nat, out: Result<Operation>)
    requires hops <= 2000, assignment_reached(index_answers(v0), root, key, hops) == Some(base),
        assignment_terminal(assignment_answers(v0), v0.log@, v1.log@, base, key, value, hops, out),
    ensures assignment_answer(v0, v1, root, key, value, out),
{}

spec fn index_terminal(s: IndexAnswers, base: Value, key: Value, hops: nat, out: Result<Operation>) -> bool {
    match index_value(s, base, key) {
        Some(v) => out == Ok::<Operation, Error>(Operation::Ready(v)),
        None if hops == 2000 => out == Err::<Operation, Error>(blamed(Blame::IndexLimit, raw(), 0)),
        None => match probe(s.methods, base, "__index") {
            None if base is Table => out == Ok::<Operation, Error>(Operation::Ready(Value::Nil)),
            None => out == Err::<Operation, Error>(blamed(Blame::IndexType(base), raw(), 0)),
            Some(f) if f is Native || f is Function => out matches Ok(Operation::Call(callee, args, event))
                && callee == f && args@ == seq![base, key] && event == "index",
            _ => false,
        },
    }
}

spec fn lookup_answer(s: IndexAnswers, root: Value, key: Value, out: Result<Operation>) -> bool {
    exists |hops: nat| 0 <= hops <= 2000 &&
        match #[trigger] index_reached(s, root, key, hops) {
            Some(base) => index_terminal(s, base, key, hops, out),
            None => false,
        }
}

proof fn lookup_exit(s: IndexAnswers, root: Value, base: Value, key: Value, hops: nat, out: Result<Operation>)
    requires hops <= 2000, index_reached(s, root, key, hops) == Some(base),
        index_terminal(s, base, key, hops, out),
    ensures lookup_answer(s, root, key, out),
{}

spec fn direct_index(s: IndexAnswers, base: Value, key: Value) -> bool {
    index_value(s, base, key) is Some
        || match probe(s.methods, base, "__index") {
            None => true,
            Some(value) => value is Native || value is Function,
        }
}

proof fn direct_index_stops(s: IndexAnswers, base: Value, key: Value, hops: nat)
    requires direct_index(s, base, key), hops > 0,
    ensures index_reached(s, base, key, hops) is None,
    decreases hops,
{
    reveal_with_fuel(reached, 2);
    if hops > 1 {
        direct_index_stops(s, base, key, (hops - 1) as nat);
    }
}

proof fn direct_index_answer(s: IndexAnswers, base: Value, key: Value, out: Result<Operation>)
    requires direct_index(s, base, key), lookup_answer(s, base, key, out),
    ensures index_terminal(s, base, key, 0, out),
{
    let hops = choose |hops: nat| 0 <= hops <= 2000 &&
        match #[trigger] index_reached(s, base, key, hops) {
            Some(value) => index_terminal(s, value, key, hops, out),
            None => false,
        };
    if hops > 0 {
        direct_index_stops(s, base, key, hops);
    }
}

spec fn field_lookup(s: IndexAnswers, r: Frame, base: Value, n: usize, out: Result<Operation>) -> bool {
    match got(r.consts@, n as int) {
        Ok(key @ Value::Bytes(_)) => lookup_answer(s, base, key, out),
        _ => out == Err::<Operation, Error>(blamed(Blame::FieldKey, raw(), 0)),
    }
}

// One redirect to an operand that completes the lookup.
proof fn redirected_index_answer(s: IndexAnswers, root: Value, target: Value, key: Value,
                                 out: Result<Operation>)
    requires index_value(s, root, key) is None,
        probe(s.methods, root, "__index") == Some(target),
        !(target is Function || target is Native),
        direct_index(s, target, key),
        lookup_answer(s, root, key, out),
    ensures index_terminal(s, target, key, 1, out),
{
    reveal_with_fuel(reached, 3);
    assert(index_reached(s, root, key, 1) == Some(target));
    assert(index_reached(s, root, key, 2) is None);
    let hops = choose |hops: nat| 0 <= hops <= 2000 &&
        match #[trigger] index_reached(s, root, key, hops) {
            Some(base) => index_terminal(s, base, key, hops, out),
            None => false,
        };
    if hops >= 2 {
        redirected_index_stops(s, root, key, hops);
    }
}

proof fn redirected_index_stops(s: IndexAnswers, root: Value, key: Value, hops: nat)
    requires index_reached(s, root, key, 2) is None, hops >= 2,
    ensures index_reached(s, root, key, hops) is None,
    decreases hops,
{
    reveal_with_fuel(reached, 2);
    if hops > 2 {
        redirected_index_stops(s, root, key, (hops - 1) as nat);
    }
}

spec fn binary_event(op: &str, a: Value, b: Value) -> Option<(&'static str, &'static str)> {
    if op@ == "=="@ || op@ == "~="@ {
        if a != b && matches!((a, b),
            (Value::Table(_), Value::Table(_)) | (Value::Userdata(_), Value::Userdata(_))) {
            Some(("__eq", "eq"))
        } else { None }
    } else if op@ == "<"@ || op@ == ">"@ { Some(("__lt", "lt")) }
    else if op@ == "<="@ || op@ == ">="@ { Some(("__le", "le")) }
    else if op@ == "+"@ { Some(("__add", "add")) }
    else if op@ == "-"@ { Some(("__sub", "sub")) }
    else if op@ == "*"@ { Some(("__mul", "mul")) }
    else if op@ == "/"@ { Some(("__div", "div")) }
    else if op@ == "//"@ { Some(("__idiv", "idiv")) }
    else if op@ == "^"@ { Some(("__pow", "pow")) }
    else if op@ == "%"@ { Some(("__mod", "mod")) }
    else if op@ == "&"@ { Some(("__band", "band")) }
    else if op@ == "|"@ { Some(("__bor", "bor")) }
    else if op@ == "~"@ { Some(("__bxor", "bxor")) }
    else if op@ == "<<"@ { Some(("__shl", "shl")) }
    else if op@ == ">>"@ { Some(("__shr", "shr")) }
    else if op@ == ".."@ { Some(("__concat", "concat")) }
    else { None }
}

spec fn ready_result(ans: Result<Value>, op: Result<Operation>) -> bool {
    match ans {
        Ok(v) => op == Ok::<Operation,Error>(Operation::Ready(v)),
        Err(e) => op == Err::<Operation,Error>(e),
    }
}

struct BinaryAnswers {
    meta: Seq<Value>, methods: Seq<(Value, &'static str, Value)>,
    unit: Result<()>, made: Result<Value>, miss: Result<Value>,
}

spec fn binary_answers(vm: Lua) -> BinaryAnswers {
    BinaryAnswers { meta: vm.meta@, methods: vm.methods@, unit: vm.unit, made: vm.made, miss: vm.miss }
}

spec fn binary_route_spec(vm: BinaryAnswers, op: &str, a: Value, b: Value) -> BinaryRoute {
    if op@ == ".."@ && (numeric(a) || a is Bytes) && (numeric(b) || b is Bytes) {
        BinaryRoute::Join
    } else if primitive_ok(op, a, b)
        || ((op@ == "<"@ || op@ == "<="@ || op@ == ">"@ || op@ == ">="@) && a is Bytes && b is Bytes)
        || (!(a is Bytes) && !(b is Bytes) && !vm.meta.contains(a) && !vm.meta.contains(b)) {
        BinaryRoute::Primitive
    } else {
        BinaryRoute::Fallback
    }
}

#[verifier::opaque]
spec fn prepared_binary(vm: BinaryAnswers, op: &str, a: Value, b: Value, out: Result<Operation>) -> bool {
    match binary_route_spec(vm, op, a, b) {
        BinaryRoute::Join | BinaryRoute::Primitive => ready_result(vm.made, out),
        BinaryRoute::Fallback => binary_fallback_post(vm, op, a, b, out),
    }
}

spec fn ordered_types(left: Value, right: Value) -> Error {
    blamed(Blame::OrderedTypes(left, right), raw(), 0)
}

spec fn binary_fallback_post(vm: BinaryAnswers, op: &str, a: Value, b: Value, out: Result<Operation>) -> bool {
    let (left, right) = if op@ == ">"@ || op@ == ">="@ { (b, a) } else { (a, b) };
    match binary_event(op, a, b) {
        None if (op@ == "=="@ || op@ == "~="@) && a == b && a is Userdata =>
            out == Ok::<Operation, Error>(Operation::Ready(Value::Bool(op@ == "=="@))),
        None => ready_result(vm.made, out),
        Some((field, event)) => {
            let f = match probe(vm.methods, left, field) {
                Some(f) => Some(f),
                None => probe(vm.methods, right, field),
            };
            match f {
                None if event@ == "eq"@ =>
                    out == Ok::<Operation, Error>(Operation::Ready(Value::Bool(op@ == "~="@))),
                None if event@ == "lt"@ || event@ == "le"@ =>
                    out == Err::<Operation, Error>(ordered_types(left, right)),
                None => ready_result(vm.miss, out),
                Some(f) => match vm.unit {
                    Err(e) => out == Err::<Operation, Error>(blamed(Blame::Metamethod(event), e, e.pc)),
                    Ok(()) => out matches Ok(Operation::Call(callee, args, label))
                        && callee == f && args@ == seq![left, right] && label == event,
                },
            }
        },
    }
}

// The c-host failure path materializes the spill and cuts the registers at
// the end of the arguments.
spec fn truncated(r0: Frame, r1: Frame, end: usize) -> bool {
    let all = r0.regs@ + r0.spill@;
    &&& r1.regs@ == if end < all.len() { all.take(end as int) } else { all }
    &&& r1 == Frame { regs: r1.regs, spill: r1.spill, ..r0 }
}

// Hooks and the accelerator write cells; they cannot add or remove one.
spec fn overlay(s: Seq<Value>, e: Seq<Value>) -> Seq<Value> {
    Seq::new(s.len(), |i: int| if i < e.len() { e[i] } else { s[i] })
}
fn write_over(regs: &mut Vec<Value>, edited: &Vec<Value>)
    ensures final(regs)@ == overlay(old(regs)@, edited@),
{
    let mut i = 0;
    while i < regs.len()
        invariant i <= regs.len(), regs.len() == old(regs).len(),
            forall |j: int| 0 <= j < regs.len() ==> #[trigger] regs@[j]
                == if j < i && j < edited@.len() { edited@[j] } else { old(regs)@[j] },
        decreases regs.len() - i,
    {
        if i < edited.len() { regs.set(i, edited[i]); }
        i += 1;
    }
    assert(regs@ =~= overlay(old(regs)@, edited@));
}
spec fn stops(v: Lua, i: int) -> bool { v.list_stop is Some && v.list_stop->0 == i }
spec fn stores(start: Seq<Ev>, id: usize, base: usize, values: Seq<Value>, n: int) -> Seq<Ev>
    decreases n,
{
    if n <= 0 { start } else {
        stores(start, id, base, values, n - 1).push(Ev::ListSet(id, base, n - 1, values[n - 1]))
    }
}

impl Lua {
    fn list_target(&self, value: Value) -> (out: Result<usize>) ensures out == self.target { self.target }
    fn table_overflow(&self) -> (out: Error) ensures out == raw() { Error { blame: Blame::Raw, cause: 0, pc: 0 } }
    fn reserve_list(&mut self, id: usize, size: usize) -> (out: Result<()>)
        ensures out == old(self).unit, logged(*old(self), *final(self), Ev::Reserve(id, size)),
            *final(self) == (Lua { log: final(self).log, ..*old(self) }),
    { self.record(Ghost(Ev::Reserve(id, size))); self.unit }
    fn list_set(&mut self, id: usize, base: usize, i: usize, value: Value) -> (out: Result<()>)
        ensures out == if stops(*old(self), i as int) { Err::<(),Error>(old(self).list_error) } else { Ok(()) },
            logged(*old(self), *final(self), Ev::ListSet(id, base, i as int, value)),
            *final(self) == (Lua { log: final(self).log, ..*old(self) }),
    {
        self.record(Ghost(Ev::ListSet(id, base, i as int, value)));
        match self.list_stop { Some(j) => if i == j { Err(self.list_error) } else { Ok(()) }, None => Ok(()) }
    }
    fn is_select(&self, callee: &Value) -> (out: bool) ensures out == self.select_name { self.select_name }
    fn untouched(&self, callee: &Value, argv: &[Value]) -> (out: bool) ensures out == self.plain { self.plain }
    fn pending_tail_close(&self) -> (out: Error) ensures out == raw() { Error { blame: Blame::Raw, cause: 0, pc: 0 } }
    fn tail_keeps_caller(&self, callee: &Value) -> (out: bool) ensures out == self.keeps_caller { self.keeps_caller }
    fn start_return(&mut self, r: &mut Frame, count: usize) -> (out: Result<()>)
        ensures out == old(self).unit, logged(*old(self), *final(self), Ev::StartReturn(count)),
            *final(self) == (Lua { log: final(self).log, ..*old(self) }),
            *final(r) == if out is Ok { Frame { closing: Some((0, Some(count))), ..*old(r) } } else { *old(r) },
    {
        self.record(Ghost(Ev::StartReturn(count)));
        if self.unit.is_ok() { r.closing = Some((0, Some(count))); }
        self.unit
    }
    fn missing_varargs(&self) -> (out: Error) ensures out == raw() { Error { blame: Blame::Raw, cause: 0, pc: 0 } }
    fn expand_varargs(&mut self, table: Value, wanted: Option<usize>, live: usize) -> (out: Result<Vec<Value>>)
        ensures out == match old(self).expanded { Some(e) => e, None => Err(raw()) },
            logged(*old(self), *final(self), Ev::Expand(table, wanted, live)),
    {
        self.record(Ghost(Ev::Expand(table, wanted, live)));
        match self.expanded.take() { Some(e) => e, None => fail() }
    }
    fn instruction_error(&self, r: &Frame, err: Error) -> (out: Error)
        ensures out == blamed(Blame::Instruction, err, r.pc),
    { Error { blame: Blame::Instruction, cause: err.cause, pc: r.pc } }
    // Decode/dispatch here starts after value-stack admission. The runtime's
    // wrapper uses stack_limit.rs before entering this same operand kernel.
    fn checked_vararg(&mut self, r: &mut Frame, ins: Instruction) -> (out: Result<()>)
        requires ins_ok(ins),
        ensures vararg_post(*old(self), *final(self), *old(r), *final(r), ins, out),
            out is Ok ==> kept(*old(r), *final(r)),
    { vararg(self, r, ins) }
    fn hook_vararg(&mut self) -> (out: Option<Value>)
        ensures out == old(self).from_hook, *final(self) == (Lua { from_hook: final(self).from_hook, ..*old(self) }),
    { self.from_hook.take() }
    fn pack_varargs(&mut self, r: &Frame) -> (out: Result<Value>)
        ensures out == old(self).made, logged(*old(self), *final(self), Ev::Pack),
    { self.record(Ghost(Ev::Pack)); self.made }
}

fn accelerate(vm: &mut Lua, r: &mut Frame, a: usize, len: usize) -> (out: Result<()>)
    ensures out == old(vm).accelerate_result, logged(*old(vm), *final(vm), Ev::Accelerate(a, len)),
        final(r).regs@ == overlay(old(r).regs@, old(vm).accelerated@), framed(*old(r), *final(r)),
{
    vm.record(Ghost(Ev::Accelerate(a, len)));
    write_over(&mut r.regs, &vm.accelerated);
    vm.accelerate_result
}

// The numeric functions are proved on their own (loops.rs, the numeric
// kernels). Here each is an arbitrary function of its arguments: the only
// unverified bodies in this file, and they claim nothing else.
struct Control { counter: Value, step: Value, index: Value }
uninterp spec fn prepared(a: Value, b: Value, c: Value) -> Result<Option<(Value,Value,Value)>>;
uninterp spec fn advanced(counter: Value, step: Value, index: Value) -> Result<(bool,Value,Value)>;
impl Control {
    fn from_slots(s: [Value; 3]) -> (c: Control) ensures c.counter == s[0], c.step == s[1], c.index == s[2] {
        Control { counter: s[0], step: s[1], index: s[2] }
    }
    #[verifier::external_body]
    fn advance(&mut self) -> (out: Result<bool>)
        ensures final(self).step == old(self).step,
            match advanced(old(self).counter, old(self).step, old(self).index) {
                Ok((more, counter, index)) => out == Ok::<bool,Error>(more)
                    && final(self).counter == counter && final(self).index == index,
                Err(e) => out == Err::<bool,Error>(e),
            },
    { unimplemented!() }
    #[verifier::external_body]
    fn prepare(a: Value, b: Value, c: Value) -> (out: Result<Option<Control>>)
        ensures match prepared(a, b, c) {
            Ok(Some(x)) => out is Ok && out->Ok_0 is Some && out->Ok_0->0.counter == x.0
                && out->Ok_0->0.step == x.1 && out->Ok_0->0.index == x.2,
            Ok(None) => out is Ok && out->Ok_0 is None,
            Err(e) => out is Err && out->Err_0 == e,
        },
    { unimplemented!() }
}

spec fn truthy(v: Value) -> bool { v != Value::Nil && v != Value::Bool(false) }
fn truth(v: &Value) -> (b: bool) ensures b == truthy(*v) { !matches!(v, Value::Nil | Value::Bool(false)) }
spec fn float(n: i64) -> Value { Value::Float(Number { bits: n, exact: true }) }
fn whole_float(n: i64) -> (v: Value) ensures v == float(n) { Value::Float(Number { bits: n, exact: true }) }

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
impl Lua {
    fn primary_math(&self) -> (out: Option<Value>)
        ensures out == self.primary,
    { self.primary }
}
// meta::numeric_primitive: bitwise operators need integer operands, the
// others numbers. No coercion from strings.
spec fn numeric(v: Value) -> bool { v is Int || v is Float }
spec fn integral(v: Value) -> bool { match v { Value::Int(_) => true, Value::Float(f) => f.exact, _ => false } }
fn integer_operand(v: &Value) -> (out: bool) ensures out == integral(*v) {
    match *v { Value::Int(_) => true, Value::Float(f) => f.exact, _ => false }
}
spec fn bitwise(op: &str) -> bool {
    op@ == "&"@ || op@ == "|"@ || op@ == "~"@ || op@ == "<<"@ || op@ == ">>"@
}
spec fn primitive_ok(op: &str, l: Value, r: Value) -> bool {
    if bitwise(op) { integral(l) && integral(r) } else { numeric(l) && numeric(r) }
}
fn is_bitwise(op: &str) -> (out: bool) ensures out == bitwise(op) {
    proof {
        reveal_strlit("&"); reveal_strlit("|"); reveal_strlit("~"); reveal_strlit("<<"); reveal_strlit(">>");
    }
    let n = op.unicode_len();
    if n == 1 {
        let c = op.get_char(0);
        proof {
            assert(c == '&' ==> op@ =~= "&"@);
            assert(c == '|' ==> op@ =~= "|"@);
            assert(c == '~' ==> op@ =~= "~"@);
        }
        c == '&' || c == '|' || c == '~'
    } else if n == 2 {
        let c = op.get_char(0);
        let d = op.get_char(1);
        proof {
            assert(c == '<' && d == '<' ==> op@ =~= "<<"@);
            assert(c == '>' && d == '>' ==> op@ =~= ">>"@);
        }
        (c == '<' && d == '<') || (c == '>' && d == '>')
    } else {
        false
    }
}
fn numeric_primitive(op: &str, l: &Value, r: &Value) -> (out: bool)
    ensures out == primitive_ok(op, *l, *r),
{
    if is_bitwise(op) {
        let x = match *l { Value::Int(_) => true, Value::Float(f) => f.exact, _ => false };
        let y = match *r { Value::Int(_) => true, Value::Float(f) => f.exact, _ => false };
        x && y
    } else {
        matches!(l, Value::Int(_) | Value::Float(_)) && matches!(r, Value::Int(_) | Value::Float(_))
    }
}

// ---- Theorem statements ----

// Delivering one value. A rejected destination changes nothing.
spec fn completed(r0: Frame, r1: Frame, dest: Destination, v: Value, ok: bool) -> bool {
    match dest {
        Destination::Register(n) => written(r0, r1, n as int, v, ok),
        Destination::Test(expected) => if truthy(v) != expected {
            ok == target(r0, 1) && r1 == if ok { moved(r0, r0.pc + 1) } else { r0 }
        } else {
            ok == pairs(r0) && r1 == paired(r0)
        },
        Destination::Discard => ok && r1 == r0,
        Destination::Results(start, count) => exists |vals: Seq<Value>|
            #[trigger] store_allowed(r0, r1, start, count, vals, ok) && vals =~= seq![v],
        Destination::NativeTail(start) => exists |vals: Seq<Value>|
            #[trigger] store_allowed(r0, r1, start, 0, vals, ok) && vals =~= seq![v],
    }
}

// This model also checks delivery with invalid destinations and failed
// result stores. No validity assumption is needed to consume the wait.
spec fn can_accept(r: Frame, results: Seq<Value>) -> bool { true }

spec fn delivered(r0: Frame, r1: Frame, results: Seq<Value>, out: Result<()>) -> bool {
    let ready = Frame {
        suspension: Suspension { waiting: None, ..r0.suspension },
        ..r0
    };
    &&& r1.suspension == ready.suspension
    &&& match r0.suspension.waiting {
        None => out == Err(raw()) && r1 == r0,
        Some(Destination::NativeTail(start)) =>
            store_allowed(ready, r1, start, 0, results, out is Ok),
        Some(Destination::Results(start, count)) =>
            store_allowed(ready, r1, start, count, results, out is Ok),
        Some(dest) => completed(ready, r1, dest,
            if results.len() == 0 { Value::Nil } else { results[0] }, out is Ok),
    }
    &&& (out is Ok ==> kept(r0, r1))
}

spec fn call_delivered(r0: Frame, r1: Frame, results: Values, out: Result<Option<Values>>) -> bool {
    &&& delivered(r0, r1, results@, if out is Ok { Ok(()) } else { Err(out->Err_0) })
    &&& (out is Ok ==> out->Ok_0 == if r0.suspension.waiting matches Some(Destination::NativeTail(_)) {
        Some(results)
    } else { None })
}

// No use of error_argument in this unit. Its contract is checked by the
// continuation fragment that models the host's direct error slot.
spec fn direct_error(waiting: Option<Destination>, callee: usize, operands: usize, len: usize) -> bool {
    &&& waiting is Some
    &&& match waiting->0 {
        Destination::Results(a, _) | Destination::NativeTail(a) => a == callee,
        _ => false,
    }
    &&& operands != 1
    &&& callee+1 < len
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
spec fn close_request(r0: Frame, r1: Frame, handler: Option<Value>, value: Value, out: Result<Step>) -> bool {
    match handler {
        None => out == Err::<Step, Error>(blamed(Blame::MissingClose, raw(), 0))
            && r1 == Frame { closing: None, ..r0 },
        Some(f) => out matches Ok(Step::Call(callee, args, name))
            && callee == f && args@ == seq![value] && name == Some(("close", "metamethod"))
            && r1 == Frame { suspension: Suspension { waiting: Some(Destination::Discard), ..r0.suspension }, ..r0 },
    }
}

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

spec fn index_request(s: IndexAnswers, r: Frame, event: Ev, ans: Result<Operation>) -> bool {
    match event {
        Ev::Lookup(base, key) => lookup_answer(s, base, key, ans),
        Ev::LookupConstant(base, n) => field_lookup(s, r, base, n, ans),
        _ => false,
    }
}

spec fn lookup_selected(s: IndexAnswers, v1: Lua, r0: Frame, r1: Frame, log: Seq<Ev>,
                        event: Ev, dest: Destination, blame: Blame, out: Result<Option<Step>>) -> bool {
    exists |ans: Result<Operation>| #[trigger] index_request(s, r0, event, ans)
        && selected(log.push(event), ans, v1, r0, r1, dest, None, Some(blame), out)
}

// SELF: the receiver is copied to A+1, then looked up.
spec fn self_call(v0: Lua, v1: Lua, r0: Frame, rm: Frame, r1: Frame, ins: Instruction, b: Value,
                  out: Result<Option<Step>>) -> bool {
    written(r0, rm, ins.ra + 1, b, true)
        && lookup_selected(index_answers(v0), v1, rm, r1, v0.log@, Ev::LookupConstant(b, ins.rc),
                           Destination::Register(ins.ra), Blame::Register(ins.rb), out)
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
        Err(e) => out == Err::<Option<Step>, Error>(e) && r1 == r0 && v1.log@ == read,
        Ok(b) => if name == Opcode::SelfOp {
            if ins.ra + 1 < r0.regs.len() {
                exists |rm: Frame| #![trigger witness(rm)]
                    witness(rm) && self_call(v0, v1, r0, rm, r1, ins, b, out)
            } else {
                out == Err::<Option<Step>, Error>(raw()) && r1 == r0 && v1.log@ == read
            }
        } else {
            match index_key(r0, name, ins, b) {
                None => out == Err::<Option<Step>, Error>(raw()) && r1 == r0 && v1.log@ == read,
                Some(event) => lookup_selected(index_answers(v0), v1, r0, r1, read, event,
                                               Destination::Register(ins.ra), blame, out),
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

spec fn assignment_selected(v0: Lua, v1: Lua, r0: Frame, r1: Frame, request: Seq<Ev>,
                            base: Value, key: Value, value: Value, blame: Blame,
                            out: Result<Option<Step>>) -> bool {
    exists |ans: Result<Operation>, effects: Seq<Ev>|
        #[trigger] selected_assignment(assignment_answers(v0), request, effects, base, key, value, ans)
        && selected(effects, ans, v1, r0, r1, Destination::Discard, None, Some(blame), out)
}

spec fn write_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, name: Opcode, ins: Instruction,
                   out: Result<Option<Step>>) -> bool {
    let up = name == Opcode::Settabup;
    let base = if up { v0.up } else { got(r0.regs@, ins.ra as int) };
    let key = assign_key(r0, name, ins);
    let value = if ins.flag { got(r0.consts@, ins.rc as int) } else { got(r0.regs@, ins.rc as int) };
    let read = if up { v0.log@.push(Ev::ReadUp(ins.ra)) } else { v0.log@ };
    if base is Ok && key is Ok && value is Ok {
        let request = read.push(Ev::Assign(base->Ok_0, key->Ok_0, value->Ok_0));
        assignment_selected(v0, v1, r0, r1, request, base->Ok_0, key->Ok_0, value->Ok_0,
                            Blame::Assignment(up, ins.ra), out)
    } else {
        upfront(r0, r1, v1, out)
    }
}

spec fn unary_selected(a: BinaryAnswers, op: &str, v: Value, out: Result<Operation>) -> bool {
    if op@ == "not"@ { ready_result(Ok(Value::Bool(!truthy(v))), out) }
    else if (op@ == "#"@ && v is Bytes) || (op@ == "-"@ && numeric(v)) || (op@ == "~"@ && integral(v)) {
        ready_result(a.made, out)
    } else {
        let candidate = if op@ == "#"@ { Some(("__len", "len")) }
            else if op@ == "-"@ { Some(("__unm", "unm")) }
            else if op@ == "~"@ { Some(("__bnot", "bnot")) } else { None };
        match candidate {
            Some((field, label)) => match probe(a.methods, v, field) {
                None => ready_result(a.miss, out),
                Some(f) => out matches Ok(Operation::Call(callee, args, event))
                    && callee == f && args@ == seq![v, v] && event == label,
            },
            None => ready_result(a.made, out),
        }
    }
}

spec fn unary_admitted(a: BinaryAnswers, op: &str, v: Value, out: Result<Operation>) -> bool {
    exists |choice: Result<Operation>| #[trigger] unary_selected(a, op, v, choice)
        && out == match (choice, a.unit) {
            (Ok(Operation::Call(_, _, event)), Err(e)) => Err::<Operation, Error>(blamed(Blame::Metamethod(event), e, e.pc)),
            _ => choice,
        }
}

spec fn unary_name(n: Opcode) -> &'static str {
    match n { Opcode::Unm => "-", Opcode::Bnot => "~", Opcode::Not => "not", _ => "#" }
}

spec fn unary_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, name: Opcode, ins: Instruction,
                   out: Result<Option<Step>>) -> bool {
    if ins.rb < r0.regs.len() {
        let op = unary_name(name);
        let v = r0.regs@[ins.rb as int];
        exists |ans: Result<Operation>| #[trigger] unary_admitted(binary_answers(v0), op, v, ans)
            && selected(v0.log@.push(Ev::Unary(op, v)), ans, v1, r0, r1,
                       Destination::Register(ins.ra), None, Some(Blame::Register(ins.rb)), out)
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
        let op = compare_name(name);
        let a = r0.regs@[ins.ra as int];
        let b = rhs->Ok_0;
        exists |ans: Result<Operation>| #[trigger] prepared_binary(binary_answers(v0), op, a, b, ans)
            && selected(v0.log@, ans, v1, r0, r1,
                        Destination::Test(ins.flag), None, None, out)
    } else {
        upfront(r0, r1, v1, out)
    }
}

spec fn constant_form(n: Opcode) -> bool {
    matches!(n, Opcode::Addk | Opcode::Subk | Opcode::Mulk | Opcode::Modk | Opcode::Powk
        | Opcode::Divk | Opcode::Idivk | Opcode::Bandk | Opcode::Bork | Opcode::Bxork)
}
spec fn immediate_form(n: Opcode) -> bool { matches!(n, Opcode::Addi | Opcode::Shli | Opcode::Shri) }
spec fn arithmetic_rhs_value(r: Frame, right: ArithmeticRhs) -> Result<Value> {
    match right {
        ArithmeticRhs::Register(n) => got(r.regs@, n as int),
        ArithmeticRhs::Constant(n) => got(r.consts@, n as int),
        ArithmeticRhs::Immediate(n) => Ok(Value::Int(n)),
    }
}

spec fn math_rhs(r: Frame, name: Opcode, ins: Instruction) -> Result<Value> {
    if constant_form(name) { got(r.consts@, ins.rc as int) }
    else if immediate_form(name) { Ok(Value::Int(ins.ssc)) }
    else { got(r.regs@, ins.rc as int) }
}

// The primary, then its helper. Order: operands, helper word, primitive,
// hook, metamethod check, selection.
spec fn helper_selected(v0: Lua, v1: Lua, r0: Frame, r1: Frame, log: Seq<Ev>, helper: Instruction,
                        dest: Destination, out: Result<Option<Step>>) -> bool {
    exists |ans: Result<Operation>| #[trigger] prepared_helper(binary_answers(v0), r0, helper, ans)
        && selected(log.push(Ev::Helper(helper, r0.regs@)), ans, v1, r0, r1, dest, None, None, out)
}

spec fn prepared_selected(v0: Lua, v1: Lua, r0: Frame, r1: Frame, op: &'static str, p: Value, q: Value,
                          dest: Destination, helper: Instruction, out: Result<Option<Step>>) -> bool {
    exists |ans: Result<Operation>| #[trigger] prepared_binary(binary_answers(v0), op, p, q, ans)
        && selected(v0.log@.push(Ev::Binary(op, p, q)), ans, v1, r0, r1, dest, None,
                    Some(Blame::Arithmetic(helper)), out)
}

spec fn math_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, name: Opcode, ins: Instruction,
                  out: Result<Option<Step>>) -> bool {
    let op = arith_name(name);
    let lhs = got(r0.regs@, ins.rb as int);
    let rhs = math_rhs(r0, name, ins);
    if op is None || lhs is Err || rhs is Err {
        upfront(r0, r1, v1, out) && v1.log@ == v0.log@
    } else if helper_at(r0) is None {
        out is Err && r1 == fetched(r0) && v1.log@ == v0.log@
    } else {
        let h = helper_at(r0)->0;
        let rh = moved(r0, r0.pc + 1);
        let l = lhs->Ok_0;
        let x = rhs->Ok_0;
        let dest = Destination::Register(ins.ra);
        let log = if v0.hook_on && !primitive_ok(op->0, l, x) { v0.log@.push(Ev::Hook) } else { v0.log@ };
        match v0.primary {
            Some(v) => v1.log@ == v0.log@ && completed(rh, r1, dest, v, out is Ok)
                && (out is Ok ==> out->Ok_0 is None),
            None => {
                let primitive = primitive_ok(op->0, l, x);
                let hooked = v0.hook_on && !primitive;
                let after = Frame { regs: r1.regs, ..rh };
                if hooked && v0.yielded is Err {
                    out == Err::<Option<Step>,Error>(v0.yielded->Err_0) && v1.log@ == v0.log@.push(Ev::Hook)
                        && r1.regs@ == overlay(rh.regs@, v0.edited@) && r1.pc == rh.pc
                } else if hooked && v0.yielded->Ok_0 {
                    out == Ok::<Option<Step>,Error>(Some(Step::HookYield)) && v1.log@ == v0.log@.push(Ev::Hook)
                        && r1.regs@ == overlay(rh.regs@, v0.edited@)
                        && r1 == (Frame { regs: r1.regs, suspension: Suspension {
                            waiting: Some(Destination::Discard), paused_hook: Some(Pause::Arithmetic(h, ins.ra))
                        }, ..rh })
                } else if !primitive && (hooked || v0.meta@.contains(l) || v0.meta@.contains(x)) {
                    // The helper reads the registers as the hook left them.
                    exists |rm: Frame| #![trigger framed(rh, rm)] framed(rh, rm)
                        && rm.regs@ == (if hooked { overlay(r0.regs@, v0.edited@) } else { r0.regs@ })
                        && helper_selected(v0, v1, rm, r1, log, h, dest, out)
                } else {
                    let (p, q) = if name == Opcode::Shli { (x, l) } else { (l, x) };
                    prepared_selected(v0, v1, rh, r1, op->0, p, q, dest, h, out)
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
    &&& v1 == (Lua { log: v1.log, ..v0 })
    &&& if end - start > 2 && v0.run is Err {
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
            exists |ans: Result<Operation>| #[trigger] prepared_binary(binary_answers(v0), "..", l, x, ans)
                && match ans {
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

spec fn loop_reads(r: Frame, ins: Instruction) -> bool { ins.ra + 2 < r.regs.len() }

// FORLOOP writes the counter and index, then jumps back. A bad target
// fails after both writes.
spec fn forloop_post(r0: Frame, r1: Frame, ins: Instruction, out: Result<Option<Step>>) -> bool {
    let a = ins.ra as int;
    if !loop_reads(r0, ins) {
        out is Err && r1 == r0
    } else {
        match advanced(r0.regs@[a], r0.regs@[a + 1], r0.regs@[a + 2]) {
            Err(e) => out == Err::<Option<Step>,Error>(e) && r1 == r0,
            Ok((false, _, _)) => out is Ok && r1 == r0,
            Ok((true, counter, index)) => {
                let back = -(ins.ubx as int);
                &&& r1.regs@ == r0.regs@.update(a, counter).update(a + 2, index)
                &&& (out is Ok) == target(r0, back)
                &&& r1 == Frame { regs: r1.regs, pc: (if out is Ok { r0.pc + back } else { r0.pc as int }) as usize, ..r0 }
            },
        }
    }
}

// FORPREP fails undecorated only on a bad skip target. A rejected control
// is blamed on the loop before any write.
spec fn forprep_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, ins: Instruction,
                     out: Result<Option<Step>>) -> bool {
    let a = ins.ra as int;
    let silent = v1.log@ == v0.log@;
    if !loop_reads(r0, ins) {
        out is Err && r1 == r0 && silent
    } else {
        match prepared(r0.regs@[a], r0.regs@[a + 1], r0.regs@[a + 2]) {
            Err(e) => out == Err::<Option<Step>,Error>(blamed(Blame::Loop, e, r0.pc)) && r1 == r0 && silent,
            Ok(None) => silent && (out is Ok) == target(r0, ins.ubx + 1)
                && r1 == if out is Ok { moved(r0, r0.pc + ins.ubx + 1) } else { r0 },
            Ok(Some((counter, step, index))) => {
                &&& logged(v0, v1, Ev::Accelerate(ins.ra, ins.ubx))
                &&& (out is Ok) == (v0.accelerate_result is Ok)
                &&& r1.regs@ == overlay(r0.regs@.update(a, counter).update(a + 1, step).update(a + 2, index), v0.accelerated@)
                &&& framed(r0, r1)
            },
        }
    }
}

// CALL and TAILCALL up to the callee check. An open argument list consumes
// top, even if the call then fails. An uncallable value leaves the frame
// alone, except in a c-host state that cannot recover.
spec fn call_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, a: usize, b: usize,
                  out: Result<(Value,usize)>) -> bool {
    let rt = consumed(r0, b);
    let end = if b == 0 { r0.top->0 } else { (a + b) as usize };
    &&& v1.log@ == v0.log@.push(Ev::Expose((r0.pc - 1) as usize, a))
    &&& v1 == (Lua { log: v1.log, ..v0 })
    &&& if b == 0 && r0.top is None {
            out is Err && r1 == r0
        } else {
            match got(r0.regs@, a as int) {
                Err(e) => out == Err::<(Value,usize),Error>(e) && r1 == rt,
                Ok(c) => if !(c is Native) && !(c is Function) && v0.unit is Err {
                    &&& out == Err::<(Value,usize),Error>(blamed(Blame::Uncallable(a), v0.unit->Err_0, r0.pc))
                    &&& if v0.unrecoverable { truncated(rt, r1, end) } else { r1 == rt }
                } else {
                    out == Ok::<(Value,usize),Error>((c, end)) && r1 == rt
                },
            }
        }
}

// SETLIST reads the stack above A before it touches the table, then stores
// one value per index in order. It writes no register.
spec fn list_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, ins: Instruction, out: Result<()>) -> bool {
    let a = ins.ra as int;
    let silent = v1.log@ == v0.log@;
    let r2 = if ins.flag { fetched(r0) } else { r0 };
    let extra = if ins.flag { extra_at(r0)->0 } else { 0usize };
    let offset = list_base(ins, extra);
    let rt = if ins.uvb == 0 { consumed(r2, 0) } else { r2 };
    let end = if ins.uvb == 0 { r2.top->0 } else { (a + 1 + ins.uvb) as usize };
    if !(a < r0.regs@.len()) || v0.target is Err {
        out is Err && r1 == r0 && silent
    } else if ins.flag && extra_at(r0) is None {
        out is Err && r1 == r2 && silent
    } else if offset is None || (ins.uvb == 0 && r2.top is None) {
        out is Err && r1 == r2 && silent
    } else {
        &&& r1 == rt
        &&& if !in_stack(r0, a + 1, end as int) {
                out is Err && silent
            } else {
                let values = stack(r0).subrange(a + 1, end as int);
                let id = v0.target->Ok_0;
                let base = offset->0;
                if values.len() == 0 {
                    out is Ok && silent
                } else if base + values.len() > usize::MAX {
                    out is Err && silent
                } else {
                    let reserved = v0.log@.push(Ev::Reserve(id, (base + values.len()) as usize));
                    if v0.unit is Err {
                        out == Err::<(),Error>(v0.unit->Err_0) && v1.log@ == reserved
                    } else if v0.list_stop is Some && v0.list_stop->0 < values.len() {
                        out == Err::<(),Error>(v0.list_error)
                            && v1.log@ == stores(reserved, id, base, values, v0.list_stop->0 + 1)
                    } else {
                        out is Ok && v1.log@ == stores(reserved, id, base, values, values.len() as int)
                    }
                }
            }
    }
}

// CALL and TAILCALL. The arguments are the stack above the callee. The
// caller's registers above them are cleared, except for a setmetatable the
// VM reports harmless, and its results are parked for A.
spec fn transfer_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, name: Opcode, a: usize, b: usize, c: usize,
                      out: Result<Option<Step>>) -> bool {
    let rt = consumed(r0, b);
    let end = if b == 0 { r0.top->0 } else { (a + b) as usize };
    let exposed = v0.log@.push(Ev::Expose((r0.pc - 1) as usize, a));
    &&& v1 == (Lua { log: v1.log, ..v0 })
    &&& if b == 0 && r0.top is None {
        out is Err && r1 == r0 && v1.log@ == exposed
    } else if !(a < r0.regs@.len()) {
        out is Err && r1 == rt && v1.log@ == exposed
    } else {
        let callee = r0.regs@[a as int];
        let w = r0.regs@.len();
        if !(callee is Native) && !(callee is Function) && v0.unit is Err {
            &&& out == Err::<Option<Step>,Error>(blamed(Blame::Uncallable(a), v0.unit->Err_0, r0.pc))
            &&& v1.log@ == exposed
            &&& if v0.unrecoverable { truncated(rt, r1, end) } else { r1 == rt }
        } else if name == Opcode::Call && b == 0 && v0.select_name && selects(v0, rt, a, end) {
            // The answer of a select over an open list is stored directly.
            let vals = v0.selected->0@;
            &&& stored_as(r1, a, c, vals)
            &&& stored_frame(Frame { spill: r1.spill, ..rt }, r1)
            &&& (out is Ok) == (w + cut(r0.spill@, end - w).len() + vals.len() <= usize::MAX
                && (c == 0 || c == 1 || a + c - 1 <= w))
            &&& out is Ok ==> out->Ok_0 is None && v1.log@ == exposed.push(Ev::Refresh)
                && result_contents(r0.regs@, cut(r0.spill@, end - w), r1, a, c, vals)
        } else if !in_stack(r0, a + 1, end as int) {
            out is Err && v1.log@ == exposed && r1.regs == r0.regs
        } else {
            let args = stack(r0).subrange(a + 1, end as int);
            let regs = if v0.plain { r0.regs@ } else { cleared(r0.regs@, end as int) };
            &&& v1.log@ == exposed
            &&& r1.regs@ == regs
            &&& r1.spill@ == cut(r0.spill@, end - w)
            &&& r1.pc == r0.pc && r1.top == rt.top && r1.concat == r0.concat
            &&& r1.no_closers == r0.no_closers
            &&& if name == Opcode::Tailcall && !r0.no_closers {
                    out is Err && r1.suspension == r0.suspension
                } else if name == Opcode::Tailcall && !v0.keeps_caller {
                    &&& r1.suspension == r0.suspension
                    &&& out matches Ok(Some(Step::End(ByteExit::TailCall(f, v)))) && f == callee && v@ == args
                } else {
                    &&& r1.suspension == (Suspension { waiting: Some(if name == Opcode::Call {
                        Destination::Results(a, c)
                    } else { Destination::NativeTail(a) }), ..r0.suspension })
                    &&& out matches Ok(Some(Step::Call(f, v, None))) && f == callee && v@ == args
                }
        }
    }
}

// RETURN. Without closers the results are the stack from A. With them the
// registers stay and only the count of the window is recorded.
spec fn return_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, a: usize, b: usize,
                    out: Result<Option<Step>>) -> bool {
    let rt = consumed(r0, b);
    let end = if b == 0 { r0.top->0 } else { (a + b - 1) as usize };
    let silent = v1.log@ == v0.log@;
    &&& v1 == (Lua { log: v1.log, ..v0 })
    &&& if b == 0 && r0.top is None {
        out is Err && r1 == r0 && silent
    } else if !in_stack(r0, a as int, end as int) {
        out is Err && silent && r1.regs == r0.regs
    } else if r0.no_closers {
        &&& silent
        &&& r1 == Frame { spill: r1.spill, ..rt }
        &&& out matches Ok(Some(Step::End(ByteExit::Return(v)))) && v@ == stack(r0).subrange(a as int, end as int)
    } else {
        &&& if r0.captured is Err {
                out is Err && silent && r1 == rt
            } else {
                &&& r1 == if v0.unit is Ok { Frame { closing: Some((0, Some((end - a) as usize))), ..rt } } else { rt }
                &&& v1.log@ == v0.log@.push(Ev::StartReturn((end - a) as usize))
                &&& (out is Ok) == (v0.unit is Ok)
                &&& out is Ok ==> out->Ok_0 is None
            }
    }
}

// VARARG with a hidden list copies it. With a named table it expands the
// table. An open result re-roots the frame.
spec fn vararg_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, ins: Instruction, out: Result<()>) -> bool {
    let done = |before: Seq<Ev>| v1.log@ == if out is Ok && ins.rc == 0 { before.push(Ev::Refresh) } else { before };
    if !ins.flag {
        if !r0.is_variadic {
            out is Err && r1 == r0 && v1.log@ == v0.log@
        } else {
            &&& store_allowed(r0, r1, ins.ra, ins.rc, r0.varargs@, out is Ok)
            &&& done(v0.log@)
        }
    } else if !(ins.rb < r0.regs@.len()) {
        out is Err && r1 == r0 && v1.log@ == v0.log@
    } else {
        let wanted = if ins.rc == 0 { None } else { Some((ins.rc - 1) as usize) };
        let asked = v0.log@.push(Ev::Expand(r0.regs@[ins.rb as int], wanted, r0.max_stack));
        match v0.expanded {
            Some(Ok(values)) => {
                &&& store_allowed(r0, r1, ins.ra, ins.rc, values@, out is Ok)
                &&& done(asked)
            },
            _ => {
                &&& r1 == r0 && v1.log@ == asked
                &&& out == Err::<(),Error>(blamed(Blame::Instruction,
                        match v0.expanded { Some(Err(e)) => e, _ => raw() }, r0.pc))
            },
        }
    }
}

// VARARGPREP with a named table. The hidden list is dropped only once the
// table is in its register.
spec fn prep_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, out: Result<()>) -> bool {
    if !r0.is_vatab {
        out is Ok && r1 == r0 && v1.log@ == v0.log@
    } else {
        let value = match v0.from_hook { Some(v) => Ok(v), None => v0.made };
        let log = if v0.from_hook is Some { v0.log@ } else { v0.log@.push(Ev::Pack) };
        &&& v1.log@ == log
        &&& match value {
                Err(e) => out == Err::<(),Error>(e) && r1 == r0,
                Ok(v) => (out is Ok) == (r0.params < r0.regs@.len()) && if out is Ok {
                    r1.regs@ == r0.regs@.update(r0.params as int, v) && r1.dropped@
                        && r1.varargs.len() == 0
                        && r1 == Frame { regs: r1.regs, dropped: r1.dropped, varargs: r1.varargs, ..r0 }
                } else {
                    r1 == r0
                },
            }
    }
}

// ---- Traces ----

// Decoder boundary: the operands describe the same raw word the suffix
// kernel reads, not an independent answer about the next PC.
spec fn decoded(word: Word) -> bool {
    let (name, ins) = word;
    let w = ins.raw;
    &&& name as u32 == w & 127u32
    &&& ins.tag == Some(name)
    &&& ins.ra == ((w >> 7) & 255u32) as usize
    &&& ins.rb == ((w >> 16) & 255u32) as usize
    &&& ins.rc == ((w >> 24) & 255u32) as usize
    &&& ins.ubx == ((w >> 15) & 131071u32) as usize
    &&& ins.uvb == ((w >> 16) & 63u32) as usize
    &&& ins.flag == (w & (1u32 << 15) != 0)
    &&& ins.ssb == ins.rb - 127
    &&& ins.ssc == ins.rc - 127
    &&& ins.ssbx == ins.ubx - 65535
    &&& ins.ssj == (((w >> 7) & 33554431u32) as int) - 16777215
    &&& ins_ok(ins)
}

// What no step of a frame changes, and what only grows.
spec fn inv(r: Frame) -> bool {
    &&& r.code.len() < 1_000_000_000 && r.pc <= r.code.len() && r.max_stack <= r.regs@.len()
    &&& forall |i: int| 0 <= i < r.code.len() ==> decoded(#[trigger] r.code@[i])
}
spec fn kept(r0: Frame, r1: Frame) -> bool {
    r0.pc <= r0.code.len() ==> {
    &&& r1.consts == r0.consts && r1.code == r0.code && r1.max_stack == r0.max_stack
    &&& r1.regs@.len() >= r0.regs@.len()
    &&& r1.pc <= r1.code.len()
    }
}
// A step that leaves the frame for a call or a hook leaves a destination.
spec fn parked(out: Result<Option<Step>>, r: Frame) -> bool {
    (out matches Ok(Some(Step::Call(_, _, _))) || out matches Ok(Some(Step::HookYield)))
        ==> r.suspension.waiting is Some
}

enum Action {
    Word, Resume(Values), Retry(Instruction, usize),
    // One pass over a CONCAT window, with the primitive run the VM answers
    // for it, and the call of a __close method. Neither fetches a word.
    Concat(usize, usize, Result<Option<(usize,Value)>>), CloseCall(Option<Value>, Value),
}

// What validation gives an instruction before it reaches a kernel.
spec fn validated(x: Action) -> bool {
    match x {
        Action::Concat(start, end, run) => start + 2 <= end <= 511
            && (run is Ok && run->Ok_0 is Some ==> start <= (run->Ok_0->0).0 < end - 1),
        _ => true,
    }
}

// The runtime expands this same match inside its loop, so each exit
// remains in its arm. This wrapper gives the expansion a proof contract.
fn dispatch_decoded(vm: &mut Lua, r: &mut Frame, name: Opcode, ins: Instruction)
    -> (out: Result<Option<Step>>)
    requires ins_ok(ins), 0 < old(r).pc < 1_000_000_000,
    ensures word_post(*old(vm), *final(vm), *old(r), *final(r), name, ins, out),
        parked(out, *final(r)), out is Ok ==> kept(*old(r), *final(r)),
{
    let (a, b, c) = (ins.a(), ins.b(), ins.c());
    dispatch_word!(vm, r, name, ins, (a, b, c), step => return Ok(Some(step)));
    Ok(None)
}

spec fn fetched_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, code: Seq<(Opcode, Instruction)>,
                     out: Result<Option<Step>>) -> bool {
    &&& parked(out, r1)
    &&& (out is Ok ==> kept(r0, r1))
    &&& if r0.pc >= code.len() {
        out == Err::<Option<Step>, Error>(raw()) && r1 == r0 && v1.log@ == v0.log@
    } else {
        let (name, ins) = code[r0.pc as int];
        word_post(v0, v1, fetched(r0), r1, name, ins, out)
    }
}

// One fetched instruction in the decoded program model. The running loop
// fetches raw words with fetch_word (which calls fetch_at), then decodes.
// This theorem assumes decoding and the hook/GC prologue are done at the
// specified boundaries; it does not treat the requested opcode as independent of PC.
fn register_step(vm: &mut Lua, r: &mut Frame) -> (out: Result<Option<Step>>)
    requires inv(*old(r)),
    ensures fetched_post(*old(vm), *final(vm), *old(r), *final(r), old(r).code@, out),
{
    let Some((name, ins)) = fetch_at(r.code.as_slice(), &mut r.pc) else { return fail(); };
    assert(*r == fetched(*old(r)));
    dispatch_decoded(vm, r, name, ins)
}

// Bind the exact cell request, status and local register effect to the
// instruction at PC; neither the source nor the upvalue index is supplied.
fn register_setupval(vm: &mut Lua, r: &mut Frame) -> (out: Result<Option<Step>>)
    requires inv(*old(r)), old(r).pc < old(r).code.len(), old(r).code@[old(r).pc as int].0 == Opcode::Setupval,
    ensures setupval_post(*old(vm), *final(vm), fetched(*old(r)), *final(r), old(r).code@[old(r).pc as int].1, out),
        final(r).pc == old(r).pc + 1,
{
    register_step(vm, r)
}

spec fn consuming_suffix(name: Opcode, ins: Instruction) -> Option<SuffixKind> {
    if arith_name(name) is Some { Some(SuffixKind::Arithmetic) }
    else if name == Opcode::Loadkx || name == Opcode::Newtable || (name == Opcode::Setlist && ins.flag) {
        Some(SuffixKind::Extra)
    } else { None }
}

spec fn reaches_suffix(v: Lua, r: Frame, name: Opcode, ins: Instruction) -> bool {
    if arith_name(name) is Some {
        got(r.regs@, ins.rb as int) is Ok && math_rhs(r, name, ins) is Ok
    } else if name == Opcode::Setlist {
        got(r.regs@, ins.ra as int) is Ok && v.target is Ok
    } else { true }
}

// The suffix step belongs to the instruction at pc, not to an independent
// dispatch at pc+1. Even an unexpected word is consumed if we reach it.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
fn register_suffix_step(vm: &mut Lua, r: &mut Frame) -> (out: Result<Option<Step>>)
    requires inv(*old(r)), old(r).pc < old(r).code.len(),
        consuming_suffix(old(r).code@[old(r).pc as int].0, old(r).code@[old(r).pc as int].1) is Some,
    ensures fetched_post(*old(vm), *final(vm), *old(r), *final(r), old(r).code@, out),
        ({
            let (name, ins) = old(r).code@[old(r).pc as int];
            let kind = consuming_suffix(name, ins)->0;
            let at = fetched(*old(r));
            if reaches_suffix(*old(vm), at, name, ins) {
                &&& final(r).pc == fetched(at).pc
                &&& suffix_at(at, kind) is None ==> out is Err
            } else { final(r).pc == at.pc && out is Err }
        }),
{
    register_step(vm, r)
}

spec fn routed(step: Result<Option<Step>>, action: Option<Follow<Error>>,
               old_depth: usize, depth: usize, pending: usize, was_charged: bool, charged: bool) -> bool {
    match step {
        Ok(Some(Step::Call(target, args, name))) => {
            let refusal = native_call_error_at(old_depth + pending + 1);
            if name is Some && was_charged {
                action == Some(Follow::InvalidCharge) && depth == old_depth && charged
            } else if name is Some && refusal is Some {
                action == Some(Follow::Overflow(refusal->0, args@.len() as usize))
                    && depth == old_depth && charged == was_charged
            } else {
                &&& action == Some(Follow::Enter(ByteExit::TailCall(target, args), name))
                &&& depth == old_depth + if name is Some { 1int } else { 0int }
                &&& charged == (was_charged || name is Some)
            }
        },
        _ => depth == old_depth && charged == was_charged && match step {
            Ok(None) => action is None,
            Err(error) => action == Some(Follow::Raise(error)),
            Ok(Some(Step::End(exit))) => action == Some(Follow::Leave(exit)),
            Ok(Some(Step::HookYield)) => action matches Some(Follow::Park(values)) && values@.len() == 0,
            _ => false,
        },
    }
}

fn follow_result(step: Result<Option<Step>>, depth: &mut usize, pending: usize, charged: &mut bool)
    -> (action: Option<Follow<Error>>)
    ensures routed(step, action, *old(depth), *final(depth), pending, *old(charged), *final(charged)),
{
    match step {
        Ok(None) => None,
        Ok(Some(step)) => Some(follow(Ok(step), depth, pending, charged)),
        Err(error) => Some(follow(Err(error), depth, pending, charged)),
    }
}

// Gate the actual step output at the heap-loop boundary. On an error the
// error token returned by the instruction itself becomes Raise's payload.
fn register_follow(vm: &mut Lua, r: &mut Frame, depth: &mut usize, pending: usize, charged: &mut bool)
    -> (out: (Option<Follow<Error>>, Ghost<Result<Option<Step>>>))
    requires inv(*old(r)),
    ensures fetched_post(*old(vm), *final(vm), *old(r), *final(r), old(r).code@, out.1@),
        routed(out.1@, out.0, *old(depth), *final(depth), pending, *old(charged), *final(charged)),
{
    let step = register_step(vm, r);
    let ghost result = step;
    (follow_result(step, depth, pending, charged), Ghost(result))
}

spec fn geti_base(r: Frame, ins: Instruction) -> Value { r.regs@[ins.rb as int] }
spec fn geti_key(ins: Instruction) -> Value { Value::Int(ins.rc as i64) }

spec fn direct_geti(v: Lua, r: Frame, ins: Instruction) -> bool {
    &&& inv(r) && r.pc < r.code.len() && r.code@[r.pc as int] == (Opcode::Geti, ins)
    &&& ins.ra < r.regs.len() && ins.rb < r.regs.len()
    &&& r.suspension.waiting is None
    &&& direct_index(index_answers(v), geti_base(r, ins), geti_key(ins))
}

spec fn immediate_geti(v: Lua, r: Frame, ins: Instruction) -> Option<Result<Value>> {
    let base = geti_base(r, ins);
    let key = geti_key(ins);
    let answers = index_answers(v);
    match index_value(answers, base, key) {
        Some(value) => Some(Ok(value)),
        None if probe(answers.methods, base, "__index") is Some => None,
        None if base is Table => Some(Ok(Value::Nil)),
        None => Some(Err(blamed(Blame::Register(ins.rb), raw(), (r.pc + 1) as usize))),
    }
}

spec fn index_call_frame(r: Frame, ins: Instruction) -> Frame {
    Frame { suspension: Suspension { waiting: Some(Destination::Register(ins.ra)), ..r.suspension },
        ..fetched(r) }
}

fn direct_geti_follow(vm: &mut Lua, r: &mut Frame, ins: Instruction, depth: &mut usize,
                      pending: usize, charged: &mut bool) -> (out: Option<Follow<Error>>)
    requires direct_geti(*old(vm), *old(r), ins), !*old(charged),
        native_call_error_at(*old(depth) as int + pending + 1) is None,
    ensures
        ({
            let base = geti_base(*old(r), ins);
            let key = geti_key(ins);
            let log = old(vm).log@.push(Ev::Lookup(base, key));
            match immediate_geti(*old(vm), *old(r), ins) {
                Some(Ok(value)) => out is None
                    && written(fetched(*old(r)), *final(r), ins.ra as int, value, true)
                    && final(vm).log@ == log && *final(depth) == *old(depth) && !*final(charged),
                Some(Err(error)) => out == Some(Follow::Raise(error))
                    && *final(r) == fetched(*old(r)) && final(vm).log@ == log
                    && *final(depth) == *old(depth) && !*final(charged),
                None => {
                    let method = probe(index_answers(*old(vm)).methods, base, "__index")->0;
                    &&& out matches Some(Follow::Enter(ByteExit::TailCall(f, args), Some(label)))
                        && f == method && args@ == seq![base, key] && label == ("index", "metamethod")
                    &&& *final(r) == index_call_frame(*old(r), ins)
                    &&& final(vm).log@ == log.push(Ev::Expose(old(r).pc, old(r).max_stack))
                    &&& *final(depth) == *old(depth) + 1 && *final(charged)
                },
            }
        }),
{
    let (action, Ghost(step)) = register_follow(vm, r, depth, pending, charged);
    proof {
        let before = fetched(*old(r));
        let base = geti_base(*old(r), ins);
        let key = geti_key(ins);
        let lookup = Ev::Lookup(base, key);
        let answers = index_answers(*old(vm));
        let log = old(vm).log@;
        let dest = Destination::Register(ins.ra);
        let blame = Blame::Register(ins.rb);
        assert(read_post(*old(vm), *vm, before, *r, Opcode::Geti, ins, step));
        assert(lookup_selected(answers, *vm, before, *r, log, lookup, dest, blame, step));
        let answer = choose |answer: Result<Operation>| #[trigger] index_request(answers, before, lookup, answer)
            && selected(log.push(lookup), answer, *vm, before, *r, dest, None, Some(blame), step);
        direct_index_answer(answers, base, key, answer);
    }
    action
}

// Compose GETI with one table redirection and a hit at that table.
fn redirected_geti_hit(vm: &mut Lua, r: &mut Frame, ins: Instruction, depth: &mut usize,
                       pending: usize, charged: &mut bool, table: Ghost<usize>,
                       value: Ghost<Value>) -> (out: Option<Follow<Error>>)
    requires
        inv(*old(r)), old(r).pc < old(r).code.len(),
        old(r).code@[old(r).pc as int] == (Opcode::Geti, ins),
        ins.ra < old(r).regs.len(), ins.rb < old(r).regs.len(),
        index_value(index_answers(*old(vm)), geti_base(*old(r), ins), geti_key(ins)) is None,
        probe(index_answers(*old(vm)).methods, geti_base(*old(r), ins), "__index") == Some(Value::Table(table@)),
        index_raw(index_answers(*old(vm)), table@, geti_key(ins)) == Some(value@),
    ensures
        out is None,
        written(fetched(*old(r)), *final(r), ins.ra as int, value@, true),
        final(vm).log@ == old(vm).log@.push(Ev::Lookup(geti_base(*old(r), ins), geti_key(ins))),
        *final(depth) == *old(depth),
        *final(charged) == *old(charged),
{
    let (action, Ghost(step)) = register_follow(vm, r, depth, pending, charged);
    proof {
        let before = fetched(*old(r));
        let base = geti_base(*old(r), ins);
        let key = geti_key(ins);
        let lookup = Ev::Lookup(base, key);
        let answers = index_answers(*old(vm));
        let log = old(vm).log@;
        let dest = Destination::Register(ins.ra);
        let blame = Blame::Register(ins.rb);
        assert(read_post(*old(vm), *vm, before, *r, Opcode::Geti, ins, step));
        assert(lookup_selected(answers, *vm, before, *r, log, lookup, dest, blame, step));
        let answer = choose |answer: Result<Operation>| #[trigger] index_request(answers, before, lookup, answer)
            && selected(log.push(lookup), answer, *vm, before, *r, dest, None, Some(blame), step);
        redirected_index_answer(answers, base, Value::Table(table@), key, answer);
        assert(step == Ok::<Option<Step>, Error>(None));
    }
    action
}

// Compose GETI with one redirect to a non-table operand without __index.
fn redirected_geti_error(vm: &mut Lua, r: &mut Frame, ins: Instruction, depth: &mut usize,
                         pending: usize, charged: &mut bool, target: Ghost<Value>)
    -> (out: Option<Follow<Error>>)
    requires
        inv(*old(r)), old(r).pc < old(r).code.len(),
        old(r).code@[old(r).pc as int] == (Opcode::Geti, ins),
        ins.ra < old(r).regs.len(), ins.rb < old(r).regs.len(),
        index_value(index_answers(*old(vm)), geti_base(*old(r), ins), geti_key(ins)) is None,
        probe(index_answers(*old(vm)).methods, geti_base(*old(r), ins), "__index") == Some(target@),
        !(target@ is Table || target@ is Function || target@ is Native),
        probe(index_answers(*old(vm)).methods, target@, "__index") is None,
    ensures
        out == Some(Follow::Raise(blamed(Blame::Register(ins.rb), raw(), (old(r).pc + 1) as usize))),
        *final(r) == fetched(*old(r)),
        final(vm).log@ == old(vm).log@.push(Ev::Lookup(geti_base(*old(r), ins), geti_key(ins))),
        *final(depth) == *old(depth),
        *final(charged) == *old(charged),
{
    let (action, Ghost(step)) = register_follow(vm, r, depth, pending, charged);
    proof {
        let before = fetched(*old(r));
        let base = geti_base(*old(r), ins);
        let key = geti_key(ins);
        let lookup = Ev::Lookup(base, key);
        let answers = index_answers(*old(vm));
        let log = old(vm).log@;
        let dest = Destination::Register(ins.ra);
        let blame = Blame::Register(ins.rb);
        assert(read_post(*old(vm), *vm, before, *r, Opcode::Geti, ins, step));
        assert(lookup_selected(answers, *vm, before, *r, log, lookup, dest, blame, step));
        let answer = choose |answer: Result<Operation>| #[trigger] index_request(answers, before, lookup, answer)
            && selected(log.push(lookup), answer, *vm, before, *r, dest, None, Some(blame), step);
        redirected_index_answer(answers, base, target@, key, answer);
    }
    action
}

spec fn redirected_geti_native_ready(v: Lua, r: Frame, ins: Instruction,
                                    target: Value, method: Value) -> bool {
    let answers = index_answers(v);
    let base = geti_base(r, ins);
    let key = geti_key(ins);
    &&& inv(r) && r.pc < r.code.len() && r.code@[r.pc as int] == (Opcode::Geti, ins)
    &&& ins.ra < r.regs.len() && ins.rb < r.regs.len() && r.suspension.waiting is None
    &&& index_value(answers, base, key) is None
    &&& probe(answers.methods, base, "__index") == Some(target)
    &&& !(target is Function || target is Native)
    &&& index_value(answers, target, key) is None
    &&& probe(answers.methods, target, "__index") == Some(method)
    &&& method is Native
}

// At a redirected native __index call, the terminal operand is the receiver.
fn redirected_geti_native_entry(vm: &mut Lua, r: &mut Frame, ins: Instruction, depth: &mut usize,
                                pending: usize, charged: &mut bool, target: Ghost<Value>,
                                method: Ghost<Value>) -> (out: Option<Follow<Error>>)
    requires
        redirected_geti_native_ready(*old(vm), *old(r), ins, target@, method@),
        !*old(charged), native_call_error_at(*old(depth) as int + pending + 1) is None,
    ensures
        out matches Some(Follow::Enter(ByteExit::TailCall(callee, args), Some(label)))
            && callee == method@ && args@ == seq![target@, geti_key(ins)] && label == ("index", "metamethod"),
        *final(r) == index_call_frame(*old(r), ins),
        final(vm).log@ == old(vm).log@.push(Ev::Lookup(geti_base(*old(r), ins), geti_key(ins)))
                                      .push(Ev::Expose(old(r).pc, old(r).max_stack)),
        *final(depth) == *old(depth) + 1,
        *final(charged),
{
    let (action, Ghost(step)) = register_follow(vm, r, depth, pending, charged);
    proof {
        let before = fetched(*old(r));
        let base = geti_base(*old(r), ins);
        let key = geti_key(ins);
        let lookup = Ev::Lookup(base, key);
        let answers = index_answers(*old(vm));
        let log = old(vm).log@;
        let dest = Destination::Register(ins.ra);
        let blame = Blame::Register(ins.rb);
        assert(read_post(*old(vm), *vm, before, *r, Opcode::Geti, ins, step));
        assert(lookup_selected(answers, *vm, before, *r, log, lookup, dest, blame, step));
        let answer = choose |answer: Result<Operation>| #[trigger] index_request(answers, before, lookup, answer)
            && selected(log.push(lookup), answer, *vm, before, *r, dest, None, Some(blame), step);
        redirected_index_answer(answers, base, target@, key, answer);
    }
    action
}

fn helper_follow(vm: &mut Lua, r: &mut Frame, helper: Instruction, target: usize,
                 depth: &mut usize, pending: usize, charged: &mut bool)
    -> (out: (Option<Follow<Error>>, Ghost<Result<Option<Step>>>))
    ensures helper_selected(*old(vm), *final(vm), *old(r), *final(r), old(vm).log@, helper,
        Destination::Register(target), out.1@),
        routed(out.1@, out.0, *old(depth), *final(depth), pending, *old(charged), *final(charged)),
{
    let step = retry_arithmetic(vm, r, helper, target);
    let ghost result = step;
    (follow_result(step, depth, pending, charged), Ghost(result))
}

spec fn pending_concat(v: Lua, r: Frame) -> bool {
    let (start, end) = r.concat->0;
    r.concat is Some && start + 2 <= end <= 511 && run_ok(v, start, end)
}

spec fn pending_concat_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, out: Result<Option<Step>>) -> bool {
    let (start, end) = r0.concat->0;
    concat_post(v0, v1, Frame { concat: None, ..r0 }, r1, start, end, out)
}

// Same Option::take as the runtime: last reduction must leave no old window.
fn pending_concat_step(vm: &mut Lua, r: &mut Frame) -> (out: Result<Option<Step>>)
    requires pending_concat(*old(vm), *old(r)),
    ensures pending_concat_post(*old(vm), *final(vm), *old(r), *final(r), out),
{
    let Some((start, end)) = r.concat.take() else { return fail(); };
    concat_step(vm, r, start, end)
}

fn concat_follow(vm: &mut Lua, r: &mut Frame, depth: &mut usize, pending: usize, charged: &mut bool)
    -> (out: (Option<Follow<Error>>, Ghost<Result<Option<Step>>>))
    requires pending_concat(*old(vm), *old(r)),
    ensures pending_concat_post(*old(vm), *final(vm), *old(r), *final(r), out.1@),
        routed(out.1@, out.0, *old(depth), *final(depth), pending, *old(charged), *final(charged)),
{
    let step = pending_concat_step(vm, r);
    let ghost result = step;
    (follow_result(step, depth, pending, charged), Ghost(result))
}

// Any sequence of validated steps of one frame, including the delivery of a
// returned value after a call. It stops at the first error.
fn trace(vm: &mut Lua, r: &mut Frame, steps: &Vec<Action>) -> (ok: bool)
    requires inv(*old(r)), forall |i: int| 0 <= i < steps.len() ==> validated(#[trigger] steps@[i]),
    ensures ok ==> inv(*final(r)) && kept(*old(r), *final(r)),
{
    let mut i = 0;
    while i < steps.len()
        invariant i <= steps.len(), inv(*r), kept(*old(r), *r),
            forall |j: int| 0 <= j < steps.len() ==> validated(#[trigger] steps@[j]),
        decreases steps.len() - i,
    {
        let ghost before = *r;
        match &steps[i] {
            Action::Word => {
                let out = register_step(vm, r);
                if out.is_err() { return false; }
                assert(kept(before, *r));
                assert(parked(out, *r));
            }
            // A callee or metamethod returned, possibly after yielding.
            Action::Resume(values) => {
                if deliver_lua_return(r, copy(values)).is_err() { return false; }
                assert(kept(before, *r));
            }
            Action::Concat(start, end, run) => {
                vm.run = *run;
                let out = concat_step(vm, r, *start, *end);
                if out.is_err() { return false; }
                assert(kept(before, *r));
                assert(parked(out, *r));
            }
            Action::CloseCall(handler, value) => {
                let Ok(step) = close_call(r, *handler, *value) else { return false; };
                assert(kept(before, *r));
                assert(parked(Ok(Some(step)), *r));
            }
            Action::Retry(helper, target) => {
                let out = retry_arithmetic(vm, r, *helper, *target);
                if out.is_err() { return false; }
                assert(kept(before, *r));
                assert(parked(out, *r));
            }
        }
        i += 1;
    }
    true
}

// The heap loop's Lua return route feeds the same destination consumer
// used by the register trace. Concrete Frame/VM adapters are separate.
fn deliver_lua_return(r: &mut Frame, values: Values) -> (out: Result<()>)
    requires can_accept(*old(r), values@),
    ensures delivered(*old(r), *final(r), values@, out),
{
    if let ReturnTo::Accept = return_to(FrameKind::Lua) {
        accept_return(r, values)
    } else {
        assert(false);
        Err(Error { blame: Blame::Raw, cause: 0, pc: 0 })
    }
}

spec fn callback_regs(parked: Frame, edit: Option<(usize,Value)>) -> Seq<Value> {
    match edit {
        None => parked.regs@,
        Some((index, value)) => parked.regs@.update(index as int, value),
    }
}

fn apply_callback_edit(r: &mut Frame, edit: Option<(usize, Value)>)
    requires edit is Some ==> (edit->0).0 < old(r).regs.len(),
    ensures framed(*old(r), *final(r)), final(r).regs@ == callback_regs(*old(r), edit),
{
    if let Some((index, value)) = edit {
        let out = r.write(index, value);
        assert(out is Ok);
    }
}

spec fn native_register_replied(parked: Frame, prefix: Seq<Frame>, after: Seq<Frame>,
    dest: usize, edit: Option<(usize, Value)>, reply: Result<Values>, out: CompletedCall) -> bool {
    let edited = callback_regs(parked, edit);
    match reply {
        Ok(values) => {
            let ready = Frame { suspension: Suspension { waiting: None, ..parked.suspension }, ..parked };
            let first = if values@.len() == 0 { Value::Nil } else { values@[0] };
            &&& out is Accepted && after.len() > 0 && after.drop_last() == prefix
            &&& framed(ready, after.last()) && after.last().regs@ == edited.update(dest as int, first)
        },
        Err(error) => out matches CompletedCall::Recovery(e, Some(f))
            && e == error && framed(parked, f) && f.regs@ == edited && after == prefix,
    }
}

// Apply the live caller edit after admission, then use the shared completion route.
#[verifier::spinoff_prover]
fn finish_native_register_reply(frames: &mut Vec<Frame>, dest: usize,
    edit: Option<(usize, Value)>, reply: Result<Values>) -> (out: CompletedCall)
    requires old(frames).len() > 0,
        old(frames)@.last().suspension.waiting == Some(Destination::Register(dest)),
        dest < old(frames)@.last().regs.len(),
        edit is Some ==> (edit->0).0 < old(frames)@.last().regs.len(),
    ensures native_register_replied(old(frames)@.last(), old(frames)@.drop_last(), final(frames)@,
        dest, edit, reply, out),
{
    apply_callback_edit(frames.last_mut().unwrap(), edit);
    assert(frames@.drop_last() =~= old(frames)@.drop_last());
    let ghost edited = frames@;
    let ghost offered = reply;
    let done = match native_reply(reply) {
        Ok(ByteExit::Return(values)) => Completion::Return(values),
        Err(error) => Completion::Err(error),
        _ => { assert(false); unreachable!() },
    };
    let out = complete_call(frames, done);
    proof {
        if let Ok(values) = offered {
            let v = values@;
            let r = edited.last();
            let ready = Frame { suspension: Suspension { waiting: None, ..r.suspension }, ..r };
            let first = if v.len() == 0 { Value::Nil } else { v[0] };
            assert(dest < ready.regs.len());
            assert forall |used: Seq<Frame>, e: Error| !(replaced(edited, used)
                && #[trigger] delivered(r, used.last(), v, Err(e))) by {
                assert(!written(ready, used.last(), dest as int, first, false));
            }
        }
    }
    out
}

#[verifier::spinoff_prover]
fn geti_native_reply(vm: &mut Lua, frames: &mut Vec<Frame>, ins: Instruction, depth: usize,
                     pending: usize, edit: Option<(usize, Value)>, reply: Result<Values>)
    -> (out: Result<Option<CompletedCall>>)
    requires old(frames).len() > 0,
        direct_geti(*old(vm), old(frames)@.last(), ins),
        ({ let r = old(frames)@.last(); immediate_geti(*old(vm), r, ins) is None
            ==> probe(index_answers(*old(vm)).methods, geti_base(r, ins), "__index")->0 is Native }),
        native_call_error_at(depth as int + pending + 1) is None,
        edit is Some ==> (edit->0).0 < old(frames)@.last().regs.len(),
    ensures ({
        let origin = old(frames)@.last();
        let before = fetched(origin);
        let after = final(frames)@;
        let a = ins.ra as int;
        let log = old(vm).log@.push(Ev::Lookup(geti_base(origin, ins), geti_key(ins)));
        match immediate_geti(*old(vm), origin, ins) {
            Some(Ok(value)) => final(vm).log@ == log && out == Ok(None)
                && replaced(old(frames)@, after) && written(before, after.last(), a, value, true),
            Some(Err(error)) => final(vm).log@ == log && out == Err(error)
                && replaced(old(frames)@, after) && after.last() == before,
            None => {
                &&& final(vm).log@ == log.push(Ev::Expose(origin.pc, origin.max_stack))
                &&& out matches Ok(Some(done))
                    && native_register_replied(index_call_frame(origin, ins), old(frames)@.drop_last(),
                        after, ins.ra, edit, reply, done)
            },
        }
    }),
{
    let mut depth = depth;
    let mut charged = false;
    let r = frames.last_mut().unwrap();
    let action = direct_geti_follow(vm, r, ins, &mut depth, pending, &mut charged);
    match action {
        None => {
            assert(frames@.drop_last() =~= old(frames)@.drop_last());
            Ok(None)
        },
        Some(Follow::Raise(error)) => {
            assert(frames@.drop_last() =~= old(frames)@.drop_last());
            Err(error)
        },
        Some(Follow::Enter(..)) => {
            assert(frames@.drop_last() =~= old(frames)@.drop_last());
            Ok(Some(finish_native_register_reply(frames, ins.ra, edit, reply)))
        },
        _ => { assert(false); unreachable!() },
    }
}

// Compose one redirected lookup through native entry and the same reply route.
#[verifier::spinoff_prover]
fn redirected_geti_native_reply(vm: &mut Lua, frames: &mut Vec<Frame>, ins: Instruction, depth: usize,
    pending: usize, target: Ghost<Value>, method: Ghost<Value>, edit: Option<(usize, Value)>,
    reply: Result<Values>) -> (out: (Option<Follow<Error>>, CompletedCall))
    requires old(frames).len() > 0,
        redirected_geti_native_ready(*old(vm), old(frames)@.last(), ins, target@, method@),
        native_call_error_at(depth as int + pending + 1) is None,
        edit is Some ==> (edit->0).0 < old(frames)@.last().regs.len(),
    ensures ({
        let origin = old(frames)@.last();
        &&& out.0 matches Some(Follow::Enter(ByteExit::TailCall(callee, args), Some(label)))
            && callee == method@ && args@ == seq![target@, geti_key(ins)] && label == ("index", "metamethod")
        &&& final(vm).log@ == old(vm).log@.push(Ev::Lookup(geti_base(origin, ins), geti_key(ins)))
                                          .push(Ev::Expose(origin.pc, origin.max_stack))
        &&& native_register_replied(index_call_frame(origin, ins), old(frames)@.drop_last(), final(frames)@,
                ins.ra, edit, reply, out.1)
    }),
{
    let mut depth = depth;
    let mut charged = false;
    let action = redirected_geti_native_entry(vm, frames.last_mut().unwrap(), ins,
        &mut depth, pending, &mut charged, target, method);
    assert(frames@.drop_last() =~= old(frames)@.drop_last());
    (action, finish_native_register_reply(frames, ins.ra, edit, reply))
}

// The native __index yields without adding a frame of its own. The
// projected stack holds one protected caller and the parked GETI frame.
#[verifier::spinoff_prover]
fn resume_parked_geti(stack: Stack, original: Ghost<Frame>, ins: Instruction,
                      handler: Ghost<Option<Value>>, yielded: Values, args: Values)
    -> (out: (Stack, Values, State, Result<()>))
    requires original@.suspension.waiting is None, ins.ra < original@.regs.len(),
        original@.pc < original@.code.len(),
        original@.code@[original@.pc as int] == (Opcode::Geti, ins),
        stack@ == seq![ParkedActivation::Protected(handler@),
                       ParkedActivation::Lua(index_call_frame(original@, ins))],
    ensures ({
        let first = if args@.len() == 0 { Value::Nil } else { args@[0] };
        &&& out.1 == yielded && out.2 is Active && out.3 is Ok
        &&& out.0@.len() == 2 && out.0@[0] == ParkedActivation::Protected(handler@)
        &&& out.0@[1] matches ParkedActivation::Lua(frame)
            && written(fetched(original@), frame, ins.ra as int, first, true)
    }),
{
    let (mut state, published) = publish(stack, Ok((yielded, true)));
    let (mut resumed, action) = begin_resume(&mut state, args).unwrap();
    let ByteExit::Return(values) = action else {
        assert(false);
        return (resumed, Vec::new(), state, fail());
    };
    let ParkedActivation::Lua(frame) = &mut resumed[1] else {
        assert(false);
        return (resumed, Vec::new(), state, fail());
    };
    let ghost first = if values@.len() == 0 { Value::Nil } else { values@[0] };
    let delivery = deliver_lua_return(frame, values);
    assert(written(fetched(original@), *frame, ins.ra as int, first, delivery is Ok));
    (resumed, published.ok().unwrap(), state, delivery)
}


// A missed raw __eq lookup on distinct tables resolves the branch
// without entering a call or parking a test.
#[verifier::spinoff_prover]
fn raw_eq_on_method_miss(vm: &mut Lua, r: &mut Frame, ins: Instruction,
                         depth: &mut usize, pending: usize, charged: &mut bool)
    -> (out: Option<Follow<Error>>)
    requires inv(*old(r)), old(r).pc < old(r).code.len(),
        old(r).code@[old(r).pc as int] == (Opcode::Eq, ins),
        ins.ra < old(r).regs.len(), ins.rb < old(r).regs.len(),
        ({
            let left = old(r).regs@[ins.ra as int];
            let right = old(r).regs@[ins.rb as int];
            &&& left is Table && right is Table && left != right
            &&& (old(vm).meta@.contains(left) || old(vm).meta@.contains(right))
            &&& probe(old(vm).methods@, left, "__eq") is None
            &&& probe(old(vm).methods@, right, "__eq") is None
        }),
        old(r).suspension.waiting is None,
        pairs(fetched(*old(r))), target(fetched(*old(r)), 1),
    ensures ({
        let before = fetched(*old(r));
        &&& out is None && final(vm).log@ == old(vm).log@
        &&& *final(depth) == *old(depth) && *final(charged) == *old(charged)
        &&& *final(r) == if ins.flag { moved(before, before.pc + 1) } else { paired(before) }
    }),
{
    let ghost before = fetched(*old(r));
    let (out, Ghost(step)) = register_follow(vm, r, depth, pending, charged);
    reveal(prepared_binary);
    assert(compare_post(*old(vm), *vm, before, *r, Opcode::Eq, ins, step));
    let ghost left = before.regs@[ins.ra as int];
    let ghost right = before.regs@[ins.rb as int];
    let ghost ans = choose |ans: Result<Operation>|
        #[trigger] prepared_binary(binary_answers(*old(vm)), "==", left, right, ans)
        && selected(old(vm).log@, ans, *vm, before, *r, Destination::Test(ins.flag), None, None, step);
    assert(binary_route_spec(binary_answers(*old(vm)), "==", left, right) == BinaryRoute::Fallback);
    assert(binary_event("==", left, right) == Some(("__eq", "eq")));
    assert(ans == Ok::<Operation, Error>(Operation::Ready(Value::Bool(false))));
    out
}

// Even with an installed __eq handler, aliasing userdata compare by
// identity and complete the register test without entering a call.
#[verifier::spinoff_prover]
fn eq_on_identical_userdata(vm: &mut Lua, r: &mut Frame, ins: Instruction,
                            depth: &mut usize, pending: usize, charged: &mut bool)
    -> (out: Option<Follow<Error>>)
    requires inv(*old(r)), old(r).pc < old(r).code.len(),
        old(r).code@[old(r).pc as int] == (Opcode::Eq, ins),
        ins.ra < old(r).regs.len(), ins.rb < old(r).regs.len(),
        ({
            let operand = old(r).regs@[ins.ra as int];
            &&& operand is Userdata && operand == old(r).regs@[ins.rb as int]
            &&& old(vm).meta@.contains(operand)
            &&& probe(old(vm).methods@, operand, "__eq") is Some
        }),
        old(r).suspension.waiting is None,
        pairs(fetched(*old(r))), target(fetched(*old(r)), 1),
    ensures ({
        let before = fetched(*old(r));
        &&& out is None && final(vm).log@ == old(vm).log@
        &&& *final(depth) == *old(depth) && *final(charged) == *old(charged)
        &&& *final(r) == if ins.flag { paired(before) } else { moved(before, before.pc + 1) }
    }),
{
    let ghost before = fetched(*old(r));
    let (out, Ghost(step)) = register_follow(vm, r, depth, pending, charged);
    reveal(prepared_binary);
    assert(compare_post(*old(vm), *vm, before, *r, Opcode::Eq, ins, step));
    let ghost operand = before.regs@[ins.ra as int];
    let ghost ans = choose |ans: Result<Operation>|
        #[trigger] prepared_binary(binary_answers(*old(vm)), "==", operand, operand, ans)
        && selected(old(vm).log@, ans, *vm, before, *r, Destination::Test(ins.flag), None, None, step);
    assert(binary_route_spec(binary_answers(*old(vm)), "==", operand, operand) == BinaryRoute::Fallback);
    assert(binary_event("==", operand, operand) is None);
    assert(ans == Ok::<Operation, Error>(Operation::Ready(Value::Bool(true))));
    out
}

spec fn immediate_order(name: Opcode) -> bool {
    matches!(name, Opcode::Lti | Opcode::Lei | Opcode::Gti | Opcode::Gei)
}

spec fn order_args(r: Frame, name: Opcode, ins: Instruction) -> (Value, Value) {
    let register = r.regs@[ins.ra as int];
    let immediate = compare_rhs(r, name, ins)->Ok_0;
    if matches!(name, Opcode::Gti | Opcode::Gei) { (immediate, register) }
    else { (register, immediate) }
}

spec fn order_field(name: Opcode) -> (&'static str, &'static str) {
    if matches!(name, Opcode::Lti | Opcode::Gti) { ("__lt", "lt") }
    else { ("__le", "le") }
}

spec fn order_method(vm: Lua, r: Frame, name: Opcode, ins: Instruction) -> Option<Value> {
    let (left, right) = order_args(r, name, ins);
    let field = order_field(name).0;
    match probe(vm.methods@, left, field) {
        Some(method) => Some(method),
        None => probe(vm.methods@, right, field),
    }
}

// Connect a fetched ordered comparison to callable admission, the heap
// boundary and the paired branch. The callback provides the reply token.
fn immediate_order_reply(vm: &mut Lua, r: &mut Frame, name: Opcode, ins: Instruction,
                         depth: usize, pending: usize, reply: Result<Values>)
    -> (out: Result<()>)
    requires inv(*old(r)), old(r).pc < old(r).code.len(),
        old(r).code@[old(r).pc as int] == (name, ins),
        immediate_order(name), ins.ra < old(r).regs.len(),
        old(r).suspension.waiting is None,
        binary_route_spec(binary_answers(*old(vm)), compare_name(name),
            old(r).regs@[ins.ra as int], compare_rhs(*old(r), name, ins)->Ok_0) == BinaryRoute::Fallback,
        order_method(*old(vm), *old(r), name, ins) is Some
            ==> order_method(*old(vm), *old(r), name, ins)->0 is Native,
        native_call_error_at(depth as int + pending + 1) is None,
        pairs(fetched(*old(r))), target(fetched(*old(r)), 1),
    ensures ({
        let before = fetched(*old(r));
        let event = order_field(name).1;
        if order_method(*old(vm), before, name, ins) is None {
            let (left, right) = order_args(before, name, ins);
            out == Err::<(), Error>(ordered_types(left, right))
                && *final(r) == before && final(vm).log@ == old(vm).log@
        } else { match old(vm).unit {
            Err(error) => out == Err::<(), Error>(blamed(Blame::Metamethod(event), error, error.pc))
                && *final(r) == before && final(vm).log@ == old(vm).log@,
            Ok(()) => final(vm).log@ == old(vm).log@.push(site(before, None))
                && match reply {
                    Err(error) => out == Err::<(), Error>(error)
                        && *final(r) == (Frame {
                            suspension: Suspension { waiting: Some(Destination::Test(ins.flag)), ..before.suspension },
                            ..before
                        }),
                    Ok(items) => {
                        let first = if items@.len() == 0 { Value::Nil } else { items@[0] };
                        out is Ok && *final(r) == if truthy(first) == ins.flag { paired(before) }
                            else { moved(before, before.pc + 1) }
                    },
                },
        } }
    }),
{
    let mut depth = depth;
    let mut charged = false;
    let ghost before = fetched(*old(r));
    let (action, step) = register_follow(vm, r, &mut depth, pending, &mut charged);
    reveal(prepared_binary);
    assert(compare_post(*old(vm), *vm, before, *r, name, ins, step@));
    let ghost op = compare_name(name);
    let ghost lhs = before.regs@[ins.ra as int];
    let ghost rhs = compare_rhs(before, name, ins)->Ok_0;
    let ghost ans = choose |ans: Result<Operation>|
        #[trigger] prepared_binary(binary_answers(*old(vm)), op, lhs, rhs, ans)
        && selected(old(vm).log@, ans, *vm, before, *r, Destination::Test(ins.flag), None, None, step@);
    let ghost (left, right) = order_args(before, name, ins);
    let ghost method = order_method(*old(vm), before, name, ins)->0;
    let ghost event = order_field(name).1;
    assert(binary_event(op, lhs, rhs) == Some(order_field(name)));
    match action {
        Some(Follow::Raise(error)) => {
            assert(order_method(*old(vm), before, name, ins) is None || old(vm).unit is Err);
            Err(error)
        },
        Some(Follow::Enter(ByteExit::TailCall(f, args), label)) => {
            assert(old(vm).unit is Ok);
            assert(f == method && args@ == seq![left, right] && label == Some((event, "metamethod")));
            match native_reply(reply) {
                Ok(ByteExit::Return(values)) => deliver_lua_return(r, values),
                Err(error) => Err(error),
                _ => { assert(false); fail() },
            }
        },
        _ => { assert(false); fail() },
    }
}

// Register EQ can fall back to the right table's native handler. The
// call arguments are read before the callback can edit the caller.
// The reply and edit are adapter inputs; error propagation ends before
// protected recovery removes the parked test.
#[verifier::spinoff_prover]
fn right_eq_native_reply(vm: &mut Lua, r: &mut Frame, ins: Instruction,
                         depth: usize, pending: usize, edit: Option<(usize, Value)>,
                         reply: Result<Values>)
    -> (out: (Ghost<Option<Follow<Error>>>, Result<()>))
    requires inv(*old(r)), old(r).pc < old(r).code.len(),
        old(r).code@[old(r).pc as int] == (Opcode::Eq, ins),
        ins.ra < old(r).regs.len(), ins.rb < old(r).regs.len(),
        ({
            let left = old(r).regs@[ins.ra as int];
            let right = old(r).regs@[ins.rb as int];
            let method = probe(old(vm).methods@, right, "__eq");
            &&& left is Table && right is Table && left != right
            &&& old(vm).meta@.contains(right)
            &&& probe(old(vm).methods@, left, "__eq") is None
            &&& method matches Some(f) && f is Native
        }),
        old(vm).unit is Ok, old(r).suspension.waiting is None,
        native_call_error_at(depth as int + pending + 1) is None,
        pairs(fetched(*old(r))), target(fetched(*old(r)), 1),
        edit is Some ==> (edit->0).0 < old(r).regs.len(),
    ensures ({
        let before = fetched(*old(r));
        let left = before.regs@[ins.ra as int];
        let right = before.regs@[ins.rb as int];
        let ready = Frame { regs: final(r).regs, ..before };
        &&& out.0@ matches Some(Follow::Enter(ByteExit::TailCall(callee, args), Some(label)))
            && callee == probe(old(vm).methods@, right, "__eq")->0
            && args@ == seq![left, right] && label == ("eq", "metamethod")
        &&& final(vm).log@ == old(vm).log@.push(site(before, None))
        &&& final(r).regs@ == callback_regs(before, edit)
        &&& match reply {
            Ok(items) => {
                let first = if items@.len() == 0 { Value::Nil } else { items@[0] };
                out.1 is Ok && *final(r) == if truthy(first) == ins.flag { paired(ready) }
                    else { moved(ready, ready.pc + 1) }
            },
            Err(error) => out.1 == Err::<(), Error>(error)
                && *final(r) == (Frame {
                    suspension: Suspension { waiting: Some(Destination::Test(ins.flag)),
                        ..ready.suspension },
                    ..ready
                }),
        }
    }),
{
    let mut depth = depth;
    let mut charged = false;
    let ghost before = fetched(*old(r));
    let (action, step) = register_follow(vm, r, &mut depth, pending, &mut charged);
    let ghost entered = action;
    reveal(prepared_binary);
    assert(compare_post(*old(vm), *vm, before, *r, Opcode::Eq, ins, step@));
    let ghost left = before.regs@[ins.ra as int];
    let ghost right = before.regs@[ins.rb as int];
    let ghost ans = choose |ans: Result<Operation>|
        #[trigger] prepared_binary(binary_answers(*old(vm)), "==", left, right, ans)
        && selected(old(vm).log@, ans, *vm, before, *r, Destination::Test(ins.flag), None, None, step@);
    assert(binary_route_spec(binary_answers(*old(vm)), "==", left, right) == BinaryRoute::Fallback);
    assert(binary_event("==", left, right) == Some(("__eq", "eq")));
    apply_callback_edit(r, edit);
    assert(r.regs@ == callback_regs(before, edit));
    let result = match native_reply(reply) {
        Ok(ByteExit::Return(values)) => deliver_lua_return(r, values),
        Err(error) => Err(error),
        _ => { assert(false); fail() },
    };
    (Ghost(entered), result)
}

// EQ selects the left Lua method when both tables supply handlers.
// The Lua callee's completed values and its edit are adapter inputs.
#[verifier::spinoff_prover]
fn left_eq_lua_return(vm: &mut Lua, r: &mut Frame, ins: Instruction,
                      depth: usize, pending: usize, edit: Option<(usize, Value)>,
                      values: Values)
    -> (out: (Ghost<Option<Follow<Error>>>, Result<()>))
    requires inv(*old(r)), old(r).pc < old(r).code.len(),
        old(r).code@[old(r).pc as int] == (Opcode::Eq, ins),
        ins.ra < old(r).regs.len(), ins.rb < old(r).regs.len(),
        ({
            let left = old(r).regs@[ins.ra as int];
            let right = old(r).regs@[ins.rb as int];
            &&& left is Table && right is Table && left != right
            &&& old(vm).meta@.contains(left) && old(vm).meta@.contains(right)
            &&& (probe(old(vm).methods@, left, "__eq") matches Some(f) && f is Function)
            &&& (probe(old(vm).methods@, right, "__eq") matches Some(f) && f is Native)
        }),
        old(vm).unit is Ok, old(r).suspension.waiting is None,
        native_call_error_at(depth as int + pending + 1) is None,
        pairs(fetched(*old(r))), target(fetched(*old(r)), 1),
        edit is Some ==> (edit->0).0 < old(r).regs.len(),
    ensures ({
        let before = fetched(*old(r));
        let left = before.regs@[ins.ra as int];
        let right = before.regs@[ins.rb as int];
        let ready = Frame { regs: final(r).regs, ..before };
        let first = if values@.len() == 0 { Value::Nil } else { values@[0] };
        &&& out.0@ matches Some(Follow::Enter(ByteExit::TailCall(callee, args), Some(label)))
            && callee == probe(old(vm).methods@, left, "__eq")->0
            && args@ == seq![left, right] && label == ("eq", "metamethod")
        &&& final(vm).log@ == old(vm).log@.push(site(before, None))
        &&& final(r).regs@ == callback_regs(before, edit)
        &&& out.1 is Ok
        &&& *final(r) == if truthy(first) == ins.flag { paired(ready) }
            else { moved(ready, ready.pc + 1) }
    }),
{
    let mut depth = depth;
    let mut charged = false;
    let ghost before = fetched(*old(r));
    let (action, step) = register_follow(vm, r, &mut depth, pending, &mut charged);
    reveal(prepared_binary);
    assert(compare_post(*old(vm), *vm, before, *r, Opcode::Eq, ins, step@));
    let ghost left = before.regs@[ins.ra as int];
    let ghost right = before.regs@[ins.rb as int];
    let ghost ans = choose |ans: Result<Operation>|
        #[trigger] prepared_binary(binary_answers(*old(vm)), "==", left, right, ans)
        && selected(old(vm).log@, ans, *vm, before, *r, Destination::Test(ins.flag), None, None, step@);
    assert(binary_route_spec(binary_answers(*old(vm)), "==", left, right) == BinaryRoute::Fallback);
    assert(binary_event("==", left, right) == Some(("__eq", "eq")));
    apply_callback_edit(r, edit);
    let result = deliver_lua_return(r, values);
    (Ghost(action), result)
}

// RETURN A=slot B=2 selects a local in the frame's register vector. C
// describes the prototype's adjustment, not an offset into this vector.
fn return_local(vm: &mut Lua, r: &mut Frame, ins: Instruction) -> (out: Result<Option<Step>>)
    requires ins_ok(ins), 0 < old(r).pc < 1_000_000_000,
        ins.rb == 2, ins.ra < old(r).regs@.len(), old(r).no_closers,
    ensures (returns(out, seq![old(r).regs@[ins.ra as int]])),
{
    let ghost before = *r;
    let step = dispatch_decoded(vm, r, Opcode::Return, ins);
    assert(stack(before).subrange(ins.ra as int, ins.ra + 1) =~= seq![before.regs@[ins.ra as int]]);
    step
}

// TAILCALL uses A and B for its argument window, never the adjustment C.
// A retained caller waits at the same A for an open list, not C results.
fn tail_window(vm: &mut Lua, r: &mut Frame, ins: Instruction) -> (out: Result<Option<Step>>)
    requires ins_ok(ins), 0 < old(r).pc < 1_000_000_000, old(r).no_closers,
        ins.ra < old(r).regs@.len(),
        old(r).regs@[ins.ra as int] is Function || old(r).regs@[ins.ra as int] is Native || old(vm).unit is Ok,
        ins.rb == 0 ==> old(r).top is Some,
        in_stack(*old(r), ins.ra + 1, if ins.rb == 0 { old(r).top->0 as int } else { ins.ra + ins.rb }),
    ensures ({
        let base = ins.ra;
        let callee = old(r).regs@[base as int];
        let end = if ins.rb == 0 { old(r).top->0 as int } else { base + ins.rb };
        let args = stack(*old(r)).subrange(base + 1, end);
        if old(vm).keeps_caller {
            &&& out matches Ok(Some(Step::Call(f, v, None))) && f == callee && v@ == args
            &&& final(r).suspension.waiting == Some(Destination::NativeTail(base))
            &&& final(r).pc == old(r).pc
        } else {
            out matches Ok(Some(Step::End(ByteExit::TailCall(f, v)))) && f == callee && v@ == args
        }
    }),
{
    dispatch_decoded(vm, r, Opcode::Tailcall, ins)
}

spec fn saved_return(r: Frame) -> Option<usize> {
    if 0 < r.pc <= r.code.len() && r.code@[r.pc - 1].0 == Opcode::Return {
        Some(r.code@[r.pc - 1].1.ra)
    } else { None }
}

spec fn materialized_for_close(r0: Frame, r1: Frame) -> bool {
    materialized_prefix(r0, r1) && r1.regs@ == stack(r0)
}

fn materialize_for_close(r: &mut Frame)
    requires stack(*old(r)).len() <= usize::MAX,
    ensures materialized_for_close(*old(r), *final(r)),
{
    let mut extent = r.spill.len();
    if extent != 0 {
        let mut tail = Vec::new();
        let mut regs = ModelCells(Vec::new());
        std::mem::swap(&mut r.spill, &mut tail);
        std::mem::swap(&mut r.regs, &mut regs.0);
        let mut spill = into_spill(tail);
        stacks::materialize(&mut regs, &mut spill, &mut extent);
        r.regs = regs.0;
    }
    assert(r.regs@ =~= stack(*old(r)));
    assert(r.regs@.take(stack(*old(r)).len() as int) =~= stack(*old(r)));
}

// RETURN0/1 leave the top frame; their selected vector goes to the
// immediately lower Lua receiver. A local error does not start delivery.
#[verifier::spinoff_prover]
fn short_return_to_caller(vm: &mut Lua, frames: &mut Vec<Frame>, depth: &mut usize,
    pending: usize, charged: &mut bool)
    -> (out: (Result<Result<()>>, Ghost<Result<Option<Step>>>))
    requires old(frames).len() >= 2, inv(old(frames)@.last()),
        ({ let r = old(frames)@.last(); let op = r.code@[r.pc as int].0;
           r.pc < r.code.len() && (op == Opcode::Return0 || op == Opcode::Return1) }),
    ensures
        final(vm).log@ == old(vm).log@, *final(depth) == *old(depth), *final(charged) == *old(charged),
        ({
            let r = old(frames)@.last();
            let lower = old(frames)@.drop_last();
            let (op, ins) = r.code@[r.pc as int];
            if op == Opcode::Return1 && ins.ra >= r.regs.len() {
                out.0 is Err && out.1@ == Err::<Option<Step>, Error>(out.0->Err_0)
                    && final(frames)@ == lower.push(fetched(r))
            } else {
                let values = if op == Opcode::Return0 { Seq::<Value>::empty() }
                    else { seq![r.regs@[ins.ra as int]] };
                returns(out.1@, values) && out.0 is Ok && replaced(lower, final(frames)@)
                    && delivered(lower.last(), final(frames)@.last(), values, out.0->Ok_0)
            }
        }),
{
    let (action, step) = register_follow(vm, frames.last_mut().unwrap(), depth, pending, charged);
    assert(frames@.drop_last() =~= old(frames)@.drop_last());
    let delivered = match action {
        Some(Follow::Leave(ByteExit::Return(values))) => {
            pop_frame(frames);
            let ghost lower = frames@;
            let out = deliver_lua_return(frames.last_mut().unwrap(), values);
            assert(frames@.drop_last() =~= lower.drop_last());
            Ok(out)
        },
        Some(Follow::Raise(error)) => {
            assert(frames@ =~= old(frames)@.drop_last().push(fetched(old(frames)@.last())));
            Err(error)
        },
        _ => { assert(false); fail() },
    };
    (delivered, step)
}

spec fn closing_step(r0: Frame, r1: Frame, c0: CloseStack, c1: CloseStack, handler: Option<Value>,
                     out: Result<Option<Step>>) -> bool {
    let p = r0.closing;
    if p is Some && c0.registers.len() > 0 && c0.registers@.last() >= p.unwrap().0 {
        &&& c1.registers@ == c0.registers@.drop_last() && c1.values@ == c0.values@.drop_last()
        &&& {
            let live = Frame { regs: r1.regs, spill: r1.spill, ..r0 };
            &&& materialized_for_close(r0, live)
            &&& match out {
                Ok(Some(step)) => close_request(live, r1, handler, c0.values@.last(), Ok(step)),
                Err(e) => close_request(live, r1, handler, c0.values@.last(), Err(e)),
                Ok(None) => false,
            }
        }
    } else {
        &&& c1.registers@ == c0.registers@ && c1.values@ == c0.values@
        &&& r1 == Frame { closing: None, ..r0 }
        &&& if p is Some && p.unwrap().1 is Some {
            let count = p.unwrap().1.unwrap();
            let start = saved_return(r0)->0;
            if start + count <= r0.regs.len() {
                returns(out, r0.regs@.subrange(start as int, start + count))
            } else { out == Err::<Option<Step>, Error>(raw()) }
        } else { out == Ok::<Option<Step>, Error>(None) }
    }
}

// One normal-close step after the initiating CLOSE or RETURN. `slots`
// projects the registered cells, and `handler` is the VM's lookup reply
// for the popped value. The saved RETURN instruction supplies A.
fn normal_close_step(r: &mut Frame, slots: &mut CloseStack, handler: Option<Value>,
                     mut scratch: Values) -> (out: Result<Option<Step>>)
    requires old(slots).registers.len() == old(slots).values.len(), stack(*old(r)).len() <= usize::MAX,
        old(r).closing matches Some((_, Some(n))) ==> scratch.len() == n && saved_return(*old(r)) is Some,
    ensures closing_step(*old(r), *final(r), *old(slots), *final(slots), handler, out),
{
    match advance_close(slots, &mut r.closing) {
        CloseAction::Continue => Ok(None),
        CloseAction::Call(cell) => {
            let value = live_result(&cell);
            materialize_for_close(r);
            Ok(Some(close_call(r, handler, value)?))
        },
        CloseAction::Return(count) => {
            assert(count == scratch.len());
            let start = r.code[r.pc - 1].1.a();
            if commit_return(start, r.regs.as_slice(), scratch.as_mut_slice()).is_none() {
                return fail();
            }
            assert(scratch@ =~= r.regs@.subrange(start as int, start + count));
            Ok(Some(Step::End(ByteExit::Return(scratch))))
        },
    }
}

fn closer_follow(r: &mut Frame, slots: &mut CloseStack, handler: Option<Value>,
                 scratch: Values, depth: &mut usize, pending: usize, charged: &mut bool)
    -> (out: (Option<Follow<Error>>, Ghost<Result<Option<Step>>>))
    requires old(slots).registers.len() == old(slots).values.len(), stack(*old(r)).len() <= usize::MAX,
        old(r).closing matches Some((_, Some(n))) ==> scratch.len() == n && saved_return(*old(r)) is Some,
    ensures closing_step(*old(r), *final(r), *old(slots), *final(slots), handler, out.1@),
        routed(out.1@, out.0, *old(depth), *final(depth), pending, *old(charged), *final(charged)),
{
    let step = normal_close_step(r, slots, handler, scratch);
    let ghost result = step;
    (follow_result(step, depth, pending, charged), Ghost(result))
}

// A metamethod call followed by its returned values leaves the frame as
// an immediate first value (or nil) would. CONCAT saves its window
// before the call and the result destination belongs to that window.
fn call_then_resume(vm: &mut Lua, r: &mut Frame, f: Value, args: Values, event: &'static str,
                    dest: Destination, values: Values) -> (ok: bool)
    requires old(r).suspension.waiting is None, !(dest is Results), !(dest is NativeTail),
    ensures completed(*old(r), *final(r), dest,
        if values.len() == 0 { Value::Nil } else { values@[0] }, ok),
{
    let out = finish(vm, r, Operation::Call(f, args, event), dest, None);
    assert(out is Ok);
    deliver_lua_return(r, values).is_ok()
}

spec fn word_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, name: Opcode, ins: Instruction,
                  out: Result<Option<Step>>) -> bool {
    let unit = match out { Ok(_) => Ok(()), Err(e) => Err(e) };
    let done = out is Ok ==> out->Ok_0 is None;
    match name {
        Opcode::Setlist => done && list_post(v0, v1, r0, r1, ins, unit),
        Opcode::Call | Opcode::Tailcall => transfer_post(v0, v1, r0, r1, name, ins.ra, ins.rb, ins.rc, out),
        Opcode::Return => return_post(v0, v1, r0, r1, ins.ra, ins.rb, out),
        Opcode::Vararg => done && vararg_post(v0, v1, r0, r1, ins, unit),
        Opcode::Varargprep => done && prep_post(v0, v1, r0, r1, unit),
        _ => step_post(v0, v1, r0, r1, name, ins, out),
    }
}

// The tags that dispatch_word routes to execute.
spec fn step_post(v0: Lua, v1: Lua, r0: Frame, r1: Frame, name: Opcode, ins: Instruction,
                  out: Result<Option<Step>>) -> bool {
    let a = ins.ra as int;
    let b = ins.rb as int;
    let done = out is Ok ==> out->Ok_0 is None;
    let silent = v1.log@ == v0.log@;
    let put = |v: Value| done && written(r0, r1, a, v, out is Ok);
    let load = |v: Result<Value>| match v {
        Ok(v) => put(v),
        Err(e) => out == Err::<Option<Step>, Error>(e) && r1 == r0,
    };
    match name {
        Opcode::Move => silent && load(got(r0.regs@, b)),
        Opcode::Loadi => silent && put(Value::Int(ins.ssbx)),
        Opcode::Loadf => silent && put(float(ins.ssbx)),
        Opcode::Loadk => silent && load(got(r0.consts@, ins.ubx as int)),
        Opcode::Loadkx => silent && done && if extra_at(r0) is None {
            out is Err && r1 == fetched(r0)
        } else {
            match got(r0.consts@, extra_at(r0)->0 as int) {
                Ok(v) => written(fetched(r0), r1, a, v, out is Ok),
                Err(_) => out is Err && r1 == fetched(r0),
            }
        },
        Opcode::Loadfalse | Opcode::Loadtrue => silent && put(Value::Bool(name == Opcode::Loadtrue)),
        // A bad skip target fails after the write.
        Opcode::Lfalseskip => silent && done && if a < r0.regs.len() {
            &&& r1.regs@ == r0.regs@.update(a, Value::Bool(false))
            &&& (out is Ok) == target(r0, 1)
            &&& r1 == Frame { regs: r1.regs, pc: (if target(r0, 1) { r0.pc + 1 } else { r0.pc as int }) as usize, ..r0 }
        } else {
            out is Err && r1 == r0
        },
        Opcode::Loadnil => silent && done && framed(r0, r1) && r1.regs.len() == r0.regs.len()
            && ((out is Ok) == (a + b < r0.regs.len()))
            && (forall |i: int| 0 <= i < r0.regs.len() ==> #[trigger] r1.regs@[i]
                    == if a <= i <= a + b { Value::Nil } else { r0.regs@[i] }),
        Opcode::Getupval => logged(v0, v1, Ev::ReadUp(ins.rb)) && load(v0.up),
        Opcode::Setupval => setupval_post(v0, v1, r0, r1, ins, out),
        Opcode::Gettabup | Opcode::Gettable | Opcode::Geti | Opcode::Getfield | Opcode::SelfOp =>
            read_post(v0, v1, r0, r1, name, ins, out),
        Opcode::Settabup | Opcode::Settable | Opcode::Seti | Opcode::Setfield =>
            write_post(v0, v1, r0, r1, name, ins, out),
        Opcode::Newtable => done && if extra_at(r0) is None {
            silent && out == Err::<Option<Step>, Error>(raw()) && r1 == fetched(r0)
        } else {
            logged(v0, v1, Ev::Table(ins, extra_at(r0)->0)) && match v0.made {
                Ok(v) => written(fetched(r0), r1, a, v, out is Ok),
                Err(e) => out == Err::<Option<Step>, Error>(e) && r1 == fetched(r0),
            }
        },
        Opcode::Unm | Opcode::Bnot | Opcode::Not | Opcode::Len => unary_post(v0, v1, r0, r1, name, ins, out),
        Opcode::Concat => v1 == v0 && done && ((out is Ok) == (b >= 2))
            && r1 == if b >= 2 { Frame { concat: Some((ins.ra, (a + b) as usize)), ..r0 } } else { r0 },
        Opcode::Close => logged(v0, v1, Ev::Close(ins.ra))
            && v1 == (Lua { log: v1.log, ..v0 })
            && r1 == (Frame { detached: r1.detached,
                closing: if v0.unit is Ok { Some((ins.ra, None)) } else { r0.closing }, ..r0 })
            && (forall |i: int| a <= i < r0.regs.len() ==> #[trigger] r1.detached@.contains(i))
            && out == match v0.unit { Ok(()) => Ok::<Option<Step>, Error>(None), Err(e) => Err(e) },
        Opcode::Tbc => logged(v0, v1, Ev::Track(ins.ra)) && r1 == r0 && out == match v0.unit {
            Ok(()) => Ok::<Option<Step>, Error>(None),
            Err(e) => Err::<Option<Step>, Error>(e),
        },
        Opcode::Jmp => silent && done && ((out is Ok) == target(r0, ins.ssj as int))
            && r1 == if out is Ok { moved(r0, r0.pc + ins.ssj) } else { r0 },
        Opcode::Test | Opcode::Testset => silent && done && match got(r0.regs@, if name == Opcode::Test { a } else { b }) {
            Err(_) => out is Err && r1 == r0,
            Ok(v) => if truthy(v) != ins.flag {
                &&& (out is Ok) == target(r0, 1)
                &&& r1 == if out is Ok { moved(r0, r0.pc + 1) } else { r0 }
            } else if name == Opcode::Testset && !(a < r0.regs.len()) {
                out is Err && r1 == r0
            } else {
                // TESTSET copies before the paired jump, which may fail.
                let rw = Frame { regs: r1.regs, ..r0 };
                &&& (out is Ok) == pairs(r0)
                &&& r1.regs@ == if name == Opcode::Testset { r0.regs@.update(a, v) } else { r0.regs@ }
                &&& r1 == paired(rw)
            },
        },
        Opcode::Eq | Opcode::Lt | Opcode::Le | Opcode::Eqk | Opcode::Eqi | Opcode::Lti | Opcode::Lei
        | Opcode::Gti | Opcode::Gei => compare_post(v0, v1, r0, r1, name, ins, out),
        Opcode::Return0 => silent && r1 == r0 && out is Ok && returns(out, Seq::<Value>::empty()),
        Opcode::Return1 => silent && r1 == r0 && (out is Ok) == (a < r0.regs.len())
            && (out is Ok ==> returns(out, seq![r0.regs@[a]])),
        Opcode::Forloop => done && silent && forloop_post(r0, r1, ins, out),
        Opcode::Forprep => done && forprep_post(v0, v1, r0, r1, ins, out),
        // The closer is tracked before the swap, and a bad jump target fails
        // after it.
        Opcode::Tforprep => done && if a + 3 < r0.regs.len() {
            &&& logged(v0, v1, Ev::Iterator((a + 2) as usize, r0.regs@[a + 3]))
            &&& if v0.unit is Err {
                    out == Err::<Option<Step>, Error>(v0.unit->Err_0) && r1 == r0
                } else {
                    &&& r1.regs@ == r0.regs@.update(a + 3, r0.regs@[a + 2]).update(a + 2, r0.regs@[a + 3])
                    &&& (out is Ok) == target(r0, ins.ubx as int)
                    &&& r1 == Frame { regs: r1.regs, pc: (if out is Ok { r0.pc + ins.ubx } else { r0.pc as int }) as usize, ..r0 }
                }
        } else {
            out is Err && r1 == r0 && silent
        },
        // The iterator owns both arguments after admission. The caller keeps
        // its prefix, and C results will replace the cleared suffix at A+3.
        Opcode::Tforcall => {
            let expose = v0.log@.push(Ev::Expose((r0.pc - 1) as usize, (a + 3) as usize));
            match got(r0.regs@, a) {
                Err(e) => v1.log@ == expose && out == Err::<Option<Step>, Error>(e) && r1 == r0,
                Ok(f) => v1.log@ == expose.push(Ev::CheckIterator(f)) && match v0.unit {
                    Err(e) => out == Err::<Option<Step>, Error>(e) && r1 == r0,
                    Ok(()) => if a + 3 >= r0.regs.len() {
                        out == Err::<Option<Step>, Error>(raw()) && r1 == r0
                    } else {
                        let dest = Destination::Results((a + 3) as usize, (ins.rc + 1) as usize);
                        r1.regs@ == cleared(r0.regs@, a + 3)
                            && r1 == Frame {
                                regs: r1.regs, suspension: Suspension { waiting: Some(dest), ..r0.suspension }, ..r0
                            }
                            && iterates(out, f, seq![r0.regs@[a + 1], r0.regs@[a + 3]])
                    },
                },
            }
        },
        Opcode::Tforloop => silent && done && match got(r0.regs@, a + 3) {
            Err(e) => out == Err::<Option<Step>, Error>(e) && r1 == r0,
            Ok(Value::Nil) => out is Ok && r1 == r0,
            Ok(_) => (out is Ok) == target(r0, -(ins.ubx as int))
                && r1 == if out is Ok { moved(r0, r0.pc - ins.ubx) } else { r0 },
        },
        Opcode::Closure => logged(v0, v1, Ev::Closure(ins.ubx)) && done
            && closure_made(v0, r0, r1, a, match out { Ok(_) => Ok(()), Err(e) => Err(e) }),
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

include!("fragments/dispatch_calls.rs");
include!("fragments/dispatch_close.rs");
include!("fragments/dispatch_concat.rs");
include!("fragments/dispatch_witnesses.rs");
include!("fragments/dispatch_live.rs");
#[path = "../src/kernels/tail_rebase.rs"]
mod tail_rebase;
use tail_rebase::rebase_native_tails;
include!("fragments/dispatch_live_tail.rs");
include!("fragments/dispatch_live_unwind.rs");
include!("fragments/dispatch_live_concat.rs");
include!("fragments/dispatch_live_close.rs");
include!("fragments/dispatch_live_witnesses.rs");

fn main() {}
