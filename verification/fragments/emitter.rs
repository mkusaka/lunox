//! Contracts of the code generator's own operations. The struct keeps the
//! fields that they use. The methods at the end belong to rules without a
//! theorem and only promise to append code in the same scope.
use super::*;
use crate::branch::{boolean_words, jump_word};
use crate::constants::constant_words;
use crate::frame_size;
use crate::loop_words::bx_word;
use crate::lowering::fixed::sequence::upvalues::{self, upvalue_slot};
use crate::lowering::{emit_immediate, emit_register, local_slot, Immediate};
use std::collections::HashSet;
use vstd::float::FloatBitsProperties;

#[path = "../../src/kernels/emitter.rs"]
mod kernels;
pub(crate) use kernels::*;

#[path = "retarget.rs"]
pub(crate) mod retarget;

#[path = "line_records.rs"]
mod line_records;
pub(crate) use line_records::{line_buffer_ready, records_flushed};

#[path = "prototype_lines.rs"]
mod prototype_lines;
pub(crate) use prototype_lines::{executable_at, prototype_at, prototype_root, published_children, published_constants, published_header, same_executable};

verus! {
pub(crate) enum Op {
    Move = 0, Loadi = 1, Loadf = 2, Loadfalse = 5, Loadtrue = 7, Loadnil = 8, Getupval = 9, Gettabup = 11,
    Gettable = 12, Geti = 13, Getfield = 14, Unm = 49, Bnot = 50, Not = 51, Len = 52, Concat = 53, Jmp = 56,
    Test = 66, Testset = 67, Setupval = 10, Settabup = 15, Settable = 16, Seti = 17, Setfield = 18, Close = 54, Tbc = 55, Tforcall = 76, SelfOp = 20, Call = 68, Tailcall = 69, Return = 70, Closure = 79, Errnnil = 82, Varargprep = 83,
    Vararg = 80, Getvarg = 81,
}

pub(crate) const PF_VATAB: u8 = 2;

impl Op {
    pub(crate) open spec fn number(self) -> u32 {
        match self {
            Op::Move => 0, Op::Loadi => 1, Op::Loadf => 2, Op::Loadfalse => 5, Op::Loadtrue => 7, Op::Loadnil => 8,
            Op::Getupval => 9, Op::Gettabup => 11, Op::Gettable => 12, Op::Geti => 13, Op::Getfield => 14,
            Op::Unm => 49, Op::Bnot => 50, Op::Not => 51, Op::Len => 52, Op::Concat => 53,
            Op::Jmp => 56, Op::Test => 66, Op::Testset => 67,
            Op::Setupval => 10, Op::Settabup => 15, Op::Settable => 16, Op::Seti => 17, Op::Setfield => 18, Op::Close => 54, Op::Tbc => 55, Op::Tforcall => 76, Op::SelfOp => 20, Op::Call => 68, Op::Tailcall => 69, Op::Return => 70, Op::Closure => 79, Op::Errnnil => 82, Op::Varargprep => 83,
            Op::Vararg => 80, Op::Getvarg => 81,
        }
    }

    pub(crate) fn code(self) -> (n: u8)
        ensures n == self.number(), n < 128,
    {
        match self {
            Op::Move => 0, Op::Loadi => 1, Op::Loadf => 2, Op::Loadfalse => 5, Op::Loadtrue => 7, Op::Loadnil => 8,
            Op::Getupval => 9, Op::Gettabup => 11, Op::Gettable => 12, Op::Geti => 13, Op::Getfield => 14,
            Op::Unm => 49, Op::Bnot => 50, Op::Not => 51, Op::Len => 52, Op::Concat => 53,
            Op::Jmp => 56, Op::Test => 66, Op::Testset => 67,
            Op::Setupval => 10, Op::Settabup => 15, Op::Settable => 16, Op::Seti => 17, Op::Setfield => 18, Op::Close => 54, Op::Tbc => 55, Op::Tforcall => 76, Op::SelfOp => 20, Op::Call => 68, Op::Tailcall => 69, Op::Return => 70, Op::Closure => 79, Op::Errnnil => 82, Op::Varargprep => 83,
            Op::Vararg => 80, Op::Getvarg => 81,
        }
    }
}

impl Instruction {
    fn abc_op(op: Op, a: u8, b: u8, c: u8, k: bool) -> (out: Instruction)
        ensures word(out.0, op.number(), a as int, b as int, c as int, k),
    { Instruction(crate::abc::encode(op.code(), a, b, c, k)) }
}

pub(crate) enum Literal { Nil, Bool(bool), Int(i64), Float(u64), Bytes(Rc<Vec<u8>>) }

pub(crate) open spec fn key(l: Literal) -> Key {
    match l {
        Literal::Nil => Key::Nil,
        Literal::Bool(b) => Key::Bool(b),
        Literal::Int(i) => Key::Int(i),
        Literal::Float(n) => Key::Float(n),
        Literal::Bytes(b) => Key::Bytes(b@),
    }
}

// The standard map, as far as the pool uses it. Production relies on
// the derived equality and hash of Literal comparing contents.
pub(crate) struct HashMap { entries: Vec<(Literal, usize)> }

pub(crate) closed spec fn entry(entries: Seq<(Literal, usize)>, k: Key) -> Option<usize>
    decreases entries.len(),
{
    if entries.len() == 0 { None } else if key(entries.last().0) == k { Some(entries.last().1) }
    else { entry(entries.drop_last(), k) }
}

impl View for HashMap {
    type V = spec_fn(Key) -> Option<usize>;
    closed spec fn view(&self) -> Self::V { |k: Key| entry(self.entries@, k) }
}

impl HashMap {
    fn with_capacity(n: usize) -> (out: HashMap)
        ensures forall |k: Key| #[trigger] (out@)(k) is None,
    { HashMap { entries: Vec::new() } }

    fn insert(&mut self, literal: Literal, index: usize)
        ensures forall |k: Key| #[trigger] (final(self)@)(k) == if k == key(literal) { Some(index) } else { (old(self)@)(k) },
    {
        self.entries.push((literal, index));
        assert(self.entries@.drop_last() =~= old(self).entries@);
    }

    fn get(&self, literal: &Literal) -> (out: Option<&usize>)
        ensures match out { Some(i) => (self@)(key(*literal)) == Some(*i), None => (self@)(key(*literal)) is None },
    {
        let mut n = self.entries.len();
        assert(self.entries@.take(n as int) =~= self.entries@);
        while n > 0
            invariant n <= self.entries.len(),
                entry(self.entries@, key(*literal)) == entry(self.entries@.take(n as int), key(*literal)),
            decreases n,
        {
            n -= 1;
            assert(self.entries@.take(n + 1).drop_last() =~= self.entries@.take(n as int));
            if same_key(&self.entries[n].0, literal) { return Some(&self.entries[n].1); }
        }
        None
    }
}

fn same_key(a: &Literal, b: &Literal) -> (out: bool)
    ensures out == (key(*a) == key(*b)),
{
    match (a, b) {
        (Literal::Nil, Literal::Nil) => true,
        (Literal::Bool(a), Literal::Bool(b)) => *a == *b,
        (Literal::Int(a), Literal::Int(b)) => *a == *b,
        (Literal::Float(a), Literal::Float(b)) => *a == *b,
        (Literal::Bytes(a), Literal::Bytes(b)) => {
            let equal = a.as_slice() == b.as_slice();
            proof { told_apart(a@, b@); }
            equal
        }
        _ => false,
    }
}

pub(crate) struct Proto {
    pub(crate) source: Option<Vec<u8>>,
    pub(crate) code: Vec<u32>, pub(crate) constants: Vec<Constant>, pub(crate) num_params: u8, pub(crate) max_stack: u8,
    pub(crate) flags: u8,
    pub(crate) upvalues: Vec<crate::lowering::fixed::sequence::Upvalue>,
    pub(crate) protos: Vec<Proto>, pub(crate) debug: DebugInfo,
    pub(crate) line_defined: u32, pub(crate) last_line_defined: u32,
}

pub(crate) struct DebugInfo {
    pub(crate) line_deltas: Vec<i8>, pub(crate) absolute_lines: Vec<(u32,u32)>, pub(crate) locals: Vec<Local>,
    pub(crate) upvalue_names: Vec<Option<Vec<u8>>>,
}

pub(crate) struct Local {
    pub(crate) name: Option<Vec<u8>>, pub(crate) start_pc: u32, pub(crate) end_pc: u32,
}

// The owner tree is moved intact; its representation is not needed here.
pub(crate) struct Lowered { pub(crate) proto: Proto, pub(crate) children: Vec<usize> }

pub(crate) struct Generator<'a> {
    pub(crate) children: Vec<usize>,
    pub(crate) literals: Option<HashMap>, pub(crate) indexed_vararg: Option<String>, pub(crate) proto: Proto,
    pub(crate) top: usize, pub(crate) locals: Vec<(String, usize)>, pub(crate) inside_closing_scope: bool,
    pub(crate) exits: Vec<usize>,
    pub(crate) last_label_pc: usize,
    pub(crate) goto_sites: Ghost<Seq<super::goto_lowering::SiteOrigin>>,
    pub(crate) captured: Vec<String>, pub(crate) outer: HashSet<String>, pub(crate) lines: Option<&'a [u32]>,
    pub(crate) line: u32, pub(crate) previous_line: u32, pub(crate) last_line: u32, pub(crate) debug_slots: Vec<usize>,
}

pub(crate) proof fn name_captured(a: Gen, b: Gen, outer: &HashSet<String>, name: Seq<char>, id: Option<usize>)
    requires
        sane(a), a.captured.len() <= usize::MAX, a.outer == outer@, b == (Gen { captured: b.captured, ..a }),
        upvalues::interned(a.captured, b.captured, outer, name, id),
    ensures extended(a, b), match id {
        Some(id) => captures(b, name, id as int),
        None => !visible(a.outer, name),
    },
{
    assert(upvalues::visible(outer, name) == visible(a.outer, name));
    assert forall |i: int| 0 <= i < b.captured.len() implies visible(b.outer, #[trigger] b.captured[i]@) by {
        if i < a.captured.len() { assert(b.captured[i] == a.captured[i]); }
    }
    assert forall |i: int| 0 <= i < a.captured.len() implies #[trigger] b.captured[i] == a.captured[i] by {}
    assert(prefix(a.captured, b.captured));
    assert(prefix(a.constants, b.constants));
    assert(sane(b));
    assert(extended(a, b));
    if let Some(i) = id {
        assert(upvalues::absent(a.captured, name) ==> i == a.captured.len() && b.captured[i as int] == b.captured.last());
        assert(0 <= i < b.captured.len());
        assert(b.captured[i as int]@ == name);
    } else {
        assert(!visible(a.outer, name));
    }
    if upvalues::absent(a.captured, name) && id.is_some() {
        assert forall |j: int| 0 <= j < id.unwrap() implies #[trigger] b.captured[j]@ != name by {
            assert(b.captured[j] == a.captured[j]);
        }
    }
}

pub(crate) proof fn appended(a: Gen, b: Gen, value: Constant)
    requires
        sane(a), fresh(a.constants, constant_key(value)), b.constants == a.constants.push(value),
        b == (Gen { constants: b.constants, index: b.index, ..a }),
        match b.index { Some(m) => b.constants.len() >= 8 && indexes(m, b.constants), None => true },
    ensures extended(a, b),
{
    assert forall |i: int, j: int| 0 <= i < j < b.constants.len() implies
        constant_key(#[trigger] b.constants[i]) != constant_key(#[trigger] b.constants[j]) by {}
}

pub(crate) proof fn next_indexed(m: Pool, pool: Seq<Constant>, i: int, after: Pool)
    requires
        0 <= i < pool.len() <= usize::MAX, distinct(pool), indexes(m, pool.take(i)),
        forall |k: Key| #[trigger] after(k) == if k == constant_key(pool[i]) { Some(i as usize) } else { m(k) },
    ensures indexes(after, pool.take(i + 1)),
{
    let next = pool.take(i + 1);
    assert forall |j: int| 0 <= j < next.len() implies after(constant_key(#[trigger] next[j])) == Some(j as usize) by {
        if j < i { assert(pool.take(i)[j] == pool[j]); }
    }
    assert forall |k: Key| (#[trigger] after(k)).is_some() implies
        after(k).unwrap() < next.len() && constant_key(next[after(k).unwrap() as int]) == k by {
        if k != constant_key(pool[i]) { assert(pool.take(i)[m(k).unwrap() as int] == pool[m(k).unwrap() as int]); }
    }
}

pub(crate) proof fn whole(m: Pool, pool: Seq<Constant>)
    requires indexes(m, pool.take(pool.len() as int)),
    ensures indexes(m, pool),
{
    assert(pool.take(pool.len() as int) =~= pool);
}

pub(crate) proof fn added_index(m: Pool, pool: Seq<Constant>, value: Constant, after: Pool)
    requires
        pool.len() <= usize::MAX, distinct(pool), fresh(pool, constant_key(value)), indexes(m, pool),
        forall |k: Key| #[trigger] after(k) == if k == constant_key(value) { Some(pool.len() as usize) } else { m(k) },
    ensures indexes(after, pool.push(value)),
{
    let next = pool.push(value);
    assert forall |i: int| 0 <= i < next.len() implies after(constant_key(#[trigger] next[i])) == Some(i as usize) by {
        if i < pool.len() { assert(next[i] == pool[i]); }
    }
    assert forall |k: Key| (#[trigger] after(k)).is_some() implies
        after(k).unwrap() < next.len() && constant_key(next[after(k).unwrap() as int]) == k by {
        if k != constant_key(value) { assert(next[m(k).unwrap() as int] == pool[m(k).unwrap() as int]); }
    }
}

pub(crate) proof fn same_pool(a: Gen, b: Gen)
    requires
        sane(a), b == (Gen { index: b.index, ..a }), a.constants.len() >= 8,
        match b.index { Some(m) => indexes(m, b.constants), None => true },
    ensures extended(a, b),
{}

pub(crate) proof fn not_indexed(m: Pool, pool: Seq<Constant>, k: Key)
    requires indexes(m, pool), m(k) is None,
    ensures fresh(pool, k),
{
    assert forall |i: int| 0 <= i < pool.len() implies constant_key(#[trigger] pool[i]) != k by {
        assert(m(constant_key(pool[i])) == Some(i as usize));
    }
}

// The two standard operations, as std documents them.
pub assume_specification [f64::to_bits] (n: f64) -> (out: u64)
    ensures out == n.to_bits_spec();

pub assume_specification<T: Clone> [<[T]>::to_vec] (s: &[T]) -> (out: Vec<T>)
    ensures out@.len() == s@.len(),
        forall |i: int| 0 <= i < s@.len() ==> vstd::pervasive::cloned::<T>(s@[i], #[trigger] out@[i]);

// What the slice comparison of vstd decides for bytes.
pub(crate) proof fn told_apart(a: Seq<u8>, b: Seq<u8>)
    ensures a != b && a.len() == b.len() ==> exists |i: int| 0 <= i < a.len() && a[i] != b[i],
{
    if a.len() == b.len() && forall |i: int| 0 <= i < a.len() ==> a[i] == b[i] { assert(a =~= b); }
}

pub(crate) open spec fn with_a(w: u32, a: u8) -> u32 {
    w ^ (((((w >> 7u32) & 255u32)) ^ (a as u32)) << 7u32)
}

pub(crate) open spec fn fallback_word(w: u32) -> bool { 46 <= (w & 127u32) <= 48 }

spec fn pending_at(a: Gen, start: int, from: int, pc: int) -> bool {
    &&& start <= pc < a.code.len() && !fallback_word(a.code[pc])
    &&& forall |i: int| pc < i < a.code.len() ==> fallback_word(#[trigger] a.code[i])
    &&& a_of(a.code[pc]) == from
}

// Field A of the last instruction after start that is no fallback moves
// from one register to another. Every other bit of the code stays.
// The same word relation also applies to trace probes, which are not
// whole generated functions. The emitter proves frame coverage separately.
pub(crate) closed spec fn retargeted(a: Gen, b: Gen, start: int, from: int, to: int) -> bool {
    exists |pc: int| #![trigger a.code[pc]] {
        &&& pending_at(a, start, from, pc)
        &&& b == (Gen { code: a.code.update(pc, b.code[pc]), ..a })
        &&& tag(b.code[pc]) == tag(a.code[pc]) && a_of(b.code[pc]) == to && b_of(b.code[pc]) == b_of(a.code[pc])
            && c_of(b.code[pc]) == c_of(a.code[pc]) && bx_of(b.code[pc]) == bx_of(a.code[pc])
    } && 0 <= to <= 255
}

pub(super) proof fn retarget_keeps_children(a:Gen,b:Gen,start:int,from:int,to:int)
    requires retargeted(a,b,start,from,to), 0<=start,
    ensures b==(Gen {code:b.code,..a}), b.code.len()==a.code.len(),
        forall |i:int| 0<=i<start && i<b.code.len() ==> #[trigger] b.code[i]==a.code[i],
        forall |i:int| 0<=i<b.code.len() && tag(#[trigger] b.code[i])==79 ==>
            tag(a.code[i])==79 && bx_of(b.code[i])==bx_of(a.code[i]),
{
    let pc=choose |pc:int| pending_at(a,start,from,pc)
        && b==(Gen {code:a.code.update(pc,b.code[pc]),..a})
        && tag(b.code[pc])==tag(a.code[pc]) && a_of(b.code[pc])==to && b_of(b.code[pc])==b_of(a.code[pc])
        && c_of(b.code[pc])==c_of(a.code[pc]) && bx_of(b.code[pc])==bx_of(a.code[pc]);
    assert forall |i:int| 0<=i<b.code.len() && tag(#[trigger] b.code[i])==79 implies
        tag(a.code[i])==79 && bx_of(b.code[i])==bx_of(a.code[i]) by {
        if i!=pc { assert(b.code[i]==a.code[i]); }
    }
}

pub(crate) proof fn moved_field(w: u32, a: u8)
    ensures tag(with_a(w, a)) == tag(w), a_of(with_a(w, a)) == a, b_of(with_a(w, a)) == b_of(w),
        c_of(with_a(w, a)) == c_of(w), bx_of(with_a(w, a)) == bx_of(w),
        (with_a(w,a)&32768u32)==(w&32768u32),
{
    let v = with_a(w, a);
    assert(v&32768u32==w&32768u32) by(bit_vector)
        requires v==w^(((((w>>7u32)&255u32))^(a as u32))<<7u32);
    assert(v & 127u32 == w & 127u32 && (v >> 7u32) & 255u32 == a as u32 && (v >> 16u32) & 255u32 == (w >> 16u32) & 255u32
        && (v >> 24u32) & 255u32 == (w >> 24u32) & 255u32 && (v >> 15u32) & 131071u32 == (w >> 15u32) & 131071u32) by (bit_vector)
        requires v == w ^ (((((w >> 7u32) & 255u32)) ^ (a as u32)) << 7u32);
}

pub(crate) proof fn replaced(a: Gen, b: Gen, pc: int, word: u32)
    requires sane(a), 0<=pc<a.code.len(), b==(Gen {code:a.code.update(pc,word),..a}),
        lowered_frame::fixed_end(word)<=a.stack,
    ensures sane(b), b.code[pc]==word,
{
    reveal(sane);
    frame_pipeline::frame_replace(a.code,pc,word,a.stack);
}

pub(crate) proof fn kept_below(a: Gen, b: Gen, start: int)
    requires sane(b), 0 <= start < a.code.len(), b.code.len() == a.code.len(),
        forall |i: int| 0 <= i < start ==> #[trigger] b.code[i] == a.code[i],
        b == (Gen { code: b.code, ..a }),
    ensures later(0, Gen { code: a.code.take(start), ..a }, b),
{
    assert(prefix(a.constants, b.constants));
    assert(prefix(a.captured, b.captured));
}

pub(crate) fn failure<T>(message: &str) -> (out: Result<T>) ensures out.is_err() { Err(()) }

pub(super) fn child_source(parent:&Generator<'_>,info:&FunctionLines) -> Option<Vec<u8>> { None }

impl Generator<'_> {
    // Source and literal owner metadata do not affect the emitted word.
    pub(crate) fn record_child(&mut self,info:&FunctionLines,children:Vec<usize>)
        ensures final(self)@==old(self)@, final(self).proto==old(self).proto,
    { self.children.push(0); }

    pub(crate) fn closure(&mut self, params: &Vec<String>, vararg: &Option<String>, body: &Block, info: &FunctionLines, dest: usize)
        -> (out: Result<()>)
        requires sane(old(self)@), dest<old(self)@.stack,
        ensures out.is_ok() ==> child_prototype::appended_closure(old(self)@, final(self)@,dest as int)
            && super::closure_lowering::closure_range(final(self)@.code,old(self)@.code.len() as int,final(self)@.code.len() as int,
                old(self).proto.protos.len() as int,final(self).proto.protos.len() as int),
        decreases body, 6int,
    {
        let variadic=match vararg { Some(name)=>Some(name.as_str()),None=>None };
        child_prototype::kernels::emit_child(self,params,variadic,body,info,dest,(|_| Vec::new(),|_| Vec::new()))
    }
}

}
