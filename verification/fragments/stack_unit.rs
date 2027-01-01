//! The transfer kernels and their specification, shared by
//! verification/stack.rs and verification/dispatch.rs. The including crate
//! supplies Value and scalar_value.
use vstd::prelude::*;
pub(crate) use super::{scalar_value, Value};

#[path = "distinct.rs"]
mod cells;
pub(crate) use cells::distinct_ids;

#[path = "../../src/kernels/arguments.rs"]
mod arguments;
#[path = "../../src/kernels/at.rs"]
mod at_kernel;
#[path = "../../src/kernels/open_results.rs"]
mod open_results;
#[path = "../../src/kernels/operands.rs"]
pub(crate) mod operands;
#[path = "../../src/kernels/stack.rs"]
mod stack_kernel;
use arguments::{hole_prefix, snapshot_holes};
use at_kernel::at;
use open_results::{adopt_prefix, return_len, split_holes};
use operands::open_top;
pub(crate) use stack_kernel::*;

verus! {
pub type Values = Vec<Value>;

impl Default for Spill {
    fn default() -> (out: Spill)
        ensures out.buffer@.len() == 0, out.prefix == 0, out.holes == 0, out.known_nils == 0,
    {
        Spill { buffer: Vec::new(), prefix: 0, holes: 0, known_nils: 0 }
    }
}

pub trait Cells: Sized {
    spec fn view(&self) -> Seq<Value>;
    // The cell of each register.
    spec fn ids(&self) -> Seq<int>;
    // Every index has a cell no other index has.
    open spec fn distinct(&self) -> bool { distinct_ids(self.ids()) }
    fn width(&self) -> (n: usize)
        ensures n == self.view().len();
    fn get(&self, n: usize) -> (out: Value)
        requires n < self.view().len(),
        ensures out == self.view()[n as int];
    fn set(&mut self, n: usize, value: Value)
        requires n < old(self).view().len(),
        ensures final(self).view() == old(self).view().update(n as int, value),
            old(self).distinct() ==> final(self).distinct();
    fn push(&mut self, value: Value)
        ensures final(self).view() == old(self).view().push(value),
            old(self).distinct() ==> final(self).distinct(),
            forall |i: int| 0 <= i < old(self).view().len() ==> #[trigger] final(self).ids()[i] == old(self).ids()[i];
    fn resize(&mut self, len: usize)
        ensures final(self).view() == padded(old(self).view(), len as int),
            old(self).distinct() ==> final(self).distinct(),
            forall |i: int| 0 <= i < old(self).view().len() && i < len ==> #[trigger] final(self).ids()[i] == old(self).ids()[i];
    fn truncate(&mut self, end: usize)
        ensures final(self).view() == cut(old(self).view(), end as int),
            forall |i: int| 0 <= i < final(self).view().len() ==> #[trigger] final(self).ids()[i] == old(self).ids()[i];
}

// A pick that a suffix answers is the pick from the whole list.
pub trait Selector {
    spec fn chosen(&self, index: Value, len: usize, tail: Seq<Value>) -> Option<Seq<Value>>;
    proof fn suffix(&self, index: Value, len: usize, head: Seq<Value>, tail: Seq<Value>)
        ensures self.chosen(index, len, tail) is Some
            ==> self.chosen(index, len, head + tail) == self.chosen(index, len, tail);
    fn select_tail(&self, index: &Value, len: usize, tail: &[Value]) -> (out: Option<Values>)
        ensures match out {
            Some(values) => self.chosen(*index, len, tail@) == Some(values@),
            None => self.chosen(*index, len, tail@) is None,
        };
}

// The model type of adopt_prefix's contract, as in verification/open_results.rs.
pub open spec fn eligible(start: usize, count: usize, registers: usize, old_len: usize) -> bool {
    start <= registers && start + count > registers && start + count >= registers + old_len
}

pub open spec fn nils(n: int) -> Seq<Value> { Seq::new(n as nat, |i: int| Value::Nil) }
pub open spec fn cut(s: Seq<Value>, n: int) -> Seq<Value> {
    if n <= 0 { Seq::empty() } else if n < s.len() { s.take(n) } else { s }
}
pub open spec fn padded(s: Seq<Value>, n: int) -> Seq<Value> {
    if n < s.len() { cut(s, n) } else { s + nils(n - s.len()) }
}
// The open results as the stack reads them.
pub open spec fn over(s: Spill) -> Seq<Value> {
    nils(s.holes as int) + s.buffer@.skip(s.prefix as int)
}
pub open spec fn stack(regs: Seq<Value>, s: Spill) -> Seq<Value> { regs + over(s) }
pub open spec fn materialized(regs: Seq<Value>, s: Spill, extent: usize) -> Seq<Value> {
    if extent == 0 { regs } else { padded(stack(regs, s), regs.len() + extent) }
}
pub open spec fn in_stack(regs: Seq<Value>, s: Spill, begin: int, end: int) -> bool {
    begin <= regs.len() && begin <= end && end <= stack(regs, s).len()
        || begin <= regs.len() && begin <= end && end <= regs.len()
}
pub open spec fn all_scalar(s: Seq<Value>) -> bool {
    forall |j: int| 0 <= j < s.len() ==> scalar_value(#[trigger] s[j])
}
pub open spec fn value_at(s: Seq<Value>, i: int) -> Value {
    if i < s.len() { s[i] } else { Value::Nil }
}
// Only an adopted tail has a prefix, and it has no holes.
pub open spec fn wf(s: Spill) -> bool {
    let tail = s.buffer@.skip(s.prefix as int);
    &&& s.prefix <= s.buffer@.len()
    &&& s.holes != 0 ==> s.prefix == 0 && s.known_nils == 0
    &&& s.holes + tail.len() <= usize::MAX
    &&& forall |j: int| 0 <= j < s.known_nils && j < tail.len() ==> #[trigger] tail[j] == Value::Nil
    &&& 0 < s.known_nils < tail.len() ==> tail[s.known_nils as int] != Value::Nil
}
pub open spec fn overwritten(old_over: Seq<Value>, tail: Seq<Value>) -> Seq<Value> {
    if old_over.len() > tail.len() { tail + old_over.skip(tail.len() as int) } else { tail }
}

// What a stored result list looks like afterwards. An open list reads back
// whole from start, everything below start is kept and top is its end. A
// fixed list writes count-1 registers, filled with nil past the values.
pub open spec fn stored(r0: Seq<Value>, s0: Spill, r1: Seq<Value>, s1: Spill, top: Option<usize>,
    start: int, count: int, vals: Seq<Value>, ok: bool) -> bool {
    if count == 0 {
        &&& ok == (start <= r0.len() && start + vals.len() <= usize::MAX)
        &&& ok ==> {
            &&& top == Some((start + vals.len()) as usize)
            &&& start + vals.len() <= stack(r1, s1).len()
            &&& stack(r1, s1).subrange(start, start + vals.len()) == vals
            &&& stack(r1, s1).take(start) == stack(r0, s0).take(start)
        }
    } else {
        &&& ok == (count == 1 || start + count - 1 <= r0.len())
        &&& ok ==> {
            &&& r1.len() == r0.len()
            &&& over(s1) == over(s0)
            &&& forall |j: int| 0 <= j < r0.len() ==> #[trigger] r1[j]
                    == if start <= j < start + count - 1 { value_at(vals, j - start) } else { r0[j] }
        }
    }
}

// The registers, spill and top before the register writes of store_results.
pub open spec fn ready(r0: Seq<Value>, s0: Spill, mid: Seq<Value>, s1: Spill, top: Option<usize>,
    start: int, count: int, vals: Seq<Value>, n: int) -> bool {
    if count == 0 {
        &&& start <= r0.len() && start + vals.len() <= usize::MAX
        &&& top == Some((start + vals.len()) as usize)
        &&& 0 <= n <= vals.len()
        &&& n > 0 ==> start + n <= mid.len()
        &&& start <= mid.len()
        &&& start + vals.len() <= stack(mid, s1).len()
        &&& forall |j: int| n <= j < vals.len() ==> #[trigger] stack(mid, s1)[start + j] == vals[j]
        &&& stack(mid, s1).take(start) == stack(r0, s0).take(start)
    } else {
        &&& mid == r0 && s1 == s0 && n == count - 1
    }
}

proof fn lemma_stored(r0: Seq<Value>, s0: Spill, mid: Seq<Value>, r1: Seq<Value>, s1: Spill,
    top: Option<usize>, start: int, count: int, vals: Seq<Value>, n: int)
    requires ready(r0, s0, mid, if count == 0 { s1 } else { s1 }, top, start, count, vals, n),
        0 <= start, 0 <= count, 0 <= n, r1.len() == mid.len(), n > 0 ==> start + n <= mid.len(),
        forall |j: int| 0 <= j < mid.len() ==> #[trigger] r1[j]
            == if start <= j < start + n { value_at(vals, j - start) } else { mid[j] },
    ensures stored(r0, s0, r1, s1, top, start, count, vals, true),
{
    if count == 0 {
        assert forall |j: int| 0 <= j < vals.len() implies
            #[trigger] stack(r1, s1).subrange(start, start + vals.len())[j] == vals[j] by {
            if j >= n {
                assert(stack(mid, s1)[start + j] == vals[j]);
            } else {
                assert(r1[start + j] == value_at(vals, start + j - start));
            }
        }
        assert(stack(r1, s1).subrange(start, start + vals.len()) =~= vals);
        assert(stack(r1, s1).take(start) =~= stack(mid, s1).take(start));
    }
}
}
