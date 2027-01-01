//! Upvalue cells that alias a live frame, and their release on CLOSE and
//! RETURN, on the kernels the runtime calls. A register holds a cell: ids
//! names the cell of each register and heap what every live cell holds.
//!
//! Assumed of Detach for the register file (src/cells.rs): detach makes a
//! cell nobody else holds, copies the value into it and changes no other
//! cell. A frame's registers start in distinct cells. A closure holds the
//! cells bind_slots gave it, slot j being registers[items[j].index] for an
//! in-stack item (proved in fragments/upvalues.rs).
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/detach.rs"]
mod detach_kernel;
use detach_kernel::*;
#[path = "../src/kernels/detach_listed.rs"]
mod listed_kernel;
use listed_kernel::*;

#[path = "fragments/distinct.rs"]
mod cells;
use cells::distinct_ids;

verus! {
pub struct Upvalue { pub in_stack: bool, pub index: u8, pub kind: u8 }

pub trait Detach: Sized {
    spec fn ids(&self) -> Seq<int>;
    spec fn heap(&self) -> Map<int, int>;
    fn width(&self) -> (n: usize)
        ensures n == self.ids().len();
    fn detach(&mut self, n: usize)
        requires n < old(self).ids().len(),
        ensures exists |c: int| !old(self).heap().dom().contains(c)
            && final(self).ids() == old(self).ids().update(n as int, c)
            && final(self).heap() == #[trigger] old(self).heap().insert(c, old(self).heap()[old(self).ids()[n as int]]);
}

// Each register has a live cell of its own.
pub open spec fn valid<R: Detach>(r: R) -> bool {
    &&& forall |i: int| 0 <= i < r.ids().len() ==> r.heap().dom().contains(#[trigger] r.ids()[i])
    &&& distinct_ids(r.ids())
}
pub open spec fn width_of<R: Detach>(r: R) -> int { r.ids().len() as int }

// The registers in set have new cells with their old values. Every cell that
// existed keeps its value and the other registers keep their cells.
pub open spec fn moved<R: Detach>(r0: R, r1: R, set: spec_fn(int) -> bool) -> bool {
    &&& r1.ids().len() == r0.ids().len()
    &&& forall |c: int| #[trigger] r0.heap().dom().contains(c)
            ==> r1.heap().dom().contains(c) && r1.heap()[c] == r0.heap()[c]
    &&& forall |i: int| 0 <= i < r0.ids().len() ==> {
            let now = #[trigger] r1.ids()[i];
            if set(i) {
                !r0.heap().dom().contains(now) && r1.heap()[now] == r0.heap()[r0.ids()[i]]
            } else {
                now == r0.ids()[i]
            }
        }
}
pub open spec fn range_set(lo: int, hi: int) -> spec_fn(int) -> bool { |i: int| lo <= i < hi }
pub open spec fn listed(items: Seq<Upvalue>, k: int) -> spec_fn(int) -> bool {
    |i: int| exists |j: int| 0 <= j < k && (#[trigger] items[j]).in_stack && items[j].index == i
}
pub open spec fn released<R: Detach>(r0: R, r1: R, lo: int, hi: int) -> bool {
    moved(r0, r1, range_set(lo, hi))
}
pub open spec fn released_listed<R: Detach>(r0: R, r1: R, items: Seq<Upvalue>, k: int) -> bool {
    moved(r0, r1, listed(items, k))
}

// One detach extends the released set by that register.
proof fn extend<R: Detach>(r0: R, a: R, b: R, set: spec_fn(int) -> bool, more: spec_fn(int) -> bool, n: int)
    requires valid(r0), valid(a), moved(r0, a, set), 0 <= n < a.ids().len(), fresh(a, b, n),
        forall |i: int| #[trigger] more(i) == (set(i) || i == n),
    ensures valid(b), moved(r0, b, more),
{
    let c = choose |c: int| !a.heap().dom().contains(c) && b.ids() == a.ids().update(n, c)
        && b.heap() == #[trigger] a.heap().insert(c, a.heap()[a.ids()[n]]);
    assert(a.heap().dom().contains(a.ids()[n]));
    assert(a.ids()[n] == b.ids()[n] || a.heap()[a.ids()[n]] == b.heap()[b.ids()[n]]);
    assert forall |i: int| 0 <= i < r0.ids().len() implies ({
        let now = #[trigger] b.ids()[i];
        if more(i) {
            !r0.heap().dom().contains(now) && b.heap()[now] == r0.heap()[r0.ids()[i]]
        } else {
            now == r0.ids()[i]
        }
    }) by {
        let was = a.ids()[i];
        assert(a.heap().dom().contains(was));
        assert(r0.heap().dom().contains(r0.ids()[i]));
        assert(r0.heap().dom().contains(r0.ids()[n]));
        assert(more(i) == (set(i) || i == n));
    }
    assert forall |i: int| 0 <= i < b.ids().len() implies b.heap().dom().contains(#[trigger] b.ids()[i]) by {
        assert(a.heap().dom().contains(a.ids()[i]));
    }
    assert forall |i: int, j: int| 0 <= i < j < b.ids().len() implies b.ids()[i] != b.ids()[j] by {
        assert(a.heap().dom().contains(a.ids()[i]));
        assert(a.heap().dom().contains(a.ids()[j]));
    }
}
pub open spec fn fresh<R: Detach>(a: R, b: R, n: int) -> bool {
    exists |c: int| !a.heap().dom().contains(c) && b.ids() == a.ids().update(n, c)
        && b.heap() == #[trigger] a.heap().insert(c, a.heap()[a.ids()[n]])
}
proof fn lemma_released<R: Detach>(r0: R, a: R, b: R, from: int, i: int)
    requires valid(r0), valid(a), released(r0, a, from, i), from <= i, 0 <= i < a.ids().len(), fresh(a, b, i),
    ensures valid(b), released(r0, b, from, i + 1),
{
    extend(r0, a, b, range_set(from, i), range_set(from, i + 1), i);
}
proof fn lemma_listed<R: Detach>(r0: R, a: R, b: R, items: Seq<Upvalue>, k: int)
    requires valid(r0), valid(a), released_listed(r0, a, items, k), 0 <= k < items.len(),
        if items[k].in_stack { items[k].index < a.ids().len() && fresh(a, b, items[k].index as int) } else { b == a },
    ensures valid(b), released_listed(r0, b, items, k + 1),
{
    let set = listed(items, k);
    let more = listed(items, k + 1);
    assert forall |i: int| #[trigger] more(i) == (set(i) || (items[k].in_stack && i == items[k].index)) by {
        if more(i) {
            let j = choose |j: int| 0 <= j < k + 1 && (#[trigger] items[j]).in_stack && items[j].index == i;
            if j < k { assert(set(i)); }
        }
        if set(i) {
            let j = choose |j: int| 0 <= j < k && (#[trigger] items[j]).in_stack && items[j].index == i;
            assert(more(i));
        }
        if items[k].in_stack && i == items[k].index { assert(more(i)); }
    }
    if items[k].in_stack {
        extend(r0, a, b, set, more, items[k].index as int);
    } else {
        assert forall |i: int| 0 <= i < r0.ids().len() implies #[trigger] more(i) == set(i) by {}
    }
}

// A live register and a closure that captured it are one value: a write
// through either is seen by the other and by no second register.
proof fn alias<R: Detach>(r: R, i: int, v: int)
    requires valid(r), 0 <= i < r.ids().len(),
    ensures ({
        let after = r.heap().insert(r.ids()[i], v);
        &&& after[r.ids()[i]] == v
        &&& forall |k: int| 0 <= k < r.ids().len() && k != i
                ==> after[#[trigger] r.ids()[k]] == r.heap()[r.ids()[k]]
    }),
{
}

// After a release the registers read as before, and a closure's cell for a
// released register is separate from the whole frame: neither side sees the
// other's later writes. A register outside the set is still the same cell.
proof fn separated<R: Detach>(r0: R, r1: R, set: spec_fn(int) -> bool, i: int, k: int, v: int)
    requires valid(r0), valid(r1), moved(r0, r1, set), 0 <= i < r0.ids().len(), 0 <= k < r0.ids().len(),
    ensures
        r1.heap()[r1.ids()[k]] == r0.heap()[r0.ids()[k]],
        set(i) ==> {
            &&& r1.ids()[k] != r0.ids()[i]
            &&& r1.heap().insert(r1.ids()[k], v)[r0.ids()[i]] == r0.heap()[r0.ids()[i]]
            &&& r1.heap().insert(r0.ids()[i], v)[r1.ids()[k]] == r1.heap()[r1.ids()[k]]
        },
        !set(i) ==> r1.ids()[i] == r0.ids()[i],
{
    assert(r0.heap().dom().contains(r0.ids()[i]));
    assert(r0.heap().dom().contains(r0.ids()[k]));
    let now = r1.ids()[k];
    let other = r1.ids()[i];
}

// CLOSE A: no register from A up is a cell any earlier closure holds.
fn close<R: Detach>(r: &mut R, a: usize)
    requires valid(*old(r)),
    ensures valid(*final(r)), moved(*old(r), *final(r), range_set(a as int, width_of(*old(r)))),
        forall |i: int, k: int| a <= i < width_of(*old(r)) && 0 <= k < width_of(*old(r))
            ==> #[trigger] final(r).ids()[k] != #[trigger] old(r).ids()[i],
{
    detach_from(r, a);
    assert forall |i: int, k: int| a <= i < width_of(*old(r)) && 0 <= k < width_of(*old(r)) implies
        #[trigger] r.ids()[k] != #[trigger] old(r).ids()[i] by {
        assert((range_set(a as int, width_of(*old(r))))(i));
        separated(*old(r), *r, range_set(a as int, width_of(*old(r))), i, k, 0);
    }
}

// RETURN with closers, for one child prototype: no register keeps a cell
// that a closure over that child could have taken from this frame.
fn returning<R: Detach>(r: &mut R, items: &[Upvalue]) -> (out: Option<()>)
    requires valid(*old(r)),
    ensures valid(*final(r)),
        out is Some ==> moved(*old(r), *final(r), listed(items@, items@.len() as int)),
        out is Some ==> forall |j: int, k: int| 0 <= j < items@.len() && (#[trigger] items@[j]).in_stack
            && 0 <= k < width_of(*old(r))
            ==> #[trigger] final(r).ids()[k] != old(r).ids()[items@[j].index as int],
{
    let out = detach_listed(r, items);
    if out.is_some() {
        assert forall |j: int, k: int| 0 <= j < items@.len() && (#[trigger] items@[j]).in_stack
            && 0 <= k < width_of(*old(r)) implies
            #[trigger] r.ids()[k] != old(r).ids()[items@[j].index as int] by {
            let i = items@[j].index as int;
            assert((listed(items@, items@.len() as int))(i));
            separated(*old(r), *r, listed(items@, items@.len() as int), i, k, 0);
        }
    }
    out
}

// The runtime releases one child after another.
proof fn composed<R: Detach>(r0: R, r1: R, r2: R, s: spec_fn(int) -> bool, t: spec_fn(int) -> bool)
    requires valid(r0), valid(r1), moved(r0, r1, s), moved(r1, r2, t),
    ensures moved(r0, r2, |i: int| s(i) || t(i)),
{
    assert forall |i: int| 0 <= i < r0.ids().len() implies ({
        let now = #[trigger] r2.ids()[i];
        if s(i) || t(i) {
            !r0.heap().dom().contains(now) && r2.heap()[now] == r0.heap()[r0.ids()[i]]
        } else {
            now == r0.ids()[i]
        }
    }) by {
        let mid = r1.ids()[i];
        assert(r1.heap().dom().contains(mid));
        assert(r0.heap().dom().contains(r0.ids()[i]));
    }
}
}

fn main() {}
