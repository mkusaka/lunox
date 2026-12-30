//! Frame arithmetic for fixed register ranges. Dynamic result lengths are
//! checked separately by the VM. Kani covers the production Rust predicates.
use vstd::prelude::*;

verus! {
    // Mirror the short-circuit test in validate::register_span. Subtraction
    // must be safe even when a malformed instruction supplies base > top.
    fn register_span(base: usize, len: usize, top: usize) -> (fits: bool)
        ensures fits == (base as int + len as int <= top as int),
    {
        // START RUST
        base <= top && len <= top - base
        // END RUST
    }

    fn range_member(base: usize, len: usize, top: usize, index: usize) -> (reg: usize)
        requires
            base as int + len as int <= top as int,
            index < len,
        ensures base <= reg < top, reg == base as int + index as int,
    {
        base + index
    }

    // A CALL with B,C nonzero reads its callee and B-1 arguments, then
    // overwrites the same base with C-1 results. C=1 writes no registers.
    proof fn fixed_call(a: int, b: int, c: int, top: int, i: int)
        requires
            0 <= a, 1 <= b, 1 <= c,
            a + b <= top, a + c - 1 <= top,
        ensures
            a < top,
            0 <= i < b - 1 ==> a < a + 1 + i < top,
            0 <= i < c - 1 ==> a <= a + i < top,
    {}

    // TFORCALL needs 3 control slots and at least one iterator result.
    // The following TFORLOOP can always access the first result.
    proof fn iterator_results(a: int, c: int, top: int, i: int)
        requires 0 <= a, c >= 1, a + 3 + c <= top,
        ensures
            a + 4 <= top,
            0 <= i < c ==> a + 3 <= a + 3 + i < top,
    {}
// Cell references are abstract immutable identities. The model excludes
// allocation failure and models Rc::ptr_eq by equality of these identities.
type Slot = u64;
struct Rc;
impl Rc {
    fn ptr_eq(a:&Slot,b:&Slot) -> (same:bool)
        ensures same==(*a==*b),
    {
        *a==*b
    }
}

// Slot ranges are opaque to this decision. The production loop reads
// only the dynamic thread, native protection depth, and detached bit.
struct Parked {
    thread: usize,
    depth: usize,
    detached: bool,
}

spec fn eligible(frame:Parked,thread:usize,depth:usize) -> bool {
    frame.thread==thread && frame.depth==depth && !frame.detached
}

    fn parked_suffix(frames: &[Parked], thread: usize, depth: usize) -> (first: usize)
        ensures
            first<=frames.len(),
            forall |j:int| first<=j<frames.len() ==> #[trigger] eligible(frames@[j],thread,depth),
            first>0 ==> !eligible(frames@[first-1],thread,depth),
    {
        // START RUST
        let mut n = frames.len();
        while n != 0
            invariant
                n<=frames.len(),
                forall |j:int| n<=j<frames.len() ==> #[trigger] eligible(frames@[j],thread,depth),
            decreases n,
        {
            let frame = &frames[n - 1];
            if frame.thread != thread || frame.depth != depth || frame.detached {
                return n;
            }
            n -= 1;
        }
        n
        // END RUST
    }

    fn slot_prefix(old: &[Slot], want: &[Slot]) -> (kept: usize)
        ensures
            kept<=old.len(), kept<=want.len(),
            old@.take(kept as int)==want@.take(kept as int),
            kept<old.len() && kept<want.len() ==> old@[kept as int]!=want@[kept as int],
    {
        // START RUST
        let mut n = 0;
        while n < old.len() && n < want.len() && Rc::ptr_eq(&old[n], &want[n])
            invariant
                n<=old.len(), n<=want.len(),
                forall |j:int| 0<=j<n ==> old@[j]==want@[j],
            decreases old.len()-n,
        {
            n += 1;
        }
        n
        // END RUST
    }

    fn root_slots(slots: &mut Vec<Slot>, base: usize, regs: &[Slot], captures: &[Slot]) -> (out: ())
        requires
            base<=old(slots).len(),
            base+regs.len()+captures.len()<=usize::MAX,
        ensures
            final(slots)@ =~= old(slots)@.take(base as int)+regs@+captures@,
    {
        let ghost original=slots@;
        // START RUST
        let old = &slots[base..];
        let fixed = slot_prefix(old, regs);
        let shared = if fixed == regs.len() {
            slot_prefix(&old[fixed..], captures)
        } else {
            0
        };
        assert(original.take(base+fixed+shared) =~= original.take(base as int)+regs@.take(fixed as int)+captures@.take(shared as int));
        slots.truncate(base + fixed + shared);
        slots.extend_from_slice(&regs[fixed..]);
        slots.extend_from_slice(&captures[shared..]);
        // END RUST
    }
}

mod active {
use super::*;
verus! {
pub(super) struct Roots {
    pub(super) slots: Vec<Slot>,
    pub(super) extras: Vec<u64>,
    pub(super) objects: Vec<u64>,
    pub(super) host_stacks: Vec<usize>,
}

#[derive(Clone, Copy)]
pub(super) struct Mark {
    pub(super) slots: usize,
    pub(super) extras: usize,
    pub(super) objects: usize,
    pub(super) host_stacks: usize,
}

pub(super) open spec fn clip(n:nat,b:usize) -> int {
    if n<=b { n as int } else { b as int }
}

pub(super) open spec fn limit(n:nat,prev:Option<Mark>) -> int {
    match prev {
        None => n as int,
        Some(b) => clip(n,b.slots),
    }
}

impl Roots {
    pub(super) fn frame(
        &mut self,
        previous: Option<Mark>,
        regs: &[Slot],
        captures: &[Slot],
    ) -> (out: Mark)
        requires limit(old(self).slots@.len(),previous)+regs.len()+captures.len()<=usize::MAX,
        ensures
            out.slots==limit(old(self).slots@.len(),previous),
            out.extras==(match previous {
                None => old(self).extras@.len() as int,
                Some(b) => clip(old(self).extras@.len(),b.extras),
            }),
            out.objects==(match previous {
                None => old(self).objects@.len() as int,
                Some(b) => clip(old(self).objects@.len(),b.objects),
            }),
            out.host_stacks==(match previous {
                None => old(self).host_stacks@.len() as int,
                Some(b) => clip(old(self).host_stacks@.len(),b.host_stacks),
            }),
            final(self).host_stacks@==old(self).host_stacks@.take(out.host_stacks as int),
            final(self).slots@==old(self).slots@.take(out.slots as int)+regs@+captures@,
            final(self).extras@==old(self).extras@.take(out.extras as int),
            final(self).objects@==old(self).objects@.take(out.objects as int),
    {
        // START RUST
        let mut base = self.mark();
        if let Some(mark) = previous {
            self.extras.truncate(mark.extras);
            self.objects.truncate(mark.objects);
            self.host_stacks.truncate(mark.host_stacks);
            base = self.mark();
            base.slots = base.slots.min(mark.slots);
        }
        root_slots(&mut self.slots, base.slots, regs, captures);
        base
        // END RUST
    }

    pub(super) fn mark(&self) -> (out: Mark)
        ensures out.slots==self.slots@.len(), out.extras==self.extras@.len(),
            out.objects==self.objects@.len(), out.host_stacks==self.host_stacks@.len(),
    {
        // START RUST
        Mark {
            slots: self.slots.len(),
            extras: self.extras.len(),
            objects: self.objects.len(),
            host_stacks: self.host_stacks.len(),
        }
        // END RUST
    }

    pub(super) fn restore(&mut self, mark: Mark) -> (out: ())
        ensures
            final(self).slots@==old(self).slots@.take(clip(old(self).slots@.len(),mark.slots)),
            final(self).extras@==old(self).extras@.take(clip(old(self).extras@.len(),mark.extras)),
            final(self).objects@==old(self).objects@.take(clip(old(self).objects@.len(),mark.objects)),
            final(self).host_stacks@==old(self).host_stacks@.take(clip(old(self).host_stacks@.len(),mark.host_stacks)),
    {
        // START RUST
        self.slots.truncate(mark.slots);
        self.extras.truncate(mark.extras);
        self.objects.truncate(mark.objects);
        self.host_stacks.truncate(mark.host_stacks);
        // END RUST
    }
}

// A child installs a fresh frame, then replaces it via the returned
// boundary. Neither pass may reorder caller identities even if the
// replacement window has a different size or aliases the caller.
fn replace_and_return(roots:&mut Roots,a:&[Slot],b:&[Slot],c:&[Slot],d:&[Slot])
    requires
        old(roots).slots@.len()+a.len()+b.len()<=usize::MAX,
        old(roots).slots@.len()+c.len()+d.len()<=usize::MAX,
    ensures
        final(roots).slots@==old(roots).slots@,
        final(roots).extras@==old(roots).extras@,
        final(roots).objects@==old(roots).objects@,
{
    let ghost caller=roots.slots@;
    let ghost extra=roots.extras@;
    let ghost objects=roots.objects@;
    let start=roots.frame(None,a,b);
    assert(caller.take(caller.len() as int) =~= caller);
    assert(extra.take(extra.len() as int) =~= extra);
    assert(objects.take(objects.len() as int) =~= objects);
    assert(roots.slots@.take(start.slots as int) =~= caller);
    let again=roots.frame(Some(start),c,d);
    assert(roots.slots@ =~= caller+c@+d@);
    assert(roots.slots@.take(start.slots as int) =~= caller);
    roots.restore(again);
}

// Register the marker identities above the caller's roots. A child may
// replace its own complete register bank before returning. The parked
// interval and the roots below it must still be exactly recoverable.
fn parked_caller(roots:&mut Roots,markers:&[Slot],a:&[Slot],b:&[Slot],c:&[Slot],d:&[Slot])
    requires
        old(roots).slots.len()+markers.len()+a.len()+b.len()<=usize::MAX,
        old(roots).slots.len()+markers.len()+c.len()+d.len()<=usize::MAX,
    ensures
        final(roots).slots@==old(roots).slots@+markers@,
        final(roots).slots@.subrange(old(roots).slots.len() as int,final(roots).slots.len() as int)==markers@,
        final(roots).extras@==old(roots).extras@,
        final(roots).objects@==old(roots).objects@,
{
    let ghost caller=roots.slots@;
    roots.slots.extend_from_slice(markers);
    replace_and_return(roots,a,b,c,d);
    assert(roots.slots@.subrange(caller.len() as int,roots.slots.len() as int) =~= markers@);
}

}
}

#[path = "fragments/handler_roots.rs"]
mod handler_roots;

#[path = "fragments/table_roots.rs"]
mod table_roots;

// Each row projects one intact parked interval. A repeated cell identity
// denotes an alias. A copied row records values in independent fresh cells.
// The later store is unrestricted, including writes to those aliases.
verus! {
spec fn read_cells(cells:Seq<Slot>,store:spec_fn(Slot)->int) -> Seq<int> {
    Seq::new(cells.len(),|i:int| store(cells[i]))
}

// Descend from the youngest frame, copying exactly the rows above first.
spec fn freeze(before:Seq<Option<Seq<int>>>,cells:Seq<Seq<Slot>>,
               store:spec_fn(Slot)->int,first:int) -> Seq<Option<Seq<int>>>
    decreases before.len()-first
{
    if first>=before.len() {before}
    else {
        freeze(before,cells,store,first+1).update(first,Some(read_cells(cells[first],store)))
    }
}

proof fn freeze_one(before:Seq<Option<Seq<int>>>,cells:Seq<Seq<Slot>>,
                    store:spec_fn(Slot)->int,first:int,i:int)
    requires before.len()==cells.len(),0<=first<=before.len(),0<=i<before.len(),
    ensures
        freeze(before,cells,store,first).len()==before.len(),
        freeze(before,cells,store,first)[i]==if i<first {before[i]}
            else {Some(read_cells(cells[i],store))},
    decreases before.len()-first
{
    if first<before.len() {freeze_one(before,cells,store,first+1,i);}
}

// The pop restores only a detached prefix on failure. Statement execution
// may have appended additional close targets to the same scope.
spec fn restore_row(row:Option<Seq<int>>,targets:Seq<int>,failed:bool) -> Seq<int> {
    match row {
        Some(saved) if failed && saved.len()<=targets.len() =>
            saved+targets.skip(saved.len() as int),
        _ => targets,
    }
}

fn restore_parked(frames:&[Parked],thread:usize,depth:usize,failed:bool,
                  Ghost(before):Ghost<Seq<Option<Seq<int>>>>,
                  Ghost(cells):Ghost<Seq<Seq<Slot>>>,
                  Ghost(store):Ghost<spec_fn(Slot)->int>,
                  Ghost(later):Ghost<spec_fn(Slot)->int>,
                  Ghost(targets):Ghost<Seq<Slot>>,Ghost(i):Ghost<int>,Ghost(j):Ghost<int>)
    -> (first:usize)
    requires
        before.len()==frames.len(),cells.len()==frames.len(),
        0<=i<frames.len(),0<=j<targets.len(),
    ensures
        first<=frames.len(),
        first>0 ==> !eligible(frames@[first-1],thread,depth),
        i>=first ==> eligible(frames@[i],thread,depth),
        ({
            let rows=freeze(before,cells,store,first as int);
            let live=read_cells(targets,later);
            let restored=restore_row(rows[i],live,failed);
            &&& rows.len()==before.len()
            &&& i<first ==> rows[i]==before[i]
            &&& restored.len()==targets.len()
            &&& !failed ==> restored==live
            &&& i>=first ==> restored[j]==if failed && cells[i].len()<=targets.len()
                                              && j<cells[i].len() {
                    store(cells[i][j])
                } else {later(targets[j])}
        }),
{
    let first=parked_suffix(frames,thread,depth);
    proof {
        freeze_one(before,cells,store,first as int,i);
        let rows=freeze(before,cells,store,first as int);
        let live=read_cells(targets,later);
        assert(live[j]==later(targets[j]));
        if let Some(saved)=rows[i] {
            if failed && saved.len()<=targets.len() {
                let restored=saved+live.skip(saved.len() as int);
                if j<saved.len() {assert(restored[j]==saved[j]);}
                else {assert(restored[j]==live[j]);}
            }
        }
    }
    first
}
}
