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
