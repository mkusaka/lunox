//! The C host reserves negative handles for static trampoline addresses.
//! A closure's entry and its mutable upvalue cell are separate identities.
use vstd::prelude::*;

verus! {
    fn native_handle(index: usize) -> (out: Option<i64>)
        ensures
            out.is_some() == (index < 256),
            out.is_some() ==> -256 <= out.unwrap() < 0,
            out.is_some() ==> -(out.unwrap() + 1) == index,
    {
        // START RUST
        if index < 256 {
            Some(-(index as i64 + 1))
        } else {
            None
        }
        // END RUST
    }

    // The Rust dispatcher uses !handle. C pointer_index uses -(handle+1).
    proof fn decode(handle: i64, callback: i64)
        requires -256 <= handle < 0, callback > 0,
        ensures
            handle != callback,
            0 <= !handle < 256,
            !handle == -(handle + 1),
    {
        assert(!handle == -(handle + 1)) by(bit_vector)
            requires -256 <= handle < 0;
    }

    // A cell is identified by its fresh function index. No sequence index
    // is reused during this history. A rebuilt alias owns a new cell.
    struct Capture {
        entry: i64,
        target: usize,
    }

    spec fn install(previous: Seq<Capture>, addresses: Seq<i64>, package: usize)
        -> Seq<Capture>
    {
        previous + Seq::new(addresses.len(), |i:int| Capture { entry: addresses[i], target: package })
    }

    proof fn reopen(previous: Seq<Capture>, addresses: Seq<i64>, a:usize, b:usize, offset:int)
        requires addresses.len()==5, 0<=offset<addresses.len(),
        ensures ({
            let new=install(install(previous,addresses,a),addresses,b);
            let first=previous.len()+offset;
            let second=first+5;
            &&& first!=second
            &&& new[first].entry==addresses[offset]
            &&& new[second].entry==addresses[offset]
            &&& new[first].target==a
            &&& new[second].target==b
            &&& forall |i:int| 0<=i<previous.len() ==> #[trigger] new[i]==previous[i]
        }),
    {
        let first=install(previous,addresses,a);
        let second=install(first,addresses,b);
        assert(first[previous.len()+offset]==second[previous.len()+offset]);
        assert forall |i:int| 0<=i<previous.len() implies #[trigger] second[i]==previous[i] by {
            assert(first[i]==previous[i]);
        }
    }

    spec fn redirect(cells: Seq<Capture>, index:int, target:usize) -> Seq<Capture>
        recommends 0<=index<cells.len(),
    {
        cells.update(index, Capture {entry:cells[index].entry, target})
    }

    proof fn clone_then_redirect(cells: Seq<Capture>, i:int, target:usize)
        requires 0<=i<cells.len(),
        ensures ({
            let last=cells.len() as int;
            let after=redirect(cells.push(cells[i]),i,target);
            &&& after.len()==cells.len()+1
            &&& after[i].entry==cells[i].entry
            &&& after[last].entry==cells[i].entry
            &&& after[i].target==target
            &&& after[last].target==cells[i].target
            &&& forall |j:int| 0<=j<cells.len() && i!=j ==> #[trigger] after[j]==cells[j]
        }),
    {
        let cloned=cells.push(cells[i]);
        let after=redirect(cloned,i,target);
        assert forall |j:int| 0<=j<cells.len() && i!=j implies #[trigger] after[j]==cells[j] by {
            assert(cloned[j]==cells[j]);
        }
    }
}
