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

    // Project the live cell table after the registry and cache lookups.
    // A truthy cache hit bypasses the package table completely.
    spec fn search_table(after: Seq<Capture>, caller:int, hit:bool) -> Option<usize>
        recommends 0<=caller<after.len(),
    {
        if hit {None} else {Some(after[caller].target)}
    }

    spec fn captured(cells: Seq<Capture>, package:usize) -> bool {
        exists |j:int| 0<=j<cells.len() && (#[trigger] cells[j]).target==package
    }

    // The cache metamethod can update the active cell or another one.
    // A clone with the same C entry still owns a distinct cell.
    proof fn cache_update(cells:Seq<Capture>, caller:int, changed:int,
                          target:usize, hit:bool)
        requires 0<=caller<cells.len(), 0<=changed<cells.len(),
        ensures ({
            let after=redirect(cells,changed,target);
            let selected=search_table(after,caller,hit);
            &&& selected.is_none()==hit
            &&& !hit ==> selected==Some(if caller==changed {target} else {cells[caller].target})
            &&& !hit ==> captured(after,selected.unwrap())
            &&& after[caller].entry==cells[caller].entry
        }),
    {
        let after=redirect(cells,changed,target);
        if !hit {
            let package=search_table(after,caller,hit).unwrap();
            assert(after[caller].target==package);
            assert(captured(after,package));
        }
    }

    // If the replaced value was unique, no capture keeps the old package
    // alive. Other roots and the timing of a collection are separate.
    proof fn last_capture(cells:Seq<Capture>, caller:int,target:usize)
        requires
            0<=caller<cells.len(), cells[caller].target!=target,
            forall |j:int| 0<=j<cells.len() && j!=caller ==>
                (#[trigger] cells[j]).target!=cells[caller].target,
        ensures
            !captured(redirect(cells,caller,target),cells[caller].target),
    {
        let after=redirect(cells,caller,target);
        assert forall |j:int| 0<=j<after.len() implies
            (#[trigger] after[j]).target!=cells[caller].target by {
            if j!=caller {assert(after[j]==cells[j]);}
        }
    }

    // A line iterator reads from the entry target. EOF cleanup instead
    // uses the current owner and auto-close flag after a stdio callback.
    spec fn cleanup(cells:Seq<Capture>, i:int, auto:bool, eof:bool) -> Option<usize>
        recommends 0<=i<cells.len(),
    {
        if auto && eof {Some(cells[i].target)} else {None}
    }

    proof fn iterator_update(cells:Seq<Capture>, i:int, target:usize,
                             auto:bool, eof:bool)
        requires 0<=i<cells.len(),
        ensures ({
            let closed=cleanup(redirect(cells,i,target),i,auto,eof);
            &&& closed.is_some()==(auto && eof)
            &&& closed.is_some() ==> closed.unwrap()==target
            &&& cells[i].target!=target ==> closed!=Some(cells[i].target)
        }),
    {}
}
