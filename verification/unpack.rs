//! Sparse table.unpack over a finite, stable, table-only __index chain.
//! Map absence denotes nil. Every present value, including false, has
//! an opaque integer identity. Slots in the output map are zero-based.
use vstd::prelude::*;

verus! {
    fn unpack_offset(start: i64, index: i64) -> (result: usize)
        requires start <= index, index - start < 999999,
        ensures result == index - start,
    {
        // START RUST
        start.abs_diff(index) as usize
        // END RUST
    }

    // Project interrupt_pending to the successive poll outcomes. Each
    // successful poll contributes one nil slot. A failed poll contributes
    // no slot and leaves all subsequent outcomes unobserved.
    fn poll_prefix(polls: &[bool], count: usize) -> (out: (usize, usize))
        requires count <= polls.len(),
        ensures
            out.1 <= count,
            forall |k:int| 0 <= k < out.1 ==> !(#[trigger] polls@[k]),
            out.1 == count ==> out.0 == count,
            out.1 < count ==> out.0 == out.1 + 1 && polls@[out.1 as int],
    {
        let mut written = 0usize;
        while written < count
            invariant
                written <= count <= polls.len(),
                forall |k:int| 0 <= k < written ==> !(#[trigger] polls@[k]),
            decreases count - written,
        {
            if polls[written] {
                return (written + 1, written);
            }
            written += 1;
        }
        (written, written)
    }

    fn admitted_offset(start:i64, end:i64, index:i64) -> (slot:usize)
        requires start <= index <= end, end - start < 999999,
        ensures slot < end - start + 1, start + slot == index,
    {
        unpack_offset(start,index)
    }

    spec fn get(t:IMap<int,int>, key:int) -> Option<int> {
        if t.dom().contains(key) { Some(t[key]) } else { None }
    }

    // Ordinary lookup tries the source table before its fallback.
    spec fn lookup(chain:Seq<IMap<int,int>>, key:int) -> Option<int>
        decreases chain.len()
    {
        if chain.len() == 0 { None }
        else if chain[0].dom().contains(key) { Some(chain[0][key]) }
        else { lookup(chain.drop_first(),key) }
    }

    // One range scan fills exactly those holes for which a raw hit exists.
    spec fn fill(out:IMap<int,int>, t:IMap<int,int>, start:int, end:int) -> IMap<int,int> {
        IMap::new(
            |i:int| out.dom().contains(i)
                || (0 <= i <= end-start && t.dom().contains(start+i)),
            |i:int| if out.dom().contains(i) { out[i] } else { t[start+i] },
        )
    }

    spec fn scatter(chain:Seq<IMap<int,int>>, out:IMap<int,int>, start:int, end:int) -> IMap<int,int>
        decreases chain.len()
    {
        if chain.len() == 0 { out }
        else { scatter(chain.drop_first(),fill(out,chain[0],start,end),start,end) }
    }

    proof fn precedence(chain:Seq<IMap<int,int>>, out:IMap<int,int>, start:int, end:int, i:int)
        ensures get(scatter(chain,out,start,end),i) ==
            if out.dom().contains(i) || i < 0 || i > end-start {
                get(out,i)
            } else {
                lookup(chain,start+i)
            },
        decreases chain.len()
    {
        if chain.len() != 0 {
            let next = fill(out,chain[0],start,end);
            precedence(chain.drop_first(),next,start,end,i);
        }
    }

    proof fn unpack_matches_lookup(chain:Seq<IMap<int,int>>, start:int, end:int, key:int)
        requires start <= key <= end,
        ensures get(scatter(chain,IMap::empty(),start,end),key-start) == lookup(chain,key),
    {
        precedence(chain,IMap::empty(),start,end,key-start);
    }
}
