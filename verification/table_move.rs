//! Lua table.move uses inclusive signed integer endpoints. The valid
//! interval can contain holes and can overlap its own destination.
use vstd::prelude::*;

verus! {
    fn move_count(first: i64, last: i64, target: i64) -> (out: std::result::Result<i64, u8>)
        ensures out==if last<first {
            Ok(0)
        } else if last-first+1>i64::MAX {
            Err(3)
        } else if target as int+(last-first)>i64::MAX {
            Err(4)
        } else { Ok((last-first+1) as i64) },
    {
        // START RUST
        if last < first {
            return Ok(0);
        }
        if first <= 0 && last >= i64::MAX + first {
            return Err(3);
        }
        let count = last - first + 1;
        if target > i64::MAX - count + 1 {
            return Err(4);
        }
        Ok(count)
        // END RUST
    }

    spec fn unsigned(x:int) -> int { if x<0 { x+0x1_0000_0000_0000_0000 } else { x } }

    proof fn casts(value:i64)
        ensures (value as u64) as int == unsigned(value as int),
    {
        if value<0 {
            assert((value as u64)==u64::MAX - ((-1i64-value) as u64)) by(bit_vector)
                requires value<0;
        }
    }

    fn sequence_position(pos: i64, end: i64, insert: bool) -> (out: bool)
        ensures
            out==if insert { unsigned(pos-1)<unsigned(end as int) }
                else { pos==end || unsigned(pos-1)<=unsigned(end as int) },
            end>=0 && insert ==> (out==(1<=pos<=end)),
            end>=0 && !insert ==> (out==(pos==end || 1<=pos<=end+1 || (end==i64::MAX && pos==i64::MIN))),
    {
        proof { casts(pos); casts(end); }
        // START RUST
        let offset = (pos as u64).wrapping_sub(1);
        if insert {
            offset < end as u64
        } else {
            pos == end || offset <= end as u64
        }
        // END RUST
    }

    spec fn index(n:int,i:int,backward:bool) -> int {
        if backward { n-1-i } else { i }
    }

    // Reads and writes in either direction stay inside the two ranges.
    // For an overlapping self-copy an earlier destination cannot
    // overwrite a later source, including a nil source slot.
    proof fn overlap(first:i64,last:i64,target:i64,i:int,j:int)
        requires
            first<=last,last-first+1<=i64::MAX,
            target as int+(last-first)<=i64::MAX,
            0<=i<j<=last-first,
        ensures ({
            let backward=first<target<=last;
            let n=last-first+1;
            let earlier=index(n,i,backward);
            let later=index(n,j,backward);
            first<=first+later<=last &&
            target<=target+earlier<=i64::MAX &&
            target+earlier!=first+later
        }),
    {}

    // A sparse sequence maps an integer to a payload identity or nil.
    // The reverse loop visits a suffix, the forward loop a prefix.
    type Array = spec_fn(int) -> Option<int>;

    spec fn visited(first:int,target:int,n:int,k:int,q:int) -> bool {
        if first < target < first+n { target+n-k<=q<target+n }
        else { target<=q<target+k }
    }

    spec fn after(a:Array,first:int,target:int,n:int,k:nat) -> Array
        decreases k,
    {
        if k==0 { a } else {
            let old=after(a,first,target,n,(k-1) as nat);
            let i=index(n,k-1,first<target<first+n);
            |q:int| if q==target+i { old(first+i) } else { old(q) }
        }
    }

    // Even when the two intervals overlap, the scalar loop is
    // observationally a snapshot for a raw table with no callbacks.
    proof fn prefix(a:Array,first:int,target:int,n:int,k:nat,q:int)
        requires k<=n,
        ensures after(a,first,target,n,k)(q)==if visited(first,target,n,k as int,q) {
            a(first+(q-target))
        } else { a(q) },
        decreases k,
    {
        if k>0 {
            let i=index(n,k-1,first<target<first+n);
            prefix(a,first,target,n,(k-1) as nat,q);
            prefix(a,first,target,n,(k-1) as nat,first+i);
            assert(!visited(first,target,n,k-1,first+i));
            assert(visited(first,target,n,k as int,q) ==
                (visited(first,target,n,k-1,q) || q==target+i));
        }
    }

    // The sparse implementation removes the destination interval, then
    // inserts only non-nil entries from the original source snapshot.
    spec fn sparse(a:Array,first:int,target:int,n:int,q:int) -> Option<int> {
        let in_range=target<=q<target+n;
        let cleared=if in_range { None } else { a(q) };
        let entry=a(first+(q-target));
        if in_range && entry.is_some() { entry } else { cleared }
    }

    proof fn same_lookup(a:Array,first:int,target:int,n:nat,q:int)
        ensures after(a,first,target,n as int,n)(q)==sparse(a,first,target,n as int,q),
    {
        prefix(a,first,target,n as int,n,q);
    }

    fn gap_edges(start: i64, end: i64) -> (out: [Option<i64>; 2])
        requires 0<=start<=end,
        ensures
            out[0]==if start<end { Some(start) } else { None },
            out[1]==if start+1<end { Some((end-1) as i64) } else { None },
    {
        // START RUST
        if start == end {
            [None, None]
        } else if start + 1 == end {
            [Some(start), None]
        } else {
            [Some(start), Some(end - 1)]
        }
        // END RUST
    }

    // During an absent-to-absent run the array capacity is constant.
    // If a store would miss the array, at least one endpoint misses it.
    proof fn gap_placement(n:int,k:int,l:int,r:int,t:int,c:int,reverse:bool)
        requires
            0<=l<=k<r<=n, c>=0,
            1<=t+index(n,l,reverse)<=c,
            1<=t+index(n,r-1,reverse)<=c,
        ensures
            1<=t+index(n,k,reverse)<=c,
            index(n,index(n,k,reverse),reverse)==k,
    {}

    // The runtime visits both the source and destination key sets.
    // A step missing from both sets is a no-op even for a self-copy.
    proof fn skip_nil(a:Array,f:int,t:int,n:nat,k:nat,q:int)
        requires
            k<n,
            ({
                let i=index(n as int,k as int,f<t<f+n);
                a(f+i).is_none() && a(t+i).is_none()
            }),
        ensures after(a,f,t,n as int,k)(q)==after(a,f,t,n as int,k+1)(q),
    {
        let i=index(n as int,k as int,f<t<f+n);
        prefix(a,f,t,n as int,k,q);
        prefix(a,f,t,n as int,k+1,q);
        assert(visited(f,t,n as int,k as int+1,q)==
            (visited(f,t,n as int,k as int,q) || q==t+i));
    }
}
