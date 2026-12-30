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

    // The lookup specification clears the destination interval, then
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

    // The callback-free copy starts after any equality handler. Distinct
    // tables can be copied in either order. A self-copy must use the
    // overlap-safe order. The schedule admits extra cache probes or even
    // the full scalar traversal in addition to every nonempty step.
    struct Plan {
        src:Array, dst:Array, first:int, target:int, count:nat,
        alias:bool, reverse:bool, keep:spec_fn(int)->bool,
    }

    spec fn offset_at(m:Plan,k:int) -> int {
        index(m.count as int,k,m.reverse)
    }

    spec fn required_step(m:Plan,k:int) -> bool {
        let i=offset_at(m,k);
        (m.src)(m.first+i).is_some() || (m.dst)(m.target+i).is_some()
    }

    spec fn complete(m:Plan) -> bool {
        (m.alias ==> m.src==m.dst && m.reverse==(m.first<m.target<m.first+m.count)) &&
        (forall|k:int| 0<=k<m.count && #[trigger] required_step(m,k) ==> (m.keep)(k))
    }

    spec fn covered(m:Plan,k:int,q:int) -> bool {
        if m.reverse { m.target+m.count-k<=q<m.target+m.count }
        else { m.target<=q<m.target+k }
    }

    spec fn execute(m:Plan,k:nat) -> Array
        decreases k,
    {
        if k==0 { m.dst } else {
            let old=execute(m,(k-1) as nat);
            let i=offset_at(m,k-1);
            let read=if m.alias { old(m.first+i) } else { (m.src)(m.first+i) };
            |q:int| if (m.keep)(k-1) && q==m.target+i { read } else { old(q) }
        }
    }

    proof fn scheduled_prefix(m:Plan,k:nat,q:int)
        requires complete(m),k<=m.count,
        ensures execute(m,k)(q)==if covered(m,k as int,q) {
            (m.src)(m.first+(q-m.target))
        } else { (m.dst)(q) },
        decreases k,
    {
        if k>0 {
            let i=offset_at(m,k-1);
            scheduled_prefix(m,(k-1) as nat,q);
            assert(covered(m,k as int,q)==(covered(m,k-1,q) || q==m.target+i));
            assert(!covered(m,k-1,m.target+i));
            if m.alias {
                assert(!covered(m,k-1,m.first+i));
                scheduled_prefix(m,(k-1) as nat,m.first+i);
            }
            if !(m.keep)(k-1) {
                assert(!required_step(m,k-1));
                assert((m.src)(m.first+i).is_none() && (m.dst)(m.target+i).is_none());
            }
        }
    }

    proof fn scheduled_result(m:Plan,q:int)
        requires complete(m),
        ensures
            execute(m,m.count)(q)==if m.target<=q<m.target+m.count {
                (m.src)(m.first+(q-m.target))
            } else { (m.dst)(q) },
            m.alias ==> execute(m,m.count)(q)==
                after(m.src,m.first,m.target,m.count as int,m.count)(q),
    {
        scheduled_prefix(m,m.count,q);
        if m.alias {
            prefix(m.src,m.first,m.target,m.count as int,m.count,q);
        }
    }

    // Each sorted, deduplicated step contributes up to two visits from
    // the preceding gap followed by the step itself. The count sentinel
    // handles a trailing gap but is never copied.
    spec fn ordered(s:Seq<int>,n:int) -> bool {
        (forall|j:int| 0<=j<s.len() ==> 0<=(#[trigger] s[j])<n) &&
        (forall|i:int,j:int| 0<=i<j<s.len() ==> (#[trigger] s[i])<(#[trigger] s[j]))
    }

    spec fn event(s:Seq<int>,n:int,j:int,phase:int) -> Option<int> {
        let start=if j==0 { 0 } else { s[j-1]+1 };
        let end=if j==s.len() { n } else { s[j] };
        if phase==0 && start<end { Some(start) }
        else if phase==1 && start+1<end { Some(end-1) }
        else if phase==2 && end<n { Some(end) }
        else { None }
    }

    proof fn chronological(s:Seq<int>,n:int,i:int,j:int,p:int,r:int,x:int,y:int)
        requires
            ordered(s,n),0<=i<=j<=s.len(),i<j || p<r,
            event(s,n,i,p)==Some(x),event(s,n,j,r)==Some(y),
        ensures 0<=x<y<n,
    {
        if i<j {
            assert(x<=s[i]);
            assert(s[i]<=s[j-1]);
            assert(s[j-1]<y);
        }
    }

    spec fn scheduled(m:Plan,s:Seq<int>) -> Plan {
        Plan {
            keep:|k:int| exists|j:int,p:int| 0<=j<=s.len() &&
                #[trigger] event(s,m.count as int,j,p)==Some(k),
            ..m
        }
    }

    proof fn from_sorted_union(m:Plan,s:Seq<int>,q:int)
        requires
            ordered(s,m.count as int),
            m.alias ==> m.src==m.dst && m.reverse==(m.first<m.target<m.first+m.count),
            forall|k:int| 0<=k<m.count && #[trigger] required_step(m,k) ==> s.contains(k),
        ensures
            execute(scheduled(m,s),m.count)(q)==if m.target<=q<m.target+m.count {
                (m.src)(m.first+(q-m.target))
            } else { (m.dst)(q) },
    {
        let p=scheduled(m,s);
        assert forall|k:int| 0<=k<m.count && #[trigger] required_step(p,k) implies (p.keep)(k) by {
            assert(required_step(m,k));
            let j=choose|j:int| 0<=j<s.len() && (#[trigger] s[j])==k;
            assert(event(s,m.count as int,j,2)==Some(k));
        }
        assert(complete(p));
        scheduled_result(p,q);
    }
}
