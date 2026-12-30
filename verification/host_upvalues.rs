//! C light userdata arrive as negative signed handles, converted to
//! u64 by host_api. Upvalue IDs use the disjoint positive range.
//! The C client's address catalog and its lifetime are outside the model.
use vstd::prelude::*;

verus! {
    fn next_upvalue(current: u64) -> (result: Option<u64>)
        ensures
            result.is_none() == (current >= i64::MAX as u64),
            result.is_some() ==> current < result.unwrap() <= i64::MAX
                && result.unwrap() == current + 1,
    {
        // START RUST
        if current < i64::MAX as u64 {
            Some(current + 1)
        } else {
            None
        }
        // END RUST
    }

    proof fn disjoint(id: u64, address: i64)
        requires 1 <= id <= i64::MAX, address < 0,
        ensures
            id != address as u64,
            (id as i64) > 0,
            ((id as i64) as u64) == id,
            ((address as u64) as i64) == address,
    {
        assert((address as u64) > (i64::MAX as u64)) by(bit_vector)
            requires address < 0;
        assert(((address as u64) as i64) == address) by(bit_vector);
    }

    // Two-way translation even at the largest representable C index.
    proof fn ordinary(index: int)
        requires 0 <= index < i64::MAX,
        ensures i64::MIN < -(index+1) < 0, -(-(index+1)+1) == index,
    {}
}

verus! {
// Entries use a stable cell identity in place of Weak::ptr_eq. Liveness
// is sampled during retain. Tokens are never reused after a cell dies.
type Entry=(usize,u64);

spec fn catalog(entries:Seq<Entry>,next:u64,count:nat) -> bool {
    &&& next<=i64::MAX
    &&& forall |i:int| 0<=i<entries.len() ==> (
        (#[trigger] entries[i]).0<count && 0<entries[i].1<=next)
    &&& forall |i:int,j:int| 0<=i<j<entries.len() ==> (
        (#[trigger] entries[i]).0!=(#[trigger] entries[j]).0 && entries[i].1!=entries[j].1)
}

spec fn present(entries:Seq<Entry>,key:usize) -> bool {
    exists |i:int| 0<=i<entries.len() && (#[trigger] entries[i]).0==key
}

spec fn retained(entries:Seq<Entry>,live:Seq<bool>,n:nat) -> Seq<Entry>
    decreases n,
{
    if n==0 {Seq::empty()}
    else {
        let previous=retained(entries,live,(n-1) as nat);
        let item=entries[n-1];
        if live[item.0 as int] {previous.push(item)} else {previous}
    }
}

proof fn pushed<T>(xs:Seq<T>,x:T,y:T)
    ensures xs.push(x).contains(y)==(xs.contains(y)||x==y),
{
    if xs.contains(y) {
        let i=choose |i:int| 0<=i<xs.len() && xs[i]==y;
        assert(xs.push(x)[i]==y);
    } else if x==y {
        assert(xs.push(x)[xs.len() as int]==y);
    } else if xs.push(x).contains(y) {
        let i=choose |i:int| 0<=i<xs.push(x).len() && xs.push(x)[i]==y;
        assert(i<xs.len());
        assert(xs[i]==y);
    }
}

proof fn extend(entries:Seq<Entry>,next:u64,count:nat,item:Entry)
    requires
        catalog(entries,next,count),item.0<count,0<item.1<=next,
        forall |i:int| 0<=i<entries.len() ==>
            (#[trigger] entries[i]).0!=item.0 && entries[i].1!=item.1,
    ensures catalog(entries.push(item),next,count),
{
    let all=entries.push(item);
    assert forall |i:int,j:int| 0<=i<j<all.len() implies (
        (#[trigger] all[i]).0!=(#[trigger] all[j]).0 && all[i].1!=all[j].1) by {
        assert(all[i]==entries[i]);
        if j<entries.len() {assert(all[j]==entries[j]);}
    }
}

// Stable filtering of expired weak references. A live entry keeps its
// exact ID and every retained entry comes from the original prefix.
fn retain(entries:&[Entry],next:u64,live:&[bool]) -> (out:Vec<Entry>)
    requires catalog(entries@,next,live@.len()),
    ensures
        out@==retained(entries@,live@,entries@.len()),
        out.len()<=entries.len(),
        catalog(out@,next,live@.len()),
        forall |e:Entry| #[trigger] out@.contains(e)
            ==(entries@.contains(e) && live@[e.0 as int]),
{
    let mut kept:Vec<Entry>=Vec::new();
    let mut i=0;
    while i<entries.len()
        invariant
            i<=entries.len(),kept.len()<=i,
            catalog(entries@,next,live@.len()),
            kept@==retained(entries@,live@,i as nat),
            catalog(kept@,next,live@.len()),
            forall |e:Entry| #[trigger] kept@.contains(e)
                ==(entries@.take(i as int).contains(e) && live@[e.0 as int]),
        decreases entries.len()-i,
    {
        let item=entries[i];
        let ghost previous=kept@;
        let ghost prefix=entries@.take(i as int);
        if live[item.0] {
            proof {
                assert forall |j:int| 0<=j<kept.len() implies (
                    (#[trigger] kept@[j]).0!=item.0 && kept@[j].1!=item.1) by {
                    assert(kept@.contains(kept@[j]));
                    assert(prefix.contains(kept@[j]));
                    let k=choose |k:int| 0<=k<prefix.len() && prefix[k]==kept@[j];
                    assert(entries@[k]==kept@[j]);
                }
                extend(kept@,next,live@.len(),item);
            }
            kept.push(item);
        }
        assert(entries@.take(i+1) =~= prefix.push(item));
        assert forall |e:Entry| #[trigger] kept@.contains(e)
            ==(entries@.take(i+1).contains(e) && live@[e.0 as int]) by {
            pushed(prefix,item,e);
            if live@[item.0 as int] {
                pushed(previous,item,e);
            }
        }
        i+=1;
    }
    assert(entries@.take(entries.len() as int) =~= entries@);
    kept
}
}

verus! {
fn find(entries:&[Entry],key:usize) -> (out:Option<u64>)
    ensures
        out.is_some()==present(entries@,key),
        out.is_some() ==> entries@.contains((key,out.unwrap())),
{
    let mut i=0;
    while i<entries.len()
        invariant
            i<=entries.len(),
            forall |k:int| 0<=k<i ==> (#[trigger] entries@[k]).0!=key,
        decreases entries.len()-i,
    {
        if entries[i].0==key {
            assert(entries@[i as int]==(key,entries@[i as int].1));
            return Some(entries[i].1);
        }
        i+=1;
    }
    None
}

// A repeated live cell reuses its previous identity, even at exhaustion.
// A newly observed cell gets a token beyond every previously issued one.
fn get(entries:&[Entry],next:u64,live:&[bool],key:usize)
    -> (out:(Vec<Entry>,u64,Option<u64>))
    requires
        catalog(entries@,next,live@.len()),
        key<live.len(),live@[key as int],
        entries.len()<usize::MAX,
    ensures ({
        let (all,n,result)=out;
        let kept=retained(entries@,live@,entries@.len());
        &&& catalog(all@,n,live@.len())
        &&& next<=n
        &&& result.is_some() ==> all@.contains((key,result.unwrap()))
        &&& result.is_none()==(!present(entries@,key) && next==i64::MAX)
        &&& if present(entries@,key) {
            n==next && all@==kept && result.is_some() && entries@.contains((key,result.unwrap()))
        } else if next<i64::MAX {
            n==next+1 && result==Some(n) && all@==kept.push((key,n))
        } else {
            n==next && all@==kept
        }
    }),
{
    let mut kept=retain(entries,next,live);
    let found=find(&kept,key);
    proof {
        if present(entries@,key) {
            let j=choose |j:int| 0<=j<entries.len() && entries@[j].0==key;
            assert(entries@.contains(entries@[j]));
            assert(kept@.contains(entries@[j]));
            let k=choose |k:int| 0<=k<kept.len() && kept@[k]==entries@[j];
            assert(kept@[k].0==key);
        }
    }
    if let Some(id)=found {
        assert(entries@.contains((key,id)));
        let ghost j=choose |j:int| 0<=j<entries.len() && entries@[j]==(key,id);
        assert(entries@[j].0==key);
        return (kept,next,Some(id));
    }
    let Some(id)=next_upvalue(next) else {return (kept,next,None);};
    proof {
        assert(catalog(kept@,id,live@.len()));
        assert forall |j:int| 0<=j<kept.len() implies
            (#[trigger] kept@[j]).0!=key && kept@[j].1!=id by {
            assert(kept@[j].1<=next);
        }
        extend(kept@,id,live@.len(),(key,id));
        pushed(kept@,(key,id),(key,id));
    }
    kept.push((key,id));
    (kept,id,Some(id))
}
}
