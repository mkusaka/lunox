//! Refinement of a compressed, hole-free array storing t[i] = i.
//! Capacity is the number of reserved slots and stays fixed for one run.
use vstd::prelude::*;

verus! {
mod growth {
    use vstd::prelude::*;

    pub(super) fn slot_key(i: usize) -> (key: i64)
        requires i < i64::MAX,
        ensures key == i+1,
    {
        // START RUST
        i as i64 + 1
        // END RUST
    }

    pub(super) fn array_offset(key: i64) -> (out: Option<usize>)
        ensures
            out.is_some() <==> 1 <= key <= usize::MAX,
            out.is_some() ==> out.unwrap()+1 == key,
    {
        // START RUST
        usize::try_from(key).ok()?.checked_sub(1)
        // END RUST
    }
}

    fn dense_run(index: i64, count: usize, len: usize, capacity: usize) -> (out: Option<(usize, i64)>)
        requires len <= capacity < i64::MAX,
        ensures
            out.is_some() <==> index == len+1 && count > 0 && len < capacity,
            match out {
                None => true,
                Some((n,end)) => 0 < n <= count && n+len <= capacity
                    && (n == count || n+len == capacity) && end == index+n,
            },
    {
        // START RUST
        let n = count.min(capacity - len);
        if n > 0 && growth::array_offset(index) == Some(len) {
            Some((n, index + n as i64))
        } else {
            None
        }
        // END RUST
    }

spec fn expanded(n:nat) -> Seq<i64> {
    Seq::new(n, |i:int| (i+1) as i64)
}

spec fn writes(start:i64,n:nat) -> Seq<i64> {
    Seq::new(n, |i:int| (start+i) as i64)
}

// Appending a run to the count yields exactly the same array as
// appending each value individually, up to the first growth boundary.
fn append(len:&mut usize, capacity:usize, index:i64, count:usize) -> (out:Option<(usize,i64)>)
    requires *old(len) <= capacity < i64::MAX,
    ensures
        *final(len) <= capacity,
        out.is_some() <==> index == *old(len)+1 && count > 0 && *old(len) < capacity,
        match out {
            None => *final(len) == *old(len),
            Some((n,end)) => {
                &&& 0 < n <= count
                &&& *final(len) == *old(len)+n
                &&& (n == count || *final(len) == capacity)
                &&& end == *final(len)+1
                &&& expanded(*final(len) as nat) == expanded(*old(len) as nat) + writes(index,n as nat)
            },
        },
{
    let (n,end) = dense_run(index,count,*len,capacity)?;
    *len += n;
    assert(expanded(*len as nat) =~= expanded(*old(len) as nat) + writes(index,n as nat));
    Some((n,end))
}

fn materialize(n:usize) -> (slots:Vec<i64>)
    requires n < i64::MAX,
    ensures slots@ == expanded(n as nat),
{
    let mut slots = Vec::new();
    while slots.len() < n
        invariant
            slots.len() <= n, n < i64::MAX,
            forall |i:int| 0 <= i < slots.len() ==> #[trigger] slots@[i] == i+1,
        decreases n-slots.len(),
    {
        slots.push(growth::slot_key(slots.len()));
    }
    assert(slots@ =~= expanded(n as nat));
    slots
}

// Membership, reads and iteration operate on integer keys only.
// Other key kinds are rejected by the runtime offset classifier.
fn contains(len:usize,key:i64) -> (yes:bool)
    requires len < i64::MAX,
    ensures yes <==> 1 <= key <= expanded(len as nat).len(),
{
    match growth::array_offset(key) { Some(i) => i < len, None => false }
}

fn get(len:usize,key:i64) -> (v:Option<i64>)
    requires len < i64::MAX,
    ensures v == if 1 <= key <= len {
        Some(expanded(len as nat)[key-1])
    } else { None },
{
    if contains(len,key) { Some(key) } else { None }
}

fn next(len:usize, key:Option<i64>) -> (out:Result<Option<(i64,i64)>,()>)
    requires len < i64::MAX,
    ensures
        out.is_err() <==> key.is_some() && !(1 <= key.unwrap() <= len),
        out.is_ok() ==> {
            let pos = if key.is_some() { key.unwrap() as int } else { 0 };
            out.unwrap() == if pos == len { None } else {
                Some(((pos+1) as i64,expanded(len as nat)[pos]))
            }
        },
{
    let i = match key {
        None => 0,
        Some(k) => {
            let Some(offset) = growth::array_offset(k) else { return Err(()); };
            if offset >= len { return Err(()); }
            offset + 1
        },
    };
    if i < len {
        let k = growth::slot_key(i);
        Ok(Some((k,k)))
    } else { Ok(None) }
}

// Each element records the available capacity after prepare_insert.
// An exhausted schedule or capacity without room for the next key
// represents a failed reservation. Either way a prefix is committed.
fn store(len:&mut usize, count:usize, capacities:&Vec<usize>) -> (used:usize)
    requires
        *old(len) < i64::MAX,
        forall |i:int| 0 <= i < capacities.len() ==> #[trigger] capacities@[i] < i64::MAX,
    ensures
        *old(len) <= *final(len) <= *old(len)+count,
        *final(len) < i64::MAX,
        expanded(*final(len) as nat) == expanded(*old(len) as nat)
            + writes((*old(len)+1) as i64,(*final(len)-*old(len)) as nat),
        used <= capacities.len(),
        used > 0 ==> *final(len) <= capacities@[used-1],
        *final(len) < *old(len)+count ==> {
            &&& used == 0 || *final(len) == capacities@[used-1]
            &&& used == capacities.len() || capacities@[used as int] <= *final(len)
        },
{
    let mut index = growth::slot_key(*len);
    let mut left = count;
    let mut i = 0;
    while left != 0 && i < capacities.len() && capacities[i] > *len
        invariant
            *old(len) <= *len < i64::MAX,
            *len + left == *old(len)+count,
            index == *len+1,
            i <= capacities.len(),
            i > 0 ==> *len <= capacities@[i-1],
            i > 0 && left > 0 ==> *len == capacities@[i-1],
            forall |j:int| 0 <= j < capacities.len() ==> #[trigger] capacities@[j] < i64::MAX,
        decreases left,
    {
        let capacity = capacities[i];
        let (n,end) = append(len,capacity,index,left).unwrap();
        i += 1;
        left -= n;
        index = end;
    }
    assert(expanded(*len as nat) =~= expanded(*old(len) as nat)
        + writes((*old(len)+1) as i64,(*len-*old(len)) as nat));
    i
}
}
