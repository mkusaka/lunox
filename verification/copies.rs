//! Nonempty ordinary strings copied through the in-process C adapter.
//! Each observation lists the strong counts of the distinct weak owners
//! of one export. New owners may appear before the first empty sweep.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/copies.rs"]
mod kernels;
pub(crate) use kernels::*;

verus! {
// A fresh export after a failed copy must not alias the forgotten ID,
// even if some intermediate allocations also consumed IDs.
fn retry(previous:i64,last:i64) -> (id:Option<i64>)
    requires 2<=previous<=last,
    ensures
        id.is_none()==(last==i64::MAX),
        id.is_some() ==> previous<id.unwrap() && id.unwrap()>=2,
{
    next_copy(last)
}

// Equal short strings share an ID across independent live allocations.
// A long string uses only its allocation token. Equal allocation tokens
// must describe the same bytes while weak references keep them distinct.
fn same_export(a:&Vec<u8>,b:&Vec<u8>,left:usize,right:usize) -> (same:bool)
    requires
        a.len()!=0, b.len()!=0,
        left==right ==> a@==b@,
    ensures same==if a.len()<=40 { a@==b@ } else { left==right },
{
    if !shared_identity(a.len()) { return left==right; }
    if !shared_identity(b.len()) || a.len()!=b.len() { return false; }
    let mut i=0usize;
    while i<a.len()
        invariant
            i<=a.len()<=40, a.len()==b.len(),
            forall |j:int| 0<=j<i ==> #[trigger] a@[j]==b@[j],
        decreases a.len()-i,
    {
        if a[i]!=b[i] { return false; }
        i+=1;
    }
    assert(a@ =~= b@);
    true
}

spec fn dead(counts:Seq<usize>,end:int) -> bool {
    forall |j:int| 0<=j<end ==> #[trigger] counts[j]==0
}

fn sweep(released:&mut Vec<i64>,id:i64,counts:&Vec<usize>,alias:bool) -> (keep:bool)
    requires id>=2, old(released).len()<usize::MAX,
    ensures
        keep==(alias || !dead(counts@,counts.len() as int)),
        final(released)@==if keep { old(released)@ } else { old(released)@.push(id) },
{
    let mut i=0usize;
    let mut live=0usize;
    while i<counts.len()
        invariant
            live<=i<=counts.len(),
            (live==0)==dead(counts@,i as int),
        decreases counts.len()-i,
    {
        proof {
            assert(dead(counts@,i+1)==(dead(counts@,i as int) && counts@[i as int]==0));
        }
        if owner_alive(counts[i]) { live+=1; }
        i+=1;
    }
    retain_copy(released,id,live,alias)
}

spec fn retained(history:Seq<Vec<usize>>,aliases:Seq<bool>,n:int) -> bool {
    forall |j:int| 0<=j<n ==> (aliases[j] || !dead(#[trigger] history[j]@,history[j].len() as int))
}

// Once the entry is removed it stops contributing notifications. Even
// an arbitrarily long suffix of observations cannot release the ID twice.
fn lifetime(released:&mut Vec<i64>,id:i64,history:&Vec<Vec<usize>>,aliases:&Vec<bool>) -> (keep:bool)
    requires aliases.len()==history.len(), id>=2, old(released).len()<usize::MAX,
    ensures
        keep==retained(history@,aliases@,history.len() as int),
        final(released)@==if keep { old(released)@ } else { old(released)@.push(id) },
{
    let mut i=0usize;
    let mut keep=true;
    while i<history.len()
        invariant
            aliases.len()==history.len(), i<=history.len(), id>=2, old(released).len()<usize::MAX,
            keep==retained(history@,aliases@,i as int),
            released@==if keep { old(released)@ } else { old(released)@.push(id) },
        decreases history.len()-i,
    {
        proof {
            assert(retained(history@,aliases@,i+1)==(retained(history@,aliases@,i as int)
                && (aliases@[i as int] || !dead(history@[i as int]@,history@[i as int].len() as int))));
        }
        if keep { keep=sweep(released,id,&history[i],aliases[i]); }
        i+=1;
    }
    keep
}
}
