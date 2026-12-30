//! Bounds and termination of the actual table.sort partition loop.
//! Integers represent payload identities. Comparator answers are arbitrary
//! and returned in reverse vector order. No order axioms are assumed.
use super::{sort_halves, sort_pivot, Item, same, swap};
use vstd::prelude::*;

verus! {
type Value = u32;
enum Key { Int(i64) }
type Result<T> = std::result::Result<T,&'static str>;
struct Roots;
impl Roots {
    fn mark(&self) -> u32 { 0 }
    fn restore(&mut self, _m:u32) {}
}

// This projection uses a constant rank to compare only the payload
// multiset. It does not constrain the order chosen by the callback.
spec fn labels(a:Seq<Value>) -> Seq<Item> {
    Seq::new(a.len(),|i:int| (0int,a[i] as int))
}

spec fn preserved(a:Seq<Value>,b:Seq<Value>) -> bool {
    a.len()==b.len() && same(labels(a),labels(b))
}

proof fn exchange(a:Seq<Value>,b:Seq<Value>,i:int,j:int)
    requires
        0<=i<a.len(),0<=j<a.len(),
        b==a.update(i,a[j]).update(j,a[i]),
    ensures preserved(a,b),
{
    let exchanged=swap(labels(a),i,j);
    assert(exchanged =~= labels(b));
}

// The logical window has fixed bounds for this invocation. In the
// unrestricted mode a comparator may change every payload in the
// window, and a read may return an arbitrary value. In tracked mode
// reads observe a dense array and callbacks leave it unchanged.
struct Lua {
    tracked:bool,
    data:Vec<Value>,
    answers:Vec<bool>,
    seeds:Vec<u32>,
    roots:Roots,
    lo:u32,
    hi:u32,
}

spec fn consistent(before:&Lua,after:&Lua) -> bool {
    before.lo==after.lo && before.hi==after.hi &&
    before.tracked==after.tracked && before.data.len()==after.data.len() &&
    (before.tracked ==> preserved(before.data@,after.data@))
}

impl Lua {
    // Source prefixes do not affect scan bounds or payloads.
    fn caller_location(&self, message: &'static str) -> &'static str {
        message
    }

    fn sequence_read(&self,_target:&Value,i:i64) -> (r:Result<Value>)
        requires self.lo<=i<=self.hi<self.data.len(),
        ensures self.tracked ==> r==Ok(self.data@[i as int]),
    {
        Ok(self.data[i as usize])
    }

    // A direct write to an existing dense element does not call
    // __newindex or allocate a fresh slot. For proxies only the
    // caller's fixed logical index range is tracked.
    fn assign_value(&mut self,_target:Value,key:Key,v:Value) -> (r:Result<()>)
        requires old(self).lo<=key->Int_0<=old(self).hi<old(self).data.len(),
        ensures
            final(self).lo==old(self).lo,final(self).hi==old(self).hi,
            final(self).tracked==old(self).tracked,
            final(self).data.len()==old(self).data.len(),
            old(self).tracked ==> r==Ok(()) &&
                final(self).data@==old(self).data@.update(key->Int_0 as int,v),
    {
        let Key::Int(i)=key;
        self.data.set(i as usize,v);
        Ok(())
    }

    fn sort_get(&mut self, target: &Value, i: u32) -> (r: Result<Value>)
        requires old(self).lo<=i<=old(self).hi<old(self).data.len(),
        ensures consistent(old(self),final(self)),
            old(self).tracked ==> r==Ok(old(self).data@[i as int]) && final(self).data@==old(self).data@,
    {
        // START RUST
        self.sequence_read(target, i64::from(i))
        // END RUST
    }

    fn sort_swap(&mut self, target: &Value, i: u32, j: u32, a: Value, b: Value) -> (r: Result<()>)
        requires
            old(self).lo<=i<=old(self).hi<old(self).data.len(),
            old(self).lo<=j<=old(self).hi,
            old(self).tracked ==> a==old(self).data@[i as int] && b==old(self).data@[j as int],
        ensures
            consistent(old(self),final(self)),
            old(self).tracked ==> r==Ok(()) &&
                final(self).data@==old(self).data@.update(i as int,b).update(j as int,a),
    {
        proof {
            if self.tracked {
                let before=self.data@;
                exchange(before,before.update(i as int,b).update(j as int,a),i as int,j as int);
            }
        }
        // START RUST
        let mark = self.roots.mark();
        self.assign_value(target.clone(), Key::Int(i64::from(i)), b)?;
        self.roots.restore(mark);
        self.assign_value(target.clone(), Key::Int(i64::from(j)), a)
        // END RUST
    }

    fn less(&mut self, _cmp:&Value, _a:&Value, _b:&Value) -> Result<bool>
        ensures consistent(old(self),final(self)),
            old(self).tracked ==> final(self).data@==old(self).data@,
    {
        match self.answers.pop() {
            Some(b)=>Ok(b),
            None=>Err("callback error"),
        }
    }

    #[verifier::loop_isolation(false)]
    fn partition(&mut self, target: &Value, cmp: &Value, lo: u32, hi: u32, p: u32) -> (out: Result<u32>)
        requires 1<=lo<p<hi<i32::MAX, lo+3<=hi, old(self).lo<=lo, hi<=old(self).hi<old(self).data.len(),
        ensures out.is_ok() ==> lo<out.unwrap()<hi,
            consistent(old(self),final(self)),
    {
        // START RUST
        const INVALID: &str = "invalid order function for sorting";
        let pivot = self.sort_get(target, p)?;
        let base = self.roots.mark();
        let last = self.sort_get(target, hi - 1)?;
        self.sort_swap(target, p, hi - 1, pivot.clone(), last)?;
        let (mut i, mut j) = (lo, hi - 1);
        loop
            invariant consistent(old(self),self),self.tracked ==> self.data@[hi-1]==pivot, self.lo<=lo, hi<=self.hi, 1<=lo, lo+3<=hi, lo<=i<hi-1, lo<j<hi,
            decreases hi-i,
        {
            let ghost previous = i;
            let left = loop
                invariant consistent(old(self),self),self.tracked ==> self.data@[hi-1]==pivot, self.lo<=lo, hi<=self.hi, 1<=lo, lo+3<=hi, lo<=i<hi-1, lo<j<hi, previous<=i,
                decreases hi-i,
            {
                self.roots.restore(base);
                i += 1;
                let a = self.sort_get(target, i)?;
                if !self.less(cmp, &a, &pivot)? {
                    break a;
                }
                if i == hi - 1 {
                    return Err(self.caller_location(INVALID.into()));
                }
            };
            let keep = self.roots.mark();
            let right = loop
                invariant consistent(old(self),self),self.tracked ==> self.data@[hi-1]==pivot, self.lo<=lo, hi<=self.hi, 1<=lo, lo+3<=hi, lo<i<hi, lo<j<hi, self.tracked ==> self.data@[i as int]==left,
                decreases j,
            {
                self.roots.restore(keep);
                j -= 1;
                let b = self.sort_get(target, j)?;
                if !self.less(cmp, &pivot, &b)? {
                    break b;
                }
                if j < i {
                    return Err(self.caller_location(INVALID.into()));
                }
            };
            if j < i {
                self.roots.restore(keep);
                self.sort_swap(target, hi - 1, i, pivot, left)?;
                return Ok(i);
            }
            self.sort_swap(target, i, j, left, right)?;
        }
        // END RUST
    }

    // A skewed split may draw a fresh host seed. Supply arbitrary
    // choices without invoking platform randomness in the proof.
    fn next_seed(&mut self) -> (seed:u32)
        ensures consistent(old(self),final(self)),
            final(self).data@==old(self).data@,
    {
        match self.seeds.pop() { Some(seed)=>seed, None=>0 }
    }

    #[verifier::loop_isolation(false)]
    fn sort_range(
        &mut self,
        target: &Value,
        cmp: &Value,
        mut lo: u32,
        mut hi: u32,
        mut seed: u32,
    ) -> (out: Result<()>)
        requires 1<=old(self).lo<=lo<=hi<=old(self).hi<i32::MAX,old(self).hi<old(self).data.len(),
        ensures consistent(old(self),final(self)),
        decreases hi-lo,
    {
        let ghost bounds=(lo,hi);
        // START RUST
        let base = self.roots.mark();
        while lo < hi
            invariant consistent(old(self),self), 1<=self.lo<=bounds.0<=lo<=hi<=bounds.1<=self.hi<i32::MAX,
            decreases hi-lo,
        {
            let left = self.sort_get(target, lo)?;
            let right = self.sort_get(target, hi)?;
            if self.less(cmp, &right, &left)? {
                self.sort_swap(target, lo, hi, left, right)?;
            }
            self.roots.restore(base);
            if hi - lo == 1 {
                break;
            }
            let p = sort_pivot(lo, hi, seed);
            let middle = self.sort_get(target, p)?;
            let keep = self.roots.mark();
            let left = self.sort_get(target, lo)?;
            if self.less(cmp, &middle, &left)? {
                self.sort_swap(target, p, lo, middle, left)?;
            } else {
                self.roots.restore(keep);
                let right = self.sort_get(target, hi)?;
                if self.less(cmp, &right, &middle)? {
                    self.sort_swap(target, p, hi, middle, right)?;
                }
            }
            self.roots.restore(base);
            if hi - lo == 2 {
                break;
            }
            let split = self.partition(target, cmp, lo, hi, p)?;
            self.roots.restore(base);
            let (small, large) = sort_halves(lo, split, hi);
            self.sort_range(target, cmp, small.0, small.1, seed)?;
            (lo, hi) = large;
            if (hi - lo) / 128 > small.1 + 1 - small.0 {
                seed = self.next_seed();
            }
        }
        Ok(())
        // END RUST
    }
}
}
