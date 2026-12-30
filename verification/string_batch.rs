//! Integer string-loop batching. Sequence semantics operates on bytes,
//! including embedded zeros and bytes outside the ASCII range.
use vstd::prelude::*;

verus! {
    spec fn cap64(n:int) -> int {
        if n>u64::MAX {u64::MAX as int} else {n}
    }

    spec fn result_limit() -> int {
        if usize::MAX<i64::MAX {usize::MAX as int} else {i64::MAX as int}
    }

    // Once the period exceeds the unsigned word, saturation still
    // leaves it strictly above the signed payload limit. Clipping the
    // product preserves every comparison at or below that limit.
    proof fn repeat_bound(period:int,count:int,separator:int)
        requires count>0,period>=separator>=0,
        ensures ({
            let full=cap64(cap64(period)*count);
            let actual=period*count;
            &&& (full>result_limit() <==> actual>result_limit())
            &&& (full<=result_limit() ==> full==actual)
            &&& actual>=separator
            &&& (full<=result_limit() ==> (actual-separator==result_limit()
                <==> full==result_limit() && separator==0))
        }),
    {
        assert(result_limit()<u64::MAX);
        assert(period*count>=period) by(nonlinear_arith)
            requires period>=0,count>=1;
        if period>u64::MAX {
            assert((u64::MAX as int)*count>=u64::MAX) by(nonlinear_arith)
                requires count>=1;
            assert(cap64(cap64(period)*count)==u64::MAX);
        } else {
            assert(cap64(period)==period);
        }
    }

    pub(crate) fn repeat_overflow(len: usize, separator: usize, count: i64) -> (out: Option<bool>)
        ensures ({
            let full=(len+separator)*count;
            &&& (out==Some(false) <==> count>0 && full>result_limit())
            &&& (out==Some(true) <==> count>0 && full<=result_limit() &&
                full-separator==result_limit())
            &&& (count<=0 ==> out.is_none())
            &&& (count>0 && out.is_none() ==> 0<=full-separator<result_limit())
        }),
    {
        proof {
            assert(usize::MAX<=u64::MAX);
            if count>0 { repeat_bound(len+separator,count as int,separator as int); }
        }
        // START RUST
        if count <= 0 {
            return None;
        }
        let limit = (usize::MAX as u64).min(i64::MAX as u64);
        let period = (len as u64).saturating_add(separator as u64);
        let full = period.saturating_mul(count as u64);
        if full > limit {
            return Some(false);
        }
        (full == limit && separator == 0).then_some(true)
        // END RUST
    }

    spec fn modulus() -> int { 18446744073709551616 }

    proof fn signed_roundtrip(n:u64)
        ensures (n as i64) as u64 == n,
    {
        assert((n as i64) as u64 == n) by(bit_vector);
    }

    proof fn projection(x:i64, delta:i64, extra:i64)
        ensures x.wrapping_add(delta.wrapping_mul(extra)) as int % modulus()
            == (x as int + delta as int * extra as int) % modulus(),
    {
        let product = delta.wrapping_mul(extra);
        assert(product as int % modulus() == (delta * extra) % modulus());
        assert(x.wrapping_add(product) as int % modulus() == (x + product) % modulus());
        assert((x + product) % modulus() == (x + product as int % modulus()) % modulus());
        assert((x + delta * extra) % modulus() == (x + (delta * extra) % modulus()) % modulus());
    }

    fn transform_batch(left: i64, x: i64, delta: i64, cap: usize) -> (out: (i64, i64, usize))
        requires 1 <= cap <= 1024,
        ensures
            1 <= out.2 <= cap,
            out.2 == cap || out.0 == 0,
            out.0 as u64 as int + out.2 == left as u64 as int + 1,
            out.1 as int % modulus() == (x + delta * (out.2 - 1)) % modulus(),
    {
        proof {
            let extra = if (left as u64) < cap {
                left as u64
            } else { (cap - 1) as u64 };
            signed_roundtrip((left as u64 - extra) as u64);
            projection(x,delta,extra as i64);
        }
        // START RUST
        let extra = (left as u64).min(cap as u64 - 1);
        let remaining = (left as u64 - extra) as i64;
        let last = x.wrapping_add(delta.wrapping_mul(extra as i64));
        (remaining, last, 1 + extra as usize)
        // END RUST
    }

    enum Mode { Reverse, Upper, Lower }

    spec fn ascii(m:Mode, b:u8) -> u8 {
        match m {
            Mode::Upper if 97 <= b <= 122 => (b-32) as u8,
            Mode::Lower if 65 <= b <= 90 => (b+32) as u8,
            _ => b,
        }
    }

    spec fn apply(m:Mode, s:Seq<u8>) -> Seq<u8> {
        Seq::new(s.len(), |i:int|
            if m is Reverse { s[s.len()-1-i] } else { ascii(m,s[i]) })
    }

    proof fn twice(m:Mode, s:Seq<u8>)
        ensures apply(m,apply(m,s)) == if m is Reverse { s } else { apply(m,s) },
    {
        let target = if m is Reverse { s } else { apply(m,s) };
        assert(apply(m,apply(m,s)) =~= target) by {
            assert forall |i:int| 0 <= i < s.len() implies
                #[trigger] apply(m,apply(m,s))[i] == target[i] by {
                assert(ascii(m,ascii(m,s[i])) == ascii(m,s[i]));
            }
        }
    }

    spec fn repeat(m:Mode, s:Seq<u8>, n:nat) -> Seq<u8>
        decreases n
    {
        if n == 0 { s } else { apply(m,repeat(m,s,(n-1) as nat)) }
    }

    proof fn collapse(m:Mode, s:Seq<u8>, n:nat)
        requires n > 0,
        ensures repeat(m,s,n) == if !(m is Reverse) || n%2==1 { apply(m,s) } else { s },
        decreases n,
    {
        if n == 1 { reveal_with_fuel(repeat,2); }
        else {
            collapse(m,s,(n-1) as nat);
            twice(m,s);
        }
    }

    fn transform_needed(reverse: bool, steps: usize) -> (out: bool)
        requires steps > 0,
        ensures forall |m:Mode,s:Seq<u8>| (m is Reverse) == reverse ==>
            #[trigger] repeat(m,s,steps as nat) == if out { apply(m,s) } else { s },
    {
        proof {
            assert forall |m:Mode,s:Seq<u8>| (m is Reverse) == reverse implies
                #[trigger] repeat(m,s,steps as nat) ==
                    if !reverse || steps%2==1 { apply(m,s) } else { s } by {
                collapse(m,s,steps as nat);
            }
        }
        // START RUST
        !reverse || steps % 2 == 1
        // END RUST
    }

    // Model Collector::charge as saturation after each ordinary visit.
    spec fn sat(n:int) -> int {
        if n > usize::MAX { usize::MAX as int } else { n }
    }

    spec fn debts(debt:int,cost:int,n:nat) -> int
        decreases n
    {
        if n == 0 { debt } else { sat(debts(debt,cost,(n-1) as nat) + cost) }
    }

    proof fn sat_plus(x:int,cost:int)
        requires cost >= 0,
        ensures sat(sat(x)+cost) == sat(x+cost),
    {}

    proof fn sum_charges(debt:int,cost:int,n:nat)
        requires 0 <= debt <= usize::MAX, cost >= 0,
        ensures debts(debt,cost,n) == sat(debt+cost*n),
        decreases n,
    {
        if n > 0 {
            sum_charges(debt,cost,(n-1) as nat);
            let prior = debt+cost*(n-1);
            sat_plus(prior,cost);
            assert(debts(debt,cost,n) == sat(sat(prior)+cost));
            assert(cost*(n-1)+cost == cost*n) by(nonlinear_arith);
            assert(prior+cost==debt+cost*n);
        } else {
            assert(cost*n==0) by(nonlinear_arith) requires n==0;
        }
    }

    fn batch_debt(debt:usize, cost:usize, steps:usize) -> (result:usize)
        ensures result == debts(debt as int,cost as int,steps as nat),
    {
        proof { sum_charges(debt as int,cost as int,steps as nat); }
        debt.saturating_add(cost.saturating_mul(steps))
    }

    // A cap no greater than the first threshold-crossing visit permits
    // exactly that last visit, while every proper prefix remains below it.
    proof fn no_early_checkpoint(debt:int,cost:int,threshold:int,cap:int,steps:int,prefix:nat)
        requires
            0 <= debt < threshold <= usize::MAX,
            cost > 0,
            0 <= prefix < steps <= cap,
            cap <= (threshold-debt-1)/cost + 1,
        ensures debts(debt,cost,prefix) < threshold,
    {
        sum_charges(debt,cost,prefix);
        assert(prefix * cost <= threshold-debt-1) by(nonlinear_arith)
            requires cost > 0, prefix <= (threshold-debt-1)/cost;
        assert(prefix * cost == cost * prefix) by(nonlinear_arith);
    }
}

verus! {
    fn charge_count(threshold: usize, debt: usize, bytes: usize) -> (count: usize)
        requires bytes > 0,
        ensures count>=1,
            debt>=threshold ==> count==1,
            debt<threshold ==> count==(threshold-debt-1)/(bytes as int)+1,
    {
        assert((threshold.saturating_sub(debt).saturating_sub(1) as int)/(bytes as int)<usize::MAX)
            by(nonlinear_arith)
            requires bytes>0, threshold.saturating_sub(debt).saturating_sub(1)<usize::MAX;
        // START RUST
        threshold.saturating_sub(debt).saturating_sub(1) / bytes + 1
        // END RUST
    }
}

verus! {
    // Compose the production cap and control update with the debt model.
    // An already-due collector can only delay the check for the current visit.
    fn checked_batch(threshold:usize, debt:usize, cost:usize, left:i64, x:i64, delta:i64)
        -> (out:(i64,i64,usize))
        requires cost>0,
        ensures
            1<=out.2<=1024,
            debt>=threshold ==> out.2==1,
            forall |n:nat| 0<n<out.2 ==> debts(debt as int,cost as int,n)<threshold,
            out.0!=0 && out.2<1024 ==> debts(debt as int,cost as int,out.2 as nat)>=threshold,
    {
        let count=charge_count(threshold,debt,cost);
        let cap=count.min(1024);
        let out=transform_batch(left,x,delta,cap);
        assert forall |n:nat| 0<n<out.2 implies debts(debt as int,cost as int,n)<threshold by {
            no_early_checkpoint(debt as int,cost as int,threshold as int,cap as int,out.2 as int,n);
        }
        if out.0!=0 && out.2<1024 {
            assert(out.2==count);
            proof {
                sum_charges(debt as int,cost as int,out.2 as nat);
                let d=threshold as int - debt as int;
                let c=cost as int;
                assert(d<=c*count) by(nonlinear_arith)
                    requires c>0,count>=1,d>0 ==> count==(d-1)/c+1;
            }
        }
        out
    }
}

verus! {
    spec fn ceil_percent(n:int) -> int {
        (n+99)/100
    }

    fn percent_ceiling(value: usize) -> (out: usize)
        ensures
            out==ceil_percent(value as int),
            out==0 <==> value==0,
            (out as int)*100>=value,
            out>0 ==> (out-1)*100<value,
    {
        // START RUST
        if value == 0 {
            return 0;
        }
        (value - 1) / 100 + 1
        // END RUST
    }

    fn step_quota(size: i64, stepsize: usize, stepmul: usize) -> (out: usize)
        ensures
            out>=1,
            ({
                let units=if size>0 {(size as usize) as int} else {(stepsize as int)/64};
                let rounded=ceil_percent(sat(units*stepmul));
                out==(if rounded>0 {rounded} else {1})
            }),
    {
        // START RUST
        let units = if size > 0 {
            size as usize
        } else {
            stepsize / 64
        };
        percent_ceiling(units.saturating_mul(stepmul)).max(1)
        // END RUST
    }

}

mod policy {
use super::*;
verus! {
    #[derive(Clone,Copy,PartialEq,Eq,Structural)]
    pub(super) enum Mode {
        Generational,
        Incremental,
    }

    pub(super) struct Collector {
        pub(super) work: Vec<usize>,
        pub(super) mode: Mode,
        pub(super) stepsize: usize,
        pub(super) pause: usize,
        pub(super) minormul: usize,
        pub(super) base: usize,
        pub(super) debt: usize,
    }

    pub(super) closed spec fn trigger_level(c:&Collector) -> int {
        if c.work@.len()>0 {
            if c.stepsize>0 {c.stepsize as int} else {1}
        } else {
            let ratio=if c.mode==Mode::Generational {c.minormul as int}
                else if c.pause>100 {c.pause-100} else {0};
            let rounded=ceil_percent(sat(sat(c.base*64)*ratio));
            if rounded>1024 {rounded} else {1024}
        }
    }

impl Collector {
    fn threshold(&self) -> (out: usize)
        ensures out==trigger_level(self), out>=1,
    {
        // START RUST
        if !self.work.is_empty() {
            return self.stepsize.max(1);
        }
        let ratio = if self.mode == Mode::Generational {
            self.minormul
        } else {
            self.pause.saturating_sub(100)
        };
        let scaled = self.base.saturating_mul(64).saturating_mul(ratio);
        percent_ceiling(scaled).max(1024)
        // END RUST
    }

    pub(super) fn due(&self) -> (out: bool)
        ensures out==(self.debt>=trigger_level(self)),
    {
        // START RUST
        self.debt >= self.threshold()
        // END RUST
    }

    pub(super) fn charges_until_due(&self, bytes: usize) -> (out: usize)
        requires bytes>0,
        ensures
            out>=1,
            self.debt>=trigger_level(self) ==> out==1,
            self.debt<trigger_level(self) ==>
                out==(trigger_level(self)-self.debt-1)/(bytes as int)+1,
    {
        // START RUST
        charge_count(self.threshold(), self.debt, bytes)
        // END RUST
    }
}
}
}
