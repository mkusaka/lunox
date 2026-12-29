//! Integer string-loop batching. Sequence semantics operates on bytes,
//! including embedded zeros and bytes outside the ASCII range.
use vstd::prelude::*;

verus! {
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
