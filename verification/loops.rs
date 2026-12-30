//! Signed mathematical loop bounds once FORPREP has rounded the limit.
//! Distance and magnitude are nonnegative, even for a minimum i64 step.
use vstd::prelude::*;

verus! {
    proof fn increasing(start:int, end:int, step:int)
        requires start <= end, step > 0,
        ensures
            start + ((end-start)/step)*step <= end,
            start + ((end-start)/step + 1)*step > end,
    {
        let distance = end-start;
        assert(distance == (distance/step)*step + distance%step)
            by (nonlinear_arith) requires step > 0;
        assert(0 <= distance%step < step)
            by (nonlinear_arith) requires step > 0;
        assert((distance/step + 1)*step == (distance/step)*step + step)
            by (nonlinear_arith);
    }

    proof fn decreasing(start:int, end:int, magnitude:int)
        requires start >= end, magnitude > 0,
        ensures
            start - ((start-end)/magnitude)*magnitude >= end,
            start - ((start-end)/magnitude + 1)*magnitude < end,
    {
        increasing(-start,-end,magnitude);
    }
}

// Moving a single integer self-update into a temporary is valid only
// when no other operation observes its destination during the loop.
// slots[dst] denotes the original binding, including any aliases of it.
verus! {
    spec fn immediate(slots:Seq<i64>, dst:int, indices:Seq<i64>, f:spec_fn(i64,i64)->i64) -> Seq<i64>
        recommends 0 <= dst < slots.len(),
        decreases indices.len()
    {
        if indices.len() == 0 { slots }
        else {
            let next = slots.update(dst, f(slots[dst],indices[0]));
            immediate(next, dst, indices.drop_first(), f)
        }
    }

    spec fn accumulate(acc:i64, indices:Seq<i64>, f:spec_fn(i64,i64)->i64) -> i64
        decreases indices.len()
    {
        if indices.len() == 0 { acc }
        else { accumulate(f(acc,indices[0]), indices.drop_first(), f) }
    }

    proof fn write_back(slots:Seq<i64>, dst:int, indices:Seq<i64>, f:spec_fn(i64,i64)->i64)
        requires 0 <= dst < slots.len(),
        ensures immediate(slots,dst,indices,f)
            == slots.update(dst,accumulate(slots[dst],indices,f)),
        decreases indices.len()
    {
        if indices.len() == 0 {
            assert(slots.update(dst,slots[dst]) =~= slots);
        } else {
            let next = slots.update(dst, f(slots[dst],indices[0]));
            write_back(next,dst,indices.drop_first(),f);
            let last = accumulate(slots[dst],indices,f);
            assert(next.update(dst,last) =~= slots.update(dst,last));
        }
    }
}

// Remaining count is an unsigned bit pattern in the register. The next
// step must stay in the signed interval, but one more than the last step
// may lie outside the machine range. State the invariant over integers.
verus! {
    spec fn live(x:int, end:int, delta:int, count:int) -> bool {
        0 <= count &&
        if delta > 0 {
            x <= x + count*delta <= end < x + (count+1)*delta
        } else {
            delta < 0 && x >= x + count*delta >= end > x + (count+1)*delta
        }
    }

    proof fn initial(x:int, end:int, d:int)
        requires x <= end, d > 0,
        ensures live(x,end,d,(end-x)/d),
            live(-x,-end,-d,(end-x)/d),
    {
        increasing(x,end,d);
        let n = (end-x)/d;
        assert(n >= 0) by(nonlinear_arith) requires n == (end-x)/d, x<=end,d>0;
        assert(n*d >= 0) by(nonlinear_arith) requires n>=0,d>0;
        assert(n*(-d) == -(n*d)) by(nonlinear_arith);
        assert((n+1)*(-d) == -((n+1)*d)) by(nonlinear_arith);
    }

    fn integer_remaining(start: i64, end: i64, delta: i64) -> (result: Option<u64>)
        requires delta != 0,
        ensures
            result.is_none() <==> (delta > 0 && start > end || delta < 0 && start < end),
            match result {
                Some(n) => live(start as int,end as int,delta as int,n as int),
                None => true,
            },
    {
        proof {
            if delta > 0 && start <= end {
                initial(start as int,end as int,delta as int);
            } else if delta < 0 && start >= end {
                initial(-start,-end,-delta);
            }
        }
        // START RUST
        if (delta > 0 && start > end) || (delta < 0 && start < end) {
            return None;
        }
        Some(start.abs_diff(end) / delta.abs_diff(0))
        // END RUST
    }

    proof fn progress(x:int, end:int, d:int, n:int)
        requires live(x,end,d,n), n>0,
        ensures
            live(x+d,end,d,n-1),
            d>0 ==> x<x+d<=end,
            d<0 ==> x>x+d>=end,
    {
        assert((n-1)*d == n*d-d) by(nonlinear_arith);
        assert((n+1)*d == n*d+d) by(nonlinear_arith);
        if d>0 {
            assert(n*d>=d) by(nonlinear_arith) requires d>0,n>0;
        } else {
            assert(n*d<=d) by(nonlinear_arith) requires d<=0,n>0;
        }
    }

    fn integer_next(count: u64, x: i64, delta: i64) -> (result: Option<(u64, i64)>)
        ensures
            result.is_none() <==> count == 0,
            match result {
                Some((n,y)) => n+1 == count &&
                    (i64::MIN <= x+delta <= i64::MAX ==> y == x+delta),
                None => true,
            },
    {
        // START RUST
        if count == 0 {
            return None;
        }
        Some((count - 1, x.wrapping_add(delta)))
        // END RUST
    }

    fn checked_transition(count:u64, x:i64, end:i64, delta:i64) -> (p:Option<(u64,i64)>)
        requires live(x as int,end as int,delta as int,count as int),
        ensures
            match p {
                None => count == 0 && (if delta > 0 { x+delta > end } else { x+delta < end }),
                Some((n,y)) => n < count && y == x+delta &&
                    live(y as int,end as int,delta as int,n as int),
            },
    {
        proof {
            if count > 0 {
                progress(x as int,end as int,delta as int,count as int);
            }
        }
        integer_next(count,x,delta)
    }
}
// A projection from the loop index or an invariant slot needs only the
// last visit. If the source equals the destination, each copy is a no-op.
verus! {
    proof fn project_last(initial:i64, indices:Seq<i64>, read:spec_fn(i64)->i64)
        requires indices.len()>0,
        ensures accumulate(initial,indices,|a:i64,i:i64| read(i)) == read(indices.last()),
        decreases indices.len(),
    {
        if indices.len()==1 {
            reveal_with_fuel(accumulate,2);
            assert(indices.last()==indices[0]);
        } else {
            project_last(read(indices[0]),indices.drop_first(),read);
            assert(indices.drop_first().last()==indices.last());
        }
    }

    proof fn copy_self(initial:i64, indices:Seq<i64>)
        ensures accumulate(initial,indices,|a:i64,i:i64| a) == initial,
        decreases indices.len(),
    {
        if indices.len()>0 {
            copy_self(initial,indices.drop_first());
        }
    }
}

// Decimal integer path only. Decimal floats, radix conversion and
// lexical trimming are separate from this signed recurrence.
verus! {
    pub(crate) open spec fn signed_prefix(s: Seq<u8>, n: nat, neg: bool) -> Option<int>
        recommends n <= s.len(),
        decreases n,
    {
        if n == 0 { Some(0int) }
        else {
            let d = s[n-1] as int - 48;
            match signed_prefix(s,(n-1) as nat,neg) {
                None => None,
                Some(p) => {
                    let x = 10*p + if neg { -d } else { d };
                    if 0 <= d <= 9 && i64::MIN <= x <= i64::MAX {
                        Some(x)
                    } else { None }
                }
            }
        }
    }

    proof fn invalid_stays_invalid(s: Seq<u8>, n: nat, end: nat, neg: bool)
        requires n <= end <= s.len(), signed_prefix(s,n,neg).is_none(),
        ensures signed_prefix(s,end,neg).is_none(),
        decreases end-n,
    {
        if n < end {
            invalid_stays_invalid(s,n,(end-1) as nat,neg);
        }
    }

    fn signed_digit(value: i64, byte: u8, negative: bool) -> (out: Option<i64>)
        requires if negative { value <= 0 } else { value >= 0 },
        ensures ({
            let d = byte as int - 48;
            let x = value * 10 + if negative { -d } else { d };
            &&& out.is_some() <==> (0 <= d <= 9 && i64::MIN <= x <= i64::MAX)
            &&& out.is_some() ==> out.unwrap() == x
            &&& out.is_some() ==> (if negative { out.unwrap() <= 0 } else { out.unwrap() >= 0 })
        }),
    {
        // START RUST
        if byte < b'0' {
            return None;
        }
        let digit = (byte - b'0') as i64;
        if digit > 9 {
            return None;
        }
        if negative {
            if value < -922337203685477580 || (value == -922337203685477580 && digit > 8) {
                return None;
            }
            Some(value * 10 - digit)
        } else {
            if value > 922337203685477580 || (value == 922337203685477580 && digit > 7) {
                return None;
            }
            Some(value * 10 + digit)
        }
        // END RUST
    }

    pub(crate) fn decimal_integer(digits: &[u8], negative: bool) -> (out: Option<i64>)
        ensures
            out.is_some() == (digits.len() > 0 && signed_prefix(digits@,digits@.len(),negative).is_some()),
            out.is_some() ==> out.unwrap() == signed_prefix(digits@,digits@.len(),negative).unwrap(),
    {
        // START RUST
        if digits.is_empty() {
            return None;
        }
        let mut value = 0;
        let mut i = 0;
        while i < digits.len()
            invariant
                digits.len()>0, i<=digits.len(),
                signed_prefix(digits@,i as nat,negative)==Some(value as int),
                if negative { value<=0 } else { value>=0 },
            decreases digits.len()-i,
        {
            let parsed = signed_digit(value, digits[i], negative);
            proof {
                let n=(i+1) as nat;
                assert((n-1) as nat==i);
                assert(digits@[n-1]==digits@[i as int]);
                if parsed.is_none() {
                    assert(signed_prefix(digits@,n,negative).is_none());
                    invalid_stays_invalid(digits@,n,digits@.len(),negative);
                } else {
                    assert(signed_prefix(digits@,n,negative)==Some(parsed.unwrap() as int));
                }
            }
            let next = parsed?;
            value = next;
            i += 1;
        }
        Some(value)
        // END RUST
    }

    fn decimal_limit(start:i64, digits:&[u8], neg:bool, step:i64) -> (count:Option<u64>)
        requires step != 0, digits.len()>0, signed_prefix(digits@,digits@.len(),neg).is_some(),
        ensures ({
            let bound=signed_prefix(digits@,digits@.len(),neg).unwrap();
            &&& count.is_none() <==> (step>0 && start>bound || step<0 && start<bound)
            &&& count.is_some() ==> live(start as int,bound,step as int,count.unwrap() as int)
        }),
    {
        let bound = decimal_integer(digits,neg).unwrap();
        integer_remaining(start,bound,step)
    }
}
