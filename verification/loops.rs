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

    // The index after any number of advances, including the full
    // u64::MAX distance, is representable. The first excluded value
    // lives in mathematical integers and need not be representable.
    proof fn visit(x:i64, end:i64, step:i64, count:u64, offset:u64)
        requires live(x as int,end as int,step as int,count as int), offset<=count,
        ensures ({
            let y=x as int + offset as int * step as int;
            &&& i64::MIN<=y<=i64::MAX
            &&& live(y,end as int,step as int,count as int-offset as int)
            &&& (offset==count <==> (if step>0 { y+step>end } else { y+step<end }))
            &&& (offset>0 ==> (if step>0 { y>x } else { y<x }))
        }),
    {
        let k=offset as int;
        let n=count as int;
        let d=step as int;
        let y=x as int+k*d;
        assert(k*d+(n-k)*d==n*d) by(nonlinear_arith);
        assert(k*d+(n-k+1)*d==(n+1)*d) by(nonlinear_arith);
        if d>0 {
            assert(0<=k*d<=n*d) by(nonlinear_arith) requires 0<=k<=n, d>0;
            if k>0 { assert(k*d>0) by(nonlinear_arith) requires k>0,d>0; }
        } else {
            assert(n*d<=k*d<=0) by(nonlinear_arith) requires 0<=k<=n,d<0;
            if k>0 { assert(k*d<0) by(nonlinear_arith) requires k>0,d<0; }
        }
        assert(live(y,end as int,d,n-k));
        assert(i64::MIN <= y <= i64::MAX);
        assert(k>0 ==> (if d>0 { y>x } else { y<x }));
        if k<n {
            progress(y,end as int,d,n-k);
        } else {
            assert(k==n);
            assert((n+1)*d==k*d+d) by(nonlinear_arith) requires n==k;
            assert(if d>0 { y+d>end } else { y+d<end });
        }
        assert(k==n <==> (if d>0 { y+d>end } else { y+d<end }));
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
    spec fn signed_prefix(s: Seq<u8>, n: nat, neg: bool) -> Option<int>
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

    // Compute in unbounded integers, with no per-digit range checks.
    spec fn magnitude(s:Seq<u8>, n:nat) -> int
        recommends n<=s.len(),
        decreases n,
    {
        if n==0 { 0 } else { 10*magnitude(s,(n-1) as nat)+(s[n-1] as int-48) }
    }

    spec fn ascii_digits(s:Seq<u8>, n:nat) -> bool {
        forall |i:int| 0<=i<n ==> 48<=#[trigger] s[i]<=57
    }

    proof fn decimal_range(s:Seq<u8>, n:nat, neg:bool)
        requires n<=s.len(),
        ensures ({
            let v=magnitude(s,n);
            let x=if neg { -v } else { v };
            &&& ascii_digits(s,n) ==> v>=0
            &&& signed_prefix(s,n,neg)==
                (if ascii_digits(s,n) && i64::MIN<=x<=i64::MAX { Some(x) } else { None })
        }),
        decreases n,
    {
        if n==0 { return; }
        let k=(n-1) as nat;
        decimal_range(s,k,neg);
        let d=s[n-1] as int-48;
        let p=magnitude(s,k);
        assert(magnitude(s,n)==10*p+d);
        if ascii_digits(s,n) {
            assert(ascii_digits(s,k));
            assert(0<=d<=9);
            assert(0<=p<=magnitude(s,n));
        }
        if ascii_digits(s,k) && 0<=d<=9 {
            assert forall |i:int| 0<=i<n implies 48<=#[trigger] s[i]<=57 by {
                if i<k { assert(48<=s[i]<=57); }
                else { assert(i==n-1); }
            }
        }
        if signed_prefix(s,k,neg).is_some() {
            assert(signed_prefix(s,k,neg).unwrap()==if neg { -p } else { p });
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

    spec fn space(b:u8) -> bool {
        b==32 || 9<=b<=13
    }

    fn number_space(byte: u8) -> (out: bool)
        ensures out==space(byte),
    {
        // START RUST
        byte == b' ' || matches!(byte, 9..=13)
        // END RUST
    }

    spec fn trimmed_at(s:Seq<u8>, start:int, lo:int, hi:int, neg:bool) -> bool {
        0<=start<=lo<=hi<=s.len()
            && (forall |i:int| 0<=i<start ==> space(#[trigger] s[i]))
            && (forall |i:int| hi<=i<s.len() ==> space(#[trigger] s[i]))
            && (start<s.len() ==> !space(s[start]))
            && (start<hi ==> !space(s[hi-1]))
            && neg==(start<hi && s[start]==45)
            && lo==(if start<hi && (s[start]==45 || s[start]==43) { start+1 } else { start })
    }

    spec fn trimmed(s:Seq<u8>, lo:int, hi:int, neg:bool) -> bool {
        exists |a:int| #[trigger] trimmed_at(s,a,lo,hi,neg)
    }

    // Without the maximal leading run, an all-space input would admit
    // every empty subrange. The first non-space byte determines both the
    // optional sign and the lower bound of the trailing scan.
    proof fn unique_span(s:Seq<u8>, lo:int, hi:int, neg:bool,
                         other_lo:int, other_hi:int, other_neg:bool)
        requires trimmed(s,lo,hi,neg), trimmed(s,other_lo,other_hi,other_neg),
        ensures lo==other_lo, hi==other_hi, neg==other_neg,
    {
        let a=choose |a:int| #[trigger] trimmed_at(s,a,lo,hi,neg);
        let b=choose |b:int| #[trigger] trimmed_at(s,b,other_lo,other_hi,other_neg);
        if a<b { assert(space(s[a])); assert(!space(s[a])); }
        if b<a { assert(space(s[b])); assert(!space(s[b])); }
        assert(a==b);
        if hi<other_hi {
            assert(space(s[other_hi-1]));
            assert(!space(s[other_hi-1]));
        }
        if other_hi<hi {
            assert(space(s[hi-1]));
            assert(!space(s[hi-1]));
        }
    }

    fn numeric_span(bytes: &[u8]) -> (out: (usize, usize, bool))
        ensures out.0<=out.1<=bytes.len(),
            trimmed(bytes@,out.0 as int,out.1 as int,out.2),
    {
        // START RUST
        let mut lo = 0;
        let mut hi = bytes.len();
        while lo < bytes.len() && number_space(bytes[lo])
            invariant
                lo<=bytes.len(),
                forall |i:int| 0<=i<lo ==> space(#[trigger] bytes@[i]),
            decreases bytes.len()-lo,
        {
            lo += 1;
        }
        while lo < hi && number_space(bytes[hi - 1])
            invariant
                lo<=hi<=bytes.len(),
                lo<bytes.len() ==> !space(bytes@[lo as int]),
                forall |i:int| 0<=i<lo ==> space(#[trigger] bytes@[i]),
                forall |i:int| hi<=i<bytes.len() ==> space(#[trigger] bytes@[i]),
            decreases hi-lo,
        {
            hi -= 1;
        }
        let ghost start = lo;
        let negative = lo < hi && bytes[lo] == b'-';
        if negative || (lo < hi && bytes[lo] == b'+') {
            lo += 1;
        }
        proof { assert(trimmed_at(bytes@,start as int,lo as int,hi as int,negative)); }
        (lo, hi, negative)
        // END RUST
    }

    // Outer None selects the nondecimal or floating fallback.
    // Some(None) is a well-formed decimal whose loop must be skipped.
    fn text_limit(start:i64, raw:&[u8], step:i64) -> (out:(usize,usize,bool,Option<Option<u64>>))
        requires step!=0,
        ensures out.0<=out.1<=raw.len(),
            trimmed(raw@,out.0 as int,out.1 as int,out.2),
            ({
                let digits=raw@.subrange(out.0 as int,out.1 as int);
                let m=magnitude(digits,digits.len());
                let bound=if out.2 { -m } else { m };
                &&& out.3.is_some()==(digits.len()>0 && ascii_digits(digits,digits.len())
                    && i64::MIN<=bound<=i64::MAX)
                &&& out.3.is_some() ==> ({
                    let count=out.3.unwrap();
                    &&& count.is_none() == (step>0 && start>bound || step<0 && start<bound)
                    &&& count.is_some() ==> live(start as int,bound,step as int,count.unwrap() as int)
                })
            }),
    {
        let (lo,hi,neg)=numeric_span(raw);
        let digits=vstd::slice::slice_subrange(raw,lo,hi);
        proof { decimal_range(digits@,digits@.len(),neg); }
        if decimal_integer(digits,neg).is_none() {
            return (lo,hi,neg,None);
        }
        (lo,hi,neg,Some(decimal_limit(start,digits,neg,step)))
    }

    fn ldexp_step(remaining: i32) -> (step: i32)
        ensures
            -1022 <= step <= 1023,
            0 < remaining ==> 0 < step <= remaining,
            remaining < 0 ==> remaining <= step < 0,
            remaining < 0 && remaining != step ==> remaining-step <= -54,
            step != remaining ==> step == -969 || step == 1023,
    {
        // START RUST
        if remaining < -1022 {
            -969
        } else if remaining > 1023 {
            1023
        } else {
            remaining
        }
        // END RUST
    }

    // Sum the exponents consumed by the Rust loop. If a product
    // becomes subnormal before the end, even the smallest normal
    // exponent -1022 has at least 54 further downward steps.
    fn scale_schedule(n:i32) -> (sum:i32)
        requires -4096 <= n <= 4096,
        ensures sum == n,
    {
        let mut sum = 0i32;
        let mut rest = n;
        while rest != 0
            invariant
                -4096 <= n <= 4096,
                sum + rest == n,
                n < 0 ==> n <= rest <= 0,
                n >= 0 ==> 0 <= rest <= n,
                n < 0 && sum != 0 && rest != 0 ==> -1022 + rest < -1075,
            decreases if rest >= 0 { rest as int } else { -(rest as int) },
        {
            let step = ldexp_step(rest);
            sum += step;
            rest -= step;
        }
        sum
    }
}
