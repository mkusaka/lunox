//! Explicit-base conversion uses the low 64 bits of each digit prefix.
use vstd::prelude::*;

verus! {
    spec fn digit(c:u8) -> int {
        if 48<=c<=57 { c-48 }
        else if 65<=c<=90 { c-55 }
        else if 97<=c<=122 { c-87 }
        else { 36 }
    }

    spec fn next(n:u64, base:u32, c:u8) -> Option<u64> {
        if digit(c)<base {
            Some(n.wrapping_mul(base as u64).wrapping_add(digit(c) as u64))
        } else {
            None
        }
    }

    proof fn project(x:u64, b:u64, d:u64)
        ensures x.wrapping_mul(b).wrapping_add(d) as int ==
            (x as int*b as int+d as int)%18446744073709551616int,
    {
        let m=18446744073709551616int;
        let p=x.wrapping_mul(b);
        assert(p as int==(x*b)%m);
        assert(p.wrapping_add(d) as int==(p+d)%m);
        assert((x*b+d)%m==((x*b)%m+d)%m);
    }

    fn radix_step(value: u64, base: u32, byte: u8) -> (out: Option<u64>)
        requires 2<=base<=36,
        ensures out==next(value,base,byte),
            out.is_some() ==> out.unwrap() as int ==
                (value as int * base as int + digit(byte)) % 18446744073709551616int,
    {
        proof { project(value,base as u64,digit(byte) as u64); }
        // START RUST
        let digit = match byte {
            b'0'..=b'9' => byte - b'0',
            b'A'..=b'Z' => byte - b'A' + 10,
            b'a'..=b'z' => byte - b'a' + 10,
            _ => return None,
        };
        if digit as u32 >= base {
            return None;
        }
        Some(value.wrapping_mul(base as u64).wrapping_add(digit as u64))
        // END RUST
    }

    spec fn prefix(bytes:Seq<u8>, n:nat, base:u32) -> Option<u64>
        recommends n<=bytes.len(),
        decreases n,
    {
        if n==0 { Some(0u64) }
        else {
            match prefix(bytes,(n-1) as nat,base) {
                None => None,
                Some(v) => next(v,base,bytes[n-1]),
            }
        }
    }

    proof fn reject(bytes:Seq<u8>, n:nat, end:nat, base:u32)
        requires n<=end<=bytes.len(), prefix(bytes,n,base).is_none(),
        ensures prefix(bytes,end,base).is_none(),
        decreases end-n,
    {
        if n<end { reject(bytes,n,(end-1) as nat,base); }
    }

    fn radix_integer(bytes: &[u8], base: u32, negative: bool) -> (out: Option<i64>)
        requires 2<=base<=36,
        ensures ({
            let parsed=prefix(bytes@,bytes@.len(),base);
            &&& out.is_some()==(bytes.len()>0 && parsed.is_some())
            &&& out.is_some() ==> out.unwrap()==(if negative {
                0u64.wrapping_sub(parsed.unwrap())
            } else { parsed.unwrap() }) as i64
        }),
    {
        // START RUST
        if bytes.is_empty() {
            return None;
        }
        let mut value = 0u64;
        let mut i = 0;
        while i < bytes.len()
            invariant
                2<=base<=36, 0<bytes.len(), i<=bytes.len(),
                prefix(bytes@,i as nat,base)==Some(value),
            decreases bytes.len()-i,
        {
            let parsed = radix_step(value, base, bytes[i]);
            proof {
                let n=(i+1) as nat;
                assert((n-1) as nat==i);
                assert(bytes@[n-1]==bytes@[i as int]);
                assert(prefix(bytes@,n,base)==parsed);
                if parsed.is_none() {
                    reject(bytes@,n,bytes@.len(),base);
                }
            }
            value = parsed?;
            i += 1;
        }
        if negative {
            value = 0u64.wrapping_sub(value);
        }
        Some(value as i64)
        // END RUST
    }
}
