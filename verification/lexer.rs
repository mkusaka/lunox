//! Maximal token prefixes over arbitrary binary input.
use vstd::prelude::*;

verus! {
    spec fn name_byte(b:u8,i:int) -> bool {
        b==95 || 65<=b<=90 || 97<=b<=122 || (i>0 && 48<=b<=57)
    }

    fn identifier_len(bytes: &[u8]) -> (out: usize)
        ensures
            out<=bytes.len(),
            forall |i:int| 0<=i<out ==> name_byte(#[trigger] bytes@[i],i),
            forall |i:int| 0<=i<out ==> #[trigger] bytes@[i]<128,
            out<bytes.len() ==> !name_byte(bytes@[out as int],out as int),
    {
        // START RUST
        let mut n = 0;
        while n < bytes.len()
            invariant
                n<=bytes.len(),
                forall |i:int| 0<=i<n ==> name_byte(#[trigger] bytes@[i],i),
                forall |i:int| 0<=i<n ==> #[trigger] bytes@[i]<128,
            decreases bytes.len()-n,
        {
            match bytes[n] {
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => {}
                b'0'..=b'9' if n != 0 => {}
                _ => return n,
            }
            n += 1;
        }
        n
        // END RUST
    }

    spec fn control(b:u8,delimiter:u8,escape:u8) -> bool {
        b==delimiter || b==escape || b==10 || b==13
    }

    fn literal_run(bytes: &[u8], delimiter: u8, escape: u8) -> (out: usize)
        ensures
            out<=bytes.len(),
            forall |i:int| 0<=i<out ==> !control(#[trigger] bytes@[i],delimiter,escape),
            out<bytes.len() ==> control(bytes@[out as int],delimiter,escape),
    {
        // START RUST
        let mut n = 0;
        while n < bytes.len()
            invariant
                n<=bytes.len(),
                forall |i:int| 0<=i<n ==> !control(#[trigger] bytes@[i],delimiter,escape),
            decreases bytes.len()-n,
        {
            let b = bytes[n];
            if b == delimiter || b == escape || matches!(b, b'\r' | b'\n') {
                return n;
            }
            n += 1;
        }
        n
        // END RUST
    }
}
