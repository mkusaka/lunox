//! Kernels proved by verification/lexer.rs.
#[cfg(verus_keep_ghost)]
use super::*;

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out<=bytes.len(),
        forall |i:int| 0<=i<out ==> name_byte(#[trigger] bytes@[i],i),
        forall |i:int| 0<=i<out ==> #[trigger] bytes@[i]<128,
        out<bytes.len() ==> !name_byte(bytes@[out as int],out as int),
))]
pub(crate) fn identifier_len(bytes: &[u8]) -> usize {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n<=bytes.len(),
            forall |i:int| 0<=i<n ==> name_byte(#[trigger] bytes@[i],i),
            forall |i:int| 0<=i<n ==> #[trigger] bytes@[i]<128,
        decreases bytes.len()-n,
    ))]
    while n < bytes.len() {
        match bytes[n] {
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => {}
            b'0'..=b'9' if n != 0 => {}
            _ => return n,
        }
        n += 1;
    }
    n
}

// A literal run ends at a delimiter, an escape or a physical newline.
// Long brackets have no escapes, so both stop bytes are ']'.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out<=bytes.len(),
        forall |i:int| 0<=i<out ==> !control(#[trigger] bytes@[i],delimiter,escape),
        out<bytes.len() ==> control(bytes@[out as int],delimiter,escape),
))]
pub(crate) fn literal_run(bytes: &[u8], delimiter: u8, escape: u8) -> usize {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n<=bytes.len(),
            forall |i:int| 0<=i<n ==> !control(#[trigger] bytes@[i],delimiter,escape),
        decreases bytes.len()-n,
    ))]
    while n < bytes.len() {
        let b = bytes[n];
        if b == delimiter || b == escape || matches!(b, b'\r' | b'\n') {
            return n;
        }
        n += 1;
    }
    n
}
