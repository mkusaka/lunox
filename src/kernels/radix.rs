//! Kernels proved by verification/radix.rs.
#[cfg(verus_keep_ghost)]
use super::*;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires 2<=base<=36,
    ensures out==next(value,base,byte),
        out.is_some() ==> out.unwrap() as int ==
            (value as int * base as int + digit(byte)) % 18446744073709551616int,
))]
pub(crate) fn radix_step(value: u64, base: u32, byte: u8) -> Option<u64> {
    #[cfg(verus_keep_ghost)]
    proof! {
        project(value,base as u64,digit(byte) as u64);
    }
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
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires 2<=base<=36,
    ensures ({
        let parsed=prefix(bytes@,bytes@.len(),base);
        &&& out.is_some()==(bytes.len()>0 && parsed.is_some())
        &&& out.is_some() ==> out.unwrap()==(if negative {
            0u64.wrapping_sub(parsed.unwrap())
        } else { parsed.unwrap() }) as i64
    }),
))]
pub(crate) fn radix_integer(bytes: &[u8], base: u32, negative: bool) -> Option<i64> {
    if bytes.is_empty() {
        return None;
    }
    let mut value = 0u64;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            2<=base<=36, 0<bytes.len(), i<=bytes.len(),
            prefix(bytes@,i as nat,base)==Some(value),
        decreases bytes.len()-i,
    ))]
    while i < bytes.len() {
        let parsed = radix_step(value, base, bytes[i]);
        #[cfg(verus_keep_ghost)]
        proof! {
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
}
