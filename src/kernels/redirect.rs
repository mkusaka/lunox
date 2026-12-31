//! Kernels proved by verification/redirect.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// Hidden __call receivers keep their own ordinals. In a method call
// the first argument after those receivers is self, represented by 0.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_none() == (index<=extra),
        (out==Some(0)) == (method && index==extra+1),
        match out {
            None=>true,
            Some(n)=>n+extra+(if method { 1int } else { 0int })==index,
        },
))]
pub(crate) fn argument_position(index: usize, extra: usize, method: bool) -> Option<usize> {
    if index <= extra {
        None
    } else if method {
        Some(index - extra - 1)
    } else {
        Some(index - extra)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        count>=15 ==> out.is_none(),
        count<15 ==> out==Some((count+1) as u8) && out.unwrap()<=15,
))]
pub(crate) fn next_redirect(count: u8) -> Option<u8> {
    if count >= 15 { None } else { Some(count + 1) }
}
