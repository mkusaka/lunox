//! Fetch from the current PC, shared by raw and decoded program views.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_some()==(*old(pc)<code.len()),
        out.is_some() ==> out.unwrap()==code@[*old(pc) as int],
        *final(pc)==*old(pc)+(if *old(pc)<code.len() {1int} else {0int}),
))]
#[inline(always)]
pub(crate) fn fetch_at<T: Copy>(code: &[T], pc: &mut usize) -> Option<T> {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(code.len()<=usize::MAX);
    }
    let word = *code.get(*pc)?;
    *pc += 1;
    Some(word)
}
