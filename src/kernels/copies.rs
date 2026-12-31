//! Kernels proved by verification/copies.rs.
#[cfg(verus_keep_ghost)]
use super::*;

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(shared =>
    ensures shared == (length<=40),
))]
pub(crate) fn shared_identity(length: usize) -> bool {
    length <= 40
}

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_none()==(last==i64::MAX),
        out.is_some() ==> out.unwrap()>last && out.unwrap()>=2
            && out.unwrap()==if last<1 { 2int } else { last+1 },
))]
pub(crate) fn next_copy(last: i64) -> Option<i64> {
    last.max(1).checked_add(1)
}

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(live =>
    ensures live==(strong>0),
))]
pub(crate) fn owner_alive(strong: usize) -> bool {
    strong != 0
}

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(keep =>
    requires old(released).len()<usize::MAX,
    ensures
        keep==(live!=0 || alias),
        final(released)@==if live==0 && !alias { old(released)@.push(id) } else { old(released)@ },
))]
pub(crate) fn retain_copy(released: &mut Vec<i64>, id: i64, live: usize, alias: bool) -> bool {
    if live == 0 && !alias {
        released.push(id);
        false
    } else {
        true
    }
}
