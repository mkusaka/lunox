//! Kernels proved by verification/assignment.rs.
#[cfg(verus_keep_ghost)]
use super::*;

#[derive(Clone, Copy)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Place {
    Local(usize),
    Upvalue(usize),
    Index(usize, usize),
    Integer(usize, usize),
    Field(usize, usize),
    Upfield(usize, usize),
}

#[cfg_attr(verus_keep_ghost, verus_spec(index =>
    ensures match index {
        Some(i) => i as int == value as int,
        None => value < 0 || value > 255,
    },
))]
pub(crate) fn integer_key(value: i64) -> Option<u8> {
    u8::try_from(value).ok()
}

#[cfg_attr(verus_keep_ghost, verus_spec(direct =>
    ensures
        direct == (match truth {
            Some(left) => if conjunction { left } else { !left },
            None => false,
        }),
))]
pub(crate) fn key_falls_through(conjunction: bool, truth: Option<bool>) -> bool {
    match truth {
        Some(value) => value == conjunction,
        None => false,
    }
}

// Fixed CALL and VARARG counts are one-based. Even a discarded tail
// must execute, with C=1 rather than the open-results sentinel C=0.
#[cfg_attr(verus_keep_ghost, verus_spec(arity =>
    ensures
        match arity {
            Some(c) => c == (if prefix < total {total-prefix+1} else {1}) && c > 0,
            None => total == usize::MAX && prefix == 0,
        },
))]
pub(crate) fn adjusted_arity(total: usize, prefix: usize) -> Option<usize> {
    total.saturating_sub(prefix).checked_add(1)
}

// Rewrite both sides of an indexed target before the right-hand side
// runs. All conflicts with one later assignment share its temporary.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out==(overwritten(table(*old(earlier)),target)||overwritten(key(*old(earlier)),target)),
        rewritten(*old(earlier),*final(earlier),target,next),
))]
pub(crate) fn rewrite_conflict(earlier: &mut Place, target: Place, next: usize) -> bool {
    match (target, *earlier) {
        (Place::Local(r), Place::Index(table, key)) if r == table || r == key => {
            *earlier = Place::Index(
                if r == table { next } else { table },
                if r == key { next } else { key },
            );
        }
        (Place::Local(r), Place::Integer(table, key)) if r == table => {
            *earlier = Place::Integer(next, key);
        }
        (Place::Local(r), Place::Field(table, key)) if r == table => {
            *earlier = Place::Field(next, key);
        }
        (Place::Upvalue(i), Place::Upfield(table, key)) if i == table => {
            *earlier = Place::Field(next, key);
        }
        _ => return false,
    }
    true
}
