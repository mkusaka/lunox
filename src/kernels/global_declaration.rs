//! A checked store has a live read target and an independently prepared write target.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    codegen::{Generator, Result},
    compiler::Expr,
    kernels::{
        assignment::Place,
        expression::{global, read},
        statement::{adjust, store as emit_store},
    },
};

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top<=temp, !(place is Local), value<temp,
        lowered_frame::place_frame(place,old(g)@.stack),
    ensures out.is_ok() ==> checked_store_words(old(g)@, final(g)@, name@, place, key as int,
        temp as int, value as int),
))]
fn checked_store(
    g: &mut Generator<'_>,
    name: &str,
    place: Place,
    key: usize,
    temp: usize,
    value: usize,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    g.register(temp)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost registered = g@; }
    // An indirect check reevaluates _ENV, not the saved receiver.
    let check = if matches!(place, Place::Index(..)) {
        let mut scratch = temp;
        global(g, name, &mut scratch)?.0
    } else {
        place
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost addressed = g@; }
    read(g, temp, check)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost loaded = g@; }
    g.emit_global_check(temp, key)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost checked = g@; }
    emit_store(g, place, value)?;
    #[cfg(verus_keep_ghost)]
    proof! { checked_store_order(start, registered, addressed, loaded, checked, g@,
    name@, check, place, key as int, temp as int, value as int); }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= 255,
    ensures out.is_ok() ==> declaration_words(old(g)@, final(g)@, names@, es@),
))]
#[inline(never)]
pub(crate) fn global_declaration(
    g: &mut Generator<'_>,
    names: &[String],
    es: &[Expr],
) -> Result<()> {
    let mut next = g.top;
    let mut places = Vec::with_capacity(names.len());
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost start = g@;
        let ghost mut prior: Seq<Prepared> = Seq::empty();
    }
    #[cfg(verus_keep_ghost)]
    proof! { same(start); no_prepared(start,names@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= names.len(), start == old(g)@, start.top <= next <= 255,
            grows(start,g@), prepared(start,g@,names@,prior,next as int),
            prior.len()==i, places.len()==i,
            forall |j:int| 0<=j<i ==> #[trigger] places@[j]==(prior[j].place,prior[j].key)
                && lowered_frame::place_frame(places@[j].0,g@.stack),
        decreases names.len()-i,
    ))]
    while i < names.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = g@; let ghost lo = next; }
        let (place, key) = global(g, &names[i], &mut next)?;
        places.push((place, key));
        #[cfg(verus_keep_ghost)]
        proof! {
            grown(start,before,g@);
            let p = Prepared { before, after:g@, place, key, lo:lo as int, hi:next as int };
            extend_prepared(start,names@,prior,p);
            prior = prior.push(p);
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost prepared_gen = g@; }
    adjust(g, es, next, names.len())?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost rhs = g@;
        let ghost mut checks: Seq<CheckRange> = Seq::empty();
    }
    #[cfg(verus_keep_ghost)]
    proof! { grown(start,prepared_gen,rhs); no_check(rhs,names@,prior,next as int); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= names.len(), start == old(g)@, grows(start,g@), start.top <= next <= 255,
            grows(prepared_gen,rhs), adjusted(prepared_gen,rhs,es@,next as int,names.len() as int),
            prepared(start,prepared_gen,names@,prior,next as int),
            names.len()==prior.len()==places.len(),
            names.len()>0 ==> next+names.len()<=rhs.stack<=g@.stack<=255,
            checks.len()==names.len()-i, checked(rhs,g@,names@,prior,checks,next as int),
            forall |j:int| 0<=j<names.len() ==> #[trigger] places@[j]==(prior[j].place,prior[j].key)
                && lowered_frame::place_frame(places@[j].0,g@.stack),
        decreases i,
    ))]
    while i != 0 {
        i -= 1;
        let (place, key) = places[i];
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = g@; }
        #[cfg(verus_keep_ghost)]
        proof! {
            prepared_not_local(start,prepared_gen,names@,prior,next as int,i as int);
            assert(places@[i as int]==(prior[i as int].place,prior[i as int].key));
            assert(g@.top==start.top) by { reveal(grows); reveal(later); }
        }
        checked_store(g, &names[i], place, key, next + i + 1, next + i)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            checked_store_grows(before,g@,names@[i as int]@,place,key as int,next+i+1int,next+i);
            grown(start,before,g@);
            let q = CheckRange { before, after:g@ };
            extend_check(rhs,names@,prior,checks,q,next as int);
            checks = checks.push(q);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! { full_declaration(start,g@,names@,es@,prior,prepared_gen,rhs,checks,next as int); }
    Ok(())
}
