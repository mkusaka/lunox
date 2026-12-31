//! Kernels proved by verification/fragments/environment.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::collections::HashSet;

// Name membership is separate from lexical register order. In particular,
// _ENV is always resolvable and needs no entry in the outer set.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires hash_set_inv(old(names)),
    ensures hash_set_inv(final(names)),
        forall |n:Seq<char>| found(final(names),n)==(found(old(names),n)||(name@==n && n!="_ENV"@)),
))]
pub(crate) fn add_name(names: &mut HashSet<String>, name: &str) {
    if name == "_ENV" {
        return;
    }
    let key = name.to_owned();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost k = key;
    }
    names.insert(key);
    #[cfg(verus_keep_ghost)]
    proof! {
        if names@.contains(k) { assert(found(names,name@)); }
        else { assert(found(old(names),name@)); }
        assert forall |n:Seq<char>| found(names,n)==(found(old(names),n)||name@==n) by {
            if found(old(names),n) {
                let s = choose |s:String| #[trigger] old(names)@.contains(s) && s@==n;
                assert(names@.contains(s));
            }
            if found(names,n) {
                let s = choose |s:String| #[trigger] names@.contains(s) && s@==n;
                assert(old(names)@.contains(s) || s==k);
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires hash_set_inv(names),
    ensures hash_set_inv(&out), forall |n:Seq<char>| found(&out,n)==(found(names,n)&&n!="_ENV"@),
))]
pub(crate) fn copy_outer(names: &HashSet<String>) -> HashSet<String> {
    let mut out = HashSet::new();
    let mut it = names.iter();
    #[cfg(verus_keep_ghost)]
    proof! {
        covers(names,it.remaining());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            hash_set_inv(&out),
            !found(&out,"_ENV"@),
            forall |n:Seq<char>| n!="_ENV"@ ==> found(names,n)==(found(&out,n)||seen(it.remaining(),n)),
        decreases it.remaining().len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = it.remaining();
        }
        let Some(name) = it.next() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(before.len()==0);
            }
            return out;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(before =~= seq![name]+it.remaining());
        }
        add_name(&mut out, name.as_str());
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires hash_set_inv(outer),
    ensures hash_set_inv(&out),
        forall |n:Seq<char>| found(&out,n)==(n!="_ENV"@ && (found(outer,n)
            || prefix_captured(captures@,captures.len() as int,n)
            || prefix_local(locals@,locals.len() as int,n))),
))]
pub(crate) fn child_environment(
    outer: &HashSet<String>,
    captures: &[String],
    locals: &[(String, usize)],
) -> HashSet<String> {
    let mut out = copy_outer(outer);
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant hash_set_inv(&out), i<=captures.len(),
            forall |n:Seq<char>| found(&out,n)==(n!="_ENV"@ && (found(outer,n)
                || prefix_captured(captures@,i as int,n))),
        decreases captures.len()-i,
    ))]
    while i < captures.len() {
        add_name(&mut out, captures[i].as_str());
        i += 1;
    }
    let mut j = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant hash_set_inv(&out), j<=locals.len(),
            forall |n:Seq<char>| found(&out,n)==(n!="_ENV"@ && (found(outer,n)
                || prefix_captured(captures@,captures.len() as int,n)
                || prefix_local(locals@,j as int,n))),
        decreases locals.len()-j,
    ))]
    while j < locals.len() {
        add_name(&mut out, locals[j].0.as_str());
        j += 1;
    }
    out
}
