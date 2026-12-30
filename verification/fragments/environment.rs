//! Construct the lexical name set passed to a nested function.
use super::*;
use vstd::std_specs::iter::IteratorSpec;
verus! {
spec fn found(names:&HashSet<String>, name:Seq<char>) -> bool {
    exists|s:String| #[trigger] names@.contains(s) && s@==name
}
    fn add_name(names: &mut HashSet<String>, name: &str) -> (out: ())
        requires hash_set_inv(old(names)),
        ensures hash_set_inv(final(names)),
            forall |n:Seq<char>| found(final(names),n)==(found(old(names),n)||(name@==n && n!="_ENV"@)),
    {
        // START RUST
        if name == "_ENV" {
            return;
        }
        let key = name.to_owned();
        let ghost k = key;
        names.insert(key);
        // END RUST
        proof {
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

spec fn seen(history:Seq<&String>,name:Seq<char>) -> bool {
    exists |j:int| 0<=j<history.len() && history[j]@==name
}

proof fn covers(names:&HashSet<String>,r:Seq<&String>)
    requires r.unref().to_set()==names@,
    ensures forall |n:Seq<char>| found(names,n)==seen(r,n),
{
    assert forall |n:Seq<char>| found(names,n)==seen(r,n) by {
        if found(names,n) {
            let s=choose |s:String| #[trigger] names@.contains(s) && s@==n;
            assert(r.unref().contains(s));
            let i=choose |i:int| 0<=i<r.len() && r.unref()[i]==s;
            assert(r[i]@==n);
        }
        if seen(r,n) {
            let j=choose |j:int| 0<=j<r.len() && r[j]@==n;
            assert(r.unref()[j]==*r[j]);
            assert(r.unref().contains(*r[j]));
            assert(names@.contains(*r[j]));
        }
    }
}

    fn copy_outer(names: &HashSet<String>) -> (out: HashSet<String>)
        requires hash_set_inv(names),
        ensures hash_set_inv(&out), forall |n:Seq<char>| found(&out,n)==(found(names,n)&&n!="_ENV"@),
    {
        // START RUST
        let mut out = HashSet::new();
        let mut it = names.iter();
        proof { covers(names,it.remaining()); }
        loop
            invariant
                hash_set_inv(&out),
                !found(&out,"_ENV"@),
                forall |n:Seq<char>| n!="_ENV"@ ==> found(names,n)==(found(&out,n)||seen(it.remaining(),n)),
            decreases it.remaining().len(),
        {
            let ghost before = it.remaining();
            let Some(name) = it.next() else {
                assert(before.len()==0);
                return out;
            };
            assert(before =~= seq![name]+it.remaining());
            add_name(&mut out, name.as_str());
        }
        // END RUST
    }

spec fn prefix_captured(items:Seq<String>,i:int,n:Seq<char>) -> bool {
    exists |j:int| 0<=j<i && items[j]@==n
}
spec fn prefix_local(items:Seq<(String,usize)>,i:int,n:Seq<char>) -> bool {
    exists |j:int| 0<=j<i && items[j].0@==n
}

    fn child_environment(
        outer: &HashSet<String>,
        captures: &[String],
        locals: &[(String, usize)],
    ) -> (out: HashSet<String>)
        requires hash_set_inv(outer),
        ensures hash_set_inv(&out),
            forall |n:Seq<char>| found(&out,n)==(n!="_ENV"@ && (found(outer,n)
                || prefix_captured(captures@,captures.len() as int,n)
                || prefix_local(locals@,locals.len() as int,n))),
    {
        // START RUST
        let mut out = copy_outer(outer);
        let mut i = 0usize;
        while i < captures.len()
            invariant hash_set_inv(&out), i<=captures.len(),
                forall |n:Seq<char>| found(&out,n)==(n!="_ENV"@ && (found(outer,n)
                    || prefix_captured(captures@,i as int,n))),
            decreases captures.len()-i,
        {
            add_name(&mut out, captures[i].as_str());
            i += 1;
        }
        let mut j = 0usize;
        while j < locals.len()
            invariant hash_set_inv(&out), j<=locals.len(),
                forall |n:Seq<char>| found(&out,n)==(n!="_ENV"@ && (found(outer,n)
                    || prefix_captured(captures@,captures.len() as int,n)
                    || prefix_local(locals@,j as int,n))),
            decreases locals.len()-j,
        {
            add_name(&mut out, locals[j].0.as_str());
            j += 1;
        }
        out
        // END RUST
    }

pub(super) fn prepare(outer:&HashSet<String>,captures:&[String],locals:&[(String,usize)])
    -> (out:HashSet<String>)
    requires hash_set_inv(outer),
    ensures hash_set_inv(&out),
        forall |n:Seq<char>| available(locals@,captures@,outer,n) ==> #[trigger] visible(&out,n),
{
    let out = child_environment(outer,captures,locals);
    assert forall |n:Seq<char>| available(locals@,captures@,outer,n) implies #[trigger] visible(&out,n) by {
        lowering::newest(locals@,n,locals@.len());
        assert(found(&out,n)==(n!="_ENV"@ && (found(outer,n)
            || prefix_captured(captures@,captures.len() as int,n)
            || prefix_local(locals@,locals.len() as int,n))));
    }
    out
}
}
