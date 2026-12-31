//! Construct the lexical name set passed to a nested function.
use super::*;

#[path = "../../src/kernels/environment.rs"]
mod kernels;
pub(crate) use kernels::*;
use vstd::std_specs::iter::IteratorSpec;
verus! {
pub(crate) open spec fn found(names:&HashSet<String>, name:Seq<char>) -> bool {
    exists|s:String| #[trigger] names@.contains(s) && s@==name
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

pub(crate) open spec fn prefix_captured(items:Seq<String>,i:int,n:Seq<char>) -> bool {
    exists |j:int| 0<=j<i && items[j]@==n
}
pub(crate) open spec fn prefix_local(items:Seq<(String,usize)>,i:int,n:Seq<char>) -> bool {
    exists |j:int| 0<=j<i && items[j].0@==n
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
