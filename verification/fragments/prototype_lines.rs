//! Executable projection used by source prototype publication.
use super::*;

#[path = "../../src/kernels/prototype_lines.rs"]
mod kernels;

verus! {

// Executable model: constants use Lua byte equality here. Scanner owner
// identities remain installed in production; this projection does not
// identify their %p answers, which belong to the call replies.
pub(super) open spec fn same_header(a:Proto,b:Proto) -> bool {
    a.code@==b.code@ && a.flags==b.flags && a.num_params==b.num_params
    && a.max_stack==b.max_stack && a.upvalues@==b.upvalues@
    && a.constants@.len()==b.constants@.len()
    && forall |i:int| 0<=i<a.constants@.len() ==>
        constant_key(#[trigger] a.constants@[i])==constant_key(#[trigger] b.constants@[i])
}

pub(crate) closed spec fn same_executable(a:Proto,b:Proto) -> bool
    decreases a,
{
    &&& same_header(a,b)
    &&& a.protos@.len()==b.protos@.len()
    &&& forall |i:int| 0<=i<a.protos@.len() ==>
        same_executable(#[trigger] a.protos@[i],#[trigger] b.protos@[i])
}

pub(crate) proof fn published_header(a:Proto,b:Proto)
    requires same_executable(a,b),
    ensures a.code@==b.code@, a.flags==b.flags, a.num_params==b.num_params,
        a.max_stack==b.max_stack, a.upvalues@==b.upvalues@,
{ reveal(same_executable); }

pub(crate) proof fn published_children(a:Proto,b:Proto)
    requires same_executable(a,b),
    ensures a.protos.len()==b.protos.len(),
        forall |i:int| 0<=i<a.protos.len() ==> same_executable(#[trigger] a.protos@[i],#[trigger] b.protos@[i]),
{ reveal(same_executable); }

pub(crate) proof fn published_constants(a:Proto,b:Proto)
    requires same_executable(a,b),
    ensures a.constants.len()==b.constants.len(),
        forall |i:int| 0<=i<a.constants.len() ==> same_constant(#[trigger] a.constants@[i],b.constants@[i]),
{ reveal(same_executable); reveal(same_constant); }

pub(super) proof fn same_children(a:Proto,b:Proto)
    requires same_header(a,b), a.protos@==b.protos@,
    ensures same_executable(a,b),
    decreases a,
{
    reveal(same_executable);
    assert forall |i:int| 0<=i<a.protos@.len() implies
        same_executable(#[trigger] a.protos@[i],#[trigger] b.protos@[i]) by {
        same_children(a.protos@[i],b.protos@[i]);
    }
}

pub(crate) closed spec fn prototype_at(p:Proto,path:Seq<int>) -> Option<Proto>
    decreases path.len(),
{
    if path.len()==0 { Some(p) }
    else if 0<=path[0]<p.protos.len() { prototype_at(p.protos@[path[0]],path.drop_first()) }
    else { None }
}

pub(crate) proof fn prototype_root(p:Proto)
    ensures prototype_at(p,Seq::empty())==Some(p),
{}

// Finishing debug records and publishing literal owners preserve the
// executable projection along every valid child path, not only the root.
pub(crate) proof fn executable_at(raw:Proto,p:Proto,path:Seq<int>)
    requires same_executable(raw,p),
    ensures prototype_at(raw,path).is_some()==prototype_at(p,path).is_some(),
        prototype_at(raw,path).is_some() ==>
            same_executable(prototype_at(raw,path).unwrap(),prototype_at(p,path).unwrap()),
    decreases path.len(),
{
    published_children(raw,p);
    if path.len()>0 && 0<=path[0]<raw.protos.len() {
        executable_at(raw.protos@[path[0]],p.protos@[path[0]],path.drop_first());
    }
}

closed spec fn trace_at(p:Proto,path:Seq<int>,l:Layout,start:Snapshot,fuel:nat) -> Option<Snapshot> {
    match prototype_at(p,path) {
        Some(child) => world_trace(l,start,child.code@,fuel),
        None => None,
    }
}

proof fn published_trace(a:Proto,b:Proto,path:Seq<int>,l:Layout,start:Snapshot,fuel:nat)
    requires same_executable(a,b),
    ensures trace_at(a,path,l,start,fuel)==trace_at(b,path,l,start,fuel),
{
    executable_at(a,b,path);
    if let Some(raw)=prototype_at(a,path) {
        published_header(raw,prototype_at(b,path).unwrap());
    }
}

} // verus!
