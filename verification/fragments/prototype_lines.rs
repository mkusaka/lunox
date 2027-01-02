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

// The ordinary machine ignores debug fields. At any descendant reached
// through a child index, publication preserves the same input program.
proof fn published_trace(a:Proto,b:Proto,path:Seq<int>,l:Layout,start:Snapshot,fuel:nat)
    requires same_executable(a,b),
    ensures trace_at(a,path,l,start,fuel)==trace_at(b,path,l,start,fuel),
    decreases path.len(),
{
    reveal(same_executable);
    if path.len()>0 && 0<=path[0]<a.protos@.len() {
        published_trace(a.protos@[path[0]],b.protos@[path[0]],path.drop_first(),l,start,fuel);
    }
}

closed spec fn trace_at(p:Proto,path:Seq<int>,l:Layout,start:Snapshot,fuel:nat) -> Option<Snapshot>
    decreases path.len(),
{
    if path.len()==0 { world_trace(l,start,p.code@,fuel) }
    else if 0<=path[0]<p.protos@.len() {
        trace_at(p.protos@[path[0]],path.drop_first(),l,start,fuel)
    } else { None }
}

} // verus!
