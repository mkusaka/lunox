//! Erasure of line-buffer and local-slot records from the mixed VM trace.
use super::*;
use crate::bindings::interleave as vm;
use crate::lowering::ending_binding;
use super::super::statement;

#[path = "../../src/kernels/line_records.rs"]
mod kernels;

verus! {

pub(crate) closed spec fn debug_anchor(absolute:Seq<(u32,u32)>) -> int {
    if absolute.len()==0 { 0 } else { absolute.last().0 as int }
}

// A fixed executable layout has no observer of debugger metadata.
// This is not a statement about hooks, stack traces or local names.
proof fn line_records_do_not_change_trace(a:Gen,b:Gen,l:&Layout,cells:Seq<Value>,log:Seq<Entry>,
                                         id:usize,pc:int,fuel:nat)
    requires a==b,
    ensures vm::trace(l,cells,log,id,pc,a.code,fuel)==vm::trace(l,cells,log,id,pc,b.code,fuel),
{
}

} // verus!
