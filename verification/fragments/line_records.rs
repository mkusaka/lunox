//! Erasure of line-buffer and local-slot records from the mixed VM trace.
use super::*;
use crate::bindings::interleave as vm;
use crate::lowering::ending_binding;
use super::super::statement;
use super::super::published_lines::{append_keeps_lines,append_line,resolve_line};

#[path = "../../src/kernels/line_records.rs"]
mod kernels;

verus! {

pub(crate) closed spec fn debug_anchor(absolute:Seq<(u32,u32)>) -> int {
    if absolute.len()==0 { 0 } else { absolute.last().0 as int }
}

pub(crate) closed spec fn line_buffer_ready(d:DebugInfo,base:u32,previous:u32,end:int) -> bool {
    &&& d.line_deltas.len()<=end<=u32::MAX
    &&& debug_anchor(d.absolute_lines@)<=d.line_deltas.len()
    &&& forall |pc:int| 0<=pc<d.line_deltas.len() ==> {
        let at=#[trigger] resolve_line(d.line_deltas@,d.absolute_lines@,base,pc);
        at.is_some() && 0<=at.unwrap()<=u32::MAX
    }
    &&& resolve_line(d.line_deltas@,d.absolute_lines@,base,d.line_deltas.len() as int-1)==Some(previous as int)
}

pub(crate) open spec fn records_flushed(a:DebugInfo,b:DebugInfo,base:u32,line:u32,end:int) -> bool {
    &&& b.line_deltas.len()==end
    &&& forall |i:int| 0<=i<end ==> #[trigger] resolve_line(b.line_deltas@,b.absolute_lines@,base,i)
        == if i<a.line_deltas.len() {resolve_line(a.line_deltas@,a.absolute_lines@,base,i)} else {Some(line as int)}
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
