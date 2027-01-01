//! Main's _ENV descriptor and the hidden-frame instruction at PC zero.
use super::*;
use crate::bindings::variadic;
use crate::lowering::fixed::sequence::Upvalue;

#[path = "../../src/kernels/main_lowering.rs"]
mod kernels;

verus! {

// The hidden-extra-argument layout is already installed by the caller
// before VARARGPREP. The instruction leaves fixed cells and the _ENV
// cell intact and enters the body at PC one.
proof fn main_entry(a:Gen,b:Gen,l:&Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize)
    requires emits_vararg_prep(a,b), a.code.len()==0, l.fixed==0,
        vm::valid(l,cells,log,id,0,b.code),
    ensures vm::trace(l,cells,log,id,0,b.code,1)==Some((cells,log,id,1)),
{
    variadic::prep_keeps_cells(l,cells,b.code[0]);
    reveal_with_fuel(vm::trace,2);
}

} // verus!
