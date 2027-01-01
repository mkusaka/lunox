//! Result transfer after the iterator has read its live index slot.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/at.rs"]
mod at_kernel;
use at_kernel::at;
#[path = "../src/kernels/iterator_return.rs"]
mod iterator_kernel;
use iterator_kernel::iterator_results;

verus! {

#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub enum Value {
    Nil,
    Bool(bool),
    Other(u64),
}

type Values = Vec<Value>;

fn callback_return(index: Value, replies: &[Value], return_slots: bool)
    -> (out: (Values, Option<Value>))
    ensures
        if replies.len() == 0 || replies@[0] is Nil {
            out.0@ == seq![Value::Nil] &&
            out.1 == if return_slots { Some(index) } else { None }
        } else {
            out.0@ == seq![index, replies@[0]] && out.1 is None
        }
{
    iterator_results(index, at(replies, 0), return_slots)
}

} // verus!
