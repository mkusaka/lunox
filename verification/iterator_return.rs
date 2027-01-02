//! Result transfer after the iterator has read its live index slot.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/at.rs"]
mod at_kernel;
use at_kernel::at;
#[path = "../src/kernels/iterator_return.rs"]
mod iterator_kernel;
use iterator_kernel::{iterator_prefix, iterator_results};

verus! {

#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub enum Value {
    Nil,
    Bool(bool),
    Other(u64),
}

type Values = Vec<Value>;

fn callback_return(index: Value, replies: &[Value], callback_slots: usize, return_slots: bool)
    -> (out: (Option<usize>, Values, Option<Value>))
    requires callback_slots > 0,
    ensures
        out.0 == if return_slots { Some((callback_slots - 1) as usize) } else { None },
        if replies.len() == 0 || replies@[0] is Nil {
            out.1@ == seq![Value::Nil] &&
            out.2 == if return_slots { Some(index) } else { None }
        } else {
            out.1@ == seq![index, replies@[0]] && out.2 is None
        }
{
    let prefix = iterator_prefix(callback_slots, return_slots);
    let (values, temporary) = iterator_results(index, at(replies, 0), return_slots);
    (prefix, values, temporary)
}

} // verus!
