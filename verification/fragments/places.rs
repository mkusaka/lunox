//! Assignment targets and the conflicts between them.
use vstd::prelude::*;

#[path = "../../src/kernels/assignment.rs"]
mod kernels;
pub(crate) use kernels::*;

verus! {
#[derive(Clone,Copy,PartialEq,Eq,Structural)]
pub(crate) enum Source { Reg(usize), Up(usize), Literal(usize), Text(usize), Absent }

pub(crate) open spec fn table(place:Place) -> Source {
    match place {
        Place::Index(t,_)|Place::Integer(t,_)|Place::Field(t,_)=>Source::Reg(t),
        Place::Upfield(t,_)=>Source::Up(t),
        _=>Source::Absent,
    }
}

pub(crate) open spec fn key(place:Place) -> Source {
    match place {
        Place::Index(_,k)=>Source::Reg(k),
        Place::Integer(_,k)=>Source::Literal(k),
        Place::Field(_,k)|Place::Upfield(_,k)=>Source::Text(k),
        _=>Source::Absent,
    }
}

pub(crate) open spec fn overwritten(src:Source,target:Place) -> bool {
    match (src,target) {
        (Source::Reg(i),Place::Local(j))=>i==j,
        (Source::Up(i),Place::Upvalue(j))=>i==j,
        _=>false,
    }
}

pub(crate) open spec fn redirect(src:Source,target:Place,next:usize) -> Source {
    if overwritten(src,target) {Source::Reg(next)} else {src}
}

pub(crate) open spec fn rewritten(before:Place,after:Place,target:Place,next:usize) -> bool {
    &&& table(after)==redirect(table(before),target,next)
    &&& key(after)==redirect(key(before),target,next)
    &&& !overwritten(table(before),target) && !overwritten(key(before),target) ==> before==after
}

}
