//! The owned extra-argument list after binding the fixed parameter prefix.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    codegen::{Generator, Result},
    kernels::{
        arguments::{argument_gap, hole_prefix},
        function_parameters::{install_fixed_iter, install_fixed_prefix},
    },
    vm::Value,
};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

// The parameter slots and the run of argument holes are all nil now.
// Leave the leading holes in place and move only the suffix after them.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires 0<fixed, fixed+holes<=old(args).len(),
        forall |i:int| 0<=i<fixed+holes ==> #[trigger] old(args)@[i]==Value::Nil,
    ensures final(args)@==old(args)@.skip(fixed as int),
))]
pub(crate) fn sparse_tail(args: &mut Vec<Value>, fixed: usize, holes: usize) {
    let gap = argument_gap(fixed, holes);
    let keep = args.len() - (gap.end - gap.start);
    let mut i = gap.start;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall |j:int| 0<=j<holes implies #[trigger] args@[j]==old(args)@[j+fixed] by {
            assert(old(args)@[j]==Value::Nil && old(args)@[j+fixed]==Value::Nil);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant holes<=i<=keep, args.len()==old(args).len()==keep+fixed, 0<fixed,
            forall |j:int| 0<=j<i ==> #[trigger] args@[j]==old(args)@[j+fixed],
            forall |j:int| i+fixed<=j<args.len() ==> #[trigger] args@[j]==old(args)@[j],
        decreases keep-i,
    ))]
    while i < keep {
        args.swap(i, i + fixed);
        i += 1;
    }
    args.truncate(keep);
    #[cfg(verus_keep_ghost)]
    proof! { assert(args@ =~= old(args)@.skip(fixed as int)); }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires args.obeys_prophetic_iter_laws(),
        forall |i:int| 0<=i<args.remaining().len() ==> #[trigger] args.produces()[i],
    ensures out@==if variadic {args.remaining()} else {Seq::<Value>::empty()},
))]
pub(crate) fn iter_tail(args: std::vec::IntoIter<Value>, variadic: bool) -> Vec<Value> {
    if variadic { args.collect() } else { Vec::new() }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(regs).len()==0, forall |v:Value| #[trigger] wrap.requires((v,)),
    ensures out@==extras(args@,fixed as int,variadic), final(regs).len()==fixed,
        forall |i:int| 0<=i<fixed ==> wrap.ensures((padded_arg(args@,i),),#[trigger] final(regs)@[i]),
))]
pub(crate) fn bind_arguments<R>(
    mut args: Vec<Value>,
    fixed: usize,
    variadic: bool,
    regs: &mut Vec<R>,
    wrap: impl Fn(Value) -> R,
) -> Vec<Value> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost original=args@; }
    if variadic && fixed != 0 && fixed < args.len() {
        let slice = &args[fixed..];
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost suffix=slice@; }
        #[cfg(verus_keep_ghost)]
        proof! { assert(suffix =~= original.skip(fixed as int)); }
        let holes = hole_prefix(slice);
        if holes != 0 {
            install_fixed_prefix(args.as_mut_slice(), fixed, regs, &wrap);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall |i:int| 0<=i<fixed+holes implies #[trigger] args@[i]==Value::Nil by {
                    if i>=fixed {
                        assert(args@[i]==original[i] && original[i]==suffix[i-fixed]);
                        assert(suffix[i-fixed]==Value::Nil);
                    }
                }
                assert forall |i:int| 0<=i<fixed implies wrap.ensures((padded_arg(original,i),),#[trigger] regs@[i]) by {
                    assert(padded_arg(original,i)==original[i]);
                }
                assert(args@.skip(fixed as int) =~= original.skip(fixed as int));
            }
            sparse_tail(&mut args, fixed, holes);
            return args;
        }
    }
    iter_tail(install_fixed_iter(args, fixed, regs, &wrap), variadic)
}

// Numeric writes performed by table.pack before publishing its count.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct PackedFields {
    tail: std::vec::IntoIter<Value>,
    index: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PackedFields {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires args.len()<=i64::MAX, args.len()<usize::MAX,
        ensures out.ready(), out.index()==0, out.remaining()==args@,
    ))]
    pub(crate) fn new(args: Vec<Value>) -> Self {
        Self {
            tail: args.into_iter(),
            index: 0,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires old(self).ready(),
        ensures final(self).ready(),
            if old(self).remaining().len()==0 {
                out.is_none() && final(self).index()==old(self).index() && final(self).remaining()==old(self).remaining()
            } else {
                out==Some(((old(self).index()+1) as i64,old(self).remaining()[0]))
                && final(self).index()==old(self).index()+1
                && final(self).remaining()==old(self).remaining().drop_first()
            },
    ))]
    pub(crate) fn next_field(&mut self) -> Option<(i64, Value)> {
        let value = self.tail.next()?;
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(PackedFields::ready);
            reveal(PackedFields::remaining);
            assert(0<old(self).remaining().len());
            assert(old(self).index + old(self).remaining().len() < usize::MAX);
            assert(self.index==old(self).index);
            assert(self.index<usize::MAX);
        }
        self.index += 1;
        Some((self.index as i64, value))
    }
}

#[cfg(verus_keep_ghost)]
verus! {
impl PackedFields {
    pub(crate) closed spec fn index(&self) -> int { self.index as int }
    pub(crate) closed spec fn remaining(&self) -> Seq<Value> { self.tail.remaining() }
    #[verifier::prophetic]
    pub(crate) closed spec fn ready(&self) -> bool {
        &&& self.tail.obeys_prophetic_iter_laws()
        &&& self.index+self.remaining().len()<=i64::MAX
        &&& self.index+self.remaining().len()<usize::MAX
        &&& forall |i:int| 0<=i<self.remaining().len() ==> #[trigger] self.tail.produces()[i]
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@) || (name.is_some() && prelude_sane(old(g)@)),
    ensures out.is_ok() ==> sane(final(g)@)
        && child_prologue(old(g)@,final(g)@,match name { Some(n)=>Some(n@), None=>None }),
))]
pub(crate) fn child_vararg_entry(g: &mut Generator<'_>, name: Option<&str>) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost a=g@; }
    // Fixed parameters are visible at PC zero, the variadic slot at PC one.
    g.begin_locals();
    if let Some(name) = name {
        g.register(g.top)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost ready=g@; }
        g.emit_vararg_prep()?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prep=g@; }
        #[cfg(verus_keep_ghost)]
        proof! { vararg_prep_grows(ready,prep); }
        let label = if name.is_empty() {
            "(vararg table)"
        } else {
            name
        };
        g.bind_child_slot(label.to_owned());
        #[cfg(verus_keep_ghost)]
        proof! { entry_words(a,ready,prep,g@,name@); }
    } else {
        #[cfg(verus_keep_ghost)]
        proof! { no_entry_words(a); }
    }
    g.begin_locals();
    Ok(())
}
