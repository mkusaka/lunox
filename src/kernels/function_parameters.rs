//! Compiler parameter names and the two runtime paths that fill their slots.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    codegen::Result,
    kernels::{emitter::byte, statement::parameter_slots},
    vm::Value,
};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_ok() ==> ({ let (n, slots)=out.unwrap();
        n==params.len() && slots@.len()==params.len()
        && forall |j:int| 0<=j<params.len() ==> (#[trigger] slots@[j]).1==j && slots@[j].0@==params@[j]@
    }),
))]
pub(crate) fn parameter_layout(params: &[String]) -> Result<(u8, Vec<(String, usize)>)> {
    Ok((byte(params.len())?, parameter_slots(params)))
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires old(regs).len()==0, fixed<=old(args).len(), forall |v:Value| #[trigger] wrap.requires((v,)),
    ensures final(regs).len()==fixed, final(args).len()==old(args).len(),
        forall |i:int| 0<=i<fixed ==> #[trigger] final(args)@[i]==Value::Nil,
        forall |i:int| fixed<=i<final(args).len() ==> #[trigger] final(args)@[i]==old(args)@[i],
        forall |i:int| 0<=i<fixed ==> wrap.ensures((old(args)@[i],),#[trigger] final(regs)@[i]),
))]
pub(crate) fn install_fixed_prefix<R>(
    args: &mut [Value],
    fixed: usize,
    regs: &mut Vec<R>,
    wrap: &impl Fn(Value) -> R,
) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=fixed<=args.len()==old(args).len(), regs.len()==i,
            forall |v:Value| #[trigger] wrap.requires((v,)),
            forall |j:int| 0<=j<i ==> #[trigger] args@[j]==Value::Nil,
            forall |j:int| i<=j<args.len() ==> #[trigger] args@[j]==old(args)@[j],
            forall |j:int| 0<=j<i ==> wrap.ensures((old(args)@[j],),#[trigger] regs@[j]),
        decreases fixed-i,
    ))]
    while i < fixed {
        let mut value = Value::Nil;
        std::mem::swap(&mut args[i], &mut value);
        regs.push(wrap(value));
        i += 1;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(tail =>
    requires old(regs).len()==0, forall |v:Value| #[trigger] wrap.requires((v,)),
    ensures final(regs).len()==fixed,
        forall |i:int| 0<=i<fixed ==> wrap.ensures((padded_arg(args@,i),),#[trigger] final(regs)@[i]),
        tail.obeys_prophetic_iter_laws(), tail.remaining()==args@.skip(min_int(fixed as int,args@.len() as int)),
        forall |j:int| 0<=j<tail.remaining().len() ==> #[trigger] tail.produces()[j],
))]
pub(crate) fn install_fixed_iter<R>(
    args: Vec<Value>,
    fixed: usize,
    regs: &mut Vec<R>,
    wrap: &impl Fn(Value) -> R,
) -> std::vec::IntoIter<Value> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost original=args@; }
    let mut tail = args.into_iter();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=fixed, regs.len()==i, original==args@,
            forall |v:Value| #[trigger] wrap.requires((v,)),
            forall |j:int| 0<=j<i ==> wrap.ensures((padded_arg(original,j),),#[trigger] regs@[j]),
            tail.obeys_prophetic_iter_laws(), tail.remaining()==original.skip(min_int(i as int,original.len() as int)),
            forall |j:int| 0<=j<tail.remaining().len() ==> #[trigger] tail.produces()[j],
        decreases fixed-i,
    ))]
    while i < fixed {
        let value = tail.next().unwrap_or(Value::Nil);
        #[cfg(verus_keep_ghost)]
        proof! { assert(value==padded_arg(original,i as int)); }
        regs.push(wrap(value));
        i += 1;
    }
    tail
}
