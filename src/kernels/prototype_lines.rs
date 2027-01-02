//! Publish debug records separately from the executable prototype.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    chunk::{Constant, MAX_SHORT_STRING, Proto},
    codegen::{Generator, Lowered},
};
use std::rc::Rc;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Generator<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires forall |name:String| #[trigger] bytes.requires((name,)),
            forall |captures:Vec<String>| #[trigger] names.requires((captures,)),
        ensures same_executable(self.proto, out.proto), out.children@ == self.children@,
            out.proto.line_defined==self.proto.line_defined,
            self.lines.is_some() && line_buffer_ready(self.proto.debug,self.proto.line_defined,
                self.previous_line,self.proto.code.len() as int) ==>
                records_flushed(self.proto.debug,out.proto.debug,self.proto.line_defined,self.line,self.proto.code.len() as int),
            out.proto.constants@ == self.proto.constants@,
            out.proto.protos@ == self.proto.protos@,
    ))]
    pub(crate) fn finish_with_names(
        mut self,
        bytes: impl Fn(String) -> Vec<u8>,
        names: impl FnOnce(Vec<String>) -> Vec<Option<Vec<u8>>>,
    ) -> Lowered {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = self.proto; }
        self.finish_debug(bytes, names);
        #[cfg(verus_keep_ghost)]
        proof! { same_children(before,self.proto); }
        Lowered {
            proto: self.proto,
            children: self.children,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Proto {
    // Scanner owners are part of source loading, not debug metadata: %p
    // can observe their sharing. Use the same lookup at every child.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires forall |b:&Rc<Vec<u8>>| #[trigger] lookup.requires((b,)),
        ensures same_executable(*old(self),*final(self)),
        decreases *old(self),
    ))]
    pub(crate) fn bind_literal_owners(
        &mut self,
        lookup: &impl Fn(&Rc<Vec<u8>>) -> Option<Rc<Vec<u8>>>,
    ) {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i<=self.constants.len(), self.constants.len()==old(self).constants.len(),
                forall |b:&Rc<Vec<u8>>| #[trigger] lookup.requires((b,)),
                forall |j:int| 0<=j<self.constants.len() ==>
                    constant_key(#[trigger] self.constants@[j])==constant_key(old(self).constants@[j]),
            decreases self.constants.len()-i,
        ))]
        while i < self.constants.len() {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost before = self.constants@; }
            let owner = match &self.constants[i] {
                Constant::Bytes(bytes) if bytes.len() > MAX_SHORT_STRING => match lookup(bytes) {
                    Some(owner) if bytes.as_slice() == owner.as_slice() => {
                        #[cfg(verus_keep_ghost)]
                        proof! { assert(bytes@ =~= owner@); }
                        Some(owner)
                    }
                    _ => None,
                },
                _ => None,
            };
            if let Some(owner) = owner {
                self.constants[i] = Constant::Bytes(owner);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(constant_key(self.constants@[i as int])==constant_key(before[i as int]));
                assert forall |j:int| 0<=j<self.constants.len() implies
                    constant_key(#[trigger] self.constants@[j])==constant_key(old(self).constants@[j]) by {
                    assert(constant_key(before[j])==constant_key(old(self).constants@[j]));
                }
            }
            i += 1;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i<=self.protos.len(), self.protos.len()==old(self).protos.len(),
                same_header(*old(self),*self),
                forall |b:&Rc<Vec<u8>>| #[trigger] lookup.requires((b,)),
                forall |j:int| 0<=j<i ==> same_executable(old(self).protos@[j],#[trigger] self.protos@[j]),
                forall |j:int| i<=j<self.protos.len() ==> #[trigger] self.protos@[j]==old(self).protos@[j],
            decreases self.protos.len()-i,
        ))]
        while i < self.protos.len() {
            self.protos[i].bind_literal_owners(lookup);
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! { reveal(same_executable); }
    }
}
