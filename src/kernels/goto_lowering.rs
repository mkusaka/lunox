//! Reserve and patch one lexical label's gotos.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    codegen::{Generator, Result, failure},
    kernels::emitter::jump,
    opcode::Opcode as Op,
};

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall |i:int| 0<=i<jumps.len() ==> start<=#[trigger] jumps@[i]<old(code).len(),
    ensures out.is_ok() ==> patched_label(old(code)@,final(code)@,jumps@,target as int),
))]
pub(crate) fn patch_label(
    code: &mut [u32],
    jumps: &[usize],
    start: usize,
    target: usize,
) -> Result<()> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=jumps.len(),
            forall |j:int| 0<=j<jumps.len() ==> start<=#[trigger] jumps@[j]<old(code).len(),
            patched_label(old(code)@,code@,jumps@.take(i as int),target as int),
        decreases jumps.len()-i,
    ))]
    while i < jumps.len() {
        let pc = jumps[i];
        debug_assert!(pc >= start);
        let word = jump(pc, target)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before=code@; }
        code[pc] = word;
        #[cfg(verus_keep_ghost)]
        proof! { patch_next(old(code)@,before,code@,jumps@,i as int,target as int); }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(jumps@.take(i as int) =~= jumps@); }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Generator<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@),
        ensures out.is_ok() ==> goto_words(old(self)@,final(self)@,level as int,out.unwrap() as int),
            level>old(self)@.top ==> out.is_err(),
    ))]
    pub(crate) fn reserve_goto(&mut self, level: usize) -> Result<usize> {
        if level > self.top {
            return failure("goto enters a local scope");
        }
        #[cfg(verus_keep_ghost)]
        proof! { same(self@); }
        if level < self.top {
            self.emit(Op::Close, level, 0, 0)?;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before=self@; }
        let pc = self.reserve_jump()?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost branched=self@; }
        if level == self.top {
            self.emit(Op::Close, 0, 1, 0)?;
        }
        #[cfg(verus_keep_ghost)]
        proof! { emitted_goto(old(self)@,before,branched,self@,level as int,pc as int); }
        Ok(pc)
    }
}
