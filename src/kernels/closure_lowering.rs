//! Install a lowered child, and bind slots visible during child lowering.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    chunk::Proto,
    codegen::{Generator, Result},
    opcode::Opcode as Op,
};

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == match variadic {
        None => 0,
        Some(name) => if name@.len()==0 || indexed {1u8} else {2u8},
    },
))]
pub(crate) fn child_vararg_flags(variadic: Option<&str>, indexed: bool) -> u8 {
    match variadic {
        None => 0,
        Some(name) if name.is_empty() || indexed => 1,
        Some(_) => 2,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Generator<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@), dest<old(self)@.stack, lowered_frame::framed(child),
            lowered_frame::capture_fits(child,old(self)@.stack), captures_named(old(self)@,child),
        ensures final(self).proto.protos@ == old(self).proto.protos@.push(child),
            final(self).line == old(self).line,
            out.is_ok() ==> installs_child(old(self)@,final(self)@,dest as int,old(self).proto.protos.len() as int)
                && closure_range(final(self)@.code,old(self)@.code.len() as int,final(self)@.code.len() as int,
                    old(self).proto.protos.len() as int,final(self).proto.protos.len() as int)
                && closures_marked(final(self)@.code.skip(old(self)@.code.len() as int),final(self).proto.protos@,
                    scanned_flags(final(self).proto.protos@,old(self).proto.protos.len() as int)),
    ))]
    pub(crate) fn install_child(&mut self, child: Proto, dest: usize, end_line: u32) -> Result<()> {
        let index = self.proto.protos.len();
        self.proto.protos.push(child);
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(sane);
            assert(self@==(Gen {children:old(self)@.children.push(child),..old(self)@}));
            assert forall |i:int| 0<=i<self@.children.len() implies lowered_frame::framed(#[trigger] self@.children[i])
                && lowered_frame::capture_fits(self@.children[i],self@.stack) by {
                if i<index { assert(self@.children[i]==old(self)@.children[i]); }
            }
            assert(sane(self@));
        }
        // Only CLOSURE belongs to the closing token; a named assignment
        // after it can still fail on the declaration line.
        let outer_line = self.current_line();
        self.move_to_line(end_line);
        let result = self.emit_bx(Op::Closure, dest, index);
        self.leave_line(outer_line);
        #[cfg(verus_keep_ghost)]
        proof! {
            if result.is_ok() {
                let before=old(self).proto.protos@;
                let after=self.proto.protos@;
                let i=index as int;
                let flags=scanned_flags(after,i);
                let word=self@.code.last();
                assert(after[i]==child);
                assert forall |j:int| 0<=j<child.upvalues.len() && (#[trigger] child.upvalues@[j]).in_stack
                    implies child.upvalues@[j].index<flags.close.len() && flags.close[child.upvalues@[j].index as int] by {
                    super::super::statement::scan_mark_child(after,i,i,child.upvalues@[j].index as usize,j);
                }
                closures_empty(before,flags);
                assert(prefix(before,after));
                closures_append(Seq::empty(),word,before,after,flags);
                assert(self@.code.skip(old(self)@.code.len() as int) =~= Seq::empty().push(word));
                assert(closure_extension(old(self)@,self@));
                installed_range(old(self)@,self@,dest as int,index as int);
            }
        }
        result
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires sane(old(self)@), old(self).top < usize::MAX,
        ensures binds_child_slot(old(self)@,final(self)@,name@),
            binds_named_slot(old(self)@,final(self)@,name),
    ))]
    pub(crate) fn bind_child_slot(&mut self, name: String) {
        let base = self.top;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost label=name; }
        self.locals.push((name, base));
        self.top += 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self@.scope.locals.drop_last() =~= old(self)@.scope.locals);
            local_for_child(old(self)@,self@,label@);
            reveal(binds_named_slot);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@),
        ensures out.is_ok() ==> emits_vararg_prep(old(self)@,final(self)@),
    ))]
    pub(crate) fn emit_vararg_prep(&mut self) -> Result<()> {
        self.emit(Op::Varargprep, 0, 0, 0)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@),
        ensures out.is_ok() ==> implicit_return(old(self)@,final(self)@,adjustment as int),
    ))]
    pub(crate) fn emit_implicit_return(&mut self, adjustment: usize) -> Result<()> {
        self.emit_k(Op::Return, self.top, 1, adjustment, true)
    }
}
