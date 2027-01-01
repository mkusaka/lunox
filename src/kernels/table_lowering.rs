//! Words emitted at constructor allocation and list publication.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    chunk::{Constant, MAX_SHORT_STRING},
    codegen::{Generator, Result, failure},
    compiler::Expr,
    kernels::{
        emitter::byte,
        expression::{fallthrough_operand, immediate_key, operand},
        operands::short_constant,
        statement::store_field,
    },
    opcode::{Instruction, Opcode, Opcode as Op},
};

#[cfg(not(verus_keep_ghost))]
const _: () = assert!(
    Opcode::Newtable as u8 == 19 && Opcode::Setlist as u8 == 78 && Opcode::Extraarg as u8 == 84
);

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.0==fields.len()-array_fields(fields@,fields.len() as nat),
        out.1==array_fields(fields@,fields.len() as nat), out.2==open_field(fields@),
))]
pub(crate) fn constructor_shape(fields: &[(Option<Expr>, Expr)]) -> (usize, usize, bool) {
    let mut i = 0;
    let mut array = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=fields.len(), array<=i, array==array_fields(fields@,i as nat),
        decreases fields.len()-i,
    ))]
    while i < fields.len() {
        if fields[i].0.is_none() {
            array += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! { next_array_field(fields@,i as nat); }
        i += 1;
    }
    let open = matches!(
        fields.last(),
        Some((None, Expr::Call(..) | Expr::Method(..) | Expr::Vararg))
    );
    (fields.len() - array, array, open)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Instruction {
    // vABC has a six-bit count and a ten-bit offset. Excess offset bits
    // occupy the suffix, which NEWTABLE always consumes.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out.is_some() == (count < 64), out.is_some() ==> table_words_shape(new,dest as int,count as int,offset as int,out.unwrap()),
    ))]
    pub(crate) fn table_words(
        new: bool,
        dest: u8,
        count: u8,
        offset: u32,
    ) -> Option<(Self, Option<Self>)> {
        if count >= 64 {
            return None;
        }
        let extra = offset >> 10;
        let tag = if new { 19 } else { 78 };
        let word = tag
            | ((dest as u32) << 7)
            | (((extra != 0) as u32) << 15)
            | ((count as u32) << 16)
            | ((offset & 1023) << 22);
        let suffix = if new || extra != 0 {
            Some(Self(84 | (extra << 7)))
        } else {
            None
        };
        #[cfg(verus_keep_ghost)]
        proof! { table_fields(new,dest,count,offset); }
        Some((Self(word), suffix))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Generator<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@),
        ensures out.is_ok() ==> table_emitted(old(self)@,final(self)@,new,dest as int,count as int,offset as int),
    ))]
    pub(crate) fn table_instruction(
        &mut self,
        new: bool,
        dest: usize,
        count: usize,
        offset: usize,
    ) -> Result<()> {
        let Ok(offset) = u32::try_from(offset) else {
            return failure("table too large");
        };
        let Some((word, suffix)) = Instruction::table_words(new, byte(dest)?, byte(count)?, offset)
        else {
            return failure("table count overflow");
        };
        self.push(word.0);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost head = self@; }
        if let Some(extra) = suffix {
            self.push(extra.0);
        }
        #[cfg(verus_keep_ghost)]
        proof! { emitted_table_words(old(self)@,head,self@,new,dest as int,count as int,offset as int,(word,suffix)); }
        Ok(())
    }

    // A literal key can travel in the opcode itself; a computed key
    // must finish before the value expression starts.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@),
        ensures extended(old(self)@,final(self)@),
            out.is_some() ==> specialized_key(final(self)@,*key,out.unwrap().0,out.unwrap().1),
    ))]
    fn key_operand(&mut self, key: &Expr) -> Option<(Op, usize)> {
        let source = fallthrough_operand(key);
        match source {
            Expr::Bytes(s) if s.len() <= MAX_SHORT_STRING => {
                let index = self.constant(Constant::Bytes(s.clone()));
                return if short_constant(index) {
                    #[cfg(verus_keep_ghost)]
                    proof! { string_key(self@,*key,*source,index); }
                    Some((Op::Setfield, index))
                } else {
                    None
                };
            }
            _ => {}
        }
        #[cfg(verus_keep_ghost)]
        proof! { same(self@); }
        let index = immediate_key(source)?;
        #[cfg(verus_keep_ghost)]
        proof! { numeric_key(self@,*key,*source,index); }
        Some((Op::Seti, usize::from(index)))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@), old(self)@.top <= next, table < next,
        ensures out.is_ok() ==> grows(old(self)@,final(self)@)
            && constructor_field_words(old(self)@,final(self)@,table,*key,*value,next as int),
    ))]
    pub(crate) fn constructor_field(
        &mut self,
        table: usize,
        key: &Expr,
        value: &Expr,
        next: usize,
    ) -> Result<()> {
        let choice = self.key_operand(key);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost pooled = self@; }
        if let Some((op, index)) = choice {
            store_field(self, op, table, index, value, next)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                specialized_place(pooled,*key,table,op,index,next as int);
                let p=field_of(op,table,index).unwrap();
                assert(field_of(op,table,index)==Some(p));
                emit_specialized_field(old(self)@,pooled,self@,table,*key,*value,op,index,next as int);
            }
        } else {
            let mut end = next;
            let index = operand(self, key, &mut end)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost ready = self@; }
            store_field(self, Op::Settable, table, index, value, end)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                constructor_places(table,index);
                assert(settled(Place::Index(table,index),end as int));
                emit_computed_field(old(self)@,pooled,ready,self@,table,*key,*value,index,next as int,end as int);
            }
        }
        Ok(())
    }
}
