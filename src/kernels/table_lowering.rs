//! Words emitted at constructor allocation and list publication.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    chunk::{Constant, MAX_SHORT_STRING},
    codegen::{Generator, Result, failure},
    compiler::Expr,
    kernels::{
        constructor::{constructor_batch, constructor_hints},
        emitter::byte,
        expression::{expression, fallthrough_operand, immediate_key, operand},
        operands::short_constant,
        statement::{multiple, store_field},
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
        requires sane(old(self)@), dest<old(self)@.stack, !new ==> dest+1+count<=old(self)@.stack,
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
        #[cfg(verus_keep_ghost)]
        proof! { reveal(table_words_shape); words(); frame_pipeline::count6(word.0); }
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
            out.is_some() ==> !table_expr(*key) && specialized_key(final(self)@,*key,out.unwrap().0,out.unwrap().1),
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
        proof! {
            same(self@);
            if table_expr(*key) { folding::constructor_does_not_fold(*source); }
        }
        let index = immediate_key(source)?;
        #[cfg(verus_keep_ghost)]
        proof! { numeric_key(self@,*key,*source,index); }
        Some((Op::Seti, usize::from(index)))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@), old(self)@.top<=next, table<next, table<old(self)@.stack, field.0.is_some(),
        ensures out.is_ok() ==> grows(old(self)@,final(self)@)
            && constructor_field_words(old(self)@,final(self)@,table,field.0.unwrap(),field.1,next as int),
        decreases field, 6int,
    ))]
    pub(crate) fn constructor_field(
        &mut self,
        table: usize,
        field: &(Option<Expr>, Expr),
        next: usize,
    ) -> Result<()> {
        let (Some(key), value) = field else {
            return failure("missing record key");
        };
        let choice = self.key_operand(key);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost pooled = self@; }
        if let Some((op, index)) = choice {
            #[cfg(verus_keep_ghost)]
            proof! {
                specialized_place(pooled,*key,table,op,index,next as int);
            }
            store_field(self, op, table, index, value, next)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                if op is Setfield { constructor_pool_key(pooled,self@,*key,index); }
                let p=field_of(op,table,index).unwrap();
                assert(field_of(op,table,index)==Some(p));
                emit_specialized_field(old(self)@,pooled,self@,table,*key,*value,op,index,next as int);
            }
        } else {
            let mut end = next;
            let index = operand(self, key, &mut end)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost ready=self@; }
            #[cfg(verus_keep_ghost)]
            proof! { constructor_places(table,index); }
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

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@), old(self)@.top <= dest < old(self)@.stack, dest < 255,
        ensures out.is_ok() ==> grows(old(self)@,final(self)@)
            && constructor_header(old(self)@,final(self)@,fields@,dest as int)
            && (!open_field(fields@) ==> constructed(old(self)@,final(self)@,fields@,dest as int))
            && (open_field(fields@) ==> constructed_open_call(old(self)@,final(self)@,fields@,dest as int)
                && constructed_expanded(old(self)@,final(self)@,fields@,dest as int)),
        decreases fields@, 0int,
    ))]
    pub(crate) fn constructor(
        &mut self,
        fields: &[(Option<Expr>, Expr)],
        dest: usize,
    ) -> Result<()> {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost start=self@; }
        let (hash, array, open) = constructor_shape(fields);
        let Some((bits, fixed)) = constructor_hints(hash, array, open) else {
            return failure("table too large");
        };
        self.table_instruction(true, dest, bits, fixed)?;
        // Lua's maxtostore keeps array slots live across record fields.
        let batch = constructor_batch(255 - (dest + 1));
        let mut stored = 0;
        let mut pending = 0;
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! { started_constructor(start,self@,fields@,dest as int,bits as int,fixed as int,batch as int); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                start==old(self)@, start.top<=dest<start.stack, dest<255,
                batch==batch_width(dest as int), 0<batch<=51, pending<batch, dest+1+pending<=self@.stack,
                255-(dest+1)>0 ==> batch<=255-(dest+1),
                i<=fields.len(), stored+pending<=i, open==open_field(fields@), open ==> i<fields.len(),
                grows(start,self@), constructor_header(start,self@,fields@,dest as int),
                constructor_prefix(start,self@,fields@,dest as int,i as nat,stored as int,pending as int),
            decreases fields.len()-i,
        ))]
        while i < fields.len() {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost before=self@; let ghost kept=stored as int; let ghost queued=pending as int; }
            let field = &fields[i];
            let next = dest + 1 + pending;
            if field.0.is_some() {
                #[cfg(verus_keep_ghost)]
                proof! { if i+1==fields.len() { assert(!open_field(fields@)); } }
                self.constructor_field(dest, field, next)?;
                #[cfg(verus_keep_ghost)]
                proof! { constructor_record(start,before,self@,fields@,dest as int,i as nat,kept,queued); }
            } else if i + 1 == fields.len() && multiple(self, &field.1, next, 0)? {
                // Publish open results on the final call's line.
                let previous = self.line;
                if let Expr::Call(_, _, line) | Expr::Method(_, _, _, line) = &field.1 {
                    self.line = *line;
                }
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost tail=self@; }
                self.table_instruction(false, dest, 0, stored)?;
                if self.line != previous {
                    self.move_to_line(previous);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    last_open(fields@,i as nat);
                    grown(before,tail,self@);
                    constructor_grows(start,before,self@,fields@,dest as int);
                    finish_open_constructor(start,before,tail,self@,fields@,dest as int,i as nat,kept,queued);
                    finish_expanded_constructor(start,before,tail,self@,fields@,dest as int,i as nat,kept,queued);
                }
                return Ok(());
            } else {
                #[cfg(verus_keep_ghost)]
                proof! { if i+1==fields.len() { assert(!open_field(fields@)); } }
                expression(self, &field.1, next)?;
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost evaluated=self@; }
                pending += 1;
                if pending == batch {
                    self.table_instruction(false, dest, pending, stored)?;
                    stored += pending;
                    pending = 0;
                }
                #[cfg(verus_keep_ghost)]
                proof! { constructor_list(start,before,evaluated,self@,fields@,dest as int,i as nat,kept,queued); }
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before=self@; }
        if pending != 0 {
            self.table_instruction(false, dest, pending, stored)?;
        }
        #[cfg(verus_keep_ghost)]
        proof! { finish_constructor(start,before,self@,fields@,dest as int,stored as int,pending as int); }
        Ok(())
    }
}
