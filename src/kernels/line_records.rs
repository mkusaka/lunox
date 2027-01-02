//! Debug records, kept separate from the executable projection.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    chunk::Local,
    codegen::{Generator, Result, failure},
    kernels::lowering::ending_binding,
};

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Generator<'_> {
    // The byte representation of a moved name is debug-only. Take the
    // spelling out of its dead slot before handing it to that encoder.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires forall |name:String| #[trigger] bytes.requires((name,)),
        ensures statement::renamed(old(self)@,final(self)@,final(self).locals@),
            final(self).proto.code@==old(self).proto.code@,
            final(self).proto.debug.line_deltas@==old(self).proto.debug.line_deltas@,
            final(self).proto.debug.absolute_lines@==old(self).proto.debug.absolute_lines@,
            final(self).proto.line_defined==old(self).proto.line_defined,
            final(self).line==old(self).line, final(self).previous_line==old(self).previous_line,
            final(self).lines==old(self).lines,
            final(self).proto.constants@==old(self).proto.constants@,
            final(self).proto.protos@==old(self).proto.protos@,
            final(self).proto.upvalues@==old(self).proto.upvalues@,
            final(self).children@==old(self).children@,
            final(self).proto.flags==old(self).proto.flags,
            final(self).proto.max_stack==old(self).proto.max_stack,
            final(self).proto.num_params==old(self).proto.num_params,
            statement::local_names_kept(old(self).locals@,final(self).locals@,top),
    ))]
    pub(crate) fn end_locals_encoded(&mut self, top: usize, bytes: impl Fn(String) -> Vec<u8>) {
        let mut remaining = self.locals.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant remaining<=self.locals.len()==old(self).locals.len(),
                forall |name:String| #[trigger] bytes.requires((name,)),
                self@==(Gen {scope:Scope {locals:self.locals@,..old(self)@.scope},..old(self)@}),
                self.proto.protos@==old(self).proto.protos@,
                self.proto.upvalues@==old(self).proto.upvalues@,
                self.children@==old(self).children@,
                self.proto.debug.line_deltas@==old(self).proto.debug.line_deltas@,
                self.proto.debug.absolute_lines@==old(self).proto.debug.absolute_lines@,
                self.proto.line_defined==old(self).proto.line_defined,
                self.line==old(self).line, self.previous_line==old(self).previous_line, self.lines==old(self).lines,
                forall |i:int| 0<=i<self.locals.len() ==> {
                    &&& #[trigger] self.locals@[i].1==old(self).locals@[i].1
                    &&& old(self).locals@[i].1<top ==> self.locals@[i]==old(self).locals@[i]
                },
            decreases self.debug_slots.len(),
        ))]
        while self.debug_slots.len() > top {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost before=self.locals@; let ghost count=self.debug_slots.len(); let ghost n=remaining; }
            let i = self.debug_slots.pop().unwrap();
            #[cfg(verus_keep_ghost)]
            proof! { assert(self.debug_slots.len()+1==count); }
            let reg = self.debug_slots.len();
            let next = ending_binding(&self.locals, remaining, reg);
            let mut name = if next == remaining {
                "(for state)".to_owned()
            } else {
                String::new()
            };
            if next != remaining {
                remaining = next;
                #[cfg(verus_keep_ghost)]
                proof! { assert(before[next as int].1==reg && reg>=top); }
                std::mem::swap(&mut self.locals[next].0, &mut name);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(self.locals@[next as int].1==before[next as int].1);
                    assert forall |i:int| 0<=i<before.len() && i!=next implies
                        #[trigger] self.locals@[i]==before[i] by {}
                }
            }
            if i < self.proto.debug.locals.len() {
                let local = &mut self.proto.debug.locals[i];
                local.name = Some(bytes(name));
                local.end_pc = self.proto.code.len() as u32;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall |j:int| 0<=j<self.locals.len() implies {
                    &&& #[trigger] self.locals@[j].1==old(self).locals@[j].1
                    &&& old(self).locals@[j].1<top ==> self.locals@[j]==old(self).locals@[j]
                } by {
                    assert(before[j].1==old(self).locals@[j].1);
                    if next==n || j!=next { assert(self.locals@[j]==before[j]); }
                    else { assert(before[j].1==reg && reg>=top); }
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            statement::renamed_fields(old(self)@,self@,self.locals@);
            assert(statement::local_names_kept(old(self).locals@,self.locals@,top)) by {
                reveal(statement::local_names_kept);
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires forall |name:String| #[trigger] bytes.requires((name,)),
            forall |captures:Vec<String>| #[trigger] names.requires((captures,)),
        ensures final(self).proto.code@==old(self).proto.code@,
            final(self).proto.line_defined==old(self).proto.line_defined,
            old(self).lines.is_some() && line_buffer_ready(old(self).proto.debug,old(self).proto.line_defined,
                old(self).previous_line,old(self).proto.code.len() as int) ==>
                records_flushed(old(self).proto.debug,final(self).proto.debug,old(self).proto.line_defined,
                    old(self).line,old(self).proto.code.len() as int),
            final(self).proto.constants@==old(self).proto.constants@,
            final(self).proto.protos@==old(self).proto.protos@,
            final(self).proto.upvalues@==old(self).proto.upvalues@,
            final(self).children@==old(self).children@,
            final(self).proto.flags==old(self).proto.flags,
            final(self).proto.max_stack==old(self).proto.max_stack,
            final(self).proto.num_params==old(self).proto.num_params,
    ))]
    pub(crate) fn finish_debug(
        &mut self,
        bytes: impl Fn(String) -> Vec<u8>,
        names: impl FnOnce(Vec<String>) -> Vec<Option<Vec<u8>>>,
    ) {
        self.end_locals_encoded(0, bytes);
        self.flush_lines();
        let mut captures = Vec::new();
        std::mem::swap(&mut captures, &mut self.captured);
        self.proto.debug.upvalue_names = names(captures);
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out==self.line))]
    pub(crate) fn current_line(&self) -> u32 {
        self.line
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures final(self)@==old(self)@))]
    pub(crate) fn statement_line(&mut self) -> Result<()> {
        if let Some(lines) = self.lines {
            self.flush_lines();
            let Some((&line, remaining)) = lines.split_first() else {
                return failure("missing statement line");
            };
            self.lines = Some(remaining);
            self.line = line;
            if self.proto.line_defined != 0 {
                self.proto.last_line_defined = self.proto.last_line_defined.max(self.line);
            }
        }
        Ok(())
    }

    // Consume the closing token without changing the loop's emitted lines.
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        final(self)@ == old(self)@, final(self).line == old(self).line,
        final(self).proto.protos@ == old(self).proto.protos@,
        match old(self).lines {
            Some(lines) => if lines@.len() == 0 {
                out.is_err() && final(self).lines.is_some() && final(self).lines.unwrap()@.len() == 0
            } else {
                out == Ok(lines@[0]) && final(self).lines.is_some()
                    && final(self).lines.unwrap()@ == lines@.skip(1)
            },
            None => out == Ok(1) && final(self).lines.is_none(),
        },
    ))]
    pub(crate) fn for_end_line(&mut self) -> Result<u32> {
        let Some(lines) = self.lines else {
            return Ok(1);
        };
        let Some((&line, remaining)) = lines.split_first() else {
            return failure("missing for end line");
        };
        self.lines = Some(remaining);
        Ok(line)
    }

    #[cold]
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out.is_err()))]
    pub(crate) fn for_span_error<T>(line: u32) -> Result<T> {
        #[cfg(not(verus_keep_ghost))]
        return Err(format!(
            "chunk:{line}: control structure too long near 'end'"
        ));
        #[cfg(verus_keep_ghost)]
        failure("control structure too long near 'end'")
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self)@==old(self)@))]
    pub(crate) fn end_statement_lines(&mut self, outer_line: u32) {
        self.flush_lines();
        // A trailing label emits nothing but still advances the line.
        self.last_line = self.previous_line.max(self.line);
        self.line = outer_line;
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self)@==old(self)@))]
    pub(crate) fn fused_word(&mut self, pc: usize) {
        let mut i = self.proto.debug.locals.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant self@==old(self)@, i<=self.proto.debug.locals.len(),
            decreases i,
        ))]
        while i != 0 {
            i -= 1;
            let local = &mut self.proto.debug.locals[i];
            if local.start_pc as usize <= pc {
                break;
            }
            local.start_pc = pc as u32;
        }
    }

    // A scope's exit words belong to the last emitted line of its body.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures final(self)@==old(self)@, final(self).proto.protos@==old(self).proto.protos@,
    ))]
    pub(crate) fn enter_last_line(&mut self) -> u32 {
        self.flush_lines();
        let line = self.line;
        self.line = self.last_line;
        line
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures
        final(self)@ == old(self)@, final(self).proto.protos@ == old(self).proto.protos@,
        final(self).line == line,
    ))]
    pub(crate) fn leave_line(&mut self, line: u32) {
        self.move_to_line(line);
    }

    // Lua reserves -128 for an absolute line record. Every absolute
    // record restarts the 128-word interval, even after a large jump.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self)@ == old(self)@, final(self).proto.protos@ == old(self).proto.protos@,
            final(self).proto.upvalues@ == old(self).proto.upvalues@, final(self).children@ == old(self).children@,
            final(self).proto.line_defined==old(self).proto.line_defined,
            debug_anchor(old(self).proto.debug.absolute_lines@) <= old(self).proto.debug.line_deltas.len()
                ==> debug_anchor(final(self).proto.debug.absolute_lines@) <= final(self).proto.debug.line_deltas.len(),
            old(self).lines.is_some() && old(self).proto.debug.line_deltas.len() <= old(self).proto.code.len()
                ==> final(self).proto.debug.line_deltas.len() == old(self).proto.code.len(),
            old(self).lines.is_some() && line_buffer_ready(old(self).proto.debug,old(self).proto.line_defined,
                old(self).previous_line,old(self).proto.code.len() as int) ==> {
                &&& records_flushed(old(self).proto.debug,final(self).proto.debug,old(self).proto.line_defined,
                    old(self).line,old(self).proto.code.len() as int)
                &&& line_buffer_ready(final(self).proto.debug,final(self).proto.line_defined,
                    final(self).previous_line,final(self).proto.code.len() as int)
            },
    ))]
    pub(crate) fn flush_lines(&mut self) {
        if self.lines.is_none() {
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost initial=self.proto.debug;
            let ghost base=self.proto.line_defined;
            let ghost source_line=self.line;
            let ghost previous=self.previous_line;
            let ghost track=line_buffer_ready(initial,base,previous,self.proto.code.len() as int);
        }
        let debug = &mut self.proto.debug;
        let end = self.proto.code.len();
        let mut pc = debug.line_deltas.len();
        if pc == end {
            #[cfg(verus_keep_ghost)]
            proof! { reveal(records_flushed); }
            return;
        }
        let mut anchor = match debug.absolute_lines.last() {
            Some(&(at, _)) => at as usize,
            None => 0,
        };
        let mut delta = self.line as i64 - self.previous_line as i64;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant pc==debug.line_deltas.len(),
                pc<=end || pc==old(self).proto.debug.line_deltas.len(),
                debug_anchor(debug.absolute_lines@)<=anchor,
                debug_anchor(old(self).proto.debug.absolute_lines@)<=old(self).proto.debug.line_deltas.len()
                    ==> anchor<=pc,
                track==line_buffer_ready(initial,base,previous,end as int),
                track ==> initial.line_deltas.len()<=pc<=end<=u32::MAX,
                track && pc==initial.line_deltas.len() ==> debug.line_deltas@==initial.line_deltas@
                    && debug.absolute_lines@==initial.absolute_lines@,
                self.line==source_line, self.proto.line_defined==base,
                track ==> delta==if pc==initial.line_deltas.len() {source_line as int-previous} else {0},
                track ==> forall |i:int| 0<=i<pc ==>
                    #[trigger] resolve_line(debug.line_deltas@,debug.absolute_lines@,base,i)
                    == if i<initial.line_deltas.len() {resolve_line(initial.line_deltas@,initial.absolute_lines@,base,i)}
                       else {Some(source_line as int)},
            decreases end - pc,
        ))]
        while pc < end {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before=debug.line_deltas@;
                let ghost abs=debug.absolute_lines@;
                let ghost start=pc as int;
                let ghost old_anchor=anchor as int;
                let ghost mut mark=false;
                let ghost mut first=0i8;
                let ghost previous_word=resolve_line(before,abs,base,start-1);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if track {
                    reveal(line_buffer_ready);
                    if start==initial.line_deltas.len() {
                        assert(previous_word==Some(previous as int));
                    } else {
                        assert(initial.line_deltas.len()<=start-1<pc);
                        assert(previous_word==Some(source_line as int));
                    }
                }
            }
            if !(-127..=127).contains(&delta) || pc.saturating_sub(anchor) >= 128 {
                let at = pc as u32;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(at <= pc) by (bit_vector) requires at == pc as u32;
                    mark=true;
                    first=-128i8;
                }
                debug.absolute_lines.push((at, self.line));
                debug.line_deltas.push(i8::MIN);
                anchor = pc;
            } else if delta != 0 {
                #[cfg(verus_keep_ghost)]
                proof! { first=delta as i8; }
                debug.line_deltas.push(delta as i8);
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost leading=debug.line_deltas@; }
            // Remaining instructions in the flush share this line.
            pc = end.min(anchor.saturating_add(128));
            debug.line_deltas.resize(pc, 0);
            #[cfg(verus_keep_ghost)]
            proof! {
                if track {
                    reveal(line_buffer_ready);
                    assert(start<pc) by { if !mark { assert(start<old_anchor+128); } }
                    assert(leading =~= if mark || delta!=0 {before.push(first)} else {before});
                    if !mark {
                        assert(-127<=delta<=127);
                        assert(first as int==delta);
                        assert(previous_word.unwrap()+first==source_line);
                    }
                    let tail=Seq::new((pc-start) as nat,|j:int| if j==0 {first} else {0i8});
                    assert(debug.line_deltas@ =~= before+tail) by {
                        assert forall |i:int| 0<=i<pc implies (#[trigger] debug.line_deltas@[i])==(before+tail)[i] by {
                            if i<leading.len() { assert(debug.line_deltas@[i]==leading[i]); }
                            else { assert(debug.line_deltas@[i]==0); }
                        }
                    }
                    assert(debug.absolute_lines@ =~= if mark {abs.push((start as u32,source_line))} else {abs});
                    assert forall |i:int| 0<=i<pc implies #[trigger] resolve_line(debug.line_deltas@,
                        debug.absolute_lines@,base,i)==if i<initial.line_deltas.len() {
                            resolve_line(initial.line_deltas@,initial.absolute_lines@,base,i)
                        } else {Some(source_line as int)} by {
                        if i<start { append_keeps_lines(before,tail,abs,base,source_line,i); }
                        else { append_line(before,tail,abs,base,source_line,i-start); }
                    }
                }
            }
            delta = 0;
        }
        self.previous_line = self.line;
        #[cfg(verus_keep_ghost)]
        proof! { reveal(records_flushed); reveal(line_buffer_ready); }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self)@ == old(self)@, final(self).proto.protos@ == old(self).proto.protos@,
            final(self).line == line,
    ))]
    pub(crate) fn move_to_line(&mut self, line: u32) {
        self.flush_lines();
        self.line = line;
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self)@ == old(self)@, final(self).proto.protos@ == old(self).proto.protos@,
    ))]
    pub(crate) fn begin_locals(&mut self) {
        if self.lines.is_none() {
            return;
        }
        let end = match self.locals.last() {
            Some((_, i)) => i.saturating_add(1),
            None => 0,
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant old(self)@ == self@,
                self.proto.protos@==old(self).proto.protos@,
            decreases end-self.debug_slots.len(),
        ))]
        while self.debug_slots.len() < end {
            // The name still belongs to the binding until its scope ends.
            self.debug_slots.push(self.proto.debug.locals.len());
            self.proto.debug.locals.push(Local {
                name: None,
                start_pc: self.proto.code.len() as u32,
                end_pc: 0,
            });
        }
    }
}
