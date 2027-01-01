//! Debug records, kept separate from the executable projection.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{chunk::Local, codegen::Generator};

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Generator<'_> {
    // Lua reserves -128 for an absolute line record. Every absolute
    // record restarts the 128-word interval, even after a large jump.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self)@ == old(self)@, final(self).proto.protos@ == old(self).proto.protos@,
            debug_anchor(old(self).proto.debug.absolute_lines@) <= old(self).proto.debug.line_deltas.len()
                ==> debug_anchor(final(self).proto.debug.absolute_lines@) <= final(self).proto.debug.line_deltas.len(),
            old(self).lines.is_some() && old(self).proto.debug.line_deltas.len() <= old(self).proto.code.len()
                ==> final(self).proto.debug.line_deltas.len() == old(self).proto.code.len(),
    ))]
    pub(crate) fn flush_lines(&mut self) {
        if self.lines.is_none() {
            return;
        }
        let debug = &mut self.proto.debug;
        let end = self.proto.code.len();
        let mut pc = debug.line_deltas.len();
        if pc == end {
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
            decreases end - pc,
        ))]
        while pc < end {
            if !(-127..=127).contains(&delta) || pc.saturating_sub(anchor) >= 128 {
                let at = pc as u32;
                #[cfg(verus_keep_ghost)]
                proof! { assert(at <= pc) by (bit_vector) requires at == pc as u32; }
                debug.absolute_lines.push((at, self.line));
                debug.line_deltas.push(i8::MIN);
                anchor = pc;
            } else if delta != 0 {
                debug.line_deltas.push(delta as i8);
            }
            // Remaining instructions in the flush share this line.
            pc = end.min(anchor.saturating_add(128));
            debug.line_deltas.resize(pc, 0);
            delta = 0;
        }
        self.previous_line = self.line;
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self)@ == old(self)@, final(self).proto.protos@ == old(self).proto.protos@,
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
