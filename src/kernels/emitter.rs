//! The operations of the code generator that append words, intern literals
//! and resolve names, proved by verification/fragments/emitter.rs.
// Verus reads kernels as edition 2021, which has no let chains.
#![allow(clippy::collapsible_if)]
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    chunk::Constant,
    codegen::{Generator, Literal, PF_VATAB, Result, failure},
    compiler::Expr,
    kernels::{
        branch::{boolean_words, jump_word},
        constants::constant_words,
        float::small_float,
        loop_words::bx_word,
        lowering::{Immediate, emit_immediate, emit_register, local_slot},
        operands::frame_size,
        upvalues::upvalue_slot,
    },
    opcode::{Instruction, Opcode as Op},
};
#[cfg(not(verus_keep_ghost))]
use std::{collections::HashMap, rc::Rc};

// The opcode numbers of the proof. MMBIN to MMBINK are its fallback words.
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(
    Op::Move as u8 == 0
        && Op::Loadi as u8 == 1
        && Op::Loadf as u8 == 2
        && Op::Loadfalse as u8 == 5
        && Op::Loadtrue as u8 == 7
        && Op::Loadnil as u8 == 8
        && Op::Getupval as u8 == 9
        && Op::Setupval as u8 == 10
        && Op::Gettabup as u8 == 11
        && Op::Gettable as u8 == 12
        && Op::Geti as u8 == 13
        && Op::Getfield as u8 == 14
        && Op::Settabup as u8 == 15
        && Op::Settable as u8 == 16
        && Op::Seti as u8 == 17
        && Op::Setfield as u8 == 18
        && Op::Mmbin as u8 == 46
        && Op::Mmbini as u8 == 47
        && Op::Mmbink as u8 == 48
        && Op::Unm as u8 == 49
        && Op::Bnot as u8 == 50
        && Op::Not as u8 == 51
        && Op::Len as u8 == 52
        && Op::Concat as u8 == 53
        && Op::Close as u8 == 54
        && Op::Tbc as u8 == 55
        && Op::Jmp as u8 == 56
        && Op::Test as u8 == 66
        && Op::Testset as u8 == 67
        && Op::Vararg as u8 == 80
        && Op::Getvarg as u8 == 81
        && Op::Closure as u8 == 79
        && Op::Errnnil as u8 == 82
        && Op::Varargprep as u8 == 83
);

// Pools up to this size are searched, larger ones use a hash index.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const SMALL_POOL: usize = 8;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures match out { Ok(b) => b == n, Err(_) => n > 255 },
))]
pub(crate) fn byte(n: usize) -> Result<u8> {
    match u8::try_from(n) {
        Ok(b) => Ok(b),
        Err(_) => failure("bytecode operand overflow"),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_ok() ==> tag(out.unwrap()) == op.number() && a_of(out.unwrap()) == dest
        && bx_of(out.unwrap()) == index,
))]
pub(crate) fn bx(op: Op, dest: usize, index: usize) -> Result<u32> {
    if index > 131_071 {
        return failure("bytecode index out of range");
    }
    match bx_word(op as u32, byte(dest)?, index) {
        Some(word) => Ok(word),
        None => failure("bytecode index out of range"),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_ok() ==> tag(out.unwrap()) == 56 && from + 1 + delta(out.unwrap()) == to,
))]
pub(crate) fn jump(from: usize, to: usize) -> Result<u32> {
    match jump_word(from, to) {
        Some(word) => Ok(word),
        None => failure("jump out of range"),
    }
}

// Float bit patterns preserve the sign of zero, which arithmetic can observe.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures key(out) == constant_key(*value),
))]
pub(crate) fn literal(value: &Constant) -> Literal {
    match value {
        Constant::Nil => Literal::Nil,
        Constant::Bool(v) => Literal::Bool(*v),
        Constant::Int(v) => Literal::Int(*v),
        Constant::Float(v) => Literal::Float(v.to_bits()),
        Constant::Bytes(v) => Literal::Bytes(v.clone()),
    }
}

// The small-pool scan needs no owned key. In particular it need not
// clone a shared byte string while comparing an unrelated literal.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == same_constant(*left, *right),
))]
pub(crate) fn same_literal(left: &Constant, right: &Constant) -> bool {
    match (left, right) {
        (Constant::Nil, Constant::Nil) => true,
        (Constant::Bool(a), Constant::Bool(b)) => *a == *b,
        (Constant::Int(a), Constant::Int(b)) => *a == *b,
        (Constant::Float(a), Constant::Float(b)) => a.to_bits() == b.to_bits(),
        (Constant::Bytes(a), Constant::Bytes(b)) => {
            let equal = a.as_slice() == b.as_slice();
            #[cfg(verus_keep_ghost)]
            proof! { told_apart(a@, b@); }
            equal
        }
        _ => false,
    }
}

// Small numbers travel in the instruction, not in the constant table.
// The signed Bx operand is biased by 65535.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures match (*value, out) {
        (Constant::Int(n), Some((op, biased))) => op is Loadi && biased == n + 65535,
        (Constant::Int(n), None) => !(-65535 <= n <= 65536),
        (Constant::Float(n), Some((op, biased))) => op is Loadf && biased <= 131071
            && immediate_float(n.to_bits_spec()) == Some((biased-65535) as i64),
        (Constant::Float(n), None) => immediate_float(n.to_bits_spec()).is_none(),
        (_, None) => true,
        _ => false,
    },
))]
pub(crate) fn small_load(value: &Constant) -> Option<(Op, usize)> {
    let (op, n) = match value {
        Constant::Int(n) if -65_535 <= *n && *n <= 65_536 => (Op::Loadi, *n),
        Constant::Float(n) if n.to_bits() != 1 << 63 => {
            (Op::Loadf, small_float(*n, -65_535, 65_536)?)
        }
        _ => return None,
    };
    Some((op, (n + 65_535) as usize))
}

// The immediate operand of EQI..GEI, with its subtype.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures match (*value, out) {
        (Constant::Int(i), Some((n, float))) => n == i && !float && -127 <= n <= 128,
        (Constant::Int(i), None) => !(-127 <= i <= 128),
        (Constant::Float(f), Some((n, float))) => float && -127 <= n <= 128
            && float_result(f.to_bits_spec()) == Value::FloatImmediate(n),
        (_, None) => true,
        _ => false,
    },
))]
pub(crate) fn small_number(value: &Constant) -> Option<(i64, bool)> {
    match value {
        Constant::Int(n) if -127 <= *n && *n <= 128 => Some((*n, false)),
        // The instruction reconstructs +0.0, which a metamethod can distinguish.
        Constant::Float(n) if n.to_bits() != 1 << 63 => {
            let i = small_float(*n, -127, 128)?;
            #[cfg(verus_keep_ghost)]
            proof! { small_comparison_float(n.to_bits_spec(), i); }
            Some((i, true))
        }
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Generator<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(n =>
        ensures n == self@.code.len(),
    ))]
    pub(crate) fn position(&self) -> usize {
        self.proto.code.len()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires sane(old(self)@), lowered_frame::fixed_end(word)<=old(self)@.stack,
        ensures tag(word)!=79 ==> pushed(old(self)@,final(self)@,word),
            pool_consumers::leaves_pool(final(self)@,pool_consumers::PoolEmission::Word(old(self)@,word)),
            final(self)@ == (Gen { code: old(self)@.code.push(word), ..old(self)@ }),
            final(self).proto.protos@ == old(self).proto.protos@,
            final(self).inside_closing_scope == old(self).inside_closing_scope,
    ))]
    pub(crate) fn push(&mut self, word: u32) {
        #[cfg(verus_keep_ghost)]
        proof! { frame_pipeline::frame_append(self@.code,word,self@.stack,self@.stack); }
        self.proto.code.push(word);
        #[cfg(verus_keep_ghost)]
        proof! {
            if tag(word)!=79 { closure_lowering::appended_plain_closures(old(self)@,self@,word); }
            reveal(prefix);
            pool_consumers::seal_emission(self@,pool_consumers::PoolEmission::Word(old(self)@,word));
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@), op.number()!=79, lowered_frame::frame_need(op.number(),a as int,b as int,c as int,false)<=old(self)@.stack,
        ensures
            out.is_ok() ==> emitted(old(self)@, final(self)@, op.number(), a as int, b as int, c as int, false)
                && pool_consumers::leaves_pool(final(self)@,pool_consumers::PoolEmission::Abc(old(self)@,op.number(),a as int,b as int,c as int,false)),
            final(self)@.constants == old(self)@.constants,
            out.is_ok() ==> final(self).proto.protos@ == old(self).proto.protos@,
            final(self).inside_closing_scope == old(self).inside_closing_scope,
    ))]
    pub(crate) fn emit(&mut self, op: Op, a: usize, b: usize, c: usize) -> Result<()> {
        self.emit_k(op, a, b, c, false)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@), op.number()!=79, lowered_frame::frame_need(op.number(),a as int,b as int,c as int,k)<=old(self)@.stack,
        ensures
            out.is_ok() ==> emitted(old(self)@, final(self)@, op.number(), a as int, b as int, c as int, k)
                && pool_consumers::leaves_pool(final(self)@,pool_consumers::PoolEmission::Abc(old(self)@,op.number(),a as int,b as int,c as int,k)),
            final(self)@.constants == old(self)@.constants,
            out.is_ok() ==> final(self).proto.protos@ == old(self).proto.protos@,
            final(self).inside_closing_scope == old(self).inside_closing_scope,
    ))]
    pub(crate) fn emit_k(&mut self, op: Op, a: usize, b: usize, c: usize, k: bool) -> Result<()> {
        self.push(Instruction::abc_op(op, byte(a)?, byte(b)?, byte(c)?, k).0);
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(prefix);
            pool_consumers::seal_emission(self@,pool_consumers::PoolEmission::Abc(old(self)@,op.number(),a as int,b as int,c as int,k));
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@), dest < old(self)@.stack,
            op is Loadi || op is Loadf || op is Closure || op is Errnnil,
        ensures final(self).proto.protos@ == old(self).proto.protos@,
            out.is_ok() ==> ({
                let w = final(self)@.code.last();
                &&& final(self)@==(Gen {code:old(self)@.code.push(w),..old(self)@})
                &&& op.number()!=79 ==> pushed(old(self)@,final(self)@,w)
                &&& tag(w)==op.number() && a_of(w)==dest && bx_of(w)==index
                &&& pool_consumers::leaves_pool(final(self)@,pool_consumers::PoolEmission::Word(old(self)@,w))
            }),
    ))]
    pub(crate) fn emit_bx(&mut self, op: Op, dest: usize, index: usize) -> Result<()> {
        self.push(bx(op, dest, index)?);
        Ok(())
    }

    // Materialize the preceding comparison.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@), dest < old(self)@.stack,
        ensures out.is_ok() ==> boolean_tail(old(self)@, final(self)@, dest as int),
    ))]
    pub(crate) fn emit_boolean(&mut self, dest: usize) -> Result<()> {
        let words = boolean_words(byte(dest)?);
        self.push(words[0]);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost jump=self@; }
        self.push(words[1]);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost skipped=self@; }
        self.push(words[2]);
        #[cfg(verus_keep_ghost)]
        proof! { grown(old(self)@,jump,skipped); grown(old(self)@,skipped,self@); }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@), dest<old(self)@.stack, reg<old(self)@.stack,
            immediate.op==21 || immediate.op==32 || immediate.op==33,
        ensures out.is_ok() ==> dest <= 255 && reg <= 255 && grows(old(self)@, final(self)@)
            && final(self)@.code == lowering::emitted(old(self)@.code, immediate, dest as u8, reg as u8),
    ))]
    pub(crate) fn emit_immediate(
        &mut self,
        immediate: Immediate,
        dest: usize,
        reg: usize,
    ) -> Result<()> {
        let (dest, reg) = (byte(dest)?, byte(reg)?);
        #[cfg(verus_keep_ghost)]
        proof! { lowering::emitted_words(self@.code, immediate, dest, reg); }
        emit_immediate(&mut self.proto.code, immediate, dest, reg);
        #[cfg(verus_keep_ghost)]
        proof! {
            let a=old(self)@;
            let w=self@.code[a.code.len() as int];
            let mid=Gen {code:a.code.push(w),..a};
            assert(self@.code =~= mid.code.push(self@.code.last()));
            closure_lowering::appended_plain_closures(a,mid,w);
            closure_lowering::appended_plain_closures(mid,self@,self@.code.last());
            closure_lowering::closure_extensions_join(a,mid,self@);
            lowering::immediate_registers(a.code,immediate,dest,reg);
            frame_pipeline::frame_append(a.code,w,a.stack,a.stack);
            frame_pipeline::frame_append(mid.code,self@.code.last(),a.stack,a.stack);
            kept(a,self@);
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@), dest<old(self)@.stack, lhs<old(self)@.stack, rhs<old(self)@.stack,
        ensures out.is_ok() ==> 6 <= event <= 17 && dest <= 255 && lhs <= 255 && rhs <= 255
            && grows(old(self)@, final(self)@)
            && final(self)@.code == old(self)@.code
                .push(lowering::packed((event + 28) as u32, dest as u8, lhs as u8, rhs as u8))
                .push(lowering::packed(46, lhs as u8, rhs as u8, event as u8)),
    ))]
    pub(crate) fn register_math(
        &mut self,
        event: usize,
        dest: usize,
        lhs: usize,
        rhs: usize,
    ) -> Result<()> {
        let (dest, lhs, rhs) = (byte(dest)?, byte(lhs)?, byte(rhs)?);
        if !emit_register(&mut self.proto.code, event, dest, lhs, rhs) {
            return failure("unknown arithmetic event");
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let a=old(self)@;
            let op=(event+28) as u32;
            let w=lowering::packed(op,dest,lhs,rhs);
            let mid=Gen {code:a.code.push(w),..a};
            lowering::fields(op,dest,lhs,rhs);
            lowering::fields(46,lhs,rhs,event as u8);
            closure_lowering::appended_plain_closures(a,mid,w);
            closure_lowering::appended_plain_closures(mid,self@,self@.code.last());
            closure_lowering::closure_extensions_join(a,mid,self@);
            let h=lowering::packed(46,lhs,rhs,event as u8);
            frame_pipeline::frame_append(a.code,w,a.stack,a.stack);
            frame_pipeline::frame_append(mid.code,h,a.stack,a.stack);
            kept(a,self@);
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@),
        ensures out.is_ok() ==> out.unwrap() == old(self)@.code.len()
            && pushed(old(self)@, final(self)@, final(self)@.code.last()) && tag(final(self)@.code.last()) == 56
            && final(self).proto.protos@ == old(self).proto.protos@,
    ))]
    pub(crate) fn reserve_jump(&mut self) -> Result<usize> {
        let pc = self.proto.code.len();
        self.emit(Op::Jmp, 0, 0, 0)?;
        Ok(pc)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@), pc < old(self)@.code.len(),
        ensures out.is_ok() ==> patched(old(self)@, final(self)@, pc as int),
    ))]
    pub(crate) fn patch(&mut self, pc: usize) -> Result<()> {
        let word = jump(pc, self.proto.code.len())?;
        self.proto.code[pc] = word;
        Ok(())
    }

    // An arithmetic instruction is followed by its metamethod fallback,
    // which finds the destination in the instruction before it.
    // It was emitted after the position start.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@), to<old(self)@.stack,
            exists |pc:int| #[trigger] result_suffix(old(self)@,from as int,pc) && start<=pc,
        ensures out.is_ok() ==> start < old(self)@.code.len()
            && later(0, Gen { code: old(self)@.code.take(start as int), ..old(self)@ }, final(self)@)
            && retargeted(old(self)@, final(self)@, start as int, from as int, to as int),
    ))]
    pub(crate) fn retarget(&mut self, start: usize, from: usize, to: usize) -> Result<()> {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost expected=choose |at:int| #[trigger] result_suffix(old(self)@,from as int,at) && start<=at; }
        let mut pc = self.proto.code.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant self@==old(self)@, sane(self@), pc<=self@.code.len(), to<self@.stack,
                start<=expected, result_suffix(self@,from as int,expected),
                forall |i: int| pc <= i < self@.code.len() ==> fallback_word(#[trigger] self@.code[i]),
            decreases pc,
        ))]
        while pc > start {
            pc -= 1;
            let word = self.proto.code[pc];
            // MMBIN, MMBINI and MMBINK.
            if 46 <= (word & 127) && (word & 127) <= 48 {
                #[cfg(verus_keep_ghost)]
                proof! { assert(fallback_word(self@.code[pc as int])); }
                continue;
            }
            if ((word >> 7) & 255) as usize != from {
                return failure("missing pending result");
            }
            // Field A is bits 7 to 14.
            let moved = word ^ ((((word >> 7) & 255) ^ (byte(to)? as u32)) << 7);
            self.proto.code[pc] = moved;
            #[cfg(verus_keep_ghost)]
            proof! {
                moved_field(word,to as u8);
                reveal(result_suffix); reveal(sane);
                assert(pc==expected) by {
                    words();
                    if pc<expected { assert(fallback_word(old(self)@.code[expected])); }
                    if expected<pc { assert(fallback_word(old(self)@.code[pc as int])); }
                }
                assert(lowered_frame::fixed_end(word)<=old(self)@.stack);
                assert(lowered_frame::fixed_end(moved)<=old(self)@.stack);
                replaced(old(self)@, self@, pc as int, moved);
                kept_below(old(self)@, self@, start as int);
            }
            return Ok(());
        }
        failure("missing pending result")
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out==slot(name@,self@.scope), sane(self@) && out.is_some() ==> out.unwrap()<self@.stack,
    ))]
    pub(crate) fn local(&self, name: &str) -> Option<usize> {
        let out = local_slot(&self.locals, name);
        #[cfg(verus_keep_ghost)]
        proof! { if sane(self@) && out.is_some() { slot_below(self@,name@); } }
        out
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@), dest as int + lowered_frame::max(0,count as int-1)<=old(self)@.stack,
        ensures out.is_ok() ==> emitted(old(self)@, final(self)@, 80, dest as int,
            old(self).proto.num_params as int, count as int, old(self).proto.flags == 2),
    ))]
    pub(crate) fn varargs(&mut self, dest: usize, count: usize) -> Result<()> {
        let table = self.proto.flags == PF_VATAB;
        let reg = usize::from(self.proto.num_params);
        #[cfg(verus_keep_ghost)]
        proof! { reveal(sane); }
        self.emit_k(Op::Vararg, dest, reg, count, table)
    }

    // Index the hidden vararg table with the key in dest.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@), dest<old(self)@.stack,
        ensures out.is_ok() ==> emitted(old(self)@, final(self)@, 81, dest as int,
            old(self).proto.num_params as int, dest as int, false),
    ))]
    pub(crate) fn emit_vararg_lookup(&mut self, dest: usize) -> Result<()> {
        self.emit(Op::Getvarg, dest, usize::from(self.proto.num_params), dest)
    }

    // The parser rejects every use of the hidden vararg table but an index.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out == hidden(*table, self@.scope),
    ))]
    pub(crate) fn hidden_table(&self, table: &Expr) -> bool {
        match (table, &self.indexed_vararg) {
            (Expr::Var(name), Some(vararg)) if name.as_str() == vararg.as_str() => {
                match self.local(name) {
                    Some(reg) => reg == usize::from(self.proto.num_params),
                    None => false,
                }
            }
            _ => false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@),
        ensures extended(old(self)@, final(self)@), match out {
            Some(id) => captures(final(self)@, name@, id as int),
            None => !visible(old(self)@.outer, name@),
        },
    ))]
    pub(crate) fn upvalue(&mut self, name: &str) -> Option<usize> {
        #[cfg(verus_keep_ghost)]
        proof! { vstd::std_specs::vec::axiom_spec_len(&self.captured); }
        let id = upvalue_slot(&mut self.captured, &self.outer, name);
        #[cfg(verus_keep_ghost)]
        proof! { name_captured(old(self)@, self@, &self.outer, name@, id); }
        id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@) || (prelude_sane(old(self)@) && dest==old(self)@.top)
            || (pending_slot(old(self)@) && dest+1==old(self)@.top),
        ensures out.is_ok() ==> extended(old(self)@, final(self)@) && dest < 255 && dest < final(self)@.stack
            && final(self)@.constants == old(self)@.constants && final(self)@.captured == old(self)@.captured,
    ))]
    pub(crate) fn register(&mut self, dest: usize) -> Result<()> {
        match frame_size(self.proto.max_stack, dest) {
            Some(size) => {
                self.proto.max_stack = size;
                #[cfg(verus_keep_ghost)]
                proof! {
                    reveal(sane); reveal(prelude_sane); reveal(pending_slot); reveal(extended); reveal(later); reveal(prefix);
                    let prior=old(self)@;
                    let source=if sane(prior) { prior }
                        else if prelude_sane(prior) { Gen {scope:Scope {flags:1,..prior.scope},..prior} }
                        else { Gen {top:prior.top-1,scope:Scope {locals:prior.scope.locals.drop_last(),..prior.scope},..prior} };
                    assert(sane(source));
                    assert(self@==(Gen {stack:size as int,..prior}));
                    assert(self@.scope.flags!=2 || self@.scope.fixed<self@.stack);
                    assert forall |i:int| 0<=i<self@.scope.locals.len() implies (#[trigger] self@.scope.locals[i]).1<self@.top by {
                        if i<source.scope.locals.len() { assert(self@.scope.locals[i]==source.scope.locals[i]); }
                        else { assert(self@.scope.locals[i]==self@.scope.locals.last()); }
                    }
                    assert forall |i:int| 0<=i<self@.children.len() implies lowered_frame::framed(#[trigger] self@.children[i])
                        && lowered_frame::capture_fits(self@.children[i],self@.stack) by {
                        assert(self@.children[i]==source.children[i]);
                        assert(lowered_frame::capture_fits(source.children[i],source.stack));
                    }
                    assert forall |i:int| 0<=i<self@.code.len() implies lowered_frame::fixed_end(#[trigger] self@.code[i])<=self@.stack by {
                        assert(self@.code[i]==old(self)@.code[i]);
                    }
                    assert(sane(self@));
                }
                Ok(())
            }
            None => failure("bytecode operand overflow"),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(index =>
        requires sane(old(self)@),
        ensures extended(old(self)@, final(self)@), index < final(self)@.constants.len(),
            final(self)@.constants[index as int] is Bytes,
            final(self)@.constants[index as int]->Bytes_0@ == vstd::utf8::encode_utf8(name@),
    ))]
    pub(crate) fn name_constant(&mut self, name: &str) -> usize {
        let bytes = name.as_bytes();
        if self.literals.is_none() {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant self@ == old(self)@, sane(self@), i <= self.proto.constants.len(), bytes@ == vstd::utf8::encode_utf8(name@),
                    forall |j: int| 0 <= j < i ==> constant_key(#[trigger] self@.constants[j]) != Key::Bytes(bytes@),
                decreases self.proto.constants.len() - i,
            ))]
            while i < self.proto.constants.len() {
                if let Constant::Bytes(other) = &self.proto.constants[i] {
                    let equal = other.as_slice() == bytes;
                    #[cfg(verus_keep_ghost)]
                    proof! { told_apart(other@, bytes@); }
                    if equal {
                        #[cfg(verus_keep_ghost)]
                        proof! { same(self@); }
                        return i;
                    }
                }
                i += 1;
            }
        }
        let copy = bytes.to_vec();
        #[cfg(verus_keep_ghost)]
        proof! { assert(copy@ =~= bytes@); }
        self.intern(Constant::Bytes(Rc::new(copy)))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(index =>
        requires sane(old(self)@),
        ensures extended(old(self)@, final(self)@), index < final(self)@.constants.len(),
            same_constant(final(self)@.constants[index as int], value),
    ))]
    pub(crate) fn constant(&mut self, value: Constant) -> usize {
        if self.literals.is_none() {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant self@ == old(self)@, sane(self@), i <= self.proto.constants.len(),
                    forall |j: int| 0 <= j < i ==> constant_key(#[trigger] self@.constants[j]) != constant_key(value),
                decreases self.proto.constants.len() - i,
            ))]
            while i < self.proto.constants.len() {
                if same_literal(&self.proto.constants[i], &value) {
                    #[cfg(verus_keep_ghost)]
                    proof! { same(self@); }
                    return i;
                }
                i += 1;
            }
        }
        self.intern(value)
    }

    // Both callers have checked for duplicates before a small-pool
    // insertion. The indexed pool looks for the literal itself.
    #[cfg_attr(verus_keep_ghost, verus_spec(index =>
        requires sane(old(self)@), old(self)@.index.is_none() ==> fresh(old(self)@.constants, constant_key(value)),
        ensures extended(old(self)@, final(self)@), index < final(self)@.constants.len(),
            same_constant(final(self)@.constants[index as int], value),
    ))]
    fn intern(&mut self, value: Constant) -> usize {
        let index = self.proto.constants.len();
        if index < SMALL_POOL {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost added = value; }
            self.proto.constants.push(value);
            #[cfg(verus_keep_ghost)]
            proof! { appended(old(self)@, self@, added); }
            return index;
        }
        self.intern_indexed(value)
    }

    // The constant pool never shrinks. Build a hash index once, when
    // a distinct constant first exceeds the small linear search.
    #[cfg_attr(verus_keep_ghost, verus_spec(index =>
        requires sane(old(self)@), old(self)@.constants.len() >= SMALL_POOL,
        ensures extended(old(self)@, final(self)@), index < final(self)@.constants.len(),
            same_constant(final(self)@.constants[index as int], value),
    ))]
    #[inline(never)]
    fn intern_indexed(&mut self, value: Constant) -> usize {
        let mut literals = match self.literals.take() {
            Some(literals) => literals,
            None => {
                let pool = &self.proto.constants;
                let mut literals = HashMap::with_capacity(pool.len().saturating_add(1));
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant i <= pool.len(), indexes(literals@, pool@.take(i as int)), distinct(pool@),
                    decreases pool.len() - i,
                ))]
                while i < pool.len() {
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost before = literals@; }
                    literals.insert(literal(&pool[i]), i);
                    #[cfg(verus_keep_ghost)]
                    proof! { next_indexed(before, pool@, i as int, literals@); }
                    i += 1;
                }
                #[cfg(verus_keep_ghost)]
                proof! { whole(literals@, pool@); }
                literals
            }
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost (pool, before) = (self@.constants, literals@); }
        let key = literal(&value);
        let found = match literals.get(&key) {
            Some(index) => *index,
            None => {
                let index = self.proto.constants.len();
                literals.insert(key, index);
                #[cfg(verus_keep_ghost)]
                proof! {
                    not_indexed(before, pool, constant_key(value));
                    added_index(before, pool, value, literals@);
                }
                self.proto.constants.push(value);
                index
            }
        };
        self.literals = Some(literals);
        #[cfg(verus_keep_ghost)]
        proof! {
            if self@.constants == pool { same_pool(old(self)@, self@); }
            else { appended(old(self)@, self@, self@.constants.last()); }
        }
        found
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@), dest<old(self)@.stack,
        ensures out.is_ok() ==> index_load(old(self)@, final(self)@, dest as int, index as int)
            && pool_consumers::leaves_pool(final(self)@,pool_consumers::PoolEmission::Load(old(self)@,dest as int,index as int)),
            out.is_ok() && index<old(self)@.constants.len() ==>
                pool_consumers::selected_at(final(self)@,old(self)@.code.len() as int,
                    pool_consumers::PoolUse::Load,old(self)@.constants[index as int]),
    ))]
    pub(crate) fn load_index(&mut self, dest: usize, index: usize) -> Result<()> {
        let Some((load, extra)) = constant_words(dest, index) else {
            return failure(if dest >= 255 {
                "bytecode operand overflow"
            } else {
                "too many constants"
            });
        };
        self.push(load.0);
        if let Some(extra) = extra {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost loaded=self@; }
            self.push(extra.0);
            #[cfg(verus_keep_ghost)]
            proof! { grown(old(self)@,loaded,self@); }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let a=old(self)@;
            let input=pool_consumers::PoolEmission::Load(a,dest as int,index as int);
            reveal(pushed); reveal(grows); reveal(later); reveal(prefix);
            pool_consumers::seal_emission(self@,input);
            if index<a.constants.len() {
                pool_consumers::emitted_selection(self@,input,pool_consumers::PoolUse::Load,index as int);
            }
        }
        Ok(())
    }
}
