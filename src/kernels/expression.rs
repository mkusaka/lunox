//! Kernels proved by verification/fragments/expression.rs.
// Verus reads kernels as edition 2021, which has no let chains.
#![allow(clippy::collapsible_if)]
#[cfg(verus_keep_ghost)]
use super::statement::{call, called_value, concat, concat_expression, raised};
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    chunk::{Constant, MAX_SHORT_STRING},
    codegen::{Generator, Result, failure, folded_number},
    compiler::Expr,
    kernels::{
        assignment::{Place, integer_key, key_falls_through},
        branch::{compare_pool, compare_small, comparison_order, relation},
        emitter::{byte, small_load, small_number},
        lowering::{immediate, indexed_event, indexed_pair},
        operands::short_constant,
        statement::{call, concat},
    },
    opcode::Opcode as Op,
};

// Where a table with a constant string key can be read from.
#[derive(Clone, Copy)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum TableSource {
    Register(usize),
    Upvalue(usize),
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures *out == bare(*expr), within(*out, *expr),
    decreases expr,
))]
pub(crate) fn unparen(expr: &Expr) -> &Expr {
    match expr {
        Expr::Paren(inner) => unparen(inner),
        _ => expr,
    }
}

// A literal left operand can let the parser reach the right one
// without any jump. Only then is the latter still a literal key or
// a reusable local. A short circuit to the left needs a register.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures stands_for(*out, *expr), within(*out, *expr), !(*out is Paren),
        operand_syntax(*out)==operand_syntax(*expr),
        operand_syntax(*out)==operand_leaf_syntax(*out),
        operand_syntax(*out).name.is_some() == (*out is Var),
        !(bare(*expr) is Binary || bare(*expr) is Chain) ==> *out == bare(*expr),
        *out!=bare(*expr) ==> bare(*expr) is Chain || bare(*expr) is Binary && logical(bare(*expr)->Binary_0@),
        negation_tail(*out) ==> negation_tail(*expr),
        statement::source_layout::simple_operand(*expr) ==> *out==bare(*expr),
        raised::fault_refines(*expr,*out),
    decreases expr, 1int,
))]
pub(crate) fn fallthrough_operand(expr: &Expr) -> &Expr {
    let key = unparen(expr);
    #[cfg(verus_keep_ghost)]
    proof! { stands_bare(*expr); negation_at_bare(*expr); not_paren_bare(*expr); operand_bare(*expr); raised::bare_fault_refines(*expr); words(); }
    match key {
        Expr::Binary(op, lhs, rhs, _) if *op == "and" || *op == "or" => {
            let truth = key_truth(lhs);
            if key_falls_through(*op == "and", truth) {
                let out = fallthrough_operand(rhs);
                #[cfg(verus_keep_ghost)]
                proof! {
                    stands_right(*key, op@ == "and"@);
                    assert(truth == Some(op@ == "and"@));
                    stands_trans(*out, **rhs, *key);
                    stands_trans(*out, *key, *expr);
                    assert(operand_syntax(*key)==operand_syntax(**rhs));
                    raised::right_fault_refines(*expr,*out);
                }
                return out;
            }
            key
        }
        Expr::Chain(first, steps) if !steps.is_empty() => {
            let mut lhs: &Expr = first;
            let mut i = 0;
            #[cfg(verus_keep_ghost)]
            proof! { reach_first(*key); }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= steps.len(), *key is Chain, **first == *key->Chain_0, *steps == key->Chain_1,
                    reached(*key, **first, steps@.take(i as int), *lhs),
                    operand_prefix(*key,i as nat),
                    *lhs==if i==0 { **first } else { steps@[i as int-1].1 },
                    decreases_to!(*key => *lhs), within(*key, *expr), *key == bare(*expr),
                    stands_for(*key, *expr), negation_tail(*key)==negation_tail(*expr),
                    operand_syntax(*key)==operand_syntax(*expr), raised::fault_refines(*expr,*key),
                decreases steps.len() - i,
            ))]
            while i < steps.len() {
                let (op, rhs) = &steps[i];
                if !(*op == "and" || *op == "or")
                    || !key_falls_through(*op == "and", key_truth(lhs))
                {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(!operand_prefix(*key,(i+1) as nat));
                        no_operand_prefix(*key,(i+1) as nat,steps@.len());
                    }
                    return key;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    reach_next(*key, i as int, *lhs, op@ == "and"@);
                    assert(operand_prefix(*key,(i+1) as nat));
                }
                lhs = rhs;
                i += 1;
            }
            let out = fallthrough_operand(lhs);
            #[cfg(verus_keep_ghost)]
            proof! {
                reach_end(*key, *lhs);
                assert(*lhs==steps@.last().1);
                assert(operand_syntax(*key)==operand_syntax(*lhs));
                stands_trans(*out, *lhs, *key);
                stands_trans(*out, *key, *expr);
                raised::chain_fault_refines(*expr,*out);
            }
            out
        }
        _ => key,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==operand_syntax(*expr).truth,
        out.is_some() ==> known_truth(*expr, out.unwrap()),
    decreases expr, 2int,
))]
pub(crate) fn key_truth(expr: &Expr) -> Option<bool> {
    let key = fallthrough_operand(expr);
    let truth = match key {
        Expr::Nil => Some(false),
        Expr::Bool(value) => Some(*value),
        Expr::Bytes(_) => Some(true),
        Expr::Unary(op, inner) if *op == "not" => {
            let value = key_truth(inner)?;
            #[cfg(verus_keep_ghost)]
            proof! { truth_of_not(*key, value); }
            Some(!value)
        }
        _ => {
            let folded = folded_number(key).is_some();
            #[cfg(verus_keep_ghost)]
            proof! { assert(folded == folding::unfolded_number(*key).is_some()); }
            if folded { Some(true) } else { None }
        }
    };
    #[cfg(verus_keep_ghost)]
    proof! { if truth.is_some() { truth_of_bare(*expr, *key, truth.unwrap()); } }
    truth
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == truth(*expr),
    decreases expr,
))]
pub(crate) fn literal_truth(expr: &Expr) -> Option<bool> {
    match expr {
        Expr::Nil => Some(false),
        Expr::Bool(b) => Some(*b),
        Expr::Int(_) | Expr::Float(_) | Expr::Bytes(_) => Some(true),
        Expr::Paren(inner) => literal_truth(inner),
        Expr::Unary(op, inner) if *op == "not" => Some(!literal_truth(inner)?),
        _ => None,
    }
}

// The numbers are the metamethod events of ltm.h.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == event(op@),
))]
pub(crate) fn arithmetic(op: &str) -> Option<usize> {
    if op == "+" {
        Some(6)
    } else if op == "-" {
        Some(7)
    } else if op == "*" {
        Some(8)
    } else if op == "%" {
        Some(9)
    } else if op == "^" {
        Some(10)
    } else if op == "/" {
        Some(11)
    } else if op == "//" {
        Some(12)
    } else if op == "&" {
        Some(13)
    } else if op == "|" {
        Some(14)
    } else if op == "~" {
        Some(15)
    } else if op == "<<" {
        Some(16)
    } else if op == ">>" {
        Some(17)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == known(op@),
))]
pub(crate) fn relational(op: &str) -> bool {
    op == "==" || op == "~=" || op == "<" || op == "<=" || op == ">" || op == ">="
}

// Small numbers travel in the instruction, not in the constant table.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), dest < 255, dest < old(g)@.stack,
    ensures out.is_ok() ==> grows(old(g)@, final(g)@)
        && yields(old(g)@.code.len() as int, final(g)@, constant(value), dest as int, 255, true)
        && (pool_consumers::pool_index(final(g)@.code,old(g)@.code.len() as int,pool_consumers::PoolUse::Load).is_some()
            ==> pool_consumers::selected_at(final(g)@,old(g)@.code.len() as int,pool_consumers::PoolUse::Load,value))
        && (value is Float ==> float_words(final(g)@, old(g)@.code.len() as int, dest as int, value->Float_0.to_bits_spec())),
))]
pub(crate) fn load(g: &mut Generator<'_>, dest: usize, value: Constant) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; let ghost input = value; }
    if let Some((op, biased)) = small_load(&value) {
        g.emit_bx(op, dest, biased)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            small_loaded(start, g@, value, dest as int);
            reveal(pushed); reveal(emitted);
            assert(tag(g@.code[start.code.len() as int])!=3 && tag(g@.code[start.code.len() as int])!=4);
            if let Constant::Float(f) = value { emitted_immediate_float(start, g@, dest as int, f); }
        }
        return Ok(());
    }
    let index = g.constant(value);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost pooled = g@; }
    g.load_index(dest, index)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        pool_loaded(start, pooled, g@, input, index as int, dest as int);
        if let Constant::Float(f) = input { emitted_pool_float(start, pooled, g@, dest as int, f, index as int); }
    }
    Ok(())
}

// A bare local stays in its own register until a later assignment
// conflicts with it. Other operands are evaluated once, left to right.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= *old(next) || reads_local(*expr, old(g)@.scope),
    ensures out.is_ok() ==> grows(old(g)@, final(g)@) && out.unwrap()<final(g)@.stack
        && placed(old(g)@, final(g)@, *expr, out.unwrap() as int, *old(next) as int, *final(next) as int)
        && (statement::source_layout::simple_operand(*expr) ==>
            *final(next) as int==statement::source_layout::after_operand(old(g)@.scope,*expr,*old(next) as int))
        && (table_lowering::table_expr(*expr) ==> out.unwrap()==*old(next) && *final(next)==*old(next)+1
            && table_lowering::placed_table(old(g)@,final(g)@,*expr,*old(next) as int))
        && (*expr is Table ==> table_lowering::header_slot(old(g)@,final(g)@,*old(next) as int))
        && (*expr is Index || *expr is Vararg ==> out.unwrap()==*old(next) && *final(next)==*old(next)+1
            && tail_reached(old(g)@,final(g)@,*expr,*old(next) as int,final(g)@.code.len()-1))
        && raised::faults(old(g)@,final(g)@,*expr,out.unwrap() as int,*old(next) as int,false),
    decreases expr, 4int,
))]
pub(crate) fn operand(g: &mut Generator<'_>, expr: &Expr, next: &mut usize) -> Result<usize> {
    let source = fallthrough_operand(expr);
    if let Expr::Var(name) = source {
        let found = g.local(name);
        #[cfg(verus_keep_ghost)]
        proof! { assert(found==operand_slot(*expr,g@.scope)); }
        if let Some(reg) = found {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(stands_for(*source, *expr));
                same(g@);
                slot_below(g@,name@);
                assert(operand_slot(*expr,g@.scope)==Some(reg));
                bare_local(g@, *expr, name@, reg as int, *next as int);
                raised::no_retained_fault(g@,g@,*expr,reg as int,*next as int);
            }
            return Ok(reg);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(operand_slot(*expr,g@.scope).is_none());
        if reads_local(*expr,g@.scope) { super::local_operand(*expr,g@.scope); }
    }
    let reg = *next;
    expression(g, expr, reg)?;
    *next += 1;
    Ok(reg)
}

// Both operands produce booleans under NOT, so De Morgan preserves
// the selected value as well as short-circuiting and evaluation order.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), dest < old(g)@.stack, old(g)@.top <= dest || reads_local(*expr, old(g)@.scope),
    ensures out.is_ok() ==> ({
        let m = negation(meaning(*expr, old(g)@.scope));
        &&& grows(old(g)@, final(g)@)
        &&& old(g)@.top <= dest ==> yields(old(g)@.code.len() as int, final(g)@, m, dest as int, dest as int, false)
        &&& reads_local(*expr, old(g)@.scope) ==> yields(old(g)@.code.len() as int, final(g)@, m, dest as int, 255, true)
        &&& negation_tail(*expr) ==> tail_for(old(g)@.code.len() as int,final(g)@,m,dest as int,final(g)@.code.len()-1)
        &&& raised::negation_faults(old(g)@,final(g)@,*expr,dest as int)
    }),
    decreases expr, 5int,
))]
pub(crate) fn logical_not(g: &mut Generator<'_>, expr: &Expr, dest: usize) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    if let Some(b) = literal_truth(expr) {
        g.emit(if b { Op::Loadfalse } else { Op::Loadtrue }, dest, 0, 0)?;
        #[cfg(verus_keep_ghost)]
        proof! { negated_literal(start, g@, *expr, b, dest as int); raised::negated_literal_no_fault(start,g@,*expr,dest as int); }
        return Ok(());
    }
    match unparen(expr) {
        Expr::Binary(op, left, right, None) if *op == "and" || *op == "or" => {
            logical_not(g, left, dest)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost first = g@; }
            g.emit_k(Op::Test, dest, 0, 0, *op == "and")?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost half = g@; }
            let skip = g.reserve_jump()?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost test = g@; }
            #[cfg(verus_keep_ghost)]
            proof! { test_pushed(first, half, test, dest as int, dest as int, op@ == "and"@); }
            logical_not(g, right, dest)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost second = g@; }
            g.patch(skip)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                negated_logical(start, first, test, second, g@, *expr, op@, **left, **right, dest as int);
                raised::demorgan_fault(start,first,test,second,g@,*expr,**left,**right,op@,dest as int);
            }
            Ok(())
        }
        Expr::Unary(op, inner) if *op == "not" && is_comparison(unparen(inner)) => {
            expression(g, inner, dest)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                negation_at_bare(*expr); double_negation(start, g@, *expr, **inner, dest as int);
                raised::double_negation_fault(start,g@,*expr,**inner,dest as int);
            }
            Ok(())
        }
        _ => {
            let mut next = dest;
            let source = operand(g, expr, &mut next)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost read = g@; }
            g.emit(Op::Not, dest, source, 0)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                negated_operand(start, read, g@, *expr, source as int, dest as int, next as int);
                if dest<start.top { super::local_operand(*expr,start.scope); }
                raised::negated_operand_fault(start,read,g@,*expr,source as int,dest as int);
            }
            Ok(())
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == (*expr is Binary && known(expr->Binary_0@)),
))]
fn is_comparison(expr: &Expr) -> bool {
    match expr {
        Expr::Binary(op, ..) => relational(op),
        _ => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(g@),
    ensures match out {
        Some(r) => r<g@.stack && bare(*expr) is Var && slot(bare(*expr)->Var_0@, g@.scope) == Some(r),
        None => true,
    },
))]
fn local_operand(g: &Generator<'_>, expr: &Expr) -> Option<usize> {
    match unparen(expr) {
        Expr::Var(name) => g.local(name),
        _ => None,
    }
}

// Use an immediate or short constant index only when the fallback
// can encode the original event, sign and operand order exactly.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), dest < old(g)@.stack, *expr is Binary, event(expr->Binary_0@) == Some(op),
        old(g)@.top <= dest || reads_local(*expr->Binary_1, old(g)@.scope)
            || reads_local(*expr->Binary_2, old(g)@.scope),
    ensures out.is_ok() ==> grows(old(g)@, final(g)@) && if out.unwrap() {
        &&& tail_reached(old(g)@,final(g)@,*expr,dest as int,final(g)@.code.len()-2)
        &&& raised::arithmetic_faults(old(g)@,final(g)@,*expr,dest as int)
        &&& tag(final(g)@.code.last())==48 ==> arithmetic_sources(final(g)@,*expr->Binary_1)
            || arithmetic_sources(final(g)@,*expr->Binary_2)
        &&& old(g)@.top <= dest ==> emits(old(g)@, final(g)@, *expr, dest as int, dest as int, false)
        &&& reads_local(*expr->Binary_1, old(g)@.scope) || reads_local(*expr->Binary_2, old(g)@.scope) ==>
            emits(old(g)@, final(g)@, *expr, dest as int, 255, true)
    } else { final(g)@.code == old(g)@.code && plain_binary(expr->Binary_0@,*expr->Binary_2) },
    out.is_ok() && statement::source_layout::arithmetic_table_rhs(*expr) ==> !out.unwrap(),
    decreases expr, 0int,
))]
fn constant_math(g: &mut Generator<'_>, expr: &Expr, op: usize, dest: usize) -> Result<bool> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    let Expr::Binary(_, left, right, span) = expr else {
        return failure("binary operator expected");
    };
    #[cfg(verus_keep_ghost)]
    proof! { folding::unfolded_atom(**right); }
    let (input, value, flip): (&Expr, Constant, bool) = if let Some(n) = folded_number(right) {
        (&**left, n, false)
    } else if op == 6 || op == 8 || (13..=16).contains(&op) {
        match folded_number(left) {
            Some(n) => (&**right, n, true),
            None => return Ok(false),
        }
    } else {
        return Ok(false);
    };
    if let Constant::Int(i) = value {
        if let Some(encoded) = immediate(op, flip, i) {
            if let Some((op_line, end_line)) = *span {
                g.move_to_line(if flip { end_line } else { op_line });
            }
            let mut next = dest;
            let reg = operand(g, input, &mut next)?;
            if let Some((op_line, _)) = *span {
                g.move_to_line(op_line);
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost read = g@; }
            #[cfg(verus_keep_ghost)]
            proof! { lowering::immediate_primary(encoded,op,flip,i); }
            g.emit_immediate(encoded, dest, reg)?;
            if let Some((_, end_line)) = *span {
                g.move_to_line(end_line);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                lowering::emitted_words(read.code,encoded,dest as u8,reg as u8);
                immediate_math(start, read, g@, *expr, op, flip, i, encoded, reg as int, dest as int, next as int);
            }
            return Ok(true);
        }
    }
    let Some(event) = indexed_event(op, flip, matches!(value, Constant::Int(_))) else {
        return Ok(false);
    };
    let index = g.constant(value);
    if !short_constant(index) {
        return Ok(false);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost pooled = g@; }
    if let Some((op_line, end_line)) = *span {
        g.move_to_line(if flip { end_line } else { op_line });
    }
    let mut next = dest;
    let reg = operand(g, input, &mut next)?;
    if let Some((op_line, _)) = *span {
        g.move_to_line(op_line);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost read = g@; }
    let (word, helper) = indexed_pair(event, flip, byte(dest)?, byte(reg)?, byte(index)?);
    g.push(word);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost fast=g@; }
    g.push(helper);
    #[cfg(verus_keep_ghost)]
    proof! { grown(read,fast,g@); }
    if let Some((_, end_line)) = *span {
        g.move_to_line(end_line);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(1u32<<15==32768u32) by(bit_vector);
        certify_indexed_arithmetic(read,fast,g@,if flip {**left} else {**right},value,index as int,event as int,flip,word,helper);
        indexed_math(start, pooled, read, g@, *expr, op, flip, value, index as int, reg as int, dest as int,
            next as int, word, helper);
    }
    Ok(true)
}

// Read lexical registers directly when neither operand has observable
// evaluation. A single store may alias either operand. The slow path
// still receives the original operands and metamethod event.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), dest < old(g)@.stack,
    ensures out.is_ok() ==> grows(old(g)@, final(g)@) && if out.unwrap() {
        *expr is Binary && event(expr->Binary_0@).is_some() && !known(expr->Binary_0@) && !logical(expr->Binary_0@)
            && emits(old(g)@, final(g)@, *expr, dest as int, 255, true)
            && tail_reached(old(g)@,final(g)@,*expr,dest as int,final(g)@.code.len()-2)
            && raised::arithmetic_faults(old(g)@,final(g)@,*expr,dest as int)
    } else { final(g)@.code == old(g)@.code },
    out.is_ok() && statement::source_layout::arithmetic_table_rhs(*expr) ==> !out.unwrap(),
    decreases expr, 1int,
))]
pub(crate) fn local_math(g: &mut Generator<'_>, expr: &Expr, dest: usize) -> Result<bool> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    let Expr::Binary(op, left, right, span) = expr else {
        return Ok(false);
    };
    let Some(op) = arithmetic(op) else {
        return Ok(false);
    };
    #[cfg(verus_keep_ghost)]
    proof! { words(); }
    match (local_operand(g, left), local_operand(g, right)) {
        (Some(lhs), Some(rhs)) => {
            #[cfg(verus_keep_ghost)]
            proof! { reveal(sane); assert(lhs<g@.stack && rhs<g@.stack); }
            if let Some((op_line, _)) = *span {
                g.move_to_line(op_line);
            }
            g.register_math(op, dest, lhs, rhs)?;
            if let Some((_, end_line)) = *span {
                g.move_to_line(end_line);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                words();
                math_operated(start, g@, expr->Binary_0@, op, dest as int, lhs as int, rhs as int);
                local_pair(start, g@, *expr, lhs as int, rhs as int, dest as int);
                super::local_operand(**left,start.scope);
                super::local_operand(**right,start.scope);
                slot_below(start,bare(**left)->Var_0@);
                slot_below(start,bare(**right)->Var_0@);
                raised::local_arithmetic_fault(start,g@,*expr,lhs as int,rhs as int,dest as int);
            }
            Ok(true)
        }
        // constant_math emits only when the other operand folds to
        // a number. The remaining input is already a local, so no
        // temporary can overwrite the destination before MMBIN*.
        (Some(_), None) | (None, Some(_)) => constant_math(g, expr, op, dest),
        (None, None) => Ok(false),
    }
}

// luaK_infix retains small numerals for order comparisons, and retains
// numerals or a short K operand for equality until the RHS is read.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= scratch, *expr is Binary, known(expr->Binary_0@),
    ensures out.is_ok() ==> grows(old(g)@,final(g)@) && if out.unwrap() {
        final(g)@.code.len()>old(g)@.code.len()
            && tests(old(g)@.code.len() as int,final(g)@,meaning(*expr,old(g)@.scope),scratch as int,jump)
            && comparison_source(final(g)@,*expr)
            && raised::comparison_faults(old(g)@,final(g)@,*expr,scratch as int)
    } else {final(g)@.code==old(g)@.code},
    decreases expr, 0int,
))]
fn compare_left_literal(
    g: &mut Generator<'_>,
    expr: &Expr,
    jump: bool,
    scratch: usize,
) -> Result<bool> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start=g@; }
    let Expr::Binary(source, left, right, span) = expr else {
        return Ok(false);
    };
    let equality = *source == "==" || *source == "~=";
    let k = if let Expr::Bytes(bytes) = &**left {
        if !equality {
            return Ok(false);
        }
        Constant::Bytes(bytes.clone())
    } else if let Some(k) = folded_number(left) {
        k
    } else {
        return Ok(false);
    };
    if matches!(&**right, Expr::Bytes(_) | Expr::Nil | Expr::Bool(_))
        || folded_number(right).is_some()
    {
        return Ok(false);
    }
    let small = small_number(&k);
    if small.is_none() && !equality {
        return Ok(false);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost literal=k; }
    let early = if let Constant::Bytes(bytes) = &k {
        let i = g.constant(Constant::Bytes(bytes.clone()));
        if !short_constant(i) {
            return Ok(false);
        }
        Some(i)
    } else {
        None
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost ready=g@; }
    if let Some((_, line)) = *span {
        g.move_to_line(line);
    }
    let mut next = scratch;
    let reg = operand(g, right, &mut next)?;
    let op = comparison_order(source, true);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost first=g@; }
    if let Some((_, line)) = *span {
        g.move_to_line(line);
    }
    let word = if let Some((n, float)) = small {
        let word = compare_small(op, byte(reg)?, n, float, jump);
        #[cfg(verus_keep_ghost)]
        proof! {
            words(); branch::small_tags(op@);
            assert(1u32<<15==32768u32) by(bit_vector);
            if literal is Float && word.is_some() {
                assert(float_result(literal->Float_0.to_bits_spec())==Value::FloatImmediate(n));
            }
            if let Some(w)=word { assert(against_encoded(w,g@,op@,reg as int,literal,jump)); }
        }
        word
    } else {
        let index = match early {
            Some(i) => i,
            None => match k {
                Constant::Int(i) => g.constant(Constant::Int(i)),
                Constant::Float(f) => g.constant(Constant::Float(f)),
                _ => return failure("invalid comparison literal"),
            },
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(index < g@.constants.len());
            assert(same_constant(g@.constants[index as int],literal));
        }
        if !short_constant(index) {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost pool=g@; }
            g.register(next)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost reserve=g@; }
            load(g, next, k)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost read=g@; }
            let Some(w) = relation(op, byte(reg)?, byte(next)?, jump) else {
                return failure("invalid comparison");
            };
            #[cfg(verus_keep_ghost)]
            proof! { branch::relation_word_fields(op@,reg as u8,next as u8,jump); }
            g.push(w);
            #[cfg(verus_keep_ghost)]
            proof! {
                words(); literal_constant(**left,literal); literal_no_slot(**left,start.scope);
                branch::relation_word_fields(op@,reg as u8,next as u8,jump);
                grown(first,pool,reserve); grown(first,reserve,read);
                same(first);
                rebase_read(start,ready,first,first,**right,reg as int,scratch as int,next as int);
                raised::extend_operand_fault(start,ready,first,first,**right,reg as int,scratch as int);
                late_equality_test(start,first,read,g@,*expr,literal,true,reg as int,next as int,scratch as int,jump,w);
            }
            return Ok(true);
        }
        let word = compare_pool(op, byte(reg)?, byte(index)?, jump);
        #[cfg(verus_keep_ghost)]
        proof! {
            words(); assert(1u32<<15==32768u32) by(bit_vector);
            if let Some(w)=word { assert(against_encoded(w,g@,op@,reg as int,literal,jump)); }
        }
        word
    };
    let Some(w) = word else {
        return failure("invalid comparison");
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost read=g@; }
    #[cfg(verus_keep_ghost)]
    proof! { branch::small_tags(op@); assert(lowered_frame::fixed_end(w)<=g@.stack); }
    g.push(w);
    #[cfg(verus_keep_ghost)]
    proof! {
        words(); branch::small_tags(op@); literal_constant(**left,literal); literal_no_slot(**left,start.scope);
        assert(against_encoded(w,read,op@,reg as int,literal,jump));
        rebase_read(start,ready,first,read,**right,reg as int,scratch as int,next as int);
        raised::extend_operand_fault(start,ready,first,read,**right,reg as int,scratch as int);
        literal_test(start,read,g@,*expr,op@,**right,**left,true,literal,reg as int,scratch as int,jump,w);
    }
    Ok(true)
}

// A lookup supplies the register. A small numeral or a short constant
// index for equality fits in the comparison word without another slot.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= scratch, *expr is Binary, known(expr->Binary_0@),
    ensures out.is_ok() ==> grows(old(g)@,final(g)@) && if out.unwrap() {
        final(g)@.code.len()>old(g)@.code.len()
            && tests(old(g)@.code.len() as int,final(g)@,meaning(*expr,old(g)@.scope),scratch as int,jump)
            && comparison_source(final(g)@,*expr)
            && raised::comparison_faults(old(g)@,final(g)@,*expr,scratch as int)
    } else { final(g)@ == old(g)@ },
    decreases expr, 0int,
))]
fn compare_index_literal(
    g: &mut Generator<'_>,
    expr: &Expr,
    jump: bool,
    scratch: usize,
) -> Result<bool> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start=g@; }
    let Expr::Binary(op, left, right, span) = expr else {
        return Ok(false);
    };
    if !matches!(unparen(left), Expr::Index(..)) {
        return Ok(false);
    }
    let equality = *op == "==" || *op == "~=";
    let literal = match unparen(right) {
        Expr::Nil if equality => Constant::Nil,
        Expr::Bool(value) if equality => Constant::Bool(*value),
        Expr::Bytes(bytes) if equality => Constant::Bytes(bytes.clone()),
        _ => match folded_number(right) {
            Some(number) => number,
            None => return Ok(false),
        },
    };
    let small = small_number(&literal);
    if small.is_none() && !equality {
        return Ok(false);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost constant=literal; }
    #[cfg(verus_keep_ghost)]
    proof! { indexed_literal_constant(**right,constant); literal_no_slot(**right,start.scope); }
    if let Some((line, _)) = *span {
        g.move_to_line(line);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost ready=g@; }
    let mut next = scratch;
    let reg = operand(g, left, &mut next)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost first=g@; }
    if let Some((_, line)) = *span {
        g.move_to_line(line);
    }
    let word = if let Some((number, float)) = small {
        let word = compare_small(op, byte(reg)?, number, float, jump);
        #[cfg(verus_keep_ghost)]
        proof! {
            words(); branch::small_tags(op@);
            assert(1u32<<15==32768u32) by(bit_vector);
            if constant is Float {
                assert(float_result(constant->Float_0.to_bits_spec())==Value::FloatImmediate(number));
            }
            if let Some(w)=word { assert(against_encoded(w,g@,op@,reg as int,constant,jump)); }
        }
        word
    } else {
        let index = match &literal {
            Constant::Int(i) => g.constant(Constant::Int(*i)),
            Constant::Float(f) => g.constant(Constant::Float(*f)),
            Constant::Bytes(bytes) => g.constant(Constant::Bytes(bytes.clone())),
            Constant::Nil => g.constant(Constant::Nil),
            Constant::Bool(value) => g.constant(Constant::Bool(*value)),
        };
        if !short_constant(index) {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost pool=g@; }
            g.register(next)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost reserve=g@; }
            let primitive = match literal {
                Constant::Nil => Some(Op::Loadnil),
                Constant::Bool(false) => Some(Op::Loadfalse),
                Constant::Bool(true) => Some(Op::Loadtrue),
                _ => None,
            };
            if let Some(opcode) = primitive {
                g.emit(opcode, next, 0, 0)?;
                #[cfg(verus_keep_ghost)]
                proof! { indexed_primitive_load(reserve,g@,constant,next as int); }
            } else {
                load(g, next, literal)?;
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost read=g@; }
            let Some(word) = relation(op, byte(reg)?, byte(next)?, jump) else {
                return failure("invalid comparison");
            };
            #[cfg(verus_keep_ghost)]
            proof! { branch::relation_word_fields(op@,reg as u8,next as u8,jump); }
            g.push(word);
            #[cfg(verus_keep_ghost)]
            proof! {
                words(); branch::relation_word_fields(op@,reg as u8,next as u8,jump);
                grown(first,pool,reserve); grown(first,reserve,read);
                same(first);
                rebase_read(start,ready,first,first,**left,reg as int,scratch as int,next as int);
                raised::extend_operand_fault(start,ready,first,first,**left,reg as int,scratch as int);
                late_equality_test(start,first,read,g@,*expr,constant,false,reg as int,next as int,scratch as int,jump,word);
            }
            return Ok(true);
        }
        let word = compare_pool(op, byte(reg)?, byte(index)?, jump);
        #[cfg(verus_keep_ghost)]
        proof! {
            words(); assert(1u32<<15==32768u32) by(bit_vector);
            if let Some(w)=word { assert(against_encoded(w,g@,op@,reg as int,constant,jump)); }
        }
        word
    };
    let Some(word) = word else {
        return failure("invalid comparison");
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost read=g@; }
    #[cfg(verus_keep_ghost)]
    proof! { branch::small_tags(op@); assert(lowered_frame::fixed_end(word)<=g@.stack); }
    g.push(word);
    #[cfg(verus_keep_ghost)]
    proof! {
        rebase_read(start,ready,first,read,**left,reg as int,scratch as int,next as int);
        raised::extend_operand_fault(start,ready,first,read,**left,reg as int,scratch as int);
        literal_test(start,read,g@,*expr,op@,**left,**right,false,constant,reg as int,scratch as int,jump,word);
    }
    Ok(true)
}

// Compare a variable with a literal without loading either twice. On
// success the final word is the comparison. The caller appends its jump.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= scratch,
    ensures out.is_ok() ==> grows(old(g)@, final(g)@) && if out.unwrap() {
        *expr is Binary && known(expr->Binary_0@)
        && final(g)@.code.len() > old(g)@.code.len()
        && tests(old(g)@.code.len() as int, final(g)@, meaning(*expr, old(g)@.scope), scratch as int, jump_on_true)
        && comparison_source(final(g)@,*expr)
        && raised::comparison_faults(old(g)@,final(g)@,*expr,scratch as int)
    } else { final(g)@.code == old(g)@.code },
    decreases expr, 1int,
))]
pub(crate) fn compare(
    g: &mut Generator<'_>,
    expr: &Expr,
    jump_on_true: bool,
    scratch: usize,
) -> Result<bool> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    let Expr::Binary(source, left, right, span) = expr else {
        return Ok(false);
    };
    if !relational(source) {
        return Ok(false);
    }
    let (left, right) = (&**left, &**right);
    let (name, literal, swap) = match (left, right) {
        (Expr::Var(x), lit) if g.local(x).is_some() => (x, lit, false),
        (lit, Expr::Var(y)) if g.local(y).is_some() => (y, lit, true),
        (Expr::Var(x), lit) => (x, lit, false),
        (lit, Expr::Var(y)) => (y, lit, true),
        _ => {
            if compare_index_literal(g, expr, jump_on_true, scratch)? {
                return Ok(true);
            }
            return compare_left_literal(g, expr, jump_on_true, scratch);
        }
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost var = if swap { *right } else { *left }; }
    let local = g.local(name);
    let op = comparison_order(source, swap);
    let constant = match literal {
        Expr::Bytes(s) => Constant::Bytes(s.clone()),
        Expr::Nil => Constant::Nil,
        Expr::Bool(b) => Constant::Bool(*b),
        _ => match folded_number(literal) {
            Some(k) => k,
            None => return Ok(false),
        },
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost value = constant; }
    #[cfg(verus_keep_ghost)]
    proof! {
        literal_constant(*literal, value);
        if *literal is Nil || *literal is Bool || *literal is Bytes {
            assert(operand_slot(*literal,start.scope).is_none()) by {
                reveal(operand_slot); reveal_with_fuel(operand_syntax,2); reveal_with_fuel(operand_leaf_syntax,2);
            }
        } else { folding::numeral_operand(*literal,start.scope); }
        same(start);
    }
    let small = small_number(&constant);
    let captured = if local.is_none() {
        let index = g.upvalue(name);
        if index.is_none() {
            return Ok(false);
        }
        index
    } else {
        None
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost bound = g@; }
    #[cfg(verus_keep_ghost)]
    proof! { same(bound); }
    let mut pooled = None;
    if small.is_none() && (op == "==" || op == "~=") {
        let index = g.constant(constant);
        if short_constant(index) {
            pooled = Some(index);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost ready = g@; }
    #[cfg(verus_keep_ghost)]
    proof! { grown(start, bound, ready); same(ready); }
    let a = match local {
        Some(reg) => reg,
        None => scratch,
    };
    let word = if let Some((n, float)) = small {
        let word = compare_small(op, byte(a)?, n, float, jump_on_true);
        #[cfg(verus_keep_ghost)]
        proof! {
            words(); branch::small_tags(op@);
            assert(1u32<<15==32768u32) by(bit_vector);
            if value is Float && word.is_some() {
                assert(float_result(value->Float_0.to_bits_spec()) == Value::FloatImmediate(n));
            }
            if let Some(w)=word { assert(against_encoded(w,ready,op@,a as int,value,jump_on_true)); }
        }
        word
    } else if let Some(index) = pooled {
        compare_pool(op, byte(a)?, byte(index)?, jump_on_true)
    } else if local.is_some() {
        if let Some((op_line, end_line)) = *span {
            // Order comparisons load a non-immediate left operand at infix.
            let left = swap && *source != "==" && *source != "~=";
            g.move_to_line(if left { op_line } else { end_line });
        }
        expression(g, literal, scratch)?;
        relation(op, byte(a)?, byte(scratch)?, jump_on_true)
    } else {
        return Ok(false);
    };
    let Some(word) = word else {
        return failure("invalid comparison");
    };
    if let Some(index) = captured {
        g.register(scratch)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost framed = g@; }
        if let Some((op_line, end_line)) = *span {
            g.move_to_line(if swap { end_line } else { op_line });
        }
        g.emit(Op::Getupval, scratch, index, 0)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            grown(start, ready, framed);
            grown(bound, ready, framed);
            captures_later(bound, framed, name@, index as int);
            upvalue_read(start, framed, g@, var, index as int, scratch as int);
            grown(ready, framed, g@);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost read = g@; }
    if let Some((_, end_line)) = *span {
        g.move_to_line(end_line);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        words(); branch::small_tags(op@);
        if small.is_none() && pooled.is_none() {
            branch::relation_word_fields(op@,a as u8,scratch as u8,jump_on_true);
        }
        assert(lowered_frame::fixed_end(word)<=g@.stack);
    }
    g.push(word);
    #[cfg(verus_keep_ghost)]
    proof! {
        words();
        assert(1u32<<15==32768u32) by(bit_vector);
        if let Some(i)=pooled {
            assert(read.constants[i as int]==ready.constants[i as int]);
        }
        if small.is_some() || pooled.is_some() {
            assert(against_encoded(word,read,op@,a as int,value,jump_on_true));
            branch::small_tags(op@);
        } else {
            branch::relation_word_fields(op@,a as u8,scratch as u8,jump_on_true);
        }
        assert(tag(word)!=79);
        if let Some(i)=captured {
            grown(bound,ready,read);
            captures_later(bound,read,name@,i as int);
        }
        grown(start,ready,read);
        raised::bound_operand_no_fault(start,read,var,a as int,scratch as int,match captured {Some(i)=>Some(i as int),None=>None});
        comparison(start, ready, read, g@, *expr, op@, var, *literal, swap, value, local, a as int, scratch as int,
            jump_on_true, word, small.is_some() || pooled.is_some());
    }
    Ok(true)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), dest<old(g)@.stack, lhs<old(g)@.stack, rhs<old(g)@.stack,
        op@ == ".."@ ==> old(g)@.top <= dest && lhs == dest && rhs == dest + 1,
    ensures out.is_ok() ==> operated(old(g)@, final(g)@, op@, dest as int, lhs as int, rhs as int)
        && (event(op@).is_some() ==> raised::register_faults(old(g)@,final(g)@,op@,lhs as int,rhs as int))
        && (known(op@) ==> raised::relation_faults(old(g)@,final(g)@,op@,lhs as int,rhs as int)),
))]
pub(crate) fn binary(
    g: &mut Generator<'_>,
    op: &str,
    dest: usize,
    lhs: usize,
    rhs: usize,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    if op == ".." {
        g.emit(Op::Concat, dest, 2, 0)?;
        #[cfg(verus_keep_ghost)]
        proof! { concatenated(start, g@, op@, dest as int, lhs as int, rhs as int); }
        return Ok(());
    }
    if let Some(event) = arithmetic(op) {
        g.register_math(event, dest, lhs, rhs)?;
        #[cfg(verus_keep_ghost)]
        proof! { math_operated(start, g@, op@, event, dest as int, lhs as int, rhs as int); }
        return Ok(());
    }
    let Some(word) = relation(op, byte(lhs)?, byte(rhs)?, true) else {
        return failure("unknown binary operator");
    };
    #[cfg(verus_keep_ghost)]
    proof! { branch::relation_word_fields(op@,lhs as u8,rhs as u8,true); }
    g.push(word);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost test = g@; }
    g.emit_boolean(dest)?;
    #[cfg(verus_keep_ghost)]
    proof! { relation_operated(start, test, g@, op@, dest as int, lhs as int, rhs as int, word); }
    Ok(())
}

// A flattened chain has no left expression to lower, only its accumulator.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= dest < old(g)@.stack,
    ensures out.is_ok() ==> grows(old(g)@,final(g)@),
        out==Ok(false) ==> extended(old(g)@,final(g)@) && plain_binary(op@,*rhs),
        out==Ok(true) ==> ({
            &&& event(op@).is_some() && final(g)@.code.len()==old(g)@.code.len()+2
            &&& result_suffix(final(g)@,dest as int,old(g)@.code.len() as int)
            &&& tag(final(g)@.code.last())==48 ==> arithmetic_sources(final(g)@,*rhs)
            &&& exists |k:Constant| #[trigger] folds_to(*rhs,k) && (k is Int || k is Float)
                && folding::unfolded_number(*rhs)==Some(folding::number_constant(k))
                && stepped(old(g)@,final(g)@,against_constant(op@,false,k),dest as int,dest as int)
        }),
))]
fn accumulator_math(g: &mut Generator<'_>, op: &str, rhs: &Expr, dest: usize) -> Result<bool> {
    #[cfg(verus_keep_ghost)]
    proof! { same(g@); }
    let Some(event) = arithmetic(op) else {
        return Ok(false);
    };
    let Some(value) = folded_number(rhs) else {
        return Ok(false);
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; let ghost k = value; }
    if let Constant::Int(n) = value {
        if let Some(encoded) = immediate(event, false, n) {
            #[cfg(verus_keep_ghost)]
            proof! { lowering::immediate_primary(encoded,event,false,n); }
            g.emit_immediate(encoded, dest, dest)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                lowering::emitted_words(start.code,encoded,dest as u8,dest as u8);
                immediate_action(start,g@,op@,event,false,n,encoded,dest as int,dest as int);
            }
            return Ok(true);
        }
    }
    let Some(event) = indexed_event(event, false, matches!(value, Constant::Int(_))) else {
        return Ok(false);
    };
    let index = g.constant(value);
    if !short_constant(index) {
        #[cfg(verus_keep_ghost)]
        proof! { same(start); }
        return Ok(false);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost pooled = g@; }
    let register = byte(dest)?;
    let (word, helper) = indexed_pair(event, false, register, register, byte(index)?);
    g.push(word);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost fast=g@; }
    g.push(helper);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(1u32<<15==32768u32) by(bit_vector);
        certify_indexed_arithmetic(pooled,fast,g@,*rhs,k,index as int,event as int,false,word,helper);
        grown(pooled,fast,g@);
        same(start);
        indexed_action(pooled,g@,op@,event as usize,false,k,index as int,dest as int,dest as int,word,helper);
        rebase_stepped(start,pooled,g@,against_constant(op@,false,k),dest as int);
    }
    Ok(true)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= dest < old(g)@.stack,
    ensures out.is_ok() ==> grows(old(g)@, final(g)@)
        && emits(old(g)@, final(g)@, *expr, dest as int, dest as int, false)
        && (chain_math(*expr) ==> tail_reached(old(g)@,final(g)@,*expr,dest as int,final(g)@.code.len()-2)),
    decreases expr, 1int,
))]
fn chain(g: &mut Generator<'_>, expr: &Expr, dest: usize) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    let Expr::Chain(first, steps) = expr else {
        return failure("operator chain expected");
    };
    expression(g, first, dest)?;
    #[cfg(verus_keep_ghost)]
    proof! { chain_start(start, g@, **first, steps@, dest as int); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= steps.len(), start == old(g)@, start.top <= dest < g@.stack, dest < 255, sane(g@),
            grows(start, g@), *expr is Chain, **first == *expr->Chain_0, *steps == expr->Chain_1,
            yields(start.code.len() as int, g@, folded(**first, steps@.take(i as int), start.scope),
                dest as int, dest as int, false),
            i>0 && event(steps@[i as int-1].0@).is_some() ==>
                tail_for(start.code.len() as int,g@,folded(**first,steps@.take(i as int),start.scope),dest as int,g@.code.len()-2),
        decreases steps.len() - i,
    ))]
    while i < steps.len() {
        let (op, rhs) = &steps[i];
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost left = g@; }
        #[cfg(verus_keep_ghost)]
        proof! { step_smaller(*expr, i as int); words(); }
        if *op == "and" || *op == "or" {
            g.emit_k(Op::Test, dest, 0, 0, *op == "or")?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost half = g@; }
            let skip = g.reserve_jump()?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost test = g@; }
            #[cfg(verus_keep_ghost)]
            proof! { test_pushed(left, half, test, dest as int, dest as int, op@ == "or"@); }
            expression(g, rhs, dest)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost right = g@; }
            g.patch(skip)?;
            #[cfg(verus_keep_ghost)]
            proof! { chain_logical(start, left, test, right, g@, **first, steps@, i as int, dest as int); }
        } else if accumulator_math(g, op, rhs, dest)? {
            #[cfg(verus_keep_ghost)]
            proof! {
                let k=choose |k:Constant| #[trigger] folds_to(*rhs,k)
                    && (k is Int || k is Float) && folding::unfolded_number(*rhs)==Some(folding::number_constant(k))
                    && stepped(left,g@,against_constant(op@,false,k),dest as int,dest as int);
                chain_literal(start,left,g@,**first,steps@,i as int,dest as int,k);
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost begin = g@; }
            expression(g, rhs, dest + 1)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost right = g@; }
            binary(g, op, dest, dest, dest + 1)?;
            #[cfg(verus_keep_ghost)]
            proof! { chain_binary(start, left, begin, right, g@, **first, steps@, i as int, dest as int); }
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { chain_end(start, g@, *expr, dest as int); }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= dest < old(g)@.stack,
        *expr is Binary, event(expr->Binary_0@).is_none(),
    ensures out.is_ok() ==> grows(old(g)@, final(g)@)
        && emits(old(g)@, final(g)@, *expr, dest as int, dest as int, false)
        && (*expr is Binary && event(expr->Binary_0@).is_some() ==>
            tail_reached(old(g)@,final(g)@,*expr,dest as int,final(g)@.code.len()-2))
        && (known(expr->Binary_0@) ==> raised::comparison_faults(old(g)@,final(g)@,*expr,dest as int))
        && (logical(expr->Binary_0@) ==> raised::faults(old(g)@,final(g)@,*expr,dest as int,dest as int,false)),
    decreases expr, 1int,
))]
fn general_binary(g: &mut Generator<'_>, expr: &Expr, dest: usize) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    let Expr::Binary(op, left, right, span) = expr else {
        return failure("binary operator expected");
    };
    if let Some((line, _)) = span {
        g.move_to_line(*line);
    }
    let concat = *op == "..";
    let mut next = dest;
    let lhs = if concat {
        expression(g, left, dest)?;
        next += 1;
        dest
    } else {
        let r = operand(g, left, &mut next)?;
        #[cfg(verus_keep_ghost)]
        proof! { assert(placed(start,g@,**left,r as int,dest as int,next as int)); }
        r
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost first = g@; let ghost low = next; }
    #[cfg(verus_keep_ghost)]
    proof! { if !concat { assert(placed(start,first,**left,lhs as int,dest as int,low as int)); } }
    if *op == "and" || *op == "or" {
        if lhs == dest {
            g.emit_k(Op::Test, dest, 0, 0, *op == "or")?;
        } else {
            g.emit_k(Op::Testset, dest, lhs, 0, *op == "or")?;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost half = g@; }
        let skip = g.reserve_jump()?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost test = g@; }
        #[cfg(verus_keep_ghost)]
        proof! { test_pushed(first, half, test, lhs as int, dest as int, op@ == "or"@); }
        expression(g, right, dest)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost second = g@; }
        g.patch(skip)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            logical_binary(start, first, test, second, g@, *expr, lhs as int, dest as int, next as int);
            raised::logical_emitted_fault(start,first,test,second,g@,*expr,lhs as int,dest as int,next as int);
        }
        return Ok(());
    }
    if let Some((_, line)) = span {
        g.move_to_line(*line);
    }
    let rhs = if concat {
        expression(g, right, next)?;
        if let Some((op_line, _)) = *span {
            g.move_to_line(op_line);
        }
        next
    } else {
        operand(g, right, &mut next)?
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost second = g@; }
    binary(g, op, dest, lhs, rhs)?;
    if let Some((_, end_line)) = *span {
        g.move_to_line(end_line);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if concat {
            pair_binary(start, first, second, g@, *expr, lhs as int, low as int, dest as int);
        } else {
            operand_pair(start,start,first,second,g@,*expr,lhs as int,rhs as int,dest as int,low as int,next as int);
            if known(op@) {
                same(start);
                raised::canonical_binary_fault(start,start,first,second,g@,*expr,lhs as int,rhs as int,dest as int,low as int,next as int);
            }
        }
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= dest < old(g)@.stack, *expr is Binary,
    ensures out.is_ok() ==> grows(old(g)@, final(g)@)
        && emits(old(g)@, final(g)@, *expr, dest as int, dest as int, false)
        && (event(expr->Binary_0@).is_some() ==>
            tail_reached(old(g)@,final(g)@,*expr,dest as int,final(g)@.code.len()-2)
                && raised::arithmetic_faults(old(g)@,final(g)@,*expr,dest as int))
        && (known(expr->Binary_0@) || logical(expr->Binary_0@) ==> raised::faults(old(g)@,final(g)@,*expr,dest as int,dest as int,false)),
        out.is_ok() && (*expr matches Expr::Binary(_,_,_,Some(_))) ==>
            emits(old(g)@,final(g)@,without_binary_span(*expr),dest as int,dest as int,false),
        out.is_ok() && statement::source_layout::arithmetic_table_rhs(*expr) ==>
            statement::source_layout::rhs_table_width(old(g)@,final(g)@,*expr,dest as int),
    decreases expr, 2int,
))]
fn binary_expression(g: &mut Generator<'_>, expr: &Expr, dest: usize) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    let Expr::Binary(op, left, right, span) = expr else {
        return failure("binary operator expected");
    };
    if compare(g, expr, true, dest)? {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost test = g@; }
        g.emit_boolean(dest)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            words();
            materialized(start, test, g@, *expr, dest as int);
            reveal(boolean_tail);
            raised::finish_comparison_fault(start,test,g@,*expr,dest as int);
            binary_span_erasure(start,g@,*expr,dest as int);
        }
        return Ok(());
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost untested = g@; }
    if local_math(g, expr, dest)? {
        #[cfg(verus_keep_ghost)]
        proof! {
            grown(start, untested, g@);
            settle(start, g@, *expr, dest as int, 255, true);
            tail_same_entry(start,untested,g@,*expr,dest as int,g@.code.len()-2);
            raised::rebase_arithmetic_fault(start,untested,g@,*expr,dest as int);
            binary_span_erasure(start,g@,*expr,dest as int);
        }
        return Ok(());
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost unread = g@; }
    #[cfg(verus_keep_ghost)]
    proof! { grown(start, untested, unread); words(); }
    if let Some(event) = arithmetic(op) {
        if constant_math(g, expr, event, dest)? {
            #[cfg(verus_keep_ghost)]
            proof! {
                grown(start, unread, g@);
                tail_same_entry(start,unread,g@,*expr,dest as int,g@.code.len()-2);
                raised::rebase_arithmetic_fault(start,unread,g@,*expr,dest as int);
                binary_span_erasure(start,g@,*expr,dest as int);
            }
            return Ok(());
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost begin = g@; }
        #[cfg(verus_keep_ghost)]
        proof! { grown(start, unread, begin); }
        if let Some((op_line, end_line)) = *span {
            // Lua can hold a numeral until the end of the expression.
            g.move_to_line(if folded_number(left).is_some() {
                end_line
            } else {
                op_line
            });
        }
        let mut next = dest;
        if let Some(k) = folded_number(left) {
            let rhs = operand(g, right, &mut next)?;
            let lhs = next;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost first=g@; let ghost literal=k; }
            g.register(lhs)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost reserve=g@; }
            load(g, lhs, k)?;
            if let Some((op_line, _)) = *span {
                g.move_to_line(op_line);
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost second=g@; }
            g.register_math(event, dest, lhs, rhs)?;
            if let Some((_, end_line)) = *span {
                g.move_to_line(end_line);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                math_operated(second,g@,op@,event,dest as int,lhs as int,rhs as int);
                literal_constant(**left,literal);
                grown(first,reserve,second);
                literal_no_slot(**left,start.scope);
                late_numeral(start,begin,first,second,g@,*expr,literal,lhs as int,rhs as int,dest as int);
                raised::late_arithmetic_fault(start,begin,first,second,g@,*expr,literal,lhs as int,rhs as int,dest as int);
                binary_span_erasure(start,g@,*expr,dest as int);
            }
            return Ok(());
        }
        let lhs = operand(g, left, &mut next)?;
        if let Some((_, end_line)) = *span {
            g.move_to_line(end_line);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost first = g@; let ghost low = next; }
        let rhs = operand(g, right, &mut next)?;
        if let Some((op_line, _)) = *span {
            g.move_to_line(op_line);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost second = g@; }
        g.register_math(event, dest, lhs, rhs)?;
        if let Some((_, end_line)) = *span {
            g.move_to_line(end_line);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            math_operated(second, g@, op@, event, dest as int, lhs as int, rhs as int);
            operand_pair(start, begin, first, second, g@, *expr, lhs as int, rhs as int, dest as int, low as int, next as int);
            raised::canonical_binary_fault(start,begin,first,second,g@,*expr,lhs as int,rhs as int,dest as int,low as int,next as int);
            if statement::source_layout::arithmetic_table_rhs(*expr) {
                grown(start, begin, first);
                statement::source_layout::record_rhs_table_width(start,first,second,g@,*expr,dest as int);
            }
            binary_span_erasure(start,g@,*expr,dest as int);
        }
        return Ok(());
    }
    general_binary(g, expr, dest)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        grown(start, unread, g@);
        if event(op@).is_some() { tail_same_entry(start,unread,g@,*expr,dest as int,g@.code.len()-2); }
        if known(op@) {
            raised::rebase_comparison_fault(start,unread,g@,*expr,dest as int);
            same(g@);
            raised::finish_comparison_fault(start,g@,g@,*expr,dest as int);
        } else if logical(op@) {
            same(g@);
            raised::extend_operand_fault(start,unread,g@,g@,*expr,dest as int,dest as int);
        }
        if span.is_some() { binary_span_erasure(start,g@,*expr,dest as int); }
    }
    Ok(())
}

// Return the register or captured slot that a lookup reads its table from.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@),
    ensures grows(old(g)@, final(g)@), final(g)@.code == old(g)@.code,
        match out {
            Some(id) => *table is Var && slot(table->Var_0@, old(g)@.scope).is_none()
                && captures(final(g)@, table->Var_0@, id as int),
            None => *table is Var && slot(table->Var_0@, old(g)@.scope).is_none()
                ==> !visible(old(g)@.outer, table->Var_0@),
        },
))]
fn captured_table(g: &mut Generator<'_>, table: &Expr) -> Option<usize> {
    match table {
        Expr::Var(name) if g.local(name).is_none() => g.upvalue(name),
        _ => None,
    }
}

// Direct field opcodes require a short string constant whose index
// fits in the C or B operand.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= *old(next), k < old(g)@.constants.len(),
        old(g)@.constants[k as int] is Bytes,
        match source { TableSource::Register(reg) => reg < *old(next) && reg < old(g)@.stack, _ => true },
    ensures out.is_ok() ==> grows(old(g)@, final(g)@) && *old(next) <= *final(next) && !(out.unwrap() is Local)
        && lowered_frame::place_frame(out.unwrap(),final(g)@.stack) && settled(out.unwrap(), *final(next) as int) && (*final(next) <= 255 || *final(next) == *old(next))
        && field_place(old(g)@, final(g)@, source, k as int, out.unwrap(), *old(next) as int)
        && selected_field(source,k,len <= MAX_SHORT_STRING && k <= 255,
            *old(next) as int,*final(next) as int,out.unwrap()),
))]
fn string_field(
    g: &mut Generator<'_>,
    source: TableSource,
    k: usize,
    len: usize,
    next: &mut usize,
) -> Result<Place> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; let ghost lo = *next as int; }
    #[cfg(verus_keep_ghost)]
    proof! { reveal(selected_field); }
    if len <= MAX_SHORT_STRING && short_constant(k) {
        let place = match source {
            TableSource::Register(reg) => Place::Field(reg, k),
            TableSource::Upvalue(id) => Place::Upfield(id, k),
        };
        #[cfg(verus_keep_ghost)]
        proof! { direct_field(start, source, k as int, place, lo); }
        return Ok(place);
    }
    let table = match source {
        TableSource::Register(reg) => reg,
        TableSource::Upvalue(id) => {
            let reg = *next;
            g.register(reg)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost framed = g@; }
            g.emit(Op::Getupval, reg, id, 0)?;
            #[cfg(verus_keep_ghost)]
            proof! { assert(extended(start, framed) && emitted(framed, g@, 9, lo, id as int, 0, false)); }
            *next += 1;
            reg
        }
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost loaded = g@; }
    let key = *next;
    g.register(key)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost ready = g@; }
    g.load_index(key, k)?;
    *next += 1;
    #[cfg(verus_keep_ghost)]
    proof! { indirect_field(start, loaded, ready, g@, source, k as int, table as int, key as int, lo); }
    Ok(Place::Index(table, key))
}

// Resolve the lexical _ENV for each global access.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= *old(next),
    ensures out.is_ok() ==> grows(old(g)@, final(g)@) && *old(next) <= *final(next)
        && settled(out.unwrap().0, *final(next) as int) && !(out.unwrap().0 is Local)
        && lowered_frame::place_frame(out.unwrap().0,final(g)@.stack)
        && (*final(next) <= 255 || *final(next) == *old(next))
        && out.unwrap().1 < final(g)@.constants.len()
        && constant_key(final(g)@.constants[out.unwrap().1 as int]) == Key::Bytes(vstd::utf8::encode_utf8(name@))
        && global_place_layout(old(g)@, final(g)@, name@,out.unwrap().0,out.unwrap().1,
            *old(next) as int,*final(next) as int)
        && named_access(old(g)@.code.len() as int,final(g)@,name@,out.unwrap().0,*old(next) as int)
        && locates(old(g)@.code.len() as int, final(g)@, named(name@, old(g)@.scope), out.unwrap().0,
            *old(next) as int),
))]
pub(crate) fn global(
    g: &mut Generator<'_>,
    name: &str,
    next: &mut usize,
) -> Result<(Place, usize)> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; let ghost lo = *next as int; }
    let source = if let Some(reg) = g.local("_ENV") {
        TableSource::Register(reg)
    } else if let Some(id) = g.upvalue("_ENV") {
        TableSource::Upvalue(id)
    } else {
        return failure("missing environment");
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost bound = g@; }
    #[cfg(verus_keep_ghost)]
    proof! { if source is Register { same(start); slot_below(start, "_ENV"@); } }
    let k = g.name_constant(name);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost ready = g@; }
    let bytes = name.as_bytes();
    let len = bytes.len();
    let place = string_field(g, source, k, len, next)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        grown(start, bound, ready);
        grown(bound, ready, g@);
        if let TableSource::Upvalue(id) = source { captures_later(bound, g@, "_ENV"@, id as int); }
        assert(prefix(ready.constants, g@.constants));
        assert(g@.constants[k as int] == ready.constants[k as int]);
        reveal(constant_key);
        assert(len == vstd::utf8::encode_utf8(name@).len());
        assert(global_place_layout(start,g@,name@,place,k,lo,*next as int)) by {
            reveal(global_place_layout);
            match source {
                TableSource::Register(r) => { assert(slot("_ENV"@,start.scope)==Some(r)); }
                TableSource::Upvalue(id) => { assert(captures(g@,"_ENV"@,id as int)); }
            }
        }
        global_field(start, ready, g@, source, name@, k as int, place, lo);
    }
    Ok((place, k))
}

// Resolve an assignment target or a lookup. Its registers stay live
// below *next until the caller loads from it or stores to it.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= *old(next),
    ensures out.is_ok() ==> grows(old(g)@, final(g)@) && *old(next) <= *final(next)
        && lowered_frame::place_frame(out.unwrap(),final(g)@.stack)
        && settled(out.unwrap(), *final(next) as int) && homed(out.unwrap(), old(g)@.top)
        && (*final(next) <= 255 || *final(next) == *old(next))
        && located_pool_key(final(g)@,*expr,out.unwrap())
        && locates(old(g)@.code.len() as int, final(g)@, target(*expr, old(g)@.scope), out.unwrap(),
            *old(next) as int)
        && statement::assignment_places::target_locates(old(g)@,final(g)@,*expr,out.unwrap(),*old(next) as int)
        && raised::target_faults(old(g)@,final(g)@,*expr,*old(next) as int),
    decreases expr, 0int,
))]
pub(crate) fn place(g: &mut Generator<'_>, expr: &Expr, next: &mut usize) -> Result<Place> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; let ghost lo = *next as int; }
    #[cfg(verus_keep_ghost)]
    proof! { reveal(located_pool_key); }
    match expr {
        Expr::Var(name) => {
            if let Some(reg) = g.local(name) {
                #[cfg(verus_keep_ghost)]
                proof! { local_place(start, *expr, reg as int, lo); slot_below(start, name@); raised::no_target_fault(start,g@,*expr,lo); }
                return Ok(Place::Local(reg));
            }
            if let Some(id) = g.upvalue(name) {
                #[cfg(verus_keep_ghost)]
                proof! { upvalue_place(start, g@, *expr, id as int, lo); raised::no_target_fault(start,g@,*expr,lo); }
                return Ok(Place::Upvalue(id));
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost free = g@; }
            let (place, _key) = global(g, name, next)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal(located_pool_key); reveal(global_place_layout); reveal(selected_field);
                assert(pool_consumers::place_key(place).is_some() ==> pool_consumers::place_key(place)==Some(_key as int));
                global_place(start, free, g@, *expr, place, _key, lo, *next as int);
                raised::no_target_fault(start,g@,*expr,lo);
            }
            Ok(place)
        }
        Expr::Index(table, source) => {
            let key = fallthrough_operand(source);
            let captured = captured_table(g, table);
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost begin = g@; }
            if let Expr::Bytes(bytes) = key {
                // Lower the receiver before interning the key. At the
                // 255/256 boundary this determines which access fits.
                let from = match captured {
                    Some(id) => TableSource::Upvalue(id),
                    None => TableSource::Register(operand(g, table, next)?),
                };
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost read = g@; let ghost low = *next as int; }
                #[cfg(verus_keep_ghost)]
                proof! { same(begin); }
                let k = g.constant(Constant::Bytes(bytes.clone()));
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost pool = g@; }
                let place = string_field(g, from, k, bytes.len(), next)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    reveal(selected_field);
                    assert(pool_consumers::place_key(place).is_some() ==> pool_consumers::place_key(place)==Some(k as int));
                    string_place(start, begin, read, pool, g@, *expr, *key, from, k as int, place, lo, low);
                    grown(read,pool,g@);
                    raised::constant_target_fault(start,begin,read,g@,*expr,*key,match from {TableSource::Register(r)=>r as int,_=>0},
                        lo,match captured {Some(i)=>Some(i as int),None=>None});
                }
                return Ok(place);
            }
            if let Some(index) = immediate_key(key) {
                let reg = operand(g, table, next)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    integer_place(start, begin, g@, *expr, *key, reg as int, index as int, lo, *next as int);
                    same(g@);
                    raised::constant_target_fault(start,begin,g@,g@,*expr,*key,reg as int,lo,None);
                }
                return Ok(Place::Integer(reg, index as usize));
            }
            let Some(id) = captured else {
                let reg = operand(g, table, next)?;
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost read = g@; let ghost low = *next as int; }
                let k = operand(g, key, next)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    index_place(start, begin, read, g@, *expr, *key, reg as int, k as int, lo, low, *next as int);
                    raised::equivalent_fault(read,g@,*key,**source,k as int,low);
                    raised::paired_target_fault(start,begin,read,g@,*expr,reg as int,k as int,lo,low);
                }
                return Ok(Place::Index(reg, k));
            };
            if deferred_key(key) {
                let reg = *next;
                g.register(reg)?;
                *next += 1;
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost framed = g@; }
                #[cfg(verus_keep_ghost)]
                proof! {
                    grown(start, begin, framed);
                    captures_later(begin, framed, (**table)->Var_0@, id as int);
                }
                // Discharge variables before loading the table, but
                // place a relocatable result in the following slot.
                if let Expr::Var(_) = key {
                    let k = operand(g, key, next)?;
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost read = g@; }
                    #[cfg(verus_keep_ghost)]
                    proof! { same(read); }
                    g.emit(Op::Getupval, reg, id, 0)?;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        captured_last(start, framed, read, read, g@, *expr, *key, id as int, reg as int, k as int, lo,
                            lo + 1, *next as int);
                        raised::equivalent_fault(framed,read,*key,**source,k as int,lo+1);
                        raised::captured_target_fault(start,framed,read,g@,*expr,id as int,k as int,lo,lo+1);
                    }
                    return Ok(Place::Index(reg, k));
                }
                g.emit(Op::Getupval, reg, id, 0)?;
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost read = g@; }
                let k = operand(g, key, next)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    captured_first(start, framed, read, g@, *expr, *key, id as int, k as int, lo, *next as int);
                    grown(framed,read,g@);
                    captures_later(framed,g@,(**table)->Var_0@,id as int);
                    raised::captured_pure_target(start,g@,*expr,*key,id as int,lo);
                }
                return Ok(Place::Index(reg, k));
            }
            let from = g.position();
            let first = *next;
            let pending = relocatable(key);
            let value = if pending {
                // The deferred-key test above already excluded a fold and a local.
                expression_with_folding(g, key, first, false)?;
                *next += 1;
                first
            } else {
                operand(g, key, next)?
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost read = g@; let ghost low = *next as int; }
            let second = *next;
            g.register(second)?;
            *next += 1;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost ready = g@; }
            // luaK_indexed places the table before a pending result.
            // Keep the operands and move only the destination.
            if pending {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let at=relocation_pc(*key,read.code.len() as int);
                    reveal(tail_reached); reveal(tail_for); reveal(extended);
                    assert(result_suffix(g@,first as int,at));
                }
                g.retarget(from, first, second)?;
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost edited = g@; }
                g.emit(Op::Getupval, first, id, 0)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    grown(begin, read, ready);
                    retarget::reaches_selected(begin,read,ready,edited,*key,first as int,second as int,
                        relocation_pc(*key,read.code.len() as int));
                    relocated_place(start,begin,read,ready,edited,g@,*expr,*key,id as int,lo);
                    raised::equivalent_fault(begin,read,*key,**source,lo,lo);
                    raised::retarget_fault(begin,read,ready,edited,g@,raised::fault_meaning(**source,begin.scope,2),lo,lo+1,
                        relocation_pc(*key,read.code.len() as int));
                    moved_result(begin,ready,edited,lo,lo+1);
                    grown(begin,edited,g@);
                    same(g@);
                    raised::captured_target_fault(start,begin,g@,g@,*expr,id as int,lo,lo,lo);
                }
                return Ok(Place::Index(first, second));
            }
            g.emit(Op::Getupval, second, id, 0)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                captured_last(start, begin, read, ready, g@, *expr, *key, id as int, second as int, value as int, lo, lo,
                    low);
                grown(read,ready,g@);
                raised::equivalent_fault(begin,read,*key,**source,value as int,lo);
                raised::captured_target_fault(start,begin,read,g@,*expr,id as int,value as int,lo,lo);
            }
            Ok(Place::Index(second, value))
        }
        _ => failure("expected an assignment target"),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_some() ==> folds_to(*expr, Constant::Int(out.unwrap() as i64))
        && !(*expr is Var)
        && folding::unfolded_number(*expr)==Some(Value::Int(out.unwrap() as i64)),
))]
pub(crate) fn immediate_key(expr: &Expr) -> Option<u8> {
    match folded_number(expr) {
        Some(Constant::Int(i)) => integer_key(i),
        _ => None,
    }
}

// These keys can be loaded after a captured receiver. An evaluated
// call result instead occupies its register before GETUPVAL.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires !(*expr is Paren),
    ensures *expr is Var ==> out, out && !(*expr is Var) ==> pure_key(*expr),
        out && !(*expr is Var) ==> !raised::fault_form(*expr) || folding::unfolded_number(*expr).is_some()
            || operand_syntax(*expr).truth.is_some(),
))]
fn deferred_key(expr: &Expr) -> bool {
    match expr {
        Expr::Nil
        | Expr::Bool(_)
        | Expr::Int(_)
        | Expr::Float(_)
        | Expr::Bytes(_)
        | Expr::Var(_) => true,
        Expr::Unary(op, value) if *op == "not" => {
            if let Some(_truth) = key_truth(value) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    pure_not_key(*expr,_truth);
                    reveal_with_fuel(operand_syntax,2); reveal_with_fuel(operand_leaf_syntax,2);
                }
                true
            } else {
                folded_number(expr).is_some()
            }
        }
        _ => folded_number(expr).is_some(),
    }
}

// Expressions that lcode.c leaves in VRELOC. The sole caller already
// passed the key through fallthrough_operand, whose result is a fixed point.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out ==> unplaced(*expr) && relocation_shape(*expr),
))]
fn relocatable(expr: &Expr) -> bool {
    match expr {
        Expr::Index(..) | Expr::Vararg => true,
        Expr::Unary(op, value) => *op != "not" || !jumps(value),
        Expr::Binary(op, ..) => arithmetic(op).is_some(),
        Expr::Chain(_, steps) => {
            !steps.is_empty() && arithmetic(steps[steps.len() - 1].0).is_some()
        }
        _ => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures !out ==> negation_tail(*expr) && !(bare(*expr) is Binary && known(bare(*expr)->Binary_0@)),
    decreases expr,
))]
fn jumps(expr: &Expr) -> bool {
    let key = fallthrough_operand(expr);
    #[cfg(verus_keep_ghost)]
    proof! { words(); }
    let op = match key {
        Expr::Unary(op, value) if *op == "not" => return jumps(value),
        Expr::Binary(op, ..) => *op,
        Expr::Chain(_, steps) if !steps.is_empty() => steps[steps.len() - 1].0,
        _ => {
            #[cfg(verus_keep_ghost)]
            proof! { assert(negation_tail(*key)); }
            return false;
        }
    };
    op != ".." && arithmetic(op).is_none()
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), dest<old(g)@.stack, lowered_frame::place_frame(place,old(g)@.stack),
    ensures out.is_ok() ==> pushed(old(g)@, final(g)@, final(g)@.code.last())
        && loads(final(g)@.code.last(), place, dest as int),
        out.is_ok() ==> match pool_consumers::place_key(place) {
            Some(i) if 0<=i<old(g)@.constants.len() => pool_consumers::selected_at(final(g)@,
                old(g)@.code.len() as int,pool_consumers::PoolUse::Key,old(g)@.constants[i]),
            _ => true,
        },
))]
pub(crate) fn read(g: &mut Generator<'_>, dest: usize, place: Place) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start=g@; }
    match place {
        Place::Local(reg) => g.emit(Op::Move, dest, reg, 0),
        Place::Upvalue(id) => g.emit(Op::Getupval, dest, id, 0),
        Place::Integer(t, k) => g.emit(Op::Geti, dest, t, k),
        Place::Index(t, k) => g.emit(Op::Gettable, dest, t, k),
        Place::Field(t, k) => {
            g.emit(Op::Getfield, dest, t, k)?;
            #[cfg(verus_keep_ghost)]
            proof! { pool_consumers::certify_field_key(start,g@,place,14,dest as int,t as int,k as int,false); }
            Ok(())
        }
        Place::Upfield(t, k) => {
            g.emit(Op::Gettabup, dest, t, k)?;
            #[cfg(verus_keep_ghost)]
            proof! { pool_consumers::certify_field_key(start,g@,place,11,dest as int,t as int,k as int,false); }
            Ok(())
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@) || (pending_slot(old(g)@) && dest+1==old(g)@.top && *expr is Function),
        old(g)@.top <= dest || direct(*expr, old(g)@.scope),
    ensures out.is_ok() ==> expression_emitted(old(g)@,final(g)@,*expr,dest as int)
        && (*expr is Table ==> table_lowering::header_slot(old(g)@,final(g)@,dest as int))
        && raised::faults(old(g)@,final(g)@,*expr,dest as int,if dest<old(g)@.top {255} else {dest as int},dest<old(g)@.top),
    decreases expr, 3int, 1int,
))]
pub(crate) fn expression(g: &mut Generator<'_>, expr: &Expr, dest: usize) -> Result<()> {
    expression_with_folding(g, expr, dest, true)
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@) || (pending_slot(old(g)@) && dest+1==old(g)@.top && *expr is Function),
        old(g)@.top <= dest || direct(*expr, old(g)@.scope),
    ensures out.is_ok() ==> expression_emitted(old(g)@,final(g)@,*expr,dest as int)
        && (*expr is Table ==> table_lowering::header_slot(old(g)@,final(g)@,dest as int))
        && (!fold && relocation_shape(*expr) ==>
            tail_reached(old(g)@,final(g)@,*expr,dest as int,relocation_pc(*expr,final(g)@.code.len() as int)))
        && raised::faults(old(g)@,final(g)@,*expr,dest as int,if dest<old(g)@.top {255} else {dest as int},dest<old(g)@.top),
    decreases expr, 3int, 0int,
))]
fn expression_with_folding(
    g: &mut Generator<'_>,
    expr: &Expr,
    dest: usize,
    fold: bool,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    g.register(dest)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost begin = g@; }
    if fold && matches!(expr, Expr::Unary(..) | Expr::Binary(..) | Expr::Chain(..)) {
        if let Some(n) = folded_number(expr) {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost literal = n; }
            load(g, dest, n)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                literal_constant(*expr, literal);
                folded_load(start, begin, g@, *expr, literal, dest as int);
                raised::no_folded_fault(start,g@,*expr,dest as int,if dest<start.top {255} else {dest as int},dest<start.top);
                if start.top<=dest && (*expr matches Expr::Binary(_,_,_,Some(_))) {
                    binary_span_erasure(start,g@,*expr,dest as int);
                }
            }
            return Ok(());
        }
    }
    match expr {
        Expr::Nil | Expr::Bool(_) => {
            let op = match expr {
                Expr::Nil => Op::Loadnil,
                Expr::Bool(true) => Op::Loadtrue,
                _ => Op::Loadfalse,
            };
            g.emit(op, dest, 0, 0)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                simple_load(start, begin, g@, *expr, dest as int);
                raised::no_expression_fault(start,g@,*expr,dest as int,if dest<start.top {255} else {dest as int},dest<start.top);
            }
            Ok(())
        }
        Expr::Int(_) | Expr::Float(_) | Expr::Bytes(_) => {
            let value = match expr {
                Expr::Int(i) => Constant::Int(*i),
                Expr::Float(f) => Constant::Float(*f),
                Expr::Bytes(s) => Constant::Bytes(s.clone()),
                _ => Constant::Nil,
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost literal = value; }
            load(g, dest, value)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                literal_constant(*expr, literal);
                folded_load(start, begin, g@, *expr, literal, dest as int);
                raised::no_expression_fault(start,g@,*expr,dest as int,if dest<start.top {255} else {dest as int},dest<start.top);
            }
            Ok(())
        }
        Expr::Vararg => {
            g.varargs(dest, 2)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                fixed_arg(start, begin, g@, dest as int);
                raised::no_expression_fault(start,g@,*expr,dest as int,dest as int,false);
            }
            Ok(())
        }
        Expr::Paren(inner) => {
            expression(g, inner, dest)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                parenthesized(start, begin, g@, *expr, dest as int);
                table_lowering::parenthesized_table(start,begin,g@,*expr,dest as int);
                raised::paren_fault(start,begin,g@,*expr,dest as int);
            }
            Ok(())
        }
        Expr::Table(fields) => {
            g.constructor(fields, dest)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                grown(start,begin,g@);
                table_lowering::constructor_expression(start, begin, g@, fields@, dest as int);
                table_lowering::table_expression_at(start, begin, g@, *expr, dest as int);
                raised::no_expression_fault(start,g@,*expr,dest as int,dest as int,false);
            }
            Ok(())
        }
        Expr::Index(table, key) if g.hidden_table(table) => {
            expression(g, key, dest)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost read = g@; }
            g.emit_vararg_lookup(dest)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                grown(start, begin, read);
                assert(emits(start, read, **key, dest as int, dest as int, false));
                hidden_lookup(start, read, g@, *expr, **table, **key, dest as int);
                raised::rebase_fault(start,begin,read,raised::fault_meaning(**key,begin.scope,2),dest as int,dest as int,false);
                raised::hidden_index_fault(start,read,g@,*expr,dest as int);
            }
            Ok(())
        }
        Expr::Var(_) | Expr::Index(..) => {
            let mut next = dest;
            let from = place(g, expr, &mut next)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost located = g@; }
            read(g, dest, from)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                if pool_consumers::place_key(from).is_some() {
                    reveal(located_pool_key);
                    certify_read_key(located,g@,*expr,from);
                }
                loaded_place(start, begin, located, g@, *expr, from, dest as int);
                raised::index_read_fault(start,begin,located,g@,*expr,from,dest as int);
            }
            Ok(())
        }
        Expr::Unary(op, value) => {
            if *op == "not" {
                logical_not(g, value, dest)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    not_operand(start, begin, g@, *expr, dest as int);
                    raised::not_expression_fault(start,begin,g@,*expr,dest as int);
                    assert(relocation_shape(*expr) ==> tail_reached(start,g@,*expr,dest as int,g@.code.len()-1));
                }
                return Ok(());
            }
            let op = if *op == "-" {
                Op::Unm
            } else if *op == "~" {
                Op::Bnot
            } else if *op == "#" {
                Op::Len
            } else {
                return failure("unknown unary operator");
            };
            // Unary instructions read B before writing A. A bare
            // local already occupies a valid source register.
            let mut next = dest;
            let source = operand(g, value, &mut next)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost first = g@; }
            g.emit(op, dest, source, 0)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                unary_operand(start, begin, first, g@, *expr, source as int, dest as int, next as int);
                raised::finish_unary_fault(start,g@,*expr,dest as int,next as int);
            }
            Ok(())
        }
        Expr::Chain(..) => {
            chain(g, expr, dest)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                grown(start, begin, g@);
                if chain_math(*expr) { tail_same_entry(start,begin,g@,*expr,dest as int,g@.code.len()-2); }
                raised::no_expression_fault(start,g@,*expr,dest as int,dest as int,false);
            }
            Ok(())
        }
        Expr::Binary(..) => {
            binary_expression(g, expr, dest)?;
            #[cfg(verus_keep_ghost)]
            proof! { finish_binary_emission(start,begin,g@,*expr,dest as int); }
            Ok(())
        }
        Expr::Concat(..) | Expr::Call(..) | Expr::Method(..) | Expr::Function(..) => {
            match expr {
                Expr::Concat(parts) => concat(g, parts, dest)?,
                Expr::Function(params, vararg, body, info) => {
                    g.closure(params, vararg, body, info, dest)?
                }
                _ => call(g, expr, dest, 2)?,
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if expr is Call || expr is Method {
                    called_value(start, begin, g@, *expr, dest as int);
                    raised::rebase_fault(start,begin,g@,raised::fault_meaning(*expr,begin.scope,2),dest as int,dest as int,false);
                } else if expr is Concat {
                    concat_expression(start, begin, g@, *expr, dest as int);
                    raised::no_expression_fault(start,g@,*expr,dest as int,dest as int,false);
                } else {
                    closure_expression(start, begin, g@, *expr, dest as int);
                    raised::no_expression_fault(start,g@,*expr,dest as int,if dest<start.top {255} else {dest as int},dest<start.top);
                }
            }
            Ok(())
        }
    }
}
