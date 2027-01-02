//! Kernels proved by verification/fragments/statement.rs.
// Verus reads kernels as edition 2021, which has no let chains.
#![allow(clippy::collapsible_if)]
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    chunk::Constant,
    codegen::{Generator, Result, failure, folded_number},
    compiler::{Block, Expr, Stmt},
    kernels::{
        assignment::{Place, adjusted_arity, rewrite_conflict},
        constants::can_emit_self,
        emitter::{byte, jump},
        expression::{
            compare, expression, fallthrough_operand, literal_truth, load, local_math, operand,
            place, read, unparen,
        },
        goto_lowering::Labels,
        local_function::local_function,
        loop_words::loop_words,
        operands::short_constant,
    },
    opcode::Opcode as Op,
};

impl Generator<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(n =>
        ensures n == self.proto.protos.len(),
    ))]
    pub(crate) fn child_count(&self) -> usize {
        self.proto.protos.len()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(found =>
        ensures found == children_capture(self.proto.protos@,first as int,self.proto.protos.len() as int,reg),
    ))]
    fn captures_child(&self, first: usize, reg: Option<usize>) -> bool {
        let mut i = first;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant first <= i, i == first || i <= self.proto.protos.len(),
                !children_capture(self.proto.protos@,first as int,i as int,reg),
            decreases self.proto.protos.len()-i,
        ))]
        while i < self.proto.protos.len() {
            let child = &self.proto.protos[i];
            let mut j = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant i < self.proto.protos.len(), first <= i, j <= child.upvalues.len(),
                    *child == self.proto.protos@[i as int],
                    !has_capture(*child,reg,j as int),
                decreases child.upvalues.len()-j,
            ))]
            while j < child.upvalues.len() {
                let slot = &child.upvalues[j];
                if slot.in_stack && (reg.is_none() || usize::from(slot.index) == reg.unwrap()) {
                    #[cfg(verus_keep_ghost)]
                    proof! { assert(has_capture(*child,reg,child.upvalues.len() as int)); }
                    return true;
                }
                j += 1;
            }
            i += 1;
        }
        false
    }

    // Inherited upvalues do not name a slot of this frame.
    #[cfg_attr(verus_keep_ghost, verus_spec(found =>
        ensures found == children_capture(self.proto.protos@,first as int,self.proto.protos.len() as int,None),
    ))]
    pub(crate) fn captures_since(&self, first: usize) -> bool {
        self.captures_child(first, None)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(found =>
        ensures found == children_capture(self.proto.protos@,first as int,self.proto.protos.len() as int,Some(reg)),
    ))]
    pub(crate) fn captures_register(&self, first: usize, reg: usize) -> bool {
        self.captures_child(first, Some(reg))
    }
}

// Emit a test that jumps when the condition is false and return the
// position of the unpatched jump.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@),
    ensures out.is_ok() ==> grows(old(g)@, final(g)@) && out.unwrap() == final(g)@.code.len() - 1
        && chooses(old(g)@, final(g)@, meaning(*expr, old(g)@.scope))
        && final(g)@.code.len() > old(g)@.code.len(),
    decreases expr,5int,
))]
pub(crate) fn condition(g: &mut Generator<'_>, expr: &Expr) -> Result<usize> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    let mut next = g.top;
    if compare(g, expr, false, next)? {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost test = g@; }
        let skip = g.reserve_jump()?;
        #[cfg(verus_keep_ghost)]
        proof! { compared_choice(start, test, g@, *expr); }
        return Ok(skip);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost begin = g@; }
    let reg = operand(g, expr, &mut next)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost read = g@; }
    g.emit(Op::Test, reg, 0, 0)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost test = g@; }
    let skip = g.reserve_jump()?;
    #[cfg(verus_keep_ghost)]
    proof! { tested_choice(start, begin, read, test, g@, *expr, reg as int, next as int); }
    Ok(skip)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), lowered_frame::place_frame(place,old(g)@.stack), value<old(g)@.stack,
    ensures out.is_ok() ==> stored(old(g)@, final(g)@, place, value as int),
        out.is_ok() ==> match pool_consumers::place_key(place) {
            Some(i) if 0<=i<old(g)@.constants.len() => pool_consumers::selected_at(final(g)@,
                old(g)@.code.len() as int,pool_consumers::PoolUse::Key,old(g)@.constants[i]),
            _ => true,
        },
))]
pub(crate) fn store(g: &mut Generator<'_>, place: Place, value: usize) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start=g@; }
    #[cfg(verus_keep_ghost)]
    proof! { same(g@); }
    match place {
        Place::Local(reg) if reg == value => Ok(()),
        Place::Local(reg) => g.emit(Op::Move, reg, value, 0),
        Place::Integer(t, k) => g.emit(Op::Seti, t, k, value),
        Place::Upvalue(id) => g.emit(Op::Setupval, value, id, 0),
        Place::Index(t, k) => g.emit(Op::Settable, t, k, value),
        Place::Field(t, k) => {
            g.emit(Op::Setfield, t, k, value)?;
            #[cfg(verus_keep_ghost)]
            proof! { pool_consumers::certify_field_key(start,g@,place,18,t as int,k as int,value as int,false); }
            Ok(())
        }
        Place::Upfield(t, k) => {
            g.emit(Op::Settabup, t, k, value)?;
            #[cfg(verus_keep_ghost)]
            proof! { pool_consumers::certify_field_key(start,g@,place,15,t as int,k as int,value as int,false); }
            Ok(())
        }
    }
}

// SET* can embed an 8-bit constant index. The key has already been
// evaluated, so no key temporary is overwritten when C needs a register.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= next,
        forall |p:Place| #[trigger] field_of(op,table,key)==Some(p) ==> lowered_frame::place_frame(p,old(g)@.stack),
        field_of(op,table,key).is_some(),
    ensures out.is_ok() ==> grows(old(g)@, final(g)@) && forall |p: Place|
        #[trigger] field_of(op, table, key) == Some(p) && settled(p, next as int)
            ==> field_stored(old(g)@, final(g)@, p, *value, next as int),
        out.is_ok() && final(g)@.code.last()&32768u32!=0 ==>
            pool_consumers::selected_source_at(final(g)@,final(g)@.code.len()-1,pool_consumers::PoolUse::Stored,*value),
        out.is_ok() && (op is Setfield || op is Settabup) && key<old(g)@.constants.len() ==>
            pool_consumers::selected_at(final(g)@,final(g)@.code.len()-1,pool_consumers::PoolUse::Key,old(g)@.constants[key as int]),
    decreases value, 5int,
))]
pub(crate) fn store_field(
    g: &mut Generator<'_>,
    op: Op,
    table: usize,
    key: usize,
    value: &Expr,
    next: usize,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(field_of);
        let p=field_of(op,table,key).unwrap();
        assert(lowered_frame::place_frame(p,start.stack));
        assert(op is Settabup || op is Settable || op is Seti || op is Setfield);
    }
    let literal = match value {
        Expr::Bytes(s) => Some(Constant::Bytes(s.clone())),
        Expr::Bool(b) => Some(Constant::Bool(*b)),
        Expr::Nil => Some(Constant::Nil),
        _ => folded_number(value),
    };
    #[cfg(verus_keep_ghost)]
    proof! { same(start); }
    if let Some(literal) = literal {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost constant = literal; }
        #[cfg(verus_keep_ghost)]
        proof! {
            if table_lowering::table_expr(*value) { folding::constructor_does_not_fold(*value); }
            assert(!table_lowering::table_expr(*value));
            literal_constant(*value, constant);
        }
        let k = g.constant(literal);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost pooled = g@; }
        if short_constant(k) {
            g.emit_k(op, table, key, k, true)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                pool_consumers::certify_field_key(pooled,g@,field_of(op,table,key).unwrap(),op.number(),table as int,key as int,k as int,true);
                assert(prefix(start.constants,pooled.constants));
                constant_field(start, pooled, g@, op, table, key, *value, constant, k as int, next as int);
            }
            return Ok(());
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost begin = g@; }
    let mut next = next;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost low = next as int; }
    let reg = operand(g, value, &mut next)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost read = g@; }
    g.emit(op, table, key, reg)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(emitted); reveal(pushed); reveal(grows); reveal(later); reveal(extended);
        pool_consumers::certify_field_key(read,g@,field_of(op,table,key).unwrap(),op.number(),table as int,key as int,reg as int,false);
        assert(prefix(start.constants,read.constants));
        register_field(start, begin, read, g@, op, table, key, *value, reg as int, low, next as int);
    }
    Ok(())
}

// Only unparenthesized calls and varargs can produce a multiple tail.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= base <= 255, count > 1 ==> base + count - 1 <= old(g)@.stack,
    ensures out.is_ok() ==> if out.unwrap() {
        grows(old(g)@, final(g)@) && opens(*expr)
        && ((*expr is Call || *expr is Method) ==> calls_with(old(g)@,final(g)@,*expr,base as int,68,count as int,false))
        && raised::call_faults(old(g)@,final(g)@,*expr,base as int,count as int)
        && if count == 0 { open_yields(old(g)@.code.len() as int, final(g)@,
            |x: Ctx, s: Store| eval_all(*expr, old(g)@.scope, x, s), base as int) }
        else { closed_values(old(g)@.code.len() as int, final(g)@,
            |x: Ctx, s: Store| fixed_values(*expr, count - 1int, old(g)@.scope, x, s), base as int) }
    } else { final(g)@ == old(g)@ && !opens(*expr) },
    decreases expr, 3int,
))]
pub(crate) fn multiple(
    g: &mut Generator<'_>,
    expr: &Expr,
    base: usize,
    count: usize,
) -> Result<bool> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    match expr {
        Expr::Call(..) | Expr::Method(..) => {
            call(g, expr, base, count)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                if count == 0 { open_call_emitted(start, g@, *expr, base as int); }
                else { fixed_call_emitted(start, g@, *expr, base as int, count - 1int); }
            }
        }
        Expr::Vararg => {
            g.register(base)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost framed = g@; }
            g.varargs(base, count)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                grown(start, framed, g@);
                if count == 0 { open_args_emitted(start, framed, g@, base as int); }
                else { fixed_varargs_emitted(start, framed, g@, base as int, count - 1int); }
                raised::vararg_emitted_fault(start,framed,g@,base as int,count as int);
            }
        }
        _ => return Ok(false),
    }
    Ok(true)
}

// Evaluate a value list into count registers from base. Extra values
// are computed and dropped, missing ones are nil.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= base <= 255,
    ensures out.is_ok() ==> grows(old(g)@, final(g)@)
        && (count > 0 ==> base + count <= final(g)@.stack)
        && adjusted(old(g)@, final(g)@, exprs@, base as int, count as int),
    decreases exprs@,2int,
))]
pub(crate) fn adjust(
    g: &mut Generator<'_>,
    exprs: &[Expr],
    base: usize,
    count: usize,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    #[cfg(verus_keep_ghost)]
    proof! { same(start); }
    if count != 0 {
        let Some(last) = base.checked_add(count - 1) else {
            return failure("bytecode operand overflow");
        };
        g.register(last)?;
    }
    #[cfg(verus_keep_ghost)]
    proof! { no_values(start, g@, exprs@, base as int); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= exprs.len(), start == old(g)@, sane(start), start.top <= base <= 255,
            i > 0 ==> base + i <= 255,
            grows(start, g@), count > 0 ==> base + count <= g@.stack,
            i == exprs.len() ==> !tail_open(exprs@),
            computed(start, g@, exprs@.take(i as int), base as int),
        decreases exprs.len() - i,
    ))]
    while i < exprs.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = g@; }
        #[cfg(verus_keep_ghost)]
        proof! { assert(decreases_to!(exprs@=>exprs@[i as int])); }
        if i + 1 == exprs.len() {
            let Some(arity) = adjusted_arity(count, i) else {
                return failure("bytecode operand overflow");
            };
            if multiple(g, &exprs[i], base + i, arity)? {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(exprs@.take(i as int) =~= exprs@.drop_last());
                    assert(exprs@.last() == exprs@[i as int]);
                    assert(arity - 1int == tail_count(count as int, exprs@.len() - 1));
                    grown(start, before, g@);
                    adjusted_tail(start, before, g@, exprs@, base as int, count as int);
                }
                return Ok(());
            }
            #[cfg(verus_keep_ghost)]
            proof! { assert(exprs@.last() == exprs@[i as int]); }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost begin = g@; }
        expression(g, &exprs[i], base + i)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            grown(before, begin, g@);
            grown(start, before, g@);
            next_value(start, before, begin, g@, exprs@, i as int, base as int);
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost listed = g@; }
    #[cfg(verus_keep_ghost)]
    proof! { assert(exprs@.take(i as int) =~= exprs@); }
    if exprs.len() < count {
        g.emit(Op::Loadnil, base + exprs.len(), count - exprs.len() - 1, 0)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            grown(start, listed, g@);
            filled(start, listed, g@, exprs@, base as int, count as int);
        }
    } else {
        #[cfg(verus_keep_ghost)]
        proof! { enough(start, g@, exprs@, base as int, count as int); }
    }
    Ok(())
}

// A value list from base. An open last item leaves all its values and
// gives 0, as Lua's open B does; otherwise the count plus one.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= base <= 255,
    ensures out.is_ok() ==> grows(old(g)@, final(g)@)
        && valued_list(old(g)@, final(g)@, exprs@, base as int, out.unwrap() as int)
        && (pool_consumers::literal_return_exprs(exprs@) ==> pool_consumers::literal_site(old(g)@.code.len() as int,final(g)@,exprs@[0]))
        && (out.unwrap()>1 ==> base+out.unwrap()-1<=final(g)@.stack)
        && raised::list_faults(old(g)@,final(g)@,exprs@,base as int,true),
    decreases exprs@, 0int,
))]
pub(crate) fn list(g: &mut Generator<'_>, exprs: &[Expr], base: usize) -> Result<usize> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        same(start); no_values(start, g@, exprs@, base as int);
        raised::no_list_fault(start,g@,exprs@.take(0),base as int,false);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= exprs.len(), start == old(g)@, sane(start), start.top <= base <= 255,
            i>0 ==> base+i<=g@.stack<=255, grows(start,g@), i==0 ==> g@==start,
            i==1 && pool_consumers::literal_return_exprs(exprs@) ==> pool_consumers::literal_site(start.code.len() as int,g@,exprs@[0]),
            i == exprs.len() ==> !tail_open(exprs@),
            computed(start, g@, exprs@.take(i as int), base as int),
            raised::list_faults(start,g@,exprs@.take(i as int),base as int,false),
        decreases exprs.len() - i,
    ))]
    while i < exprs.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = g@; }
        if i + 1 == exprs.len() && multiple(g, &exprs[i], base + i, 0)? {
            #[cfg(verus_keep_ghost)]
            proof! {
                grown(start, before, g@);
                assert(exprs@.take(i as int) =~= exprs@.drop_last());
                assert(prefixed(start, before, g@, exprs@.drop_last(), base as int));
                assert(exprs@.last() == exprs@[i as int]);
                open_list(start, before, g@, exprs@, base as int);
                raised::list_fault_next(start,before,g@,exprs@,i as int,base as int,0,true);
                assert(exprs@.take(i as int+1) =~= exprs@);
            }
            return Ok(0);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost begin = g@; }
        expression(g, &exprs[i], base + i)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            grown(before, begin, g@);
            grown(start, before, g@);
            next_value(start, before, begin, g@, exprs@, i as int, base as int);
            raised::list_fault_next(start,begin,g@,exprs@,i as int,base as int,2,false);
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(exprs@.take(i as int) =~= exprs@);
        raised::close_list_fault(start,g@,exprs@,base as int);
    }
    match exprs.len().checked_add(1) {
        Some(b) => Ok(b),
        None => failure("bytecode operand overflow"),
    }
}

// The callee in base and the arguments above it. Gives the B of the CALL.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= base <= 255,
    ensures out.is_ok() ==> grows(old(g)@, final(g)@) && base < final(g)@.stack
        && operands(old(g)@, final(g)@, *expr, base as int, out.unwrap() as int)
        && (out.unwrap()>0 ==> base+out.unwrap()<=final(g)@.stack)
        && raised::window_faults(old(g)@,final(g)@,*expr,base as int),
    decreases expr, 1int,
))]
pub(crate) fn call_operands(g: &mut Generator<'_>, expr: &Expr, base: usize) -> Result<usize> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; let ghost mut callee = g@; }
    #[cfg(verus_keep_ghost)]
    proof! { same(start); }
    let (args, offset) = match expr {
        Expr::Call(func, args, _) => {
            let target = fallthrough_operand(func);
            expression(g, target, base)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                callee = g@;
                equivalent_operand(start, callee, *target, **func, base as int);
                raised::equivalent_fault(start,callee,*target,**func,base as int,base as int);
                let es = seq![**func];
                no_values(start, start, es, base as int);
                next_value(start, start, start, callee, es, 0, base as int);
                assert(es.take(1) =~= es);
            }
            (args, 1)
        }
        Expr::Method(obj, key, args, _) => {
            let mut next = base;
            let receiver = operand(g, obj, &mut next)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost found = g@; }
            g.register(base + 1)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost named_frame=g@; }
            let name: &str = key;
            let k = g.name_constant(name);
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost named = g@; }
            #[cfg(verus_keep_ghost)]
            proof! { grown(found,named_frame,named); assert(extended(found,named)); }
            if can_emit_self(k, name.len()) {
                g.emit(Op::SelfOp, base, receiver, k)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    method_key(named,g@,key@,base as int,receiver as int,k as int);
                    self_lookup(start, found, named, g@, **obj, key@, receiver as int, base as int, next as int, k as int,
                        true, named, named, named);
                    raised::method_lookup_fault(start, found, named, g@, *expr, receiver as int, base as int, next as int,
                        k as int, true, named, named, named);
                }
            } else {
                // Keep the receiver intact if evaluating it used the call base.
                g.register(base + 2)?;
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost sized = g@; }
                g.load_index(base + 2, k)?;
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost loaded = g@; }
                g.emit(Op::Move, base + 1, receiver, 0)?;
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost copied = g@; }
                g.emit(Op::Gettable, base, receiver, base + 2)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    self_lookup(start, found, named, g@, **obj, key@, receiver as int, base as int, next as int, k as int,
                        false, sized, loaded, copied);
                    raised::method_lookup_fault(start, found, named, g@, *expr, receiver as int, base as int, next as int,
                        k as int, false, sized, loaded, copied);
                }
            }
            (args, 2)
        }
        _ => return failure("function call expected"),
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost ready = g@; }
    let n = list(g, args, base + offset)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        grown(start, ready, g@);
        raised::call_window_fault(start,ready,g@,*expr,base as int);
        if tail_open(args@) {
            open_operands(start, ready, g@, *expr, args@, base as int, offset as int);
        } else if expr is Method {
            method_window(start, ready, g@, *expr->Method_0, expr->Method_1@, args@, base as int);
        }
        if expr is Call {
            let es = seq![*expr->Call_0];
            if tail_open(args@) {
                let m = choose|m: Gen| #[trigger] prefixed(ready, m, g@, args@.drop_last(), base + 1);
                appended(start, ready, m, es, args@.drop_last(), base as int);
                grown(ready, m, g@);
                assert(prefixed(start, m, g@, es + args@.drop_last(), base as int));
            } else {
                appended(start, ready, g@, es, args@, base as int);
            }
        }
    }
    if n == 0 {
        return Ok(0);
    }
    match n.checked_add(offset - 1) {
        Some(b) => Ok(b),
        None => failure("bytecode operand overflow"),
    }
}

// The call word carries the line of the call, not of the last argument.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), base<old(g)@.stack,
        argc>0 ==> base+argc<=old(g)@.stack,
        !tail && count>1 ==> base+count-1<=old(g)@.stack,
    ensures out.is_ok() ==> appended_word(old(g)@, final(g)@, if tail { 69 } else { 68 },
        base as int, argc as int, count as int, tail),
))]
pub(crate) fn emit_call(
    g: &mut Generator<'_>,
    expr: &Expr,
    base: usize,
    argc: usize,
    count: usize,
    tail: bool,
) -> Result<()> {
    let line = match expr {
        Expr::Call(_, _, line) | Expr::Method(_, _, _, line) => *line,
        _ => return failure("function call expected"),
    };
    let previous = g.current_line();
    g.move_to_line(line);
    g.emit_k(
        if tail { Op::Tailcall } else { Op::Call },
        base,
        argc,
        count,
        tail,
    )?;
    g.leave_line(previous);
    Ok(())
}

// count is the C of the CALL: the number of results plus one, or 0 for all.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= base <= 255,
        count>1 ==> base+count-1<=old(g)@.stack,
    ensures out.is_ok() ==> grows(old(g)@, final(g)@) && base < final(g)@.stack
        && calls_with(old(g)@, final(g)@, *expr, base as int, 68, count as int, false)
        && raised::call_faults(old(g)@,final(g)@,*expr,base as int,count as int),
    decreases expr, 2int,
))]
pub(crate) fn call(g: &mut Generator<'_>, expr: &Expr, base: usize, count: usize) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    let b = call_operands(g, expr, base)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost ready = g@; }
    emit_call(g, expr, base, b, count, false)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(operands(start, ready, *expr, base as int, b as int));
        grown(start, ready, g@);
        raised::emitted_call_fault(start,ready,g@,*expr,base as int,b as int,count as int,false);
    }
    Ok(())
}

// The parts in consecutive registers, then one CONCAT over them.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= dest <= 255,
    ensures out.is_ok() ==> grows(old(g)@, final(g)@)
        && (exists|m: Gen| grows(old(g)@, m) && #[trigger] computed(old(g)@, m, parts@, dest as int)
            && appended_word(m, final(g)@, 53, dest as int, parts@.len() as int, 0, false))
        && yields(old(g)@.code.len() as int, final(g)@,
            |x: Ctx, s: Store| concatenate(parts@, old(g)@.scope, x, s), dest as int, dest as int, false),
    decreases parts@, 0int,
))]
pub(crate) fn concat(g: &mut Generator<'_>, parts: &[Expr], dest: usize) -> Result<()> {
    if parts.len() < 2 {
        return failure("invalid concatenation");
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    #[cfg(verus_keep_ghost)]
    proof! { same(start); no_values(start, g@, parts@, dest as int); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts.len(), start == old(g)@, sane(start), start.top <= dest <= 255,
            i>0 ==> dest+i<=g@.stack<=255, grows(start,g@),
            computed(start, g@, parts@.take(i as int), dest as int),
        decreases parts.len() - i,
    ))]
    while i < parts.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = g@; }
        #[cfg(verus_keep_ghost)]
        proof! { assert(decreases_to!(parts@ => parts@[i as int])); }
        expression(g, &parts[i], dest + i)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            grown(start, before, g@);
            same(before);
            next_value(start, before, before, g@, parts@, i as int, dest as int);
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost listed = g@; }
    #[cfg(verus_keep_ghost)]
    proof! { assert(parts@.take(i as int) =~= parts@); }
    g.emit(Op::Concat, dest, parts.len(), 0)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        grown(start, listed, g@);
        concat_computed(start, listed, g@, parts@, dest as int);
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), base + lowered_frame::max(0,count as int-1)<=old(g)@.stack,
    ensures out.is_ok() ==> exists|adj: int| #[trigger] appended_word(old(g)@, final(g)@, 70, base as int, count as int, adj, true),
))]
fn return_values(g: &mut Generator<'_>, base: usize, count: usize) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    let adjustment = g.return_adjustment();
    g.emit_k(Op::Return, base, count, adjustment, true)?;
    #[cfg(verus_keep_ghost)]
    proof! { assert(appended_word(start, g@, 70, base as int, count as int, adjustment as int, true)); }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= 255,
    ensures out.is_ok() ==> returned(old(g)@, final(g)@, exprs@, old(g).inside_closing_scope)
        && grows(old(g)@,final(g)@) && returned_values(old(g)@,final(g)@,exprs@,old(g).inside_closing_scope)
        && (pool_consumers::literal_return_exprs(exprs@) ==> pool_consumers::literal_site(old(g)@.code.len() as int,final(g)@,exprs@[0]))
        && (old(g).inside_closing_scope ==> closing_returned(old(g)@,final(g)@,exprs@))
        && (!old(g).inside_closing_scope && exprs@.len()==1 && (exprs@[0] is Call || exprs@[0] is Method)
            ==> tail_block_result(old(g)@,final(g)@,exprs@[0]))
        && raised::list_faults(old(g)@,final(g)@,exprs@,old(g)@.top,true),
    decreases exprs@,2int,
))]
pub(crate) fn return_statement(g: &mut Generator<'_>, exprs: &[Expr]) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    #[cfg(verus_keep_ghost)]
    proof! { same(start); }
    if exprs.len() == 1 {
        if let Expr::Var(name) = unparen(&exprs[0]) {
            if let Some(reg) = g.local(name) {
                return_values(g, reg, 2)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    let adj = choose|adj: int| #[trigger] appended_word(start, g@, 70, reg as int, 2, adj, true);
                    assert(bare(exprs@[0]) == Expr::Var(*name));
                    assert(appended_word(start, g@, 70, reg as int, 2, adj, true));
                    return_executes(start, g@, exprs@, old(g).inside_closing_scope);
                    raised::local_return_no_fault(start,g@,exprs@);
                }
                return Ok(());
            }
        }
    }
    let base = g.top;
    let closing = g.inside_closing_scope;
    g.register(base)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost framed = g@; }
    // Only a bare, single call can transfer its frame. An iterator
    // may still have a pending close operation, even in nested blocks.
    if !closing && exprs.len() == 1 && matches!(exprs[0], Expr::Call(..) | Expr::Method(..)) {
        #[cfg(verus_keep_ghost)]
        proof! { assert(decreases_to!(exprs@=>exprs@[0])); }
        let argc = call_operands(g, &exprs[0], base)?;
        let adjustment = g.return_adjustment();
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost ready = g@; }
        emit_call(g, &exprs[0], base, argc, adjustment, true)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost called = g@; }
        return_values(g, base, 0)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            reframed(start, framed, ready, exprs@[0], exprs@, base as int, argc as int);
            raised::emitted_call_fault(framed,ready,called,exprs@[0],base as int,argc as int,adjustment as int,true);
            grown(framed,ready,called);
            grown(start,framed,called);
            raised::rebase_fault(start,framed,called,raised::fault_meaning(exprs@[0],framed.scope,0),base as int,base as int,false);
            raised::tail_return_fault(start,called,g@,exprs@);
            assert(calls_with(start, called, exprs@[0], base as int, 69, adjustment as int, true));
            let adj = choose|adj: int| #[trigger] appended_word(called, g@, 70, base as int, 0, adj, true);
            assert(calls_with(start, called, exprs@[0], start.top, 69, adjustment as int, true));
            assert(appended_word(called, g@, 70, start.top, 0, adj, true));
            assert(returned(start, g@, exprs@, closing));
            return_executes(start, g@, exprs@, closing);
        }
        Ok(())
    } else {
        let b = list(g, exprs, base)?;
        if let Some(Expr::Function(_, _, _, info)) = exprs.last() {
            g.move_to_line(info.last);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost ready = g@; }
        return_values(g, base, b)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            reframed(start, framed, ready, exprs@[0], exprs@, base as int, b as int);
            raised::rebase_fault(start,framed,ready,|x:Ctx,s:Store| raised::raised_list(exprs@,framed.scope,x,s,true),base as int,base as int,false);
            raised::list_fault_suffix(start,ready,g@,exprs@,base as int,true);
            let adj = choose|adj: int| #[trigger] appended_word(ready, g@, 70, base as int, b as int, adj, true);
            assert(valued_list(start, ready, exprs@, start.top, b as int) && grows(start, ready)
                && appended_word(ready, g@, 70, start.top, b as int, adj, true));
            if pool_consumers::literal_return_exprs(exprs@) {
                pool_consumers::append_literal_site(ready,g@,start.code.len() as int,exprs@[0]);
            }
            assert(returned(start, g@, exprs@, closing));
            return_executes(start, g@, exprs@, closing);
        }
        Ok(())
    }
}

// Match lparser.c's check_conflict. Stores happen in reverse order, so
// t[i], i = x, y must save i before evaluating the right-hand side.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= *old(next),
        lowered_frame::place_frame(target,old(g)@.stack),
        forall |j:int| 0<=j<old(places).len() ==> lowered_frame::place_frame(#[trigger] old(places)@[j],old(g)@.stack),
    ensures out.is_ok() ==> *old(next) <= *final(next)
        && (forall |j:int| 0<=j<final(places).len() ==> lowered_frame::place_frame(#[trigger] final(places)@[j],final(g)@.stack))
        && (*final(next) <= 255 || *final(next) == *old(next))
        && protected(old(g)@, final(g)@, old(places)@, final(places)@, target, *old(next), *final(next)),
))]
fn protect(
    g: &mut Generator<'_>,
    places: &mut [Place],
    target: Place,
    next: &mut usize,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; let ghost before = places@; let ghost temp = *next; }
    #[cfg(verus_keep_ghost)]
    proof! { same(start); }
    let (opcode, src) = match target {
        Place::Local(reg) => (Op::Move, reg),
        Place::Upvalue(id) => (Op::Getupval, id),
        _ => return Ok(()),
    };
    let mut save = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= places.len(), places.len() == before.len(), *next == temp,
            forall |j: int| 0 <= j < i ==> rewritten(before[j], #[trigger] places@[j], target, temp),
            forall |j: int| i <= j < before.len() ==> #[trigger] places@[j] == before[j],
            save == exists |j: int| 0 <= j < i && #[trigger] conflicts(before[j], target),
        decreases places.len() - i,
    ))]
    while i < places.len() {
        let conflict = rewrite_conflict(&mut places[i], target, *next);
        #[cfg(verus_keep_ghost)]
        proof! { assert(conflict == conflicts(before[i as int], target)); }
        save |= conflict;
        i += 1;
    }
    if save {
        g.register(*next)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost framed = g@; }
        g.emit(opcode, *next, src, 0)?;
        #[cfg(verus_keep_ghost)]
        proof! { grown(start, framed, g@); }
        *next += 1;
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |j: int| 0 <= j < before.len() implies places@[j] == before[j] by {
                assert(!conflicts(before[j], target));
            }
            assert(places@ =~= before);
        }
    }
    Ok(())
}

// Assign directly to a local when no input can observe the old value.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), dest < old(g)@.top, old(g)@.top <= old(g)@.stack,
    ensures out.is_ok() ==> grows(old(g)@, final(g)@) && if out.unwrap() {
        emits(old(g)@, final(g)@, *expr, dest as int, old(g)@.top, true)
    } else { final(g)@.code == old(g)@.code },
    decreases expr,4int,
))]
fn assign_local(g: &mut Generator<'_>, expr: &Expr, dest: usize) -> Result<bool> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    #[cfg(verus_keep_ghost)]
    proof! { same(start); }
    // A literal cannot observe the old destination or invoke a
    // metamethod. Load it directly so count hooks see one instruction.
    // Unary instructions consume a local input before publishing.
    let direct = match expr {
        Expr::Nil | Expr::Bool(_) | Expr::Int(_) | Expr::Float(_) | Expr::Bytes(_) => true,
        Expr::Unary(_, value) => match unparen(value) {
            Expr::Var(name) => g.local(name).is_some(),
            _ => false,
        },
        _ => false,
    };
    if direct {
        expression(g, expr, dest)?;
        #[cfg(verus_keep_ghost)]
        proof! { lowered(start, g@, *expr, dest as int); }
        return Ok(true);
    }
    // Keep any key and base temporaries above the locals, so a
    // callback can still see the old target.
    let lookup = match expr {
        Expr::Var(_) => true,
        Expr::Index(table, _) => !g.hidden_table(table),
        _ => false,
    };
    if lookup {
        let mut next = g.top;
        let source = place(g, expr, &mut next)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost located = g@; }
        if let Place::Local(reg) = source {
            if reg == dest {
                #[cfg(verus_keep_ghost)]
                proof! { kept_local(start, g@, *expr, dest as int); }
                return Ok(true);
            }
        }
        read(g, dest, source)?;
        #[cfg(verus_keep_ghost)]
        proof! { loaded_local(start, located, g@, *expr, source, dest as int); }
        return Ok(true);
    }
    if let Some(n) = folded_number(expr) {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost literal = n; }
        load(g, dest, n)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            folded_load(start, start, g@, *expr, literal, dest as int);
            folded_local_store(start,g@,*expr,dest as int);
            lowered(start, g@, *expr, dest as int);
        }
        return Ok(true);
    }
    let done = local_math(g, expr, dest)?;
    #[cfg(verus_keep_ghost)]
    proof! { if done { lowered(start, g@, *expr, dest as int); } }
    Ok(done)
}

// Resolve every target from the left, then evaluate the values, then
// store from the right.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= old(g)@.stack,
    ensures out.is_ok() ==> grows(old(g)@, final(g)@)
        && performs(old(g)@, final(g)@, assignment(targets@, values@, old(g)@.scope)),
    decreases Stmt::Assign(*targets,*values),4int,
))]
#[allow(clippy::ptr_arg)] // Measure the original assignment, not a copy of its slices.
pub(crate) fn assign(g: &mut Generator<'_>, targets: &Vec<Expr>, values: &Vec<Expr>) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; let ghost whole=Stmt::Assign(*targets,*values); }
    #[cfg(verus_keep_ghost)]
    proof! {
        same(start);
        assert(decreases_to!(whole=>whole->Assign_0) && decreases_to!(whole=>whole->Assign_1));
        assert(decreases_to!(*targets=>targets@) && decreases_to!(*values=>values@));
    }
    if targets.len() == 1 && values.len() == 1 {
        if let Expr::Var(name) = &targets[0] {
            if let Some(dest) = g.local(name) {
                #[cfg(verus_keep_ghost)]
                proof! { slot_below(start, name@); }
                #[cfg(verus_keep_ghost)]
                proof! { assert(decreases_to!(values@=>values@[0])); }
                if assign_local(g, &values[0], dest)? {
                    #[cfg(verus_keep_ghost)]
                    proof! { local_assigned(start, g@, targets@, values@, dest as int); }
                    return Ok(());
                }
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost begin = g@; }
    let mut next = g.top;
    let mut places: Vec<Place> = Vec::with_capacity(targets.len());
    #[cfg(verus_keep_ghost)]
    proof! { no_targets(start, begin, targets@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= targets.len(), places.len()==i, start == old(g)@, sane(start), start.top <= next <= 255,
            whole==Stmt::Assign(*targets,*values), grows(start, g@),
            apart(places@,start.top),
            forall |j:int| 0<=j<places@.len() ==> settled(#[trigger] places@[j],next as int),
            assignment_places::located_live(start,g@,targets@.take(i as int),places@,next as int),
            forall |j:int| 0<=j<places.len() ==> lowered_frame::place_frame(#[trigger] places@[j],g@.stack),
        decreases targets.len() - i,
    ))]
    while i < targets.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = g@;
            let ghost earlier = places@;
            let ghost low = next as int;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(decreases_to!(whole=>whole->Assign_0));
            assert(decreases_to!(*targets=>targets@));
            assert(decreases_to!(targets@=>targets@[i as int]));
        }
        let target = place(g, &targets[i], &mut next)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost found = g@; let ghost temp = next; }
        protect(g, &mut places, target, &mut next)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            next_target(start, before, found, g@, targets@, i as int, earlier, places@, target, low, temp, next);
        }
        places.push(target);
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost found = g@; }
    #[cfg(verus_keep_ghost)]
    proof! { assert(targets@.take(i as int) =~= targets@); }
    assign_places(g, &places, values, next)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        grown(start, found, g@);
        all_assigned(start, found, g@, targets@, values@, places@, next as int);
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= next <= 255, apart(places@, old(g)@.top),
        forall |j:int| 0<=j<places.len() ==> lowered_frame::place_frame(#[trigger] places@[j],old(g)@.stack),
        forall |j: int| 0 <= j < places@.len() ==> settled(#[trigger] places@[j], next as int),
    ensures out.is_ok() ==> grows(old(g)@, final(g)@)
        && fills(old(g)@, final(g)@, places@, values@),
    decreases values@,3int,
))]
fn assign_places(
    g: &mut Generator<'_>,
    places: &[Place],
    values: &[Expr],
    next: usize,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    let count = places.len();
    // The final local value is read before the first store, even when
    // another target aliases that register. Earlier values need copies.
    let mut direct = None;
    if count > 0 && values.len() == count {
        if let Expr::Var(name) = &values[count - 1] {
            direct = g.local(name);
        }
    }
    if direct.is_none() && count == 1 && values.len() == 1 {
        let table = match places[0] {
            Place::Index(t, key) => Some((Op::Settable, t, key)),
            Place::Integer(t, key) => Some((Op::Seti, t, key)),
            Place::Field(t, key) => Some((Op::Setfield, t, key)),
            Place::Upfield(t, key) => Some((Op::Settabup, t, key)),
            _ => None,
        };
        if let Some((op, t, key)) = table {
            #[cfg(verus_keep_ghost)]
            proof! { assert(field_of(op,t,key)==Some(places@[0])); }
            store_field(g, op, t, key, &values[0], next)?;
            #[cfg(verus_keep_ghost)]
            proof! { one_field(start, g@, places@, values@, next as int); }
            return Ok(());
        }
    }
    let mut i = count;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost srcs = sources(next as int, count as int, direct);
        let ghost mut ready = start;
    }
    if let Some(reg) = direct {
        adjust(g, &values[..count - 1], next, count - 1)?;
        #[cfg(verus_keep_ghost)]
        proof! { ready = g@; slot_below(start, values@[count - 1]->Var_0@); }
        i -= 1;
        store(g, places[i], reg)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            last_local(start, ready, values@, next as int, count as int, reg);
            first_store(ready, g@, places@, srcs);
            grown(start, ready, g@);
        }
    } else {
        // Keep every table and key temporary below the value list.
        adjust(g, values, next, count)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            ready = g@;
            listed(start, g@, values@, next as int, count as int);
            no_stores(g@, places@, srcs);
            same(g@);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= count, count == places.len(), start == old(g)@, sane(g@), sane(start), start.top <= next <= 255, grows(start, g@),
            i>0 ==> next+i<=g@.stack<=255, srcs==sources(next as int,count as int,direct), direct.is_some() ==> i<count,
            forall |j:int| 0<=j<places.len() ==> lowered_frame::place_frame(#[trigger] places@[j],g@.stack),
            count==1 && values.len()==1 && !(places@[0] is Local || places@[0] is Upvalue)
                ==> values@[0] is Var && reads_local(values@[0],start.scope),
            apart(places@, start.top), valued(start, ready, values@, srcs, next as int), grows(start, ready), grows(ready, g@),
            stores_down(ready, g@, places@, srcs, i as int),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = g@; }
        store(g, places[i], next + i)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            next_store(ready, before, g@, places@, srcs, i as int);
            grown(ready, before, g@);
            grown(start, before, g@);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! { stored_all(start, ready, g@, places@, values@, srcs, next as int); }
    Ok(())
}

// Evaluate the values before any of the new names is in scope.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= old(g)@.stack,
    ensures out.is_ok() ==> closure_extension(old(g)@,final(g)@),
        out.is_ok() && close.is_none() ==> scoped(old(g)@, final(g)@, names@)
        && entered(old(g)@, final(g)@) && housed(old(g)@, final(g)@)
        && final(g)@.exits == old(g)@.exits
        && performs(old(g)@, final(g)@, declaration(names@, exprs@, old(g)@.scope)),
        out.is_ok() ==> final(g)@.goto_sites==old(g)@.goto_sites,
        out.is_ok() && close.is_some() ==> final(g).inside_closing_scope
            && close_declaration(old(g)@, final(g)@, names@, exprs@, close.unwrap() as int)
            && scoped(old(g)@, final(g)@, names@) && entered(old(g)@, final(g)@) && housed(old(g)@, final(g)@)
            && final(g)@.exits == old(g)@.exits
            && steps(old(g)@, final(g)@, close_init(names@, exprs@, old(g)@.scope, close.unwrap())),
    decreases exprs@,3int,
))]
pub(crate) fn local_declaration(
    g: &mut Generator<'_>,
    names: &[String],
    exprs: &[Expr],
    close: Option<usize>,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    let base = g.top;
    adjust(g, exprs, base, names.len())?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost ready = g@; }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names.len(), names.len() > 0 ==> base + names.len() <= ready.stack,
            sane(ready), grows(start, ready), start.top == base,
            declared(ready, g@, names@.take(i as int)), g.top == base + i,
        decreases names.len() - i,
    ))]
    while i < names.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = g@; }
        g.locals.push((names[i].clone(), g.top));
        g.top += 1;
        #[cfg(verus_keep_ghost)]
        proof! { next_name(ready, before, g@, names@, i as int); }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(names@.take(i as int) =~= names@);
        all_declared(start, ready, g@, names@, exprs@);
        assert(closure_extension(start,ready));
        assert(closure_extension(start,g@));
    }
    g.begin_locals();
    if let Some(index) = close {
        if index >= names.len() {
            return failure("invalid to-be-closed local index");
        }
        g.inside_closing_scope = true;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost bound = g@; }
        g.emit(Op::Tbc, base + index, 0, 0)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            declared_close(start,bound,g@,names@,exprs@,index);
            closure_extensions_join(start,bound,g@);
        }
    }
    Ok(())
}

// A marked entry may start at the first LOADNIL, but never at the removed one.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires 0 < pc, old(g)@.code.len() == pc + 1,
    ensures out.is_ok() ==> {
        &&& forall |at:int| 0<=at<old(g)@.code.len() && at<=old(g).last_label_pc ==> {
            &&& at<final(g)@.code.len()
            &&& #[trigger] final(g)@.code[at] == old(g)@.code[at] || at==pc-1
        }
        &&& final(g)@!=old(g)@ ==> old(g).last_label_pc<pc
        &&& if pc>old(g).last_label_pc && touching(old(g)@.code[pc - 1], old(g)@.code[pc as int]) {
            exists |w: u32| covers(w, old(g)@.code[pc - 1], old(g)@.code[pc as int])
                && final(g)@ == (Gen { code: #[trigger] old(g)@.code.take(pc - 1).push(w), ..old(g)@ })
        } else { final(g)@ == old(g)@ }
    },
))]
pub(crate) fn merge_nil(g: &mut Generator<'_>, pc: usize) -> Result<()> {
    if pc <= g.last_label_pc {
        return Ok(());
    }
    let prev = g.proto.code[pc - 1];
    let curr = g.proto.code[pc];
    let (a, b) = ((prev >> 7) & 255, (prev >> 16) & 255);
    let (c, d) = ((curr >> 7) & 255, (curr >> 16) & 255);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((prev >> 7) & 255 <= 255 && (prev >> 16) & 255 <= 255) by (bit_vector);
        assert((curr >> 7) & 255 <= 255 && (curr >> 16) & 255 <= 255) by (bit_vector);
    }
    if a + b + 1 < c || c + d + 1 < a {
        return Ok(());
    }
    let first = if a < c { a } else { c };
    let last = if a + b > c + d { a + b } else { c + d };
    if last - first > 255 {
        return failure("bytecode operand overflow");
    }
    g.proto.code.pop();
    g.proto.code.pop();
    let count = last - first;
    g.proto.code.push(8 | (first << 7) | (count << 16));
    #[cfg(verus_keep_ghost)]
    proof! {
        let w = 8u32 | (first << 7) | (count << 16);
        assert(first <= 255 && count <= 255 ==> (8u32 | (first << 7) | (count << 16)) & 127 == 8
            && ((8u32 | (first << 7) | (count << 16)) >> 7) & 255 == first
            && ((8u32 | (first << 7) | (count << 16)) >> 16) & 255 == count) by (bit_vector);
        assert(covers(w, prev, curr));
        assert(g@.code =~= start.code.take(pc - 1).push(w));
    }
    g.fused_word(pc);
    Ok(())
}

// One statement. Those without a theorem are lowered by other_statement.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(50))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), label_stack(old(stack)@,old(g)@.code.len() as int),
    ensures out.is_ok() ==> entered(old(g)@, final(g)@) && housed(old(g)@, final(g)@)
        && label_stack(final(stack)@,final(g)@.code.len() as int) && kept_label_stack(old(stack)@,final(stack)@)
        && steps(old(g)@, final(g)@, one(*stmt, old(g)@.scope))
        && (pool_consumers::literal_return(*stmt) ==> pool_consumers::literal_site(old(g)@.code.len() as int,final(g)@,stmt->Return_0@[0]))
        && lexical_step(*stmt,old(g)@,final(g)@)
        && goto_lowering::same_outer_frontiers(old(stack)@,final(stack)@)
        && site_history(old(g)@,final(g)@,final(layout)@)
        && site_parks(final(layout)@,final(g)@.code)
        && layout_site(*stmt, final(layout)@) && site_recorded(final(layout)@,final(stack)@)
        && final(layout)@.left == old(g)@.code.len()
        && final(layout)@.right == final(g)@.code.len()
        && group_child(*stmt,RunGroup {from:0,to:1,pre:old(g)@,post:final(g)@},final(layout)@)
        && (*stmt is Label ==> final(g)@==old(g)@
            && marked_active(old(stack)@,final(stack)@,stmt->Label_0@,old(g).proto.code.len())
            && final(layout)@.mark==Some(active_mark(final(stack)@))
            && (forall |j:usize| j<old(stack).len()
                && pending_scope(old(stack)@[j as int].entries@,j,old(g).proto.code.len() as int)
                ==> #[trigger] pending_scope(final(stack)@[j as int].entries@,j,final(g).proto.code.len() as int)))
        && (*stmt is Goto ==> final(layout)@.jump_words==Some((old(g)@,final(g)@))
            && goto_lowering::goto_words(old(g)@,final(g)@,
            final(layout)@.jump.unwrap().level as int,final(layout)@.jump.unwrap().pc as int)
            && goto_lowering::emitted_site(old(g)@,final(g)@,old(stack)@,final(stack)@,stmt->Goto_0@))
        && (*stmt is Local || *stmt is CloseLocal || *stmt is Assign ==>
            final(g)@.exits == old(g)@.exits && final(stack)@==old(stack)@
            && final(g)@.goto_sites == old(g)@.goto_sites)
        && goto_lowering::jump_ownership(old(g)@,final(g)@)
        && (*stmt is CloseLocal ==> old(g)@.top<final(g)@.top)
        && closure_extension(old(g)@,final(g)@)
        && raised::statement_faults(old(g)@,final(g)@,*stmt),
    decreases stmt, 5int,
))]
pub(crate) fn statement(
    g: &mut Generator<'_>,
    stack: &mut Vec<Labels>,
    stmt: &Stmt,
    #[cfg(verus_keep_ghost)] layout: &mut Ghost<LayoutSite>,
) -> Result<()> {
    // Not proved unreachable: lowering outside the kernels moves `top`. Every
    // generated and upstream source compiles without reaching it.
    if g.top > g.proto.max_stack as usize {
        return failure("local without a register");
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; let ghost before_labels=stack@; }
    #[cfg(verus_keep_ghost)]
    let mut blocks = verus_exec_expr!(Ghost(Seq::<LayoutBlock>::empty()));
    #[cfg(verus_keep_ghost)]
    let mut jump: Ghost<Option<goto_lowering::SiteOrigin>> = verus_exec_expr!(Ghost(None));
    let out = match stmt {
        Stmt::LocalFunction(name, rhs) => local_function(g, name, rhs),
        Stmt::Local(names, exprs) => {
            local_declaration(g, names, exprs, None)?;
            #[cfg(verus_keep_ghost)]
            proof! { declared_step(start, g@, *stmt, *names, *exprs, None); }
            Ok(())
        }
        Stmt::CloseLocal(names, exprs, index) => {
            local_declaration(g, names, exprs, Some(*index))?;
            #[cfg(verus_keep_ghost)]
            proof! {
                declared_step(start, g@, *stmt, *names, *exprs, Some(*index));
                assert(start.top<g@.top) by { reveal(close_declaration); reveal(scoped); }
            }
            Ok(())
        }
        Stmt::Assign(targets, values) => {
            assign(g, targets, values)?;
            #[cfg(verus_keep_ghost)]
            proof! { assigned_step(start, g@, *stmt, *targets, *values); }
            Ok(())
        }
        Stmt::Do(body) => {
            #[cfg(verus_keep_ghost)]
            let mut child = verus_exec_expr!(Ghost(empty_layout(0)));
            scope(
                g,
                stack,
                body,
                #[cfg(verus_keep_ghost)]
                &mut child,
            )?;
            #[cfg(verus_keep_ghost)]
            {
                blocks = verus_exec_expr!(Ghost(Seq::empty().push(child@)));
            }
            #[cfg(verus_keep_ghost)]
            proof! { do_step(start, g@, *stmt, *body); }
            Ok(())
        }
        Stmt::If(branches, fallback) => {
            conditional(
                g,
                stack,
                branches,
                fallback,
                #[cfg(verus_keep_ghost)]
                &mut blocks,
            )?;
            #[cfg(verus_keep_ghost)]
            proof! { if_step(start, g@, *stmt, *branches, *fallback); }
            Ok(())
        }
        Stmt::Repeat(body, until) => {
            #[cfg(verus_keep_ghost)]
            let mut child = verus_exec_expr!(Ghost(empty_layout(0)));
            repeat_loop(
                g,
                stack,
                body,
                until,
                #[cfg(verus_keep_ghost)]
                &mut child,
            )?;
            #[cfg(verus_keep_ghost)]
            {
                blocks = verus_exec_expr!(Ghost(Seq::empty().push(child@)));
            }
            #[cfg(verus_keep_ghost)]
            proof! { repeat_step(start, g@, *stmt, *body, *until); }
            Ok(())
        }
        Stmt::For(name, first, last, step, body) => {
            #[cfg(verus_keep_ghost)]
            let mut child = verus_exec_expr!(Ghost(empty_layout(0)));
            numeric_loop(
                g,
                stack,
                name,
                first,
                last,
                step,
                body,
                #[cfg(verus_keep_ghost)]
                &mut child,
            )?;
            #[cfg(verus_keep_ghost)]
            {
                blocks = verus_exec_expr!(Ghost(Seq::empty().push(child@)));
            }
            #[cfg(verus_keep_ghost)]
            proof! { counted_step(start, g@, *stmt, *name, *first, *last, *step, *body); }
            Ok(())
        }
        Stmt::ForIn(names, values, body) => {
            #[cfg(verus_keep_ghost)]
            let mut child = verus_exec_expr!(Ghost(empty_layout(0)));
            generic_loop(
                g,
                stack,
                names,
                values,
                body,
                #[cfg(verus_keep_ghost)]
                &mut child,
            )?;
            #[cfg(verus_keep_ghost)]
            {
                blocks = verus_exec_expr!(Ghost(Seq::empty().push(child@)));
            }
            #[cfg(verus_keep_ghost)]
            proof! { generic_step(start, g@, *stmt, *names, *values, *body); }
            Ok(())
        }
        Stmt::While(condition, body) => {
            #[cfg(verus_keep_ghost)]
            let mut child = verus_exec_expr!(Ghost(empty_layout(0)));
            while_loop(
                g,
                stack,
                condition,
                body,
                #[cfg(verus_keep_ghost)]
                &mut child,
            )?;
            #[cfg(verus_keep_ghost)]
            {
                blocks = verus_exec_expr!(Ghost(Seq::empty().push(child@)));
            }
            #[cfg(verus_keep_ghost)]
            proof! { while_step(start, g@, *stmt, *condition, *body); }
            Ok(())
        }
        Stmt::Call(expr) => {
            call(g, expr, g.top, 1)?;
            #[cfg(verus_keep_ghost)]
            proof! { call_step(start, g@, *stmt, *expr); }
            Ok(())
        }
        Stmt::Return(values) => {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost closing = g.inside_closing_scope; }
            return_statement(g, values)?;
            #[cfg(verus_keep_ghost)]
            proof! { return_step(start,g@,*stmt,*values,closing); }
            Ok(())
        }
        Stmt::Break => {
            let pc = g.reserve_jump()?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost reserved=g@; }
            // lparser.c reserves an unreachable CLOSE after each jump.
            // A forward edge can later require closing captured locals.
            g.emit(Op::Close, 0, 1, 0)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost closed=g@; }
            g.exits.push(pc);
            #[cfg(verus_keep_ghost)]
            proof! {
                emitted_break(start,reserved,closed,g@,*stmt);
                goto_lowering::one_break_owner(start,g@,pc);
            }
            Ok(())
        }
        Stmt::Label(name) => {
            g.mark_label(stack, name)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                marked_statement(start,*stmt);
                unchanged_closures(start,g@);
                active_mark_name(before_labels,stack@,name@,g.proto.code.len());
            }
            Ok(())
        }
        Stmt::Goto(name) => {
            #[cfg(verus_keep_ghost)]
            let mut site = verus_exec_expr!(Ghost(goto_lowering::SiteOrigin {
                name:name@,pc:0,scope:0,depth:0,top:0,level:0,
            }));
            g.jump_to(
                stack,
                name,
                #[cfg(verus_keep_ghost)]
                &mut site,
            )?;
            #[cfg(verus_keep_ghost)]
            {
                proof! {
                    goto_statement(start,g@,*stmt,site@);
                    one_added_origin(start,g@,site@);
                    goto_lowering::goto_word_view(start,g@,site@.level as int,site@.pc as int);
                }
                jump = verus_exec_expr!(Ghost(Some(site@)));
            }
            Ok(())
        }
        _ => g.other_statement(stmt),
    };
    #[cfg(verus_keep_ghost)]
    {
        proof! {
            if out.is_ok() {
                assert(lexical_step(*stmt,start,g@)) by {
                    reveal(widened); reveal(grows); reveal(later);
                    match *stmt {
                        Stmt::Local(names,_) | Stmt::CloseLocal(names,_,_) => scoped_binding(start,g@,names@),
                        _ => {}
                    }
                }
            }
            if out.is_ok() && !(*stmt is Do || *stmt is If || *stmt is While || *stmt is Repeat || *stmt is For
                || *stmt is ForIn || *stmt is Label || *stmt is Goto) {
                label_stack_same(before_labels);
                label_stack_extends(before_labels,start.code.len() as int,g@.code.len() as int);
            }
            if out.is_ok() && !(*stmt is Do || *stmt is If || *stmt is While || *stmt is Repeat
                || *stmt is For || *stmt is ForIn || *stmt is Goto || *stmt is Break) {
                reveal(grows); reveal(later);
                goto_lowering::no_new_owner(start,g@);
            }
        }
        *layout = verus_exec_expr!(Ghost(LayoutSite {
            left:start.code.len() as int,right:g@.code.len() as int,blocks:blocks@,
            mark:if *stmt is Label {Some(active_mark(stack@))} else {None}, jump:jump@,
            jump_words:if *stmt is Goto {Some((start,g@))} else {None},
        }));
        proof! {
            if out.is_ok() {
                assert(closure_extension(start,g@));
                assert(layout_site(*stmt,layout@)) by { reveal(layout_site); }
                record_site(layout@,stack@);
                assert(site_parks(layout@,g@.code)) by {
                    if *stmt is Goto {
                        let o=jump@.unwrap();
                        goto_lowering::goto_word_view(start,g@,o.level as int,o.pc as int);
                        assert(park_in(g@.code,layout@.left,layout@.right,o));
                    }
                    stmt_park_words(layout@,g@.code);
                }
                if *stmt is Goto || *stmt is If || *stmt is Do || *stmt is Repeat || *stmt is For || *stmt is ForIn || *stmt is While {
                    assert forall |o:goto_lowering::SiteOrigin| #[trigger] added_origin(start,g@,o)
                        implies site_origin(layout@,o) by {
                        if *stmt is Goto {
                            assert(jump@.is_some() && o==jump@.unwrap());
                            assert(layout@.jump==Some(o));
                        } else if *stmt is If {
                            assert(child_origins(layout@.blocks,o));
                        } else {
                            child_range(blocks@[0],start,g@,o);
                            assert(0<blocks@.len());
                            child_this_origin(layout@.blocks,0,o);
                        }
                    }
                } else { no_added_origin(start,g@); }
                assert forall |o:goto_lowering::SiteOrigin| #[trigger] site_origin(layout@,o)
                    implies added_origin(start,g@,o) by {
                    if layout@.jump==Some(o) {
                        assert(*stmt is Goto && jump@==Some(o));
                        origin_added(start,g@,start.goto_sites.len() as int);
                    } else if !(*stmt is If) {
                        let j=child_origin_index(layout@.blocks,o);
                        assert(j==0);
                        child_origin_delta(layout@.blocks[j],start,g@,o);
                    }
                }
            }
        }
    }
    out
}

// The statements of a block, whose locals stay declared.
#[cfg_attr(verus_keep_ghost, verifier::rlimit(70))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), label_stack(old(stack)@,old(g)@.code.len() as int),
    ensures out.is_ok() ==> entered(old(g)@, final(g)@) && housed(old(g)@, final(g)@)
        && label_stack(final(stack)@,final(g)@.code.len() as int) && kept_label_stack(old(stack)@,final(stack)@)
        && runs(old(g)@, final(g)@, body_meaning(*body, old(g)@.scope))
        && goto_lowering::same_outer_frontiers(old(stack)@,final(stack)@)
        && out.unwrap() == declares_closer(body@, body@.len() as int)
        && (out.unwrap() ==> old(g)@.top<final(g)@.top)
        && closure_extension(old(g)@,final(g)@)
        && final(layout)@.image==Some(BlockImage {entry:old(g)@,patched:final(g)@.code,repeat})
        && grouped_runs(body@,final(layout)@.sites,final(layout)@.runs,old(g)@,layout_image(final(layout)@,old(g)@))
        && goto_lowering::jump_ownership(old(g)@,final(g)@)
        && layout_image(final(layout)@,old(g)@).code.len()==final(g)@.code.len()
        && layout_image(final(layout)@,old(g)@).constants==final(g)@.constants
        && layout_image(final(layout)@,old(g)@).exits==final(g)@.exits
        && layout_image(final(layout)@,old(g)@).goto_sites==final(g)@.goto_sites
        && goto_lowering::patched_scope(layout_image(final(layout)@,old(g)@).code,final(g)@.code,final(layout)@.labels)
        && goto_lowering::keeps_goto_closes(layout_image(final(layout)@,old(g)@).code,final(g)@.code,final(layout)@.labels)
        && goto_lowering::scope_sites(final(layout)@.labels,layout_image(final(layout)@,old(g)@).code,old(g).proto.code.len())
        && goto_lowering::layout_targets(body@,final(layout)@.sites,final(layout)@.labels)
        && goto_lowering::layout_levels(body@,final(layout)@.labels,repeat,old(g)@.top)
        && pending_recorded(final(layout)@,final(stack)@)
        && layout_block(*body, final(layout)@) && final(layout)@.left == old(g)@.code.len()
        && final(layout)@.right == final(g)@.code.len()
        && (pool_consumers::literal_return_body(*body) ==> pool_consumers::literal_site(old(g)@.code.len() as int,final(g)@,body@[0]->Return_0@[0]))
        && (empty_block(*body) ==> final(g)@ == old(g)@)
        && (!declares_label(body@) ==>
            layout_image(final(layout)@,old(g)@)==final(g)@
            && steps(old(g)@, final(g)@, upto(body@, old(g)@.scope, body@.len() as int))),
    decreases body, 1int,
))]
pub(crate) fn statements(
    g: &mut Generator<'_>,
    stack: &mut Vec<Labels>,
    body: &Block,
    repeat: bool,
    #[cfg(verus_keep_ghost)] layout: &mut Ghost<LayoutBlock>,
) -> Result<bool> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost first = g@; let ghost outer_stack=stack@; }
    let declared = g.declare_labels(stack, body, repeat)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost declared_stack=stack@; }
    let start = g.position();
    let outer_line = g.current_line();
    let mut close_local = false;
    let mut previous_nil = false;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut m = first;
        let ghost mut sites = Seq::<LayoutSite>::empty();
        let ghost mut groups = Seq::<RunGroup>::empty();
        let ghost mut before = upto(body@, first.scope, 0);
        let ghost mut last: spec_fn(Scope) -> Steps = |h: Scope| one(body@[0], h);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        no_statements(first,body@); no_groups(body@,first); empty_block_history(first,sites); lexical_start(body@,first);
        goto_lowering::no_new_owner(first,first);
        label_stack_same(declared_stack); empty_recorded(declared_stack);
        unchanged_closures(first,g@);
        if declared { goto_lowering::no_marks(body@,declared_stack.last()); }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= body.len(), sane(first), entered(first, g@), housed(first, g@),
            closure_extension(first,g@), close_local ==> first.top<g@.top,
            steps(first, g@, upto(body@, first.scope, i as int)), goto_lowering::jump_ownership(first,g@),
            recorded_parks(sites,g@.code),
            sites.len() == i, ordered_sites(sites), tiled_sites(sites,first.code.len() as int,g@.code.len() as int),
            grouped_runs(body@,sites,groups,first,g@), block_recorded(sites,stack@),
            lexical_at(body@,i as nat,first,g@),
            forall |j:int| 0<=j<groups.len() ==> lexical_at(body@,(#[trigger] groups[j]).from as nat,first,groups[j].pre),
            forall |j:int| 0<=j<i && declared ==> site_frontier(#[trigger] sites[j],outer_stack.len() as usize,
                first.top+goto_lowering::declared_slots(body@,j as nat)),
            forall |o:goto_lowering::SiteOrigin| #[trigger] added_origin(first,g@,o) <==> block_origin(sites,o),
            label_stack(stack@,g@.code.len() as int), kept_label_stack(declared_stack,stack@),
            declared==declares_label(body@), start==first.code.len(),
            goto_lowering::same_outer_frontiers(outer_stack,stack@),
            declared ==> stack@.last().frontier<=g@.top,
            if declared {
                declared_stack==outer_stack.push(declared_stack.last())
                    && goto_lowering::label_plan(declared_stack.last().entries@,body@,repeat,first.top)
                    && declared_stack.last().opened@==start && marks_match(body@,sites,stack@.last())
            } else { declared_stack==outer_stack },
            previous_nil ==> groups.len()>0 && groups.last().pre==m
                && last(m.scope)==span(body@,groups.last().from,i as int,m.scope)
                && (forall |j:int| groups.last().from<=j<i ==> ({ let st=#[trigger] body@[j]; st is Local || st is Assign })),
            forall |j:int| 0<=j<i ==> ({
                let p=#[trigger] sites[j]; first.code.len()<=p.left<=p.right<=g@.code.len() && layout_site(body@[j],p)
            }),
            close_local == declares_closer(body@, i as int),
            i == 0 ==> g@ == first && !previous_nil,
            i==1 && pool_consumers::literal_return_body(*body) ==> pool_consumers::literal_site(first.code.len() as int,g@,body@[0]->Return_0@[0]),
            previous_nil ==> i>0 && !(body@[i as int-1] is Label)
                && sites.last().left+1==g@.code.len() && sites.last().right==g@.code.len()
                && open_nil(first, m, g@, before, last, upto(body@, first.scope, i as int)),
        decreases body.len() - i,
    ))]
    while i < body.len() {
        g.statement_line()?;
        if declared {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost before=stack@; }
            let owner = stack.len() - 1;
            // Retain the width visible to gotos escaping any child of this statement.
            stack[owner].frontier = g.top;
            #[cfg(verus_keep_ghost)]
            proof! {
                goto_lowering::advance_frontier(before,stack@,g.top,g@.code.len() as int);
                label_stack_kept(declared_stack,before,stack@);
                keep_block_recorded(sites,before,stack@);
                goto_lowering::marks_same(body@,sites,before.last(),stack@.last());
                goto_lowering::keep_frontiers(outer_stack,before.drop_last(),stack@);
            }
        }
        let pc = g.position();
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost old_gen = g@; let ghost before_stmt=stack@; }
        #[cfg(verus_keep_ghost)]
        let mut site = verus_exec_expr!(Ghost(LayoutSite {
            left: 0,
            right: 0,
            blocks: Seq::empty(),
            mark: None,
            jump: None,
            jump_words: None,
        }));
        statement(
            g,
            stack,
            &body[i],
            #[cfg(verus_keep_ghost)]
            &mut site,
        )?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost new_gen = g@; }
        #[cfg(verus_keep_ghost)]
        proof! {
            one_more(first, old_gen, new_gen, body@, i as int);
            entered_sane(old_gen,new_gen);
            closure_extensions_join(first,old_gen,new_gen);
            lexical_append(body@,i as nat,first,old_gen,new_gen);
        }
        let current_nil = matches!(body[i], Stmt::Assign(..) | Stmt::Local(..))
            && g.proto.code.len() - pc == 1
            && g.proto.code[pc] & 127 == 8;
        let fuse = previous_nil && current_nil;
        if fuse {
            merge_nil(g, pc)?;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if current_nil {
                let next: spec_fn(Scope) -> Steps = |h: Scope| one(body@[i as int], h);
                assert(new_gen.code =~= old_gen.code.push(new_gen.code.last()));
                if fuse && g@ != new_gen {
                    let joined: spec_fn(Scope) -> Steps = |h: Scope| chain(last(h), next);
                    fused_step(first, m, old_gen, new_gen, g@, before, last, next, body@, i as int);
                    let w=choose |w:u32| covers(w,new_gen.code[pc as int-1],new_gen.code[pc as int])
                        && g@==(Gen {code:#[trigger] new_gen.code.take(pc as int-1).push(w),..new_gen});
                    assert forall |at:int| first.code.len()<=at<g@.code.len() && tag(#[trigger] g@.code[at])==79
                        implies g@.code[at]==new_gen.code[at] by {
                        if at==pc-1 { assert(g@.code[at]==w && tag(w)==8); }
                    }
                    kept_closures(first,new_gen,g@);
                    group_image(body@,sites,groups,first,old_gen);
                    span_more(body@,groups.last().from,i as int,m.scope);
                    last = joined;
                } else {
                    m = old_gen;
                    before = upto(body@, first.scope, i as int);
                    last = next;
                    step_splits(body@, first.scope, i as int);
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let p = if fuse && g@ != new_gen {
                layout_fused(body@[i as int],site@);
                LayoutSite {left:site@.left-1,right:site@.right-1,..site@}
            } else { site@ };
            assert(first.code.len()<=p.left<=p.right<=g@.code.len());
            assert(old_gen.code.len()<=g@.code.len());
            if i>0 { assert(sites.last()==sites[i as int-1]); }
            if current_nil { assert(p.left+1==p.right && p.right==g@.code.len()); }
            assert(p.right==g@.code.len());
            assert(p.jump_words.is_some() ==> p.jump_words==Some((old_gen,g@)) && p.right==p.left+2) by {
                reveal(layout_site);
                assert(layout_site(body@[i as int],p));
            }
            if fuse { label_stack_extends(stack@,old_gen.code.len() as int,g@.code.len() as int); }
            if g@!=new_gen {
                assert(current_nil && (body@[i as int] is Assign || body@[i as int] is Local));
                assert(g@==(Gen {code:g@.code,..new_gen}));
                assert(old_gen.exits==g@.exits && old_gen.goto_sites==g@.goto_sites);
                goto_lowering::retain_jump_ownership(first,old_gen,g@);
            } else {
                goto_lowering::append_jump_ownership(first,old_gen,g@);
            }
            label_stack_kept(declared_stack,before_stmt,stack@);
            goto_lowering::keep_frontiers(outer_stack,before_stmt,stack@);
            if declared {
                if body@[i as int] is Label { goto_lowering::marked_layout_entry(before_stmt,stack@,body@[i as int]->Label_0@,pc,p); }
                marks_append(body@,sites,p,before_stmt.last(),stack@.last());
            }
            tile_append(sites,p,first.code.len() as int,old_gen.code.len() as int);
            assert(lexical_at(body@,(i+1) as nat,first,g@));
            let previous=groups;
            if fuse && g@ != new_gen {
                let r=groups.last();
                assert(r.post==old_gen && group_site(r,p));
                assert(last(m.scope)==span(body@,r.from,i as int+1,m.scope));
                assert forall |j:int| r.from<=j<=i implies ({ let st=#[trigger] body@[j]; st is Local || st is Assign }) by {
                    if j==i { assert(current_nil); }
                }
                fuse_group(body@,sites,groups,first,old_gen,g@,p);
                groups=groups.update(groups.len()-1,RunGroup {to:i as int+1,post:g@,..r});
            } else {
                append_group(body@,sites,groups,first,old_gen,g@,p);
                groups=groups.push(RunGroup {from:i as int,to:i as int+1,pre:old_gen,post:g@});
                if current_nil { span_one(body@,i as int,m.scope); }
            }
            assert forall |j:int| 0<=j<groups.len() implies lexical_at(body@,(#[trigger] groups[j]).from as nat,first,groups[j].pre) by {
                if j<previous.len() { assert(groups[j].from==previous[j].from && groups[j].pre==previous[j].pre); }
                else { assert(groups[j].pre==old_gen); }
            }
            if fuse && g@!=new_gen {
                assert(p.jump.is_none() && p.blocks.len()==0) by {
                    reveal(layout_site);
                    assert(layout_site(body@[i as int],p));
                }
                record_site(p,stack@);
                stmt_park_words(p,g@.code);
            }
            if declared {
                record_frontier(p,stack@,outer_stack.len() as usize,g@.code.len() as int,old_gen.top);
            }
            assert forall |j:int| 0<=j<old_gen.code.len() && (tag(old_gen.code[j])==54 || tag(old_gen.code[j])==56)
                implies #[trigger] g@.code[j]==old_gen.code[j] by {
                entered_sane(old_gen,new_gen);
                if g@!=new_gen { assert(j!=pc-1); }
            }
            append_parks(sites,p,old_gen.code,g@.code);
            record_append(sites,p,before_stmt,stack@);
            rebase_site_history(old_gen,new_gen,g@,site@,p);
            block_origins_append(sites,p,first,old_gen,g@);
            let next = LayoutBlock {left:first.code.len() as int,right:g@.code.len() as int,sites:sites.push(p),runs:groups,
                labels:Set::empty(),owner:None,pending:ISet::empty(),routes:IMap::empty(),image:None,closed:None};
            layout_append(*body,sites,next,p);
            sites = next.sites;
        }
        previous_nil = current_nil;
        close_local |= matches!(body[i], Stmt::CloseLocal(..));
        i += 1;
    }
    g.end_statement_lines(outer_line);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost ran = g@; let ghost ran_stack=stack@; let ghost ran_depth=stack.len(); }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(g.proto.code.len()<=usize::MAX);
        assert(body@.take(body@.len() as int) =~= body@);
        finished(first, ran, *body);
    }
    if declared {
        #[cfg(verus_keep_ghost)]
        proof! {
            goto_lowering::ready_labels(body,sites,declared_stack,stack@,repeat,first.top,start,ran.code.len() as int);
            goto_lowering::output_targets(*body,sites,repeat,first.top,declared_stack.last(),stack@.last());
        }
        g.close_labels(stack, start)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            relabelled(first, ran, g@, *body);
            goto_lowering::patch_keeps_closures(ran.code,g@.code,ran_stack.last().entries@.to_set());
            kept_closures(first,ran,g@);
        }
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            goto_lowering::empty_patch(body@,sites,ran.code,start);
            goto_lowering::empty_levels(body@,repeat,first.top);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        goto_lowering::scoped_stack_done(outer_stack,declared_stack,ran_stack,stack@,declared,g@.code.len() as int);
        goto_lowering::retain_jump_ownership(first,ran,g@);
        assert(goto_lowering::same_outer_frontiers(outer_stack,stack@));
    }
    #[cfg(verus_keep_ghost)]
    {
        *layout = verus_exec_expr!(Ghost(LayoutBlock {
            left:first.code.len() as int,right:g@.code.len() as int,sites,runs:groups,
            labels:if declared {ran_stack.last().entries@.to_set()} else {Set::empty()},
            owner:if declared {Some((ran_stack.len()-1) as usize)} else {None},
            pending:pending_at(sites,if declared {Some((ran_stack.len()-1) as usize)} else {None}),
            routes:emitted_routes(sites),
            image:Some(BlockImage {entry:first,patched:g@.code,repeat}),closed:None,
        }));
        proof! {
            assert(ran_stack.len()==ran_depth);
            record_close(*body,layout@,ran_stack,stack@,ran.code.len() as int);
            patched_parks(layout@,ran.code,stack@);
            group_image(body@,sites,groups,first,ran);
            assert(!declares_label(body@) ==> layout_image(layout@,first)==g@);
            child_block_history(layout@,first,ran);
            layout_finish(*body,layout@);
        }
    }
    Ok(close_local)
}

// A block. Its locals leave scope again and captured slots are closed.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), label_stack(old(stack)@,old(g)@.code.len() as int),
    ensures out.is_ok() ==> widened(old(g)@, final(g)@)
        && label_stack(final(stack)@,final(g)@.code.len() as int) && kept_label_stack(old(stack)@,final(stack)@)
        && runs(old(g)@, final(g)@, block_meaning(*body, old(g)@.scope))
        && scope_departures(old(g)@,final(g)@,*body)
        && goto_lowering::same_outer_frontiers(old(stack)@,final(stack)@)
        && goto_lowering::jump_ownership(old(g)@,final(g)@)
        && final(layout)@.closed==Some(final(g)@) && pending_parks(final(layout)@,final(g)@.code)
        && pending_recorded(final(layout)@,final(stack)@) && layout_block(*body,final(layout)@) && child_at(final(layout)@,old(g)@.code.len() as int,final(g)@.code.len() as int)
        && final(layout)@.left == old(g)@.code.len()
        && final(layout)@.image.unwrap().entry==old(g)@ && !final(layout)@.image.unwrap().repeat
        && layout_image(final(layout)@,old(g)@).goto_sites==final(g)@.goto_sites
        && prefix(final(layout)@.image.unwrap().patched,final(g)@.code)
        && (empty_block(*body) ==> final(g)@ == old(g)@)
        && closure_extension(old(g)@,final(g)@)
        && (exists |inner: Gen| #[trigger] scope_boundary(old(g)@,inner,final(g)@,old(g).proto.protos.len(),final(g).proto.protos@)),
    decreases body, 2int,
))]
pub(crate) fn scope(
    g: &mut Generator<'_>,
    stack: &mut Vec<Labels>,
    body: &Block,
    #[cfg(verus_keep_ghost)] layout: &mut Ghost<LayoutBlock>,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    g.begin_locals();
    let first_child = g.child_count();
    let locals = g.locals.len();
    let top = g.top;
    let previous = g.inside_closing_scope;
    let direct_close = statements(
        g,
        stack,
        body,
        false,
        #[cfg(verus_keep_ghost)]
        layout,
    )?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost inner = g@; let ghost children = g.proto.protos@; }
    if g.top > top && (direct_close || g.inside_closing_scope || g.captures_since(first_child)) {
        let line = g.enter_last_line();
        let closed = g.emit(Op::Close, top, 0, 0);
        g.leave_line(line);
        closed?;
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(!declares_closer(body@,body@.len() as int));
            if start.top<inner.top {
                assert(!children_capture(children,first_child as int,children.len() as int,None));
                extension_range(start,inner);
                unmarked_scope_words(start,inner,first_child as int,children,Seq::new(start.top as nat,|_:int| true));
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost closed = g@; }
    g.inside_closing_scope = previous;
    g.end_locals(top);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost named = g.locals@; }
    #[cfg(verus_keep_ghost)]
    proof! { assert(local_names_kept(closed.scope.locals,named,top)); }
    g.locals.truncate(locals);
    g.top = top;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(local_names_kept);
        assert forall |i: int| 0 <= i < start.scope.locals.len() implies
            #[trigger] g@.scope.locals[i] == start.scope.locals[i] by {
            assert(start.scope.locals[i].1 < start.top);
            assert(inner.scope.locals[i] == start.scope.locals[i]);
            assert(closed.scope.locals[i] == inner.scope.locals[i]);
            assert(named[i].1 == closed.scope.locals[i].1);
            assert(named[i] == closed.scope.locals[i]);
            assert(g@.scope.locals[i] == named[i]);
        }
        assert(g@.scope.locals =~= start.scope.locals);
        left_block(start, inner, closed, g@, *body);
        if closed!=inner { closure_extensions_join(start,inner,closed); }
        assert(closure_extension(start,g@));
        left_block_departures(start,g@,*body);
        goto_lowering::retain_jump_ownership(start,inner,g@);
        if !declares_label(body@) {
            assert(layout_image(layout@,start)==inner);
            assert(inner==closed || grows(inner,closed));
            assert(inner.exits==g@.exits && prefix(inner.code,g@.code));
            left_block_raw_entry(start,inner,g@);
        }
        label_stack_extends(stack@,inner.code.len() as int,g@.code.len() as int);
        assert(first_child == old(g).proto.protos.len() && children == g.proto.protos@);
        assert(scope_boundary(start,inner,g@,first_child,children));
        assert(scope_ending(start,layout@.right,g@)) by {
            assert(layout@.right==inner.code.len());
            if closed!=inner {
                assert(word(g@.code.last(),54,start.top,0,0,false));
                assert(!stopped(start,g@,inner.code.len() as int)) by {
                    assert forall |j:int| start.exits.len()<=j<g@.exits.len() implies
                        (#[trigger] g@.exits[j])<inner.code.len() by { assert(g@.exits[j]==inner.exits[j]); }
                }
            }
        }
        pending_in_image(*body,layout@);
        pending_parks_slice(layout@,layout@.image.unwrap().patched,g@.code);
        layout_left_scope(*body,layout@,g@);
    }
    #[cfg(verus_keep_ghost)]
    {
        *layout = verus_exec_expr!(Ghost(LayoutBlock {closed:Some(g@),..layout@}));
    }
    Ok(())
}

// The locals of a new function's generator: parameter i in register i.
// With the empty pool and visible captures that codegen.rs starts from,
// such a state satisfies the invariant every operation assumes.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out@.len() == params@.len(),
        forall |j: int| 0 <= j < out@.len() ==> (#[trigger] out@[j]).1 == j && out@[j].0@ == params@[j]@,
        forall |g: Gen| made(g, out@, params@.len() as int) ==> #[trigger] sane(g),
))]
pub(crate) fn parameter_slots(params: &[String]) -> Vec<(String, usize)> {
    let mut locals = Vec::with_capacity(params.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= params.len(), locals@.len() == i,
            forall |j: int| 0 <= j < i ==> (#[trigger] locals@[j]).1 == j && locals@[j].0@ == params@[j]@,
        decreases params.len() - i,
    ))]
    while i < params.len() {
        locals.push((params[i].clone(), i));
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall |j: int| 0 <= j < locals@.len() implies (#[trigger] locals@[j]).1 == j
            && locals@[j].0@ == params@[j]@ by {
            assert(j < i);
            assert(locals@[j].1 == j);
            assert(locals@[j].0@ == params@[j]@);
        }
    }
    locals
}

#[cfg(not(verus_keep_ghost))]
use super::sequence as close_scan;

// A while loop. Its breaks land behind it, before the CLOSE for what an
// iteration may have left open.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), label_stack(old(stack)@,old(g)@.code.len() as int),
    ensures out.is_ok() ==> control_grows(old(g)@,final(g)@) && child_history(final(layout)@,old(g)@,final(g)@)
        && label_stack(final(stack)@,final(g)@.code.len() as int) && kept_label_stack(old(stack)@,final(stack)@)
        && layout_block(*body,final(layout)@) && child_at(final(layout)@,old(g)@.code.len() as int,final(g)@.code.len() as int)
        && pending_recorded(final(layout)@,final(stack)@) && goto_lowering::jump_ownership(old(g)@,final(g)@)
        && pending_parks(final(layout)@,final(g)@.code)
        && goto_lowering::same_outer_frontiers(old(stack)@,final(stack)@)
        && forall |n: nat| runs(old(g)@, final(g)@, #[trigger] left_loop(*test, *body, old(g)@.scope, n)),
    decreases Stmt::While(*test,*body),4int,
))]
#[inline(never)]
pub(crate) fn while_loop(
    g: &mut Generator<'_>,
    stack: &mut Vec<Labels>,
    test: &Expr,
    body: &Block,
    #[cfg(verus_keep_ghost)] layout: &mut Ghost<LayoutBlock>,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    let base = g.top;
    let outer = g.exits.len();
    let (first_child, body_start) = while_words(
        g,
        stack,
        test,
        body,
        #[cfg(verus_keep_ghost)]
        layout,
    )?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost words = g@; }
    if g.exits.len() > outer {
        g.finish_loop(outer)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost patched = g@; }
        if g.captures_since(first_child) || close_scan::has_closer_since(&g.proto.code, body_start)
        {
            g.emit(Op::Close, base, 0, 0)?;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            kept_closures(start,words,patched);
            if g@!=patched { closure_extensions_join(start,patched,g@); }
            assert(words.exits.take(outer as int) =~= start.exits);
            if g@ == patched {
                assert(!children_capture(words.children,first_child as int,words.children.len() as int,None));
                assert(no_tbc_words(start,words,body_start as int)) by {
                    reveal(no_tbc_words);
                    assert forall |i: int| body_start <= i < words.code.len() && !stopped(start,words,i)
                        implies tag(#[trigger] words.code[i]) != 55 && tag(words.code[i]) != 75 by {
                            assert(words.code[i] == patched.code[i]);
                        }
                }
            }
            looped_out(start, words, patched, g@, body_start as int, *test, *body);
        }
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(words.exits =~= start.exits);
            looped_out(start, words, words, words, body_start as int, *test, *body);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        label_stack_extends(stack@,words.code.len() as int,g@.code.len() as int);
        goto_lowering::retain_jump_ownership(start,words,g@);
        assert(start.exits==layout@.image.unwrap().entry.exits
            && words.exits==layout_image(layout@,layout@.image.unwrap().entry).exits) by { reveal(loop_parts); }
        finish_loop_parks(*body,layout@,start,words,g@);
    }
    Ok(())
}

impl Generator<'_> {
    // Point the breaks recorded since `outer` at the next instruction.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires sane(old(self)@), outer <= old(self)@.exits.len(),
            forall |j: int| outer <= j < old(self)@.exits.len() ==>
                #[trigger] old(self)@.exits[j] < old(self)@.code.len(),
        ensures out.is_ok() ==> sane(final(self)@)
            && final(self)@ == (Gen { code: final(self)@.code, exits: old(self)@.exits.take(outer as int), ..old(self)@ })
            && final(self)@.code.len() == old(self)@.code.len()
            && (forall |k: int| 0 <= k < old(self)@.code.len()
                && (forall |j: int| outer <= j < old(self)@.exits.len() ==> #[trigger] old(self)@.exits[j] != k)
                ==> #[trigger] final(self)@.code[k] == old(self)@.code[k])
            && (forall |j: int| outer <= j < old(self)@.exits.len() ==> jumps_to(final(self)@.code,
                #[trigger] old(self)@.exits[j] as int, old(self)@.code.len() as int))
            && (forall |pc:int| 0<=pc<final(self)@.code.len() && tag(#[trigger] final(self)@.code[pc])==79 ==>
                final(self)@.code[pc]==old(self)@.code[pc]),
    ))]
    pub(crate) fn finish_loop(&mut self, outer: usize) -> Result<()> {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost start = self@; }
        let mut i = outer;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                outer <= i <= self.exits.len(), sane(self@),
                self@ == (Gen { code: self@.code, ..start }), self@.code.len() == start.code.len(),
                forall |j: int| outer <= j < start.exits.len() ==> #[trigger] start.exits[j] < start.code.len(),
                forall |k: int| 0 <= k < start.code.len()
                    && (forall |j: int| outer <= j < i ==> #[trigger] start.exits[j] != k)
                    ==> #[trigger] self@.code[k] == start.code[k],
                forall |j: int| outer <= j < i ==>
                    jumps_to(self@.code, #[trigger] start.exits[j] as int, start.code.len() as int),
            decreases self.exits.len() - i,
        ))]
        while i < self.exits.len() {
            self.patch(self.exits[i])?;
            i += 1;
        }
        self.exits.truncate(outer);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |pc:int| 0<=pc<self@.code.len() && tag(#[trigger] self@.code[pc])==79 implies
                self@.code[pc]==start.code[pc] by {
                if exists |j:int| outer<=j<start.exits.len() && #[trigger] start.exits[j]==pc {
                    let j=choose |j:int| outer<=j<start.exits.len() && #[trigger] start.exits[j]==pc;
                    assert(jumps_to(self@.code,start.exits[j] as int,start.code.len() as int));
                }
            }
        }
        Ok(())
    }
}

// The words of a while loop up to the exits of its breaks, which the
// caller patches. Returns what the caller needs to decide on their CLOSE.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), label_stack(old(stack)@,old(g)@.code.len() as int),
    ensures out.is_ok() ==> widened(old(g)@, final(g)@) && child_history(final(layout)@,old(g)@,final(g)@)
        && label_stack(final(stack)@,final(g)@.code.len() as int) && kept_label_stack(old(stack)@,final(stack)@)
        && layout_block(*body,final(layout)@) && child_at(final(layout)@,old(g)@.code.len() as int,final(g)@.code.len() as int)
        && out.unwrap().1 <= final(g)@.code.len() && pending_recorded(final(layout)@,final(stack)@)
        && closure_extension(old(g)@,final(g)@)
        && goto_lowering::jump_ownership(old(g)@,final(g)@)
        && final(layout)@.closed.is_some() && pending_parks(final(layout)@,final(g)@.code)
        && goto_lowering::same_outer_frontiers(old(stack)@,final(stack)@)
        && loop_parts(old(g)@,final(layout)@.image.unwrap().entry,final(layout)@.closed.unwrap(),final(g)@,*test,*body)
        && forall |n: nat| runs(old(g)@, final(g)@, #[trigger] looped(*test, *body, old(g)@.scope, n))
            && no_tbc_exit(old(g)@,final(g)@,out.unwrap().1 as int,looped(*test,*body,old(g)@.scope,n))
            && (!children_capture(final(g)@.children,out.unwrap().0 as int,final(g)@.children.len() as int,None)
                ==> while_cells(old(g)@,final(g)@,looped(*test,*body,old(g)@.scope,n))),
    decreases Stmt::While(*test,*body),3int,
))]
pub(crate) fn while_words(
    g: &mut Generator<'_>,
    stack: &mut Vec<Labels>,
    test: &Expr,
    body: &Block,
    #[cfg(verus_keep_ghost)] layout: &mut Ghost<LayoutBlock>,
) -> Result<(usize, usize)> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        let whole=Stmt::While(*test,*body);
        assert(decreases_to!(whole=>whole->While_0) && decreases_to!(whole=>whole->While_1));
    }
    let begin = g.position();
    let skip = if literal_truth(test) == Some(true) {
        None
    } else {
        Some(condition(g, test)?)
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost tested = g@; }
    let first_child = g.child_count();
    let body_start = g.position();
    #[cfg(verus_keep_ghost)]
    proof! { label_stack_extends(stack@,start.code.len() as int,g@.code.len() as int); }
    scope(
        g,
        stack,
        body,
        #[cfg(verus_keep_ghost)]
        layout,
    )?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost ran = g@; }
    let line = g.enter_last_line();
    let back = jump(g.position(), begin);
    if let Ok(word) = &back {
        g.proto.code.push(*word);
    }
    g.leave_line(line);
    back?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost closed = g@; }
    if let Some(skip) = skip {
        g.patch(skip)?;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if start==tested { unchanged_closures(start,tested); }
        entered_sane(tested,ran);
        closure_extensions_join(start,tested,ran);
        appended_plain_closures(ran,closed,closed.code.last());
        closure_extensions_join(start,ran,closed);
        if let Some(pc)=skip { patched_closures(start,closed,g@,pc as int); }
        let unmarked=!children_capture(ran.children,first_child as int,ran.children.len() as int,None);
        if unmarked {
            extension_range(tested,ran);
            let owners=Seq::new(start.top as nat,|_:int| true);
            assert(scope_owners(owners,ran.top,false)==owners);
            unmarked_scope_words(tested,ran,first_child as int,ran.children,owners);
        }
        loop_runs(start,tested,ran,closed,g@,*test,*body,unmarked);
        goto_lowering::lift_jump_ownership(start,tested,ran,g@);
        assert forall |i:int| layout@.left<=i<layout@.right implies #[trigger] g@.code[i]==ran.code[i] by { reveal(loop_parts); }
        pending_parks_slice(layout@,ran.code,g@.code);
        label_stack_extends(stack@,ran.code.len() as int,g@.code.len() as int);
    }
    Ok((first_child, body_start))
}

// A repeat loop. The condition sees the locals of the body, and what an
// iteration may have left open is closed before the next one and on exit.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), label_stack(old(stack)@,old(g)@.code.len() as int),
    ensures out.is_ok() ==> widened(old(g)@, final(g)@) && final(g)@.exits == old(g)@.exits
        && child_history(final(layout)@,old(g)@,final(g)@)
        && label_stack(final(stack)@,final(g)@.code.len() as int) && kept_label_stack(old(stack)@,final(stack)@)
        && layout_block(*body,final(layout)@) && child_at(final(layout)@,old(g)@.code.len() as int,final(g)@.code.len() as int)
        && pending_recorded(final(layout)@,final(stack)@) && goto_lowering::jump_ownership(old(g)@,final(g)@)
        && closure_extension(old(g)@,final(g)@) && pending_parks(final(layout)@,final(g)@.code)
        && goto_lowering::same_outer_frontiers(old(stack)@,final(stack)@)
        && forall |n: nat| runs(old(g)@,final(g)@,#[trigger] repeat_finished(*body,*until,old(g)@.scope,n)),
    decreases Stmt::Repeat(*body,*until),3int,
))]
#[inline(never)]
pub(crate) fn repeat_loop(
    g: &mut Generator<'_>,
    stack: &mut Vec<Labels>,
    body: &Block,
    until: &Expr,
    #[cfg(verus_keep_ghost)] layout: &mut Ghost<LayoutBlock>,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof! {
        let whole=Stmt::Repeat(*body,*until);
        assert(decreases_to!(whole=>whole->Repeat_0) && decreases_to!(whole=>whole->Repeat_1));
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    let base = g.top;
    let outer = g.exits.len();
    let begin = g.position();
    let locals = g.locals.len();
    let previous = g.inside_closing_scope;
    let first_child = g.child_count();
    let direct_close = statements(
        g,
        stack,
        body,
        true,
        #[cfg(verus_keep_ghost)]
        layout,
    )?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost inner = g@; }
    let test = literal_truth(until) != Some(true);
    if test {
        let top = g.top;
        expression(g, until, top)?;
    }
    #[cfg(verus_keep_ghost)]
    proof! { truth_value(*until); }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost read = g@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        if !test { unchanged_closures(inner,read); }
        closure_extensions_join(start,inner,read);
    }
    // The condition is inside the iteration's lexical scope and can
    // itself create the first closure over a loop-local register.
    let cleanup = direct_close || g.inside_closing_scope || g.captures_since(first_child);
    #[cfg(verus_keep_ghost)]
    proof! {
        if !cleanup {
            extension_range(start,read);
            unmarked_scope_words(start,read,first_child as int,read.children,Seq::new(start.top as nat,|_:int| true));
            assert(repeat_capture_cut(start,read));
        }
    }
    if test {
        // Test while the locals are live. A close handler may call
        // back into Lua or mutate an upvalue used in the condition.
        g.emit_k(Op::Test, g.top, 0, 0, true)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost tested = g@; }
        let done = g.reserve_jump()?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost jumped = g@; }
        if cleanup {
            g.emit(Op::Close, base, 0, 0)?;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost kept = g@; }
        let back = jump(g.position(), begin)?;
        g.proto.code.push(back);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost backed = g@; }
        g.patch(done)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            closure_extensions_join(start,read,tested);
            closure_extensions_join(start,tested,jumped);
            if kept!=jumped { closure_extensions_join(start,jumped,kept); }
            appended_plain_closures(kept,backed,back);
            closure_extensions_join(start,kept,backed);
            patched_closures(start,backed,g@,done as int);
            assert(pushed(kept, backed, back));
            retried_words(start, inner, read, tested, jumped, kept, backed, g@, *until);
            assert(direct_close ==> retry_has_close(read,g@));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost words = g@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        repeat_runs(start, inner, read, words, *until, *body);
        pending_in_image(*body,layout@);
        assert(prefix(inner.code,words.code)) by { reveal(repeat_parts); reveal(retried); }
        pending_parks_slice(layout@,inner.code,words.code);
        assert forall |j: int| outer <= j < words.exits.len() implies
            #[trigger] words.exits[j] < words.code.len() by { assert(words.exits[j] == inner.exits[j]); }
    }
    if cleanup || g.exits.len() > outer {
        g.finish_loop(outer)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost patched = g@; }
        g.emit(Op::Close, base, 0, 0)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            kept_closures(start,words,patched);
            closure_extensions_join(start,patched,g@);
            assert(words.exits.take(outer as int) =~= start.exits);
            repeat_left(start, outside(start, words), outside(start, patched), outside(start, g@),
                *until, *body, repeat_capture_cut(start,read));
        }
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(words.exits =~= start.exits);
            repeat_left(start, outside(start, words), outside(start, words), outside(start, words),
                *until, *body, repeat_capture_cut(start,read));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost closed = g@; }
    #[cfg(verus_keep_ghost)]
    proof! { assert(closed.scope.locals == g.locals@); }
    g.end_locals(base);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost named = g.locals@; }
    #[cfg(verus_keep_ghost)]
    proof! { assert(local_names_kept(closed.scope.locals,named,base)); }
    g.locals.truncate(locals);
    g.top = base;
    g.inside_closing_scope = previous;
    #[cfg(verus_keep_ghost)]
    proof! {
        same_prefix(start.scope.locals, closed.scope.locals, named, base);
        assert(g@.scope.locals =~= start.scope.locals);
        assert(g@ == outside(start, closed));
        goto_lowering::retain_jump_ownership(start,inner,g@);
        finish_loop_parks(*body,layout@,start,words,g@);
        label_stack_extends(stack@,inner.code.len() as int,g@.code.len() as int);
    }
    Ok(())
}

// A numeric for: init, limit and step in the three registers from base, the
// last of which is the loop variable. The breaks land behind FORLOOP.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(40))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= 255, label_stack(old(stack)@,old(g)@.code.len() as int),
    ensures out.is_ok() ==> widened(old(g)@, final(g)@) && final(g)@.exits == old(g)@.exits
        && child_history(final(layout)@,old(g)@,final(g)@)
        && label_stack(final(stack)@,final(g)@.code.len() as int) && kept_label_stack(old(stack)@,final(stack)@)
        && layout_block(*body,final(layout)@) && child_at(final(layout)@,old(g)@.code.len() as int,final(g)@.code.len() as int)
        && pending_recorded(final(layout)@,final(stack)@) && goto_lowering::jump_ownership(old(g)@,final(g)@)
        && closure_extension(old(g)@,final(g)@) && pending_parks(final(layout)@,final(g)@.code)
        && goto_lowering::same_outer_frontiers(old(stack)@,final(stack)@)
        && runs(old(g)@, final(g)@, left(counted(*name, *first, *last, **step, *body, old(g)@.scope))),
    decreases Stmt::For(*name,*first,*last,*step,*body),3int,
))]
#[inline(never)]
#[allow(clippy::ptr_arg, clippy::borrowed_box)] // Measure the original loop node.
pub(crate) fn numeric_loop(
    g: &mut Generator<'_>,
    stack: &mut Vec<Labels>,
    name: &String,
    first: &Expr,
    last: &Expr,
    step: &Box<Expr>,
    body: &Block,
    #[cfg(verus_keep_ghost)] layout: &mut Ghost<LayoutBlock>,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof! {
        let whole=Stmt::For(*name,*first,*last,*step,*body);
        assert(decreases_to!(whole=>whole->For_1) && decreases_to!(whole=>whole->For_2));
        assert(decreases_to!(whole=>*whole->For_3));
        assert(decreases_to!(whole=>whole->For_4));
    }
    let step = &**step;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    let base = g.top;
    let outer = g.exits.len();
    expression(g, first, base)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost v1 = g@; }
    expression(g, last, base + 1)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost v2 = g@; }
    expression(g, step, base + 2)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost v3 = g@; }
    g.top += 3;
    g.locals.push((name.clone(), base + 2));
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost loop_locals=g@; }
    let pc = g.reserve_jump()?;
    let first_child = g.child_count();
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost prepared = g@; }
    #[cfg(verus_keep_ghost)]
    proof! { label_stack_extends(stack@,start.code.len() as int,prepared.code.len() as int); }
    scope(
        g,
        stack,
        body,
        #[cfg(verus_keep_ghost)]
        layout,
    )?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost ran = g@; }
    if g.captures_register(first_child, base + 2) {
        g.emit(Op::Close, base + 2, 0, 0)?;
    }
    let end = g.for_end_line()?;
    let (header, back) = match loop_words(byte(base)?, pc, g.position(), false) {
        Some(words) => words,
        None => return Generator::for_span_error(end),
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost closed = g@; }
    g.proto.code[pc] = header;
    g.proto.code.push(back);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost looped = g@; }
    g.top = base;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost ended = g@; }
    g.end_locals(base);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost named = g.locals@; }
    #[cfg(verus_keep_ghost)]
    proof! { assert(local_names_kept(ended.scope.locals,named,base)); }
    g.locals.pop();
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost words = g@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall |j: int| outer <= j < words.exits.len() implies
            #[trigger] words.exits[j] < words.code.len() && v3.code.len() < words.exits[j] by {
            assert(words.exits[j] == ran.exits[j]);
        }
        assert(prepared.code.len() == v3.code.len() + 1);
        closure_extensions_join(start,v1,v2);
        closure_extensions_join(start,v2,v3);
        assert(closure_extension(start,loop_locals));
        closure_extensions_join(start,loop_locals,prepared);
        entered_sane(prepared,ran);
        closure_extensions_join(start,prepared,ran);
        if ran!=closed { closure_extensions_join(start,ran,closed); }
        loop_closures(start,closed,looped,pc as int,header,back);
        assert(widened(start, outside(start, looped))) by {
            assert forall |i: int| 0 <= i < start.code.len() implies #[trigger] looped.code[i] == start.code[i] by {
                assert(v3.code[i] == start.code[i]);
                assert(ran.code[i] == prepared.code[i]);
                assert(closed.code[i] == ran.code[i]);
            }
        }
        assert(prepared.scope.locals =~= start.scope.locals.push((*name,(base+2) as usize)));
        super::super::closure_lowering::unnamed_slot(prepared,base as int);
        super::super::closure_lowering::unnamed_slot(prepared,base as int+1);
        unnamed_capture_scan(prepared,ran,base);
        unnamed_capture_scan(prepared,ran,(base+1) as usize);
        let closed_cell=closed.code.len()==ran.code.len()+1;
        if !closed_cell {
            assert(!children_capture(ran.children,first_child as int,ran.children.len() as int,Some((base+2) as usize)));
        }
        counted_range(prepared,ran,base as int,closed_cell);
        assert(counted_parts(start, v1, v2, v3, prepared, ran, looped, *first, *last, *step, *body));
        counted_runs(start, v1, v2, v3, prepared, ran, looped, *name, *first, *last, *step, *body);
        assert(looped.exits == words.exits);
        assert forall |i:int| layout@.left<=i<layout@.right implies #[trigger] words.code[i]==ran.code[i] by { reveal(counted_parts); }
        pending_parks_slice(layout@,ran.code,words.code);
    }
    if g.exits.len() > outer {
        g.finish_loop(outer)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost patched = g@; }
        g.emit(Op::Close, base, 0, 0)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            kept_closures(start,words,patched);
            closure_extensions_join(start,patched,g@);
            assert(words.exits.take(outer as int) =~= start.exits);
            counted_left(start, outside(start, looped), outside(start, patched), outside(start, g@),
                *name, *first, *last, *step, *body);
        }
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(words.exits =~= start.exits);
            counted_left(start, outside(start, looped), outside(start, looped), outside(start, looped),
                *name, *first, *last, *step, *body);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(g@.exits =~= start.exits);
        same_prefix(start.scope.locals, ended.scope.locals, named, base);
        assert(g@.scope.locals =~= start.scope.locals);
        assert(g@.scope == start.scope);
        goto_lowering::lift_jump_ownership(start,prepared,ran,g@);
        finish_loop_parks(*body,layout@,start,words,g@);
        label_stack_extends(stack@,ran.code.len() as int,g@.code.len() as int);
    }
    Ok(())
}

// A generic for: iterator, state, control and closing value in the four
// registers from base, the loop variables above them.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(50))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), old(g)@.top <= 255, label_stack(old(stack)@,old(g)@.code.len() as int),
    ensures out.is_ok() ==> control_grows(old(g)@,final(g)@) && child_history(final(layout)@,old(g)@,final(g)@)
        && label_stack(final(stack)@,final(g)@.code.len() as int) && kept_label_stack(old(stack)@,final(stack)@)
        && layout_block(*body,final(layout)@) && child_at(final(layout)@,old(g)@.code.len() as int,final(g)@.code.len() as int)
        && pending_recorded(final(layout)@,final(stack)@) && goto_lowering::jump_ownership(old(g)@,final(g)@)
        && pending_parks(final(layout)@,final(g)@.code)
        && goto_lowering::same_outer_frontiers(old(stack)@,final(stack)@)
        && runs(old(g)@, final(g)@, generic_meaning(names@, values@, *body, old(g)@.scope)),
    decreases Stmt::ForIn(*names,*values,*body),3int,
))]
#[inline(never)]
#[allow(clippy::ptr_arg)] // Measure the original iterator loop node.
pub(crate) fn generic_loop(
    g: &mut Generator<'_>,
    stack: &mut Vec<Labels>,
    names: &Vec<String>,
    values: &Vec<Expr>,
    body: &Block,
    #[cfg(verus_keep_ghost)] layout: &mut Ghost<LayoutBlock>,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; }
    let base = g.top;
    let outer = g.exits.len();
    let locals = g.locals.len();
    #[cfg(verus_keep_ghost)]
    proof! {
        let whole=Stmt::ForIn(*names,*values,*body);
        assert(decreases_to!(whole=>whole->ForIn_1) && decreases_to!(*values=>values@));
        assert(decreases_to!(whole=>whole->ForIn_2));
    }
    adjust(g, values, base, 4)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost args = g@; }
    g.register(base.saturating_add(2).saturating_add(if names.len() > 3 {
        names.len()
    } else {
        3
    }))?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost sized = g@; }
    g.top = base + 3 + names.len();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(names@.take(0) =~= Seq::<String>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names.len(), base + 3 + names.len() <= sized.stack, base + 4 <= sized.stack,
            g.top == base + 3 + names.len(), locals == start.scope.locals.len(),
            g@ == (Gen { scope: g@.scope, top: g@.top, ..sized }),
            g@.scope == bound(start.scope, names@.take(i as int), base as int + 3),
            sane(g@), prefix(start.scope.locals, g@.scope.locals),
        decreases names.len() - i,
    ))]
    while i < names.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prior = g@; }
        g.locals.push((names[i].clone(), base + 3 + i));
        #[cfg(verus_keep_ghost)]
        proof! {
            let glued = bound(start.scope, names@.take(i + 1int), base as int + 3);
            assert(g.locals@ =~= glued.locals) by {
                assert forall |j: int| 0 <= j < i implies names@.take(i as int)[j] == #[trigger] names@.take(i + 1int)[j] by {};
            }
            assert(prefix(start.scope.locals, g@.scope.locals));
            assert forall |j: int| 0 <= j < g@.scope.locals.len() implies #[trigger] g@.scope.locals[j].1 < g@.top by {
                if j < prior.scope.locals.len() {
                    assert(g@.scope.locals[j] == prior.scope.locals[j]);
                    assert(prior.scope.locals[j].1 < prior.top);
                }
            }
            assert(g@ == (Gen { scope: Scope { locals: g.locals@, ..prior.scope }, ..prior }));
            assert(sane(prior));
            assert(sane(g@));
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(names@.take(i as int) =~= names@); }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost loop_locals=g@; }
    let prep = g.reserve_jump()?;
    let previous = g.inside_closing_scope;
    g.inside_closing_scope = true;
    let first_child = g.child_count();
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost prepared = g@; }
    #[cfg(verus_keep_ghost)]
    proof! { label_stack_extends(stack@,start.code.len() as int,prepared.code.len() as int); }
    scope(
        g,
        stack,
        body,
        #[cfg(verus_keep_ghost)]
        layout,
    )?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost ran = g@; }
    g.inside_closing_scope = previous;
    if g.captures_since(first_child) {
        g.emit(Op::Close, base + 3, 0, 0)?;
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            extension_range(prepared,ran);
            unmarked_scope_words(prepared,ran,first_child as int,ran.children,Seq::new((base+3) as nat,|_:int| true));
        }
    }
    let end = g.for_end_line()?;
    let (header, back) = match loop_words(byte(base)?, prep, g.position(), true) {
        Some(words) => words,
        None => return Generator::for_span_error(end),
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost closed = g@; }
    g.proto.code[prep] = header;
    #[cfg(verus_keep_ghost)]
    proof! { replaced(closed, g@, prep as int, header); }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost patched_header = g@; }
    g.emit(Op::Tforcall, base, 0, names.len())?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost foot = g@; }
    g.proto.code.push(back);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost words = g@; }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost w = outside(start, words); }
    #[cfg(verus_keep_ghost)]
    proof! {
        closure_extensions_join(start,args,sized);
        assert(closure_extension(start,loop_locals));
        closure_extensions_join(start,loop_locals,prepared);
        entered_sane(prepared,ran);
        closure_extensions_join(start,prepared,ran);
        if ran!=closed { closure_extensions_join(start,ran,closed); }
        assert forall |i:int| start.code.len()<=i<patched_header.code.len() && tag(#[trigger] patched_header.code[i])==79
            implies patched_header.code[i]==closed.code[i] by { assert(i!=prep); }
        kept_closures(start,closed,patched_header);
        closure_extensions_join(start,patched_header,foot);
        appended_plain_closures(foot,words,back);
        closure_extensions_join(start,foot,words);
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(generic_parts(start, args, prepared, ran, w, names@, values@, *body)) by {
        assert forall |j: int| outer <= j < words.exits.len() implies
            prepared.code.len() <= #[trigger] words.exits[j] < ran.code.len() by { assert(words.exits[j] == ran.exits[j]); }
        let w = outside(start, words);
        assert(widened(start, w)) by {
            assert forall |k: int| 0 <= k < args.code.len() implies #[trigger] w.code[k] == args.code[k] by {
                assert(patched_header.code[k] == closed.code[k]);
                assert(closed.code[k] == ran.code[k]);
                assert(ran.code[k] == prepared.code[k]);
            }
        }
        let call = closed.code.len() as int;
        assert(prep == args.code.len() && prepared.code.len() == prep + 1 && prepared.exits == start.exits);
        assert(w.code.len() == call + 2 && w.code[prep as int] == header && w.code[call + 1] == back);
        assert(w.code[call] == foot.code.last() && word(w.code[call], 76, base as int, 0, names.len() as int, false));
        assert(prefix(args.code, w.code));
        assert(prefix(args.constants, w.constants) && prefix(args.captured, w.captured)) by {
            assert forall |k: int| 0 <= k < args.constants.len() implies #[trigger] w.constants[k] == args.constants[k] by {
                assert(prepared.constants[k] == args.constants[k]);
                assert(ran.constants[k] == prepared.constants[k]);
            }
            assert forall |k: int| 0 <= k < args.captured.len() implies #[trigger] w.captured[k] == args.captured[k] by {
                assert(prepared.captured[k] == args.captured[k]);
                assert(ran.captured[k] == prepared.captured[k]);
            }
        }
        assert(grows(start, args) && adjusted(start, args, values@, start.top, 4));
        assert(sane(prepared) && prepared.scope == bound(start.scope, names@, start.top + 3)
            && prepared.top == start.top + 3 + names.len());
        assert(widened(prepared, ran) && runs(prepared, ran, block_meaning(*body, prepared.scope)));
        assert(prefix(ran.constants, w.constants));
        assert(prefix(ran.captured, w.captured)) by {
            assert forall |k: int| 0 <= k < ran.captured.len() implies #[trigger] w.captured[k] == ran.captured[k] by {
                assert(closed.captured[k] == ran.captured[k]);
            }
        }
        assert(w.outer == ran.outer && w.stack >= ran.stack && w.stack >= args.stack && w.exits == ran.exits);
        assert(prepared.top <= prepared.stack && ran.top <= w.stack && base + 4 <= w.stack);
        assert(tag(w.code[prep as int]) == 75 && a_of(w.code[prep as int]) == base && prep + 1 + bx_of(w.code[prep as int]) == call);
        assert(ran.code.len() <= call <= ran.code.len() + 1);
        if call > ran.code.len() {
            assert(closed.code.last() == w.code[ran.code.len() as int]);
            assert(tag(w.code[ran.code.len() as int]) == 54 && a_of(w.code[ran.code.len() as int]) == base + 3);
        }
        assert(tag(back) == 77 && a_of(back) == base && call + 2 - bx_of(back) == prepared.code.len());
        assert forall |k: int| prepared.code.len() <= k < ran.code.len() implies #[trigger] w.code[k] == ran.code[k] by {
            assert(patched_header.code[k] == closed.code[k]);
        }
    } }
    #[cfg(verus_keep_ghost)]
    proof! { pending_parks_slice(layout@,ran.code,words.code); }
    g.finish_loop(outer)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost patched = g@; }
    g.emit(Op::Close, base, 0, 0)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost ended = g@; }
    g.end_locals(base);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost named = g.locals@; }
    #[cfg(verus_keep_ghost)]
    proof! { assert(local_names_kept(ended.scope.locals,named,base)); }
    g.locals.truncate(locals);
    g.top = base;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(g@.exits =~= start.exits);
        same_prefix(start.scope.locals, ended.scope.locals, named, base);
        assert(g@.scope.locals =~= start.scope.locals);
        assert(g@ == outside(start, ended));
        kept_closures(start,words,patched);
        closure_extensions_join(start,patched,ended);
        assert(words.exits.take(outer as int) =~= start.exits);
        generic_exited(start, args, prepared, ran, outside(start, words), outside(start, patched), g@,
            names@, values@, *body);
        goto_lowering::lift_jump_ownership(start,prepared,ran,g@);
        finish_loop_parks(*body,layout@,start,words,g@);
        label_stack_extends(stack@,ran.code.len() as int,g@.code.len() as int);
    }
    Ok(())
}

// If, its elseif branches and else. Each test jumps to the next one and
// each taken branch jumps past the rest.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sane(old(g)@), label_stack(old(stack)@,old(g)@.code.len() as int),
    ensures out.is_ok() ==> widened(old(g)@, final(g)@)
        && label_stack(final(stack)@,final(g)@.code.len() as int) && kept_label_stack(old(stack)@,final(stack)@)
        && runs(old(g)@, final(g)@, choice(branches@, *fallback, old(g)@.scope))
        && closure_extension(old(g)@,final(g)@)
        && choice_departures(old(g)@,final(g)@,branches@,*fallback)
        && goto_lowering::same_outer_frontiers(old(stack)@,final(stack)@)
        && goto_lowering::jump_ownership(old(g)@,final(g)@)
        && final(layout)@.len()==branches@.len()+1
        && (forall |o:goto_lowering::SiteOrigin| #[trigger] added_origin(old(g)@,final(g)@,o) <==> child_origins(final(layout)@,o))
        && (forall |j:int| 0<=j<final(layout)@.len() ==> pending_recorded(#[trigger] final(layout)@[j],final(stack)@)
            && pending_parks(final(layout)@[j],final(g)@.code))
        && layout_block(*fallback,final(layout)@[branches@.len() as int])
        && child_at(final(layout)@[branches@.len() as int],old(g)@.code.len() as int,final(g)@.code.len() as int)
        && forall |j:int| 0<=j<branches@.len() ==> layout_block(branches@[j].1,#[trigger] final(layout)@[j])
            && child_at(final(layout)@[j],old(g)@.code.len() as int,final(g)@.code.len() as int),
    decreases Stmt::If(*branches, *fallback), 4int,
))]
#[inline(never)]
#[allow(clippy::ptr_arg)] // Verus measures the recursion by the vector.
pub(crate) fn conditional(
    g: &mut Generator<'_>,
    stack: &mut Vec<Labels>,
    branches: &Vec<(Expr, Block)>,
    fallback: &Block,
    #[cfg(verus_keep_ghost)] layout: &mut Ghost<Seq<LayoutBlock>>,
) -> Result<()> {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost start = g@; let ghost initial=stack@; let ghost mut blocks=Seq::<LayoutBlock>::empty(); }
    #[cfg(verus_keep_ghost)]
    proof! {
        no_branches(start, branches@, *fallback); empty_child_history(start,blocks); label_stack_same(initial);
        goto_lowering::no_new_owner(start,start);
        unchanged_closures(start,g@);
    }
    let mut ends: Vec<usize> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= branches.len(), start == old(g)@, sane(start), widened(start, g@),
            closure_extension(start,g@),
            branched(start, g@, branches@, *fallback, i as int, ends@), goto_lowering::jump_ownership(start,g@),
            label_stack(stack@,g@.code.len() as int), kept_label_stack(initial,stack@), blocks.len()==i,
            goto_lowering::same_outer_frontiers(initial,stack@),
            forall |o:goto_lowering::SiteOrigin| #[trigger] added_origin(start,g@,o) <==> child_origins(blocks,o),
            forall |j:int| 0<=j<i ==> layout_block(branches@[j].1,#[trigger] blocks[j])
                && child_at(blocks[j],start.code.len() as int,g@.code.len() as int) && pending_recorded(blocks[j],stack@)
                && pending_parks(blocks[j],g@.code),
            forall |j:int,k:int| 0<=j<i && 0<=k<ends@.len() ==> !((#[trigger] blocks[j]).left<=(#[trigger] ends@[k])<blocks[j].right),
            forall |j: int| 0 <= j < ends@.len() ==> start.code.len() <= #[trigger] ends@[j] < g@.code.len()
                && !stopped(start, g@, ends@[j] as int),
        decreases branches.len() - i,
    ))]
    while i < branches.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost (g0, before) = (g@, ends@); let ghost before_branch=stack@; }
        let test = &branches[i].0;
        let body = &branches[i].1;
        #[cfg(verus_keep_ghost)]
        proof! {
            let whole = Stmt::If(*branches, *fallback);
            assert(decreases_to!(whole => whole->If_0));
            assert(decreases_to!(*branches => branches@));
            assert(decreases_to!(branches@ => branches@[i as int]));
            assert(decreases_to!(branches@[i as int] => branches@[i as int].0));
            assert(decreases_to!(branches@[i as int] => branches@[i as int].1));
        }
        let skip = condition(g, test)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost g1 = g@; }
        #[cfg(verus_keep_ghost)]
        proof! { label_stack_extends(stack@,g0.code.len() as int,g1.code.len() as int); }
        #[cfg(verus_keep_ghost)]
        let mut child = verus_exec_expr!(Ghost(empty_layout(0)));
        scope(
            g,
            stack,
            body,
            #[cfg(verus_keep_ghost)]
            &mut child,
        )?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost g2 = g@; }
        if i + 1 < branches.len() || !fallback.is_empty() {
            let line = g.enter_last_line();
            let jump = g.reserve_jump();
            g.leave_line(line);
            ends.push(jump?);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost g3 = g@; }
        g.patch(skip)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            entered_sane(g1,g2);
            closure_extensions_join(start,g0,g1);
            closure_extensions_join(start,g1,g2);
            if g2!=g3 { closure_extensions_join(start,g2,g3); }
            patched_closures(start,g3,g@,skip as int);
            next_branch(start, g0, g1, g2, g3, g@, branches@, *fallback, i as int, before, ends@);
            goto_lowering::lift_jump_ownership(g0,g1,g2,g@);
            goto_lowering::append_jump_ownership(start,g0,g@);
            label_stack_extends(stack@,g2.code.len() as int,g@.code.len() as int);
            label_stack_kept(initial,before_branch,stack@);
            goto_lowering::keep_frontiers(initial,before_branch,stack@);
            carry_blocks(blocks,before_branch,stack@);
            child_origins_append(blocks,child@,start,g0,g@);
            assert forall |k:int| 0<=k<g0.code.len() implies #[trigger] g@.code[k]==g0.code[k] by {
                assert(g@.code[k]==g3.code[k] && g3.code[k]==g2.code[k] && g2.code[k]==g1.code[k]);
            }
            assert forall |k:int| child@.left<=k<child@.right implies #[trigger] g@.code[k]==g2.code[k] by {
                assert(skip<child@.left && g@.code[k]==g3.code[k] && g3.code[k]==g2.code[k]);
            }
            pending_parks_slice(child@,g2.code,g@.code);
            let next=blocks.push(child@);
            assert forall |j:int| 0<=j<next.len() implies pending_parks(#[trigger] next[j],g@.code) by {
                if j<blocks.len() { pending_parks_slice(blocks[j],g0.code,g@.code); }
            }
            assert forall |j:int,k:int| 0<=j<next.len() && 0<=k<ends@.len() implies
                !((#[trigger] next[j]).left<=(#[trigger] ends@[k])<next[j].right) by {
                if k==before.len() { assert(ends@[k]==g2.code.len()); }
                else if j==blocks.len() { assert(ends@[k]==before[k] && before[k]<g0.code.len()); }
                else { assert(next[j]==blocks[j] && ends@[k]==before[k]); }
            }
            blocks=next;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost tested = g@; let ghost before_tail=stack@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        let whole = Stmt::If(*branches, *fallback);
        assert(decreases_to!(whole => whole->If_1));
    }
    #[cfg(verus_keep_ghost)]
    let mut tail = verus_exec_expr!(Ghost(empty_layout(0)));
    scope(
        g,
        stack,
        fallback,
        #[cfg(verus_keep_ghost)]
        &mut tail,
    )?;
    #[cfg(verus_keep_ghost)]
    {
        proof! {
            entered_sane(tested,g@);
            closure_extensions_join(start,tested,g@);
            carry_blocks(blocks,before_tail,stack@); child_origins_append(blocks,tail@,start,tested,g@);
            assert(prefix(tested.code,g@.code)) by { reveal(widened); entered_sane(tested,g@); }
            let next=blocks.push(tail@);
            assert forall |j:int| 0<=j<next.len() implies pending_parks(#[trigger] next[j],g@.code) by {
                if j<blocks.len() { pending_parks_slice(blocks[j],tested.code,g@.code); }
            }
            assert forall |j:int,k:int| 0<=j<next.len() && 0<=k<ends@.len() implies
                !((#[trigger] next[j]).left<=(#[trigger] ends@[k])<next[j].right) by {
                if j==blocks.len() { assert(ends@[k]<tested.code.len()==tail@.left); }
            }
        }
        *layout = verus_exec_expr!(Ghost(blocks.push(tail@)));
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost last = g@; }
    #[cfg(verus_keep_ghost)]
    proof! { goto_lowering::append_jump_ownership(start,tested,last); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ends.len(), sane(g@), g@ == (Gen { code: g@.code, ..last }), g@.code.len() == last.code.len(),
            closure_extension(start,g@),
            forall |o:goto_lowering::SiteOrigin| #[trigger] added_origin(start,last,o) <==> child_origins(layout@,o),
            layout@==blocks.push(tail@), blocks.len()==branches@.len(),
            layout_block(*fallback,tail@) && child_at(tail@,start.code.len() as int,last.code.len() as int),
            forall |j:int| 0<=j<blocks.len() ==> layout_block(branches@[j].1,#[trigger] blocks[j])
                && child_at(blocks[j],start.code.len() as int,last.code.len() as int),
            forall |j: int| 0 <= j < ends@.len() ==> #[trigger] ends@[j] < last.code.len(),
            forall |k: int| 0 <= k < last.code.len() && !opened(ends@, k) ==> #[trigger] g@.code[k] == last.code[k],
            forall |j: int| 0 <= j < i ==> tag(g@.code[#[trigger] ends@[j] as int]) == 56
                && ends@[j] + 1 + delta(g@.code[ends@[j] as int]) == last.code.len(),
        decreases ends.len() - i,
    ))]
    while i < ends.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before=g@; }
        g.patch(ends[i])?;
        #[cfg(verus_keep_ghost)]
        proof! { patched_closures(start,before,g@,ends@[i as int] as int); }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        last_branch(start,tested,last,g@,branches@,*fallback,ends@);
        label_stack_kept(initial,before_tail,stack@);
        goto_lowering::keep_frontiers(initial,before_tail,stack@);
        same_origin_delta(start,last,g@);
        goto_lowering::retain_jump_ownership(start,last,g@);
        assert forall |j:int| 0<=j<layout@.len() implies pending_parks(#[trigger] layout@[j],g@.code) by {
            let child=layout@[j];
            assert forall |k:int| child.left<=k<child.right implies #[trigger] g@.code[k]==last.code[k] by {
                assert(!opened(ends@,k));
            }
            pending_parks_slice(child,last.code,g@.code);
        }
    }
    Ok(())
}
