//! Constant folding. Operations that need floating-point evaluation use
//! the same native primitives as the interpreter.
#[cfg(not(verus_keep_ghost))]
use super::float::foldable_float;
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::{
    chunk::Constant,
    compiler::{Expr, fold_native_binary, fold_native_unary},
    kernels::expression::arithmetic,
};

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Expr {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out.is_some() ==> folds_to(*self,out.unwrap()) && !(bare(*self) is Var)
            && unfolded_number(*self)==Some(number_constant(out.unwrap())),
    ))]
    pub(crate) fn numeric_constant(&self) -> Option<Constant> {
        fold_number(self, &fold_native_unary, &fold_native_binary)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_some() ==> folds_to(*expr,out.unwrap()) && !(bare(*expr) is Var)
        && unfolded_number(*expr)==Some(number_constant(out.unwrap())),
))]
pub(crate) fn folded_number(expr: &Expr) -> Option<Constant> {
    expr.numeric_constant()
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires 6<=event<=17, event!=10 && event!=11, event==9 || event==12 ==> y!=0,
    ensures Value::Int(out)==lowering::binary(event,Value::Int(x),Value::Int(y)),
))]
fn integer(event: usize, x: i64, y: i64) -> i64 {
    #[cfg(not(verus_keep_ghost))]
    use crate::ops::{fold_floor_pair as nonzero_pair, shift};
    #[cfg(verus_keep_ghost)]
    use crate::{floor::nonzero_pair, shift};
    #[cfg(verus_keep_ghost)]
    proof! { lowering::binary_integer(event,x,y); }
    match event {
        6 => x.wrapping_add(y),
        7 => x.wrapping_sub(y),
        8 => x.wrapping_mul(y),
        9 => nonzero_pair(x, y).1,
        12 => nonzero_pair(x, y).0,
        13 => x & y,
        14 => x | y,
        15 => x ^ y,
        16 => shift(x, y),
        _ => shift(x, 0i64.wrapping_sub(y)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==match k { Constant::Int(_) => Some(k),
        Constant::Float(f) if may_fold_float(f.to_bits_spec()) => Some(k), _ => None },
))]
fn keep(k: Constant) -> Option<Constant> {
    match k {
        Constant::Int(_) => Some(k),
        Constant::Float(f) if foldable_float(f) => Some(k),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires super::event(op@)==Some(event), left is Int || left is Float, right is Int || right is Float,
        forall |op:&'static str,l:Constant,r:Constant| #[trigger] native.requires((op,l,r)),
        forall |op:&'static str,l:Constant,r:Constant,o:Option<Constant>|
            (l is Int || l is Float) && (r is Int || r is Float) && o.is_some()
            && #[trigger] native.ensures((op,l,r),o) ==> Some(number_constant(o.unwrap()))
                ==numeric_binary_reply(super::event(op@).unwrap(),number_constant(l),number_constant(r)),
    ensures out.is_some() ==> ({
        let k=out.unwrap();
        &&& unfolded_binary(op@,left,right)==Some(number_constant(k))
        &&& k is Int || k is Float
        &&& left is Int && right is Int && integer_event(op@) ==> k is Int
            && operate(op@,Value::Int(left->Int_0),Value::Int(right->Int_0))==Some(Value::Int(k->Int_0))
    }),
))]
fn binary(
    op: &'static str,
    event: usize,
    left: Constant,
    right: Constant,
    native: &impl Fn(&'static str, Constant, Constant) -> Option<Constant>,
) -> Option<Constant> {
    if matches!(event, 9 | 11 | 12)
        && match &right {
            Constant::Int(y) => *y == 0,
            Constant::Float(y) => y.to_bits() << 1 == 0,
            _ => false,
        }
    {
        return None;
    }
    match (&left, &right) {
        (Constant::Int(x), Constant::Int(y)) if !matches!(event, 10 | 11) => {
            Some(Constant::Int(integer(event, *x, *y)))
        }
        _ => keep(native(op, left, right)?),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall |op:&'static str,v:Constant| #[trigger] native_unary.requires((op,v)),
        forall |op:&'static str,l:Constant,r:Constant| #[trigger] native_binary.requires((op,l,r)),
        forall |op:&'static str,v:Constant,o:Option<Constant>|
            v is Float && o.is_some() && #[trigger] native_unary.ensures((op,v),o) ==> Some(number_constant(o.unwrap()))
                ==numeric_unary_reply(op@,number_constant(v)),
        forall |op:&'static str,l:Constant,r:Constant,o:Option<Constant>|
            (l is Int || l is Float) && (r is Int || r is Float) && o.is_some()
            && #[trigger] native_binary.ensures((op,l,r),o) ==> Some(number_constant(o.unwrap()))
                ==numeric_binary_reply(super::event(op@).unwrap(),number_constant(l),number_constant(r)),
    ensures out.is_some() ==> ({
        let k=out.unwrap();
        &&& unfolded_number(*expr)==Some(number_constant(k))
        &&& folds_to(*expr,k) && !(bare(*expr) is Var)
        &&& forall |g:Scope,x:Ctx,s:Store| has_native_numbers(x) ==> #[trigger] eval(*expr,g,x,s)==Some((number_constant(k),s))
        &&& k is Int || k is Float
        &&& integral_tree(*expr) ==> k is Int && integer_evaluates(*expr,k->Int_0)
    }),
    decreases expr,
))]
pub(crate) fn fold_number(
    expr: &Expr,
    native_unary: &impl Fn(&'static str, Constant) -> Option<Constant>,
    native_binary: &impl Fn(&'static str, Constant, Constant) -> Option<Constant>,
) -> Option<Constant> {
    let accepted = match expr {
        Expr::Int(i) => {
            #[cfg(verus_keep_ghost)]
            proof! { folded_integer(*expr,*i); }
            Some(Constant::Int(*i))
        }
        Expr::Float(f) => Some(Constant::Float(*f)),
        Expr::Paren(inner) => {
            let number = fold_number(inner, native_unary, native_binary)?;
            #[cfg(verus_keep_ghost)]
            proof! { folded_paren(*expr, number); }
            Some(number)
        }
        Expr::Unary(op, inner) if *op == "-" || *op == "~" => {
            let v = fold_number(inner, native_unary, native_binary)?;
            if let Constant::Int(i) = v {
                let n = if *op == "-" { 0i64.wrapping_sub(i) } else { !i };
                #[cfg(verus_keep_ghost)]
                proof! { folded_unary(*expr, i, n); }
                Some(Constant::Int(n))
            } else {
                keep(native_unary(op, v)?)
            }
        }
        Expr::Binary(op, lhs, rhs, _) => {
            let l = fold_number(lhs, native_unary, native_binary)?;
            let event = arithmetic(op)?;
            let r = fold_number(rhs, native_unary, native_binary)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost a=l; let ghost b=r; }
            let result = binary(op, event, l, r, native_binary)?;
            #[cfg(verus_keep_ghost)]
            proof! { folded_binary(*expr,a,b,result); }
            Some(result)
        }
        Expr::Chain(first, steps) => {
            let mut v = fold_number(first, native_unary, native_binary)?;
            let mut i = 0;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost initial=number_constant(v); }
            #[cfg(verus_keep_ghost)]
            proof! { folded_chain_start(*expr,v); assert(steps@.take(0) =~= Seq::empty()); }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant i<=steps.len(), *expr==Expr::Chain(*first,*steps), v is Int || v is Float,
                    unfolded_number(**first)==Some(initial), unfolded_chain(initial,steps@.take(i as int))==Some(number_constant(v)),
                    forall |op:&'static str,v:Constant| #[trigger] native_unary.requires((op,v)),
                    forall |op:&'static str,l:Constant,r:Constant| #[trigger] native_binary.requires((op,l,r)),
                    forall |op:&'static str,v:Constant,o:Option<Constant>|
                        v is Float && o.is_some() && #[trigger] native_unary.ensures((op,v),o) ==> Some(number_constant(o.unwrap()))
                            ==numeric_unary_reply(op@,number_constant(v)),
                    forall |op:&'static str,l:Constant,r:Constant,o:Option<Constant>|
                        (l is Int || l is Float) && (r is Int || r is Float) && o.is_some()
                        && #[trigger] native_binary.ensures((op,l,r),o) ==> Some(number_constant(o.unwrap()))
                            ==numeric_binary_reply(super::event(op@).unwrap(),number_constant(l),number_constant(r)),
                    integral_tree(*expr) ==> v is Int && integer_chain(*expr,i as int,v->Int_0),
                decreases steps.len()-i,
            ))]
            while i < steps.len() {
                let (op, rhs) = &steps[i];
                let event = arithmetic(op)?;
                #[cfg(verus_keep_ghost)]
                proof! { chain_subexpression(*expr,i as int); }
                let r = fold_number(rhs, native_unary, native_binary)?;
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost a=v; let ghost b=r; }
                v = binary(op, event, v, r, native_binary)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    folded_chain_step(*expr,i as int,a,b,v);
                    unfolded_chain_step(initial,steps@,i as int,a,b,v);
                }
                i += 1;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                folded_chain_end(*expr,v);
                assert(steps@.take(steps.len() as int) =~= steps@);
            }
            Some(v)
        }
        _ => None,
    };
    #[cfg(verus_keep_ghost)]
    proof! { if accepted.is_some() { unfolded_refines(*expr,accepted.unwrap()); } }
    accepted
}
