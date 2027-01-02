//! Refinement of the shared fold walk; native numeric calls are symbolic.
use super::*;
use super::float_literals::{may_fold_float,foldable_float};

#[path = "../../src/kernels/folding.rs"]
mod kernels;

verus! {
// The parser and emitter call this same fold walk, with the two native
// adapters pinned by check_proof_bodies.py. Only those leaves are abstract.
pub(super) fn folded_number(expr: &Expr) -> (out: Option<Constant>)
    ensures number_option(out)==unfolded_number(*expr),
        out.is_some() ==> folds_to(*expr,out.unwrap()) && !(bare(*expr) is Var)
            && !(bare(*expr) is Call || bare(*expr) is Method || bare(*expr) is Index || bare(*expr) is Vararg),
{
    let out=kernels::fold_number(expr, &fold_native_unary, &fold_native_binary);
    proof! { if out.is_some() { unfolded_not_lookup(*expr); } }
    out
}

// Numbers premise: abstract just the native calls in src/compiler.rs.
#[verifier::external]
fn fold_native_unary(_: &'static str, _: Constant) -> Option<Constant> { unimplemented!() }

#[verifier::external]
fn fold_native_binary(_: &'static str, _: Constant, _: Constant) -> Option<Constant> { unimplemented!() }

assume_specification[fold_native_unary](op: &'static str, v: Constant) -> (out: Option<Constant>)
    ensures v is Float ==> number_option(out)==numeric_unary(op@,number_constant(v));

assume_specification[fold_native_binary](op: &'static str, l: Constant, r: Constant) -> (out: Option<Constant>)
    ensures (l is Int || l is Float) && (r is Int || r is Float) && event(op@).is_some()
        ==> number_option(out)==numeric_binary(event(op@).unwrap(),number_constant(l),number_constant(r));

// The numbers premise fixes these two replies for the original typed
// inputs. No identity such as commutativity of the opaque part is assumed.
pub(crate) uninterp spec fn binary64_negation(v:Value) -> Option<Value>;
pub(crate) open spec fn numeric_unary_reply(op:Seq<char>, v:Value) -> Option<Value> {
    if op=="~"@ {
        match bind::table_key(v) { Some(Value::Int(i)) => Some(Value::Int(!i)), _ => None }
    } else if op=="-"@ { binary64_negation(v) }
    else { None }
}
pub(crate) uninterp spec fn numeric_binary_reply(event:usize, l:Value, r:Value) -> Option<Value>;

pub(crate) open spec fn model_number(v:Value) -> bool { v is Int || v is FloatBits || v is FloatImmediate }

pub(crate) open spec fn number_constant(k:Constant) -> Value {
    match k {
        Constant::Int(i) => Value::Int(i),
        Constant::Float(f) => float_result(f.to_bits_spec()),
        _ => Value::Nil,
    }
}

pub(crate) open spec fn numeric_unary(op:Seq<char>, v:Value) -> Option<Value> {
    if !model_number(v) || (op!="-"@ && op!="~"@) { None }
    else if let Value::Int(i)=v {
        Some(Value::Int(if op=="-"@ { 0i64.wrapping_sub(i) } else { !i }))
    } else {
        match numeric_unary_reply(op,v) { Some(r) if model_number(r) => Some(r), _ => None }
    }
}

pub(crate) open spec fn as_exact_integer(v:Value) -> Option<Value> {
    if model_number(v) {
        match bind::table_key(v) { Some(Value::Int(n)) => Some(Value::Int(n)), _ => None }
    } else { None }
}

pub(crate) open spec fn arithmetic_inputs(e:usize,l:Value,r:Value) -> bool {
    if 13<=e<=17 { as_exact_integer(l).is_some() && as_exact_integer(r).is_some() }
    else { 6<=e<=12 && model_number(l) && model_number(r) }
}

pub(crate) open spec fn negative_zero(v:Value) -> bool { v==Value::FloatBits(0x8000_0000_0000_0000u64) }

pub(crate) open spec fn nan_value(v:Value) -> bool {
    v is FloatBits && (v->FloatBits_0 & 0x7fff_ffff_ffff_ffffu64)>0x7ff0_0000_0000_0000u64
}

pub(crate) open spec fn numeral_rank(v:Value) -> int {
    match v {
        Value::Int(i) => i as int,
        Value::FloatImmediate(i) => 0x1_0000_0000_0000_0000int+(i as int),
        Value::FloatBits(b) => 0x2_0000_0000_0000_0000int+(b as int),
        _ => 0,
    }
}

// The binary64 adapter preserves addition/multiplication under exchange
// with at most one NaN. Keep the order when both operands are NaNs.
pub(crate) open spec fn binary64_result(e:usize,l:Value,r:Value) -> Option<Value> {
    if (e==6 || e==8) && !(nan_value(l) && nan_value(r)) && numeral_rank(l)<numeral_rank(r) {
        numeric_binary_reply(e,r,l)
    } else { numeric_binary_reply(e,l,r) }
}

pub(crate) open spec fn numeric_binary(e:usize, l:Value, r:Value) -> Option<Value> {
    if !arithmetic_inputs(e,l,r) { None }
    else if 13<=e<=17 {
        Some(lowering::binary(e,as_exact_integer(l).unwrap(),as_exact_integer(r).unwrap()))
    }
    else if l is Int && r is Int && e!=10 && e!=11 {
        if (e==9 || e==12) && r->Int_0==0 { None }
        else { Some(lowering::binary(e,l,r)) }
    } else if e==7 && r is Int && -127<=r->Int_0<=127 {
        if negative_zero(l) && r->Int_0==0 { Some(l) }
        else {
            match binary64_result(6,l,Value::Int((-r->Int_0) as i64)) {
                Some(v) if model_number(v) => Some(v), _ => None,
            }
        }
    } else {
        match binary64_result(e,l,r) { Some(v) if model_number(v) => Some(v), _ => None }
    }
}

pub(super) proof fn numeric_commutes(e:usize,a:Value,b:Value)
    requires (e==6 || e==8) && !(nan_value(a) && nan_value(b)) || 13<=e<=15,
    ensures numeric_binary(e,a,b)==numeric_binary(e,b,a),
{
    if e==6 || e==8 {
        if a is Int && b is Int { lowering::commute(e,a->Int_0,b->Int_0); }
        else if model_number(a) && model_number(b) && numeral_rank(a)==numeral_rank(b) {
            assert(a==b);
        }
    } else if arithmetic_inputs(e,a,b) {
        lowering::commute(e,as_exact_integer(a).unwrap()->Int_0,as_exact_integer(b).unwrap()->Int_0);
    }
}

pub(super) proof fn numeric_shift_negation(a:Value,k:i64)
    requires -127<=k<=127,
    ensures numeric_binary(16,a,Value::Int(k))==numeric_binary(17,a,Value::Int((-k) as i64)),
{
    if let Some(i)=as_exact_integer(a) {
        assert(i is Int);
        lowering::binary_integer(16,i->Int_0,k);
        lowering::binary_integer(17,i->Int_0,(-k) as i64);
        assert(0i64.wrapping_sub((-k) as i64)==k) by(bit_vector) requires -127<=k<=127;
    }
}

pub(crate) open spec fn number_option(k:Option<Constant>) -> Option<Value> {
    match k { Some(n) => Some(number_constant(n)), None => None }
}

pub(super) open spec fn zero_number(v:Value) -> bool {
    v==Value::Int(0) || v==Value::FloatImmediate(0) || v==Value::FloatBits(1u64<<63)
}

pub(super) open spec fn keep_number(out:Option<Value>) -> Option<Value> {
    match out {
        Some(Value::Int(i)) => Some(Value::Int(i)),
        Some(Value::FloatImmediate(i)) if i!=0 => Some(Value::FloatImmediate(i)),
        Some(Value::FloatBits(b)) if may_fold_float(b) => Some(Value::FloatBits(b)),
        _ => None,
    }
}

proof fn float_foldability(bits:u64)
    ensures
        keep_number(Some(float_result(bits))).is_some()==may_fold_float(bits),
        zero_number(float_result(bits))==(bits<<1u64==0),
{
    super::float_literals::immediate_zero(bits);
    if bits==1u64<<63 {
        super::float_literals::foldable_magnitude(bits);
    }
    assert((bits<<1u64==0)==(bits==0 || bits==1u64<<63)) by(bit_vector);
}

pub(super) proof fn folding_predicates(k:Constant)
    ensures
        keep_number(Some(number_constant(k))).is_some()==match k {
            Constant::Int(_) => true, Constant::Float(f) => may_fold_float(f.to_bits_spec()), _ => false,
        },
        zero_number(number_constant(k))==match k {
            Constant::Int(i) => i==0, Constant::Float(f) => f.to_bits_spec()<<1u64==0, _ => false,
        },
{
    if let Constant::Float(f)=k { float_foldability(f.to_bits_spec()); }
}

pub(super) open spec fn literal_binary(e:usize,l:Value,r:Value) -> Option<Value> {
    if (e==9 || e==11 || e==12) && zero_number(r) { None }
    else { keep_number(numeric_binary(e,l,r)) }
}

pub(super) open spec fn unfolded_binary(op:Seq<char>, l:Constant, r:Constant) -> Option<Value> {
    match event(op) { Some(e) => literal_binary(e,number_constant(l),number_constant(r)), None => None }
}

pub(crate) closed spec fn unfolded_number(e:Expr) -> Option<Value>
    decreases e, 1int,
{
    match e {
        Expr::Int(i) => Some(Value::Int(i)),
        Expr::Float(f) => Some(float_result(f.to_bits_spec())),
        Expr::Paren(v) => unfolded_number(*v),
        Expr::Unary(op,v) => match unfolded_number(*v) {
            Some(v) => keep_number(numeric_unary(op@,v)),
            None => None,
        },
        Expr::Binary(op,l,r,_) => match (event(op@),unfolded_number(*l),unfolded_number(*r)) {
            (Some(e),Some(a),Some(b)) => literal_binary(e,a,b),
            _ => None,
        },
        Expr::Chain(first,steps) => match unfolded_number(*first) {
            Some(k) => unfolded_chain(k,steps@),
            None => None,
        },
        _ => None,
    }
}

pub(super) proof fn folded_binary_has_event(e:Expr)
    requires e is Binary, unfolded_number(e).is_some(),
    ensures event(e->Binary_0@).is_some(),
{}

pub(super) proof fn folded_chain_has_last_event(e:Expr)
    requires e is Chain, e->Chain_1@.len()>0, unfolded_number(e).is_some(),
    ensures event(e->Chain_1@.last().0@).is_some(),
{
    reveal_with_fuel(unfolded_number,1);
    reveal_with_fuel(unfolded_chain,2);
    let values=e->Chain_1@;
    assert(unfolded_number(*e->Chain_0).is_some());
    assert(unfolded_chain(unfolded_number(*e->Chain_0).unwrap(),values).is_some());
}

pub(super) proof fn folded_is_number(e:Expr)
    ensures unfolded_number(e).is_some() ==> model_number(unfolded_number(e).unwrap()),
    decreases e,
{
    match e {
        Expr::Paren(inner)=>folded_is_number(*inner),
        Expr::Chain(first,steps) => {
            let first_value=unfolded_number(*first).unwrap();
            if unfolded_number(e).is_some() {
                assert(unfolded_number(*first).is_some());
                if steps@.len()==0 { folded_is_number(*first); }
                else {
                    reveal_with_fuel(unfolded_chain,1);
                    assert(unfolded_chain(first_value,steps@)==unfolded_number(e));
                }
            }
        },
        _=>{},
    }
}

pub(super) proof fn variable_does_not_fold(e:Expr)
    requires bare(e) is Var,
    ensures unfolded_number(e).is_none(),
    decreases e,
{
    if let Expr::Paren(inner)=e { variable_does_not_fold(*inner); }
}

pub(super) proof fn constructor_does_not_fold(e:Expr)
    requires bare(e) is Table,
    ensures unfolded_number(e).is_none(),
    decreases e,
{
    if let Expr::Paren(inner)=e { constructor_does_not_fold(*inner); }
}

proof fn computed_zero_is_not_a_foldable_literal()
    requires numeric_binary_reply(7,Value::FloatImmediate(1),Value::FloatImmediate(1))
        ==Some(Value::FloatImmediate(0)),
    ensures literal_binary(7,Value::FloatImmediate(1),Value::FloatImmediate(1)).is_none(),
{}

pub(super) proof fn unfolded_children(e:Expr)
    requires unfolded_number(e).is_some(),
    ensures match e {
        Expr::Paren(v)=>unfolded_number(*v).is_some(),
        Expr::Unary(op,v)=>unfolded_number(*v).is_some() && numeric_unary(op@,unfolded_number(*v).unwrap()).is_some(),
        Expr::Binary(op,l,r,_)=> {
            let ev=event(op@).unwrap();
            let a=unfolded_number(*l).unwrap();
            let b=unfolded_number(*r).unwrap();
            &&& event(op@).is_some() && unfolded_number(*l).is_some() && unfolded_number(*r).is_some()
            &&& arithmetic_inputs(ev,a,b) && !((ev==9 || ev==12) && b==Value::Int(0))
        },
        _=>true,
    },
{}

pub(super) proof fn unfolded_not_lookup(e:Expr)
    requires unfolded_number(e).is_some(),
    ensures !(bare(e) is Call || bare(e) is Method || bare(e) is Index || bare(e) is Var || bare(e) is Vararg),
    decreases e,
{
    if let Expr::Paren(inner)=e { unfolded_not_lookup(*inner); }
}

pub(super) proof fn unfolded_atom(e:Expr)
    ensures match e {
        Expr::Int(i)=>unfolded_number(e)==Some(Value::Int(i)),
        Expr::Float(f)=>unfolded_number(e)==Some(float_result(f.to_bits_spec())),
        Expr::Paren(inner)=>unfolded_number(e)==unfolded_number(*inner),
        Expr::Call(..)|Expr::Table(..)=>unfolded_number(e).is_none(),
        _=>true,
    },
{}

pub(super) closed spec fn unfolded_chain(first:Value, steps:Seq<(&'static str,Expr)>) -> Option<Value>
    decreases steps, 2int,
{
    if steps.len()==0 { Some(first) } else {
        let (op,e)=steps.last();
        match (event(op@),unfolded_chain(first,steps.drop_last()),unfolded_number(e)) {
            (Some(e),Some(a),Some(b)) => literal_binary(e,a,b),
            _ => None,
        }
    }
}

pub(super) proof fn unfolded_chain_next(first:Value, steps:Seq<(&'static str,Expr)>, i:int, a:Value, e:usize, b:Value)
    requires 0<=i<steps.len(), unfolded_chain(first,steps.take(i))==Some(a),
        unfolded_number(steps[i].1)==Some(b), event(steps[i].0@)==Some(e),
    ensures unfolded_chain(first,steps.take(i+1))==literal_binary(e,a,b),
{
    assert(steps.take(i+1).drop_last() =~= steps.take(i));
    assert(steps.take(i+1).last()==steps[i]);
}

pub(super) proof fn unfolded_chain_prefix(first:Value, steps:Seq<(&'static str,Expr)>, n:int)
    requires unfolded_chain(first,steps).is_some(), 0<=n<=steps.len(),
    ensures unfolded_chain(first,steps.take(n)).is_some(),
    decreases steps.len(),
{
    if n==steps.len() {
        assert(steps.take(n) =~= steps);
    } else {
        unfolded_chain_prefix(first,steps.drop_last(),n);
        assert(steps.take(n) =~= steps.drop_last().take(n));
    }
}

proof fn keep_number_is_not_nan(v:Option<Value>)
    requires v.is_some(), keep_number(v)==v,
    ensures !nan_value(v.unwrap()),
{
    if let Value::FloatBits(bits)=v.unwrap() { super::float_literals::foldable_magnitude(bits); }
}

pub(super) proof fn folded_literal_not_nan(e:Expr,g:Scope,x:Ctx,s:Store,n:Value)
    requires unfolded_number(e)==Some(n), eval(e,g,x,s).is_some(),
    ensures !nan_value(n),
    decreases e,
{
    match e {
        Expr::Paren(inner) => folded_literal_not_nan(*inner,g,x,s,n),
        Expr::Unary(op,inner) => {
            let v=numeric_unary(op@,unfolded_number(*inner).unwrap());
            assert(keep_number(v)==Some(n) && v==Some(n));
            keep_number_is_not_nan(v);
        },
        Expr::Binary(op,l,r,_) => {
            let v=numeric_binary(event(op@).unwrap(),unfolded_number(*l).unwrap(),unfolded_number(*r).unwrap());
            assert(keep_number(v)==Some(n) && v==Some(n));
            keep_number_is_not_nan(v);
        },
        Expr::Chain(first,steps) => {
            reveal_with_fuel(unfolded_number,2);
            let v=unfolded_number(*first).unwrap();
            assert(unfolded_number(*first)==Some(v) && unfolded_chain(v,steps@)==Some(n));
            if steps@.len()==0 {
                assert(v==n);
                folded_literal_not_nan(*first,g,x,s,n);
            } else {
                let a=unfolded_chain(v,steps@.drop_last()).unwrap();
                let (op,r)=steps@.last();
                let v=numeric_binary(event(op@).unwrap(),a,unfolded_number(r).unwrap());
                assert(keep_number(v)==Some(n) && v==Some(n));
                keep_number_is_not_nan(v);
            }
        },
        _ => {},
    }
}

pub(super) proof fn unfolded_refines(e:Expr,k:Constant)
    requires unfolded_number(e)==Some(number_constant(k)), k is Int || k is Float,
    ensures folds_to(e,k), !(bare(e) is Var),
    decreases e,
{
    if let Expr::Paren(inner)=e {
        unfolded_refines(*inner,k);
    }
    assert forall |g:Scope,x:Ctx,s:Store| (#[trigger] eval(e,g,x,s)).is_some()
        implies eval(e,g,x,s)==Some((number_constant(k),s)) by {
        unfolded_agrees(e,g,x,s,number_constant(k));
    }
}

pub(in crate::bindings::interleave::expression) proof fn numeral_operand(e:Expr,g:Scope)
    requires unfolded_number(e).is_some(),
    ensures operand_slot(e,g).is_none(),
    decreases e,
{
    words();
    reveal(operand_slot);
    reveal_with_fuel(operand_syntax,2);
    reveal_with_fuel(operand_leaf_syntax,2);
    match e {
        Expr::Paren(inner) => { numeral_operand(*inner,g); assert(operand_slot(e,g)==operand_slot(*inner,g)); },
        Expr::Chain(first,steps) if steps@.len()>0 => {
            let (op,_)=steps@.last();
            let a=unfolded_number(*first).unwrap();
            assert(unfolded_chain(a,steps@).is_some());
            reveal_with_fuel(unfolded_chain,1);
            assert(op==steps@[steps@.len()-1].0);
            assert(event(op@).is_some() && !logical(op@));
            assert(!operand_prefix(e,steps@.len()));
            assert(operand_syntax(e).name.is_none());
        },
        Expr::Binary(op,_,_,_) => {
            assert(event(op@).is_some() && !logical(op@));
            assert(operand_syntax(e).name.is_none());
        },
        _ => { assert(operand_syntax(e).name.is_none()); },
    }
}

pub(in crate::bindings::interleave::expression) proof fn unfolded_agrees(e:Expr,g:Scope,x:Ctx,s:Store,k:Value)
    requires unfolded_number(e)==Some(k), eval(e,g,x,s).is_some(),
    ensures eval(e,g,x,s)==Some((k,s)),
    decreases e, 1int,
{
    match e {
        Expr::Paren(inner) => unfolded_agrees(*inner,g,x,s,k),
        Expr::Unary(op,inner) => {
            let a=unfolded_number(*inner).unwrap();
            unfolded_agrees(*inner,g,x,s,a);
            assert(eval(e,g,x,s)==unary_action(op@)(x,a,s)) by {};
            assert(unary_action(op@)(x,a,s)==Some((k,s)));
        },
        Expr::Binary(op,l,r,_) => {
            let a=unfolded_number(*l).unwrap();
            let b=unfolded_number(*r).unwrap();
            assert(event(op@).is_some() && !logical(op@) && op@!=".."@);
            unfolded_agrees(*l,g,x,s,a);
            numeral_operand(*l,g);
            assert(eval(e,g,x,s)==combine_operand(op@,*l,a,*r,g,x,s));
            assert(eval(*r,g,x,s).is_some());
            assert(eval(e,g,x,s)==combine(op@,a,*r,g,x,s)) by { reveal(combine); };
            unfolded_agrees(*r,g,x,s,b);
            fold_combines(op@,a,b,*r,g,x,s,k);
        },
        Expr::Chain(first,steps) => {
            let a=unfolded_number(*first).unwrap();
            unfolded_agrees(*first,g,x,s,a);
            unfolded_steps_agree(steps@,a,g,x,s,k);
        },
        _ => {},
    }
}

proof fn fold_combines(op:Seq<char>,a:Value,b:Value,rhs:Expr,g:Scope,x:Ctx,s:Store,k:Value)
    requires event(op).is_some(), literal_binary(event(op).unwrap(),a,b)==Some(k),
        unfolded_number(rhs)==Some(b), eval(rhs,g,x,s)==Some((b,s)),
    ensures combine(op,a,rhs,g,x,s)==Some((k,s)),
{
    let i=source_arithmetic::subtraction_literal(op,Some(b));
    assert(model_number(a) && model_number(b));
    if i.is_some() {
        words();
        assert(event(op)==Some(7usize) && b==Value::Int(i.unwrap()));
        if let Value::Int(n)=a {
            source_arithmetic::integer_selection(op,None,Some(source_arithmetic::LiteralNumber::Integer(i.unwrap())),n,b->Int_0);
        } else if negative_zero(a) && b==Value::Int(0) {
            assert(numeric_binary(7,a,b)==Some(a));
            let bits=0x8000_0000_0000_0000u64;
            super::float_literals::foldable_magnitude(bits);
            assert(bits & 0x7fff_ffff_ffff_ffffu64==0) by(bit_vector)
                requires bits==0x8000_0000_0000_0000u64;
            assert(!may_fold_float(bits));
            assert(keep_number(Some(a)).is_none());
            assert(false);
        }
    }
    assert(combine(op,a,rhs,g,x,s)==source_binary_effect(x,op,a,b,s,i)) by { reveal(combine); };
}

proof fn unfolded_steps_agree(steps:Seq<(&'static str,Expr)>, a:Value,g:Scope,x:Ctx,s:Store,k:Value)
    requires unfolded_chain(a,steps)==Some(k), apply(steps,a,g,x,s).is_some(),
    ensures apply(steps,a,g,x,s)==Some((k,s)),
    decreases steps, 2int,
{
    if steps.len()!=0 {
        let op=steps.last().0@;
        let e=steps.last().1;
        let l=unfolded_chain(a,steps.drop_last()).unwrap();
        let r=unfolded_number(e).unwrap();
        unfolded_steps_agree(steps.drop_last(),a,g,x,s,l);
        assert(event(op).is_some() && !logical(op) && op!=".."@);
        assert(apply(steps,a,g,x,s)==combine(op,l,e,g,x,s)) by {};
        assert(eval(e,g,x,s).is_some()) by { reveal(combine); };
        unfolded_agrees(e,g,x,s,r);
        fold_combines(op,l,r,e,g,x,s,k);
    }
}

pub(crate) open spec fn integer_event(op:Seq<char>) -> bool {
    match event(op) { Some(e) => e!=10 && e!=11, None => false }
}

pub(crate) closed spec fn integral_tree(e:Expr) -> bool
    decreases e,
{
    match e {
        Expr::Int(_) => true,
        Expr::Paren(inner) => integral_tree(*inner),
        Expr::Unary(op,inner) => (op@=="-"@ || op@=="~"@) && integral_tree(*inner),
        Expr::Binary(op,l,r,_) => integer_event(op@) && integral_tree(*l) && integral_tree(*r),
        Expr::Chain(first,steps) => integral_tree(*first) && forall |i:int| 0<=i<steps.len() ==> ({
            let step=#[trigger] steps@[i];
            decreases_to!(e => step.1) && integer_event(step.0@) && integral_tree(step.1)
        }),
        _ => false,
    }
}

pub(crate) closed spec fn integer_evaluates(e:Expr,n:i64) -> bool {
    forall |g:Scope,x:Ctx,s:Store| #[trigger] eval(e,g,x,s)==Some((Value::Int(n),s))
}

pub(crate) closed spec fn integer_chain(e:Expr,i:int,n:i64) -> bool {
    forall |g:Scope,x:Ctx,s:Store| #[trigger] chained(*e->Chain_0,e->Chain_1@.take(i),g,x,s)==Some((Value::Int(n),s))
}

pub(super) proof fn folded_integer(e:Expr,i:i64)
    requires e==Expr::Int(i),
    ensures integer_evaluates(e,i),
{
}

pub(super) proof fn folded_paren(e:Expr,v:Constant)
    requires e is Paren, integral_tree(e) ==> v is Int && integer_evaluates(*e->Paren_0,v->Int_0),
    ensures integral_tree(e) ==> v is Int && integer_evaluates(e,v->Int_0),
{
    if integral_tree(e) {
        assert forall |g:Scope,x:Ctx,s:Store| #[trigger] eval(e,g,x,s)==Some((Value::Int(v->Int_0),s)) by {
            assert(eval(e,g,x,s)==eval(*e->Paren_0,g,x,s));
        }
    }
}

pub(super) proof fn folded_unary(e:Expr,i:i64,n:i64)
    requires e is Unary, e->Unary_0@=="-"@ || e->Unary_0@=="~"@,
        n==if e->Unary_0@=="-"@ { 0i64.wrapping_sub(i) } else { !i },
        integral_tree(e) ==> integer_evaluates(*e->Unary_1,i),
    ensures integral_tree(e) ==> integer_evaluates(e,n),
{
    words();
    if integral_tree(e) {
        assert forall |g:Scope,x:Ctx,s:Store| #[trigger] eval(e,g,x,s)==Some((Value::Int(n),s)) by {
            assert(eval(*e->Unary_1,g,x,s)==Some((Value::Int(i),s)));
        }
    }
}

proof fn integer_combine(op:Seq<char>,l:i64,r:i64,v:Value,rhs:Expr,g:Scope,x:Ctx,s:Store)
    requires event(op).is_some(), !logical(op), operate(op,Value::Int(l),Value::Int(r))==Some(v),
        unfolded_number(rhs)==Some(Value::Int(r)), eval(rhs,g,x,s)==Some((Value::Int(r),s)),
    ensures combine(op,Value::Int(l),rhs,g,x,s)==Some((v,s)),
{
    let i=source_arithmetic::subtraction_literal(op,Some(Value::Int(r)));
    if i.is_some() {
        source_arithmetic::integer_selection(op,None,Some(source_arithmetic::LiteralNumber::Integer(r)),l,r);
    }
    assert(combine(op,Value::Int(l),rhs,g,x,s)==source_binary_effect(x,op,Value::Int(l),Value::Int(r),s,i)) by {
        reveal(combine);
    };
}

pub(super) proof fn folded_binary(e:Expr,a:Constant,b:Constant,r:Constant)
    requires e is Binary,
        integral_tree(e) ==> a is Int && b is Int && r is Int
            && integer_evaluates(*e->Binary_1,a->Int_0) && integer_evaluates(*e->Binary_2,b->Int_0)
            && unfolded_number(*e->Binary_2)==Some(Value::Int(b->Int_0))
            && operate(e->Binary_0@,Value::Int(a->Int_0),Value::Int(b->Int_0))==Some(Value::Int(r->Int_0)),
    ensures integral_tree(e) ==> r is Int && integer_evaluates(e,r->Int_0),
{
    words();
    if integral_tree(e) {
        let op=e->Binary_0@;
        assert(event(op).is_some() && op!=".."@ && !logical(op));
        assert forall |g:Scope,x:Ctx,s:Store| #[trigger] eval(e,g,x,s)==Some((Value::Int(r->Int_0),s)) by {
            assert(eval(*e->Binary_1,g,x,s)==Some((Value::Int(a->Int_0),s)));
            assert(eval(*e->Binary_2,g,x,s)==Some((Value::Int(b->Int_0),s)));
            let (l,rhs)=(*e->Binary_1,*e->Binary_2);
            let v=Value::Int(a->Int_0);
            operand_syntax_agrees(l,g,x,s,v,s);
            assert(operand_read(l,g,s,v)==v);
            integer_combine(op,a->Int_0,b->Int_0,Value::Int(r->Int_0),rhs,g,x,s);
            assert(eval(e,g,x,s)==combine_operand(op,l,v,rhs,g,x,s));
            assert(combine_operand(op,l,v,rhs,g,x,s)==combine(op,v,rhs,g,x,s)) by { reveal(combine_operand); reveal(combine); }
        }
    }
}

pub(super) proof fn chain_subexpression(e:Expr,i:int)
    requires e is Chain, 0<=i<e->Chain_1.len(),
    ensures decreases_to!(e => e->Chain_1@[i].1), integral_tree(e) ==> integral_tree(e->Chain_1@[i].1)
        && integer_event(e->Chain_1@[i].0@),
{
    step_smaller(e,i);
}

pub(super) proof fn folded_chain_start(e:Expr,k:Constant)
    requires e is Chain, integral_tree(e) ==> k is Int && integer_evaluates(*e->Chain_0,k->Int_0),
    ensures integral_tree(e) ==> k is Int && integer_chain(e,0,k->Int_0),
{
    if integral_tree(e) {
        assert forall |g:Scope,x:Ctx,s:Store| #[trigger] chained(*e->Chain_0,e->Chain_1@.take(0),g,x,s)
            ==Some((Value::Int(k->Int_0),s)) by {
            assert(eval(*e->Chain_0,g,x,s)==Some((Value::Int(k->Int_0),s)));
        }
    }
}

pub(super) proof fn folded_chain_step(e:Expr,i:int,a:Constant,b:Constant,r:Constant)
    requires e is Chain, 0<=i<e->Chain_1.len(),
        integral_tree(e) ==> a is Int && b is Int && r is Int && integer_chain(e,i,a->Int_0)
            && integer_evaluates(e->Chain_1@[i].1,b->Int_0)
            && unfolded_number(e->Chain_1@[i].1)==Some(Value::Int(b->Int_0))
            && operate(e->Chain_1@[i].0@,Value::Int(a->Int_0),Value::Int(b->Int_0))==Some(Value::Int(r->Int_0)),
    ensures integral_tree(e) ==> r is Int && integer_chain(e,i+1,r->Int_0),
{
    words();
    if integral_tree(e) {
        let steps=e->Chain_1@;
        let first=*e->Chain_0;
        let op=steps[i].0@;
        assert(event(op).is_some() && op!=".."@ && !logical(op));
        assert(steps.take(i+1) =~= steps.take(i).push(steps[i]));
        assert(steps.take(i+1).drop_last() =~= steps.take(i));
        assert(steps.take(i+1).last()==steps[i]);
        assert forall |g:Scope,x:Ctx,s:Store| #[trigger] chained(first,steps.take(i+1),g,x,s)
            ==Some((Value::Int(r->Int_0),s)) by {
            assert(chained(first,steps.take(i),g,x,s)==Some((Value::Int(a->Int_0),s)));
            assert(eval(steps[i].1,g,x,s)==Some((Value::Int(b->Int_0),s)));
            integer_combine(op,a->Int_0,b->Int_0,Value::Int(r->Int_0),steps[i].1,g,x,s);
            let (v,t)=eval(first,g,x,s).unwrap();
            assert(apply(steps.take(i),v,g,x,t)==Some((Value::Int(a->Int_0),s)));
            assert(apply(steps.take(i+1),v,g,x,t)==combine(op,Value::Int(a->Int_0),steps[i].1,g,x,s));
        }
    }
}

pub(super) proof fn folded_chain_end(e:Expr,k:Constant)
    requires e is Chain, integral_tree(e) ==> k is Int && integer_chain(e,e->Chain_1.len() as int,k->Int_0),
    ensures integral_tree(e) ==> k is Int && integer_evaluates(e,k->Int_0),
{
    assert(e->Chain_1@.take(e->Chain_1.len() as int) =~= e->Chain_1@);
    if integral_tree(e) {
        assert forall |g:Scope,x:Ctx,s:Store| #[trigger] eval(e,g,x,s)==Some((Value::Int(k->Int_0),s)) by {
            assert(eval(e,g,x,s)==chained(*e->Chain_0,e->Chain_1@,g,x,s));
        }
    }
}
}
