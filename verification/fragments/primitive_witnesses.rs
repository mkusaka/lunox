//! Ordinary source examples for primitive lowering.
use super::*;

verus! {
fn integer_folds(Ghost(g): Ghost<Scope>, Ghost(x): Ghost<Ctx>, Ghost(s): Ghost<Store>) {
    let negated = Expr::Unary("-", Box::new(Expr::Int(2)));
    let added = Expr::Binary("+", Box::new(Expr::Int(2)), Box::new(Expr::Int(3)), None);
    proof {
        words();
        reveal_with_fuel(eval, 3);
        reveal(combine);
        assert(folding::numeric_binary(6, Value::Int(2), Value::Int(3)) == Some(Value::Int(5))) by {
            lowering::binary_integer(6, 2, 3);
        }
        assert(binary_effect(x, "+"@, Value::Int(2), Value::Int(3), s) == Some((Value::Int(5), s)));
        assert(eval(negated, g, x, s) == Some((Value::Int(-2i64), s)));
        assert(eval(added, g, x, s) == Some((Value::Int(5), s)));
    }
    let _ = folded_number(&negated);
    let _ = folded_number(&added);
}
}
