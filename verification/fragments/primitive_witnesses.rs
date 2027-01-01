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

fn boolean_raw_key(Ghost(x): Ghost<Ctx>) {
    let name = "t".to_string();
    let name_ref = Expr::Var("t".to_string());
    let ghost receiver = name_ref;
    let index = Expr::Index(Box::new(name_ref), Box::new(Expr::Bool(true)));
    let ghost g = Scope { locals: seq![(name, 0usize)], vararg: None, fixed: 0,
        flags: 0, table_slot: None };
    let ghost at = Address { table: 1, key: Value::Bool(true) };
    let ghost s = Store { locals: seq![Value::Table(1)], outside: Seq::empty(),
        log: seq![Entry::Write { at, value: Value::Int(7) }], id: 2 };
    proof {
        assert(variable("t"@, g.locals, x, s) == Some(Ref::Slot(0)));
        assert(place_of(receiver, g, x, s) == Some((Ref::Slot(0), s)));
        assert(eval(receiver, g, x, s) == Some((Value::Table(1), s)));
        assert(!hidden(receiver, g));
        assert(!pending(receiver, Expr::Bool(true), g, x));
        assert(place_of(index, g, x, s) == Some((Ref::Field(at), s))) by {
            reveal(place_of);
        };
        assert(field(Value::Table(1), Value::Bool(true)) == Some(Ref::Field(at)));
        assert(raw(s.log, at) == Value::Int(7)) by {
            super::super::super::last_write(Seq::empty(), s.log.last(), at);
            assert(Seq::<Entry>::empty().push(s.log.last()) =~= s.log);
        }
        assert(!needs_field(Request::Index, at, store_heap(s)));
        assert(read_ref(x, Ref::Field(at), s) == Some((Value::Int(7), s)));
        assert(eval(index, g, x, s) == Some((Value::Int(7), s)));
    }
}
}
