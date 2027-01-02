//! Syntax-directed numeric choices observed in the Lua 5.5.1 reference.
use super::*;

verus! {
pub(super) enum LiteralNumber { Integer(i64), Binary64(u64) }
pub(super) enum PrimitiveChoice { AsWritten, AddNegation, Reverse }

// This chooses a numeric primitive, not the operation a metamethod sees.
pub(super) open spec fn source_choice(
    op: Seq<char>, left: Option<LiteralNumber>, right: Option<LiteralNumber>,
) -> PrimitiveChoice {
    if op == "-"@ && (right matches Some(LiteralNumber::Integer(k)) && -127 <= k <= 127) {
        PrimitiveChoice::AddNegation
    } else if (op == "+"@ || op == "*"@) && left.is_some() && right.is_none() {
        PrimitiveChoice::Reverse
    } else { PrimitiveChoice::AsWritten }
}

pub(super) open spec fn subtraction_literal(op:Seq<char>, right:Option<Value>) -> Option<i64> {
    match right {
        Some(Value::Int(k)) if source_choice(op,None,Some(LiteralNumber::Integer(k))) is AddNegation => Some(k),
        _ => None,
    }
}

pub(super) open spec fn primitive(op: Seq<char>, a: Value, b: Value) -> Option<Value> {
    match event(op) {
        Some(e) => folding::numeric_binary(e, a, b),
        None => None,
    }
}

pub(super) open spec fn selected_numeric(
    op: Seq<char>, left: Option<LiteralNumber>, right: Option<LiteralNumber>, a: Value, b: Value,
) -> Option<Value> {
    match source_choice(op, left, right) {
        PrimitiveChoice::AsWritten => primitive(op, a, b),
        PrimitiveChoice::Reverse => primitive(op, b, a),
        PrimitiveChoice::AddNegation => match right {
            Some(LiteralNumber::Integer(k)) => primitive("+"@, a, Value::Int((-k) as i64)),
            _ => None,
        },
    }
}

pub(super) proof fn integer_selection(op: Seq<char>, left: Option<LiteralNumber>, right: Option<LiteralNumber>, a: i64, b: i64)
    requires right matches Some(LiteralNumber::Integer(k)) ==> k == b,
    ensures selected_numeric(op, left, right, Value::Int(a), Value::Int(b))
        == primitive(op, Value::Int(a), Value::Int(b)),
{
    words();
    match source_choice(op, left, right) {
        PrimitiveChoice::AsWritten => {},
        PrimitiveChoice::AddNegation => {
            assert(-127 <= b <= 127);
            lowering::binary_integer(6, a, (-b) as i64);
            lowering::binary_integer(7, a, b);
            assert(a.wrapping_add((-b) as i64) == a.wrapping_sub(b)) by (bit_vector);
        },
        PrimitiveChoice::Reverse => {
            if op == "+"@ {
                lowering::binary_integer(6, a, b);
                lowering::binary_integer(6, b, a);
                assert(a.wrapping_add(b) == b.wrapping_add(a)) by (bit_vector);
            } else {
                lowering::binary_integer(8, a, b);
                lowering::binary_integer(8, b, a);
                assert(a.wrapping_mul(b) == b.wrapping_mul(a)) by (bit_vector);
            }
        },
    }
}

// Canonical and reversed numerical evaluation agree when a source numeral
// is present. Source numerals cannot supply a NaN literal.
proof fn reversed_numeral(op:Seq<char>,left:LiteralNumber,a:Value,b:Value)
    requires source_choice(op,Some(left),None) is Reverse, !folding::nan_value(a),
    ensures selected_numeric(op,Some(left),None,a,b)==primitive(op,a,b),
{
    words();
    folding::numeric_commutes(event(op).unwrap(),a,b);
}

// The numbers premise supplies these two results; the fixture checks
// their signs on the reference rather than deriving native float bits.
pub(super) proof fn signed_zero_selection(negative: Value, positive: Value)
    requires negative == Value::FloatBits(0x8000_0000_0000_0000u64), positive == Value::FloatImmediate(0),
        folding::numeric_binary_reply(6, negative, Value::Int(0)) == Some(positive),
        folding::numeric_binary_reply(7, negative, Value::Int(0)) == Some(negative),
    ensures selected_numeric("-"@, None, Some(LiteralNumber::Integer(0)), negative, Value::Int(0)) == Some(positive),
        selected_numeric("-"@, None, None, negative, Value::Int(0)) == Some(negative),
        positive != negative,
{
    words();
    assert(selected_numeric("-"@, None, Some(LiteralNumber::Integer(0)), negative, Value::Int(0))
        == primitive("+"@, negative, Value::Int(0)));
}
}
