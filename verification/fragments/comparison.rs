//! Primitive Lua comparisons in the C locale, before a metamethod reply.
use super::*;

verus! {
pub(super) closed spec fn bytes_less(a:Seq<u8>,b:Seq<u8>) -> bool {
    (prefix(a,b) && a.len()<b.len()) || exists |i:int|
        0<=i<a.len() && i<b.len() && #[trigger] a[i]<b[i] && a.take(i)==b.take(i)
}

spec fn exact_float_int(v:Value) -> Option<Value> { folding::as_exact_integer(v) }

pub(super) closed spec fn equal(l:Layout,a:Value,b:Value) -> bool {
    if folding::nan_value(a) || folding::nan_value(b) { false }
    else if a is Int && folding::model_number(b) { exact_float_int(b)==Some(a) }
    else if b is Int && folding::model_number(a) { exact_float_int(a)==Some(b) }
    else if folding::model_number(a) && folding::model_number(b) {
        a==b || (exact_float_int(a).is_some() && exact_float_int(a)==exact_float_int(b))
    }
    else if a is Text && b is Text {
        super::super::strings::data(&l,a)==super::super::strings::data(&l,b)
    } else { a==b }
}

spec fn integral(v:Value) -> bool { v is Int || v is FloatImmediate }
pub(super) open spec fn integer(v:Value) -> i64 { if v is Int { v->Int_0 } else { v->FloatImmediate_0 } }

// Numbers premise: scalar binary64 order and stdlib::integer_float_order
// for a mixed pair. Values in the immediate domain are compared exactly.
pub(super) uninterp spec fn binary64_less(a:Value,b:Value) -> bool;

spec fn less(l:Layout,a:Value,b:Value) -> Option<bool> {
    if folding::model_number(a) && folding::model_number(b) {
        Some(if folding::nan_value(a) || folding::nan_value(b) { false }
            else if integral(a) && integral(b) { integer(a)<integer(b) }
            else { binary64_less(a,b) })
    } else if a is Text && b is Text {
        Some(bytes_less(super::super::strings::data(&l,a),super::super::strings::data(&l,b)))
    } else { None }
}

pub(super) closed spec fn compare(l:Layout,e:u32,a:Value,b:Value) -> Option<bool> {
    if comparison_pair(e,a,b) { None }
    else if e==57 { Some(equal(l,a,b)) }
    else if e==58 || e==59 {
        match less(l,a,b) { Some(v) => Some(v || (e==59 && equal(l,a,b))), None => None }
    } else { None }
}

pub(super) proof fn same_compare(l:Layout,r:Layout,e:u32,a:Value,b:Value)
    requires l.strings@==r.strings@,
    ensures compare(l,e,a,b)==compare(r,e,a,b),
{
    super::super::strings::same_data(&l,&r,a);
    super::super::strings::same_data(&l,&r,b);
}

pub(super) proof fn scalar(l:Layout,e:u32,a:Value,b:Value)
    requires 57<=e<=59, a is Int || a is FloatImmediate, b is Int || b is FloatImmediate,
    ensures compare(l,e,a,b)==Some(if e==57 { integer(a)==integer(b) }
         else if e==58 { integer(a)<integer(b) } else { integer(a)<=integer(b) }),
{}

pub(super) proof fn text_example(l:Layout,a:Value,b:Value)
    requires a is Text, b is Text,
        super::super::strings::data(&l,a)==seq![107u8], super::super::strings::data(&l,b)==seq![122u8],
    ensures compare(l,57,a,a)==Some(true), compare(l,58,a,b)==Some(true),
{
    let left=super::super::strings::data(&l,a);
    let right=super::super::strings::data(&l,b);
    assert(left.take(0) =~= right.take(0));
    assert(left[0]<right[0]);
}

pub(super) proof fn symmetric(l:Layout,a:Value,b:Value)
    ensures compare(l,57,a,b)==compare(l,57,b,a),
{}
}
