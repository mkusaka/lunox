//! Binary64 integral operand selection. Float arithmetic and parsing are
//! not part of this model; the input is an existing literal's exact bits.
use super::*;

#[path = "../../src/kernels/float.rs"]
mod kernels;
pub(crate) use kernels::small_float;

verus! {

spec fn exponent(bits:u64) -> u64 { (bits >> 52u64) & 0x7ff }
spec fn fraction(bits:u64) -> u64 { bits & 0x000f_ffff_ffff_ffffu64 }

// Decode using the implicit leading bit of a normal binary64. Shifting
// down then up tests integrality without any host floating arithmetic.
pub(crate) closed spec fn integral_float(bits:u64, low:int, high:int) -> Option<i64> {
    let e = exponent(bits);
    let f = fraction(bits);
    let shift = (1075 - e) as u64;
    let sig = f | (1u64 << 52u64);
    let abs = if e==0 && f==0 { 0 } else { sig >> shift };
    let n = if bits >> 63u64 == 0 { abs as int } else { -(abs as int) };
    if ((e==0 && f==0) || (1023<=e<=1054 && abs << shift == sig)) && low<=n<=high {
        Some(n as i64)
    } else { None }
}

pub(crate) closed spec fn may_fold_float(bits:u64) -> bool {
    let e=exponent(bits);
    let f=fraction(bits);
    (e!=0 || f!=0) && (e!=2047 || f==0)
}

pub(super) proof fn foldable_magnitude(bits:u64)
    ensures may_fold_float(bits) == ((bits & 0x7fff_ffff_ffff_ffffu64) != 0
        && (bits & 0x7fff_ffff_ffff_ffffu64) <= 0x7ff0_0000_0000_0000u64),
{
    let mag = bits & 0x7fff_ffff_ffff_ffffu64;
    let e = exponent(bits);
    let f = fraction(bits);
    assert((mag!=0)==(e!=0 || f!=0) && (mag<=0x7ff0_0000_0000_0000u64)==(e!=2047 || f==0)) by(bit_vector)
        requires mag==bits & 0x7fff_ffff_ffff_ffffu64, e==(bits>>52u64)&0x7ffu64, f==bits&0x000f_ffff_ffff_ffffu64;
}

pub(crate) open spec fn immediate_float(bits:u64) -> Option<i64> {
    if bits == (1u64 << 63u64) { None } else { integral_float(bits,-65535,65536) }
}

proof fn fraction_bound(bits:u64)
    ensures fraction(bits) < (1u64 << 52u64),
{
    assert(bits & 0x000f_ffff_ffff_ffffu64 < (1u64 << 52u64)) by(bit_vector);
}

pub(super) proof fn magnitude_bound(e:u64, f:u64, abs:u64)
    requires f < (1u64 << 52u64),
        (e==0 && f==0 && abs==0) || (1023<=e<=1054 && abs == (f | (1u64 << 52u64)) >> ((1075-e) as u64)),
    ensures abs <= u32::MAX,
{
    if 1023<=e<=1054 {
        let shift = (1075-e) as u64;
        let sig = f | (1u64 << 52u64);
        assert(sig < (1u64 << 53u64)) by(bit_vector) requires f < (1u64 << 52u64), sig == f | (1u64 << 52u64);
        assert(sig >> shift <= u32::MAX as u64) by(bit_vector)
            requires 21<=shift<=52, sig < (1u64 << 53u64);
    }
}

spec fn pool_float_words(b:Gen, start:int, dest:int, bits:u64, index:int) -> bool {
    &&& 0<=index<b.constants.len()
    &&& constant_key(b.constants[index]) == Key::Float(bits)
    &&& a_of(b.code[start])==dest
    &&& if b.code.len()==start+1 { tag(b.code[start])==3 && bx_of(b.code[start])==index }
        else { b.code.len()==start+2 && tag(b.code[start])==4 && tag(b.code[start+1])==84
            && delta(b.code[start+1])+16777215==index }
}

pub(crate) closed spec fn float_words(b:Gen, start:int, dest:int, bits:u64) -> bool {
    &&& 0<=start<b.code.len()
    &&& 0<=dest<b.stack
    &&& match immediate_float(bits) {
        Some(n) => b.code.len()==start+1 && tag(b.code[start])==2
            && bx_of(b.code[start])==n+65535 && a_of(b.code[start])==dest,
        None => exists |i:int| #[trigger] pool_float_words(b,start,dest,bits,i),
    }
}

pub(super) proof fn emitted_immediate_float(a:Gen, b:Gen, dest:int, f:f64)
    requires pushed(a,b,b.code.last()), 0<=dest<a.stack, a_of(b.code.last())==dest,
        tag(b.code.last())==2, immediate_float(f.to_bits_spec())==Some((bx_of(b.code.last())-65535) as i64),
    ensures float_words(b,a.code.len() as int,dest,f.to_bits_spec()),
{
    let w = b.code.last();
    assert(((w >> 15u32) & 131071u32) <= 131071) by(bit_vector);
}

pub(super) proof fn emitted_pool_float(a:Gen, mid:Gen, b:Gen, dest:int, f:f64, index:int)
    requires extended(a,mid), 0<=index<mid.constants.len(),
        same_constant(mid.constants[index],Constant::Float(f)), index_load(mid,b,dest,index),
        dest<a.stack, immediate_float(f.to_bits_spec()).is_none(),
    ensures float_words(b,a.code.len() as int,dest,f.to_bits_spec()),
{
    assert(pool_float_words(b,a.code.len() as int,dest,f.to_bits_spec(),index));
}

spec fn literal_layout(b:Gen, start:int, dest:int, code:Seq<u32>, pool:Seq<Value>, regs:Seq<Value>) -> bool {
    &&& b.code.len()<=code.len() && dest<regs.len() && b.constants.len()<=pool.len()
    &&& forall |p:int| start<=p<b.code.len() ==> #[trigger] code[p]==b.code[p]
    &&& forall |i:int| 0<=i<b.constants.len() && (#[trigger] constant_key(b.constants[i])) is Float
        ==> pool[i]==Value::Opaque(constant_key(b.constants[i])->Float_0)
}

// The scalar register model represents LOADF by its exact i64 operand.
// Pool floats are opaque binary64 payloads, supplied by prototype loading.
// No float arithmetic, equality or table-key conversion is inferred.
spec fn float_result(bits:u64) -> Value {
    match immediate_float(bits) { Some(n) => Value::FloatImmediate(n), None => Value::Opaque(bits) }
}

proof fn loaded_float_bits(b:Gen, start:int, dest:int, bits:u64, code:Seq<u32>,
                           pool:Seq<Value>, regs:Seq<Value>)
    requires float_words(b,start,dest,bits), literal_layout(b,start,dest,code,pool,regs),
    ensures crate::trace(code,pool,regs,start,1)==Some((regs.update(dest,float_result(bits)),b.code.len() as int)),
{
    reveal_with_fuel(crate::trace, 2);
    assert(code[start]==b.code[start]);
    if immediate_float(bits).is_none() {
        let i = choose |i:int| pool_float_words(b,start,dest,bits,i);
        assert(pool[i]==Value::Opaque(bits));
        if b.code.len()==start+2 { assert(code[start+1]==b.code[start+1]); }
    }
}

// A mixed entry already ties the code and destination window to the
// lowering state. Only the pool arm needs a relation on literal bits.
proof fn literal_in_mixed_frame(b:Gen,start:int,dest:int,bits:u64,x:Ctx,code:Seq<u32>,c:Snapshot)
    requires float_words(b,start,dest,bits), starts(start,b,x,code,c),
        immediate_float(bits).is_none() ==> forall |i:int| #[trigger] pool_float_words(b,start,dest,bits,i)
            ==> x.l.constants@[i]==Value::Opaque(bits),
    ensures lands(b,x,code,c,(float_result(bits),store(b,x,c)),
        (c.0.update(dest,float_result(bits)),c.1,c.2,b.code.len() as int),dest,255,true),
{
    assert(code[start]==b.code[start]);
    if immediate_float(bits).is_none() {
        let i=choose |i:int| pool_float_words(b,start,dest,bits,i);
        assert(x.l.constants@[i]==Value::Opaque(bits));
        if b.code.len()==start+2 { assert(code[start+1]==b.code[start+1]); }
    }
    write_value(x,code,c,dest,float_result(bits),b.code.len() as int);
    landed(b,x,code,c,start,dest,float_result(bits));
}

closed spec fn float_entry(b:Gen,start:int,dest:int,bits:u64,x:Ctx,code:Seq<u32>,c:Snapshot) -> bool {
    starts(start,b,x,code,c) && (immediate_float(bits).is_none() ==> forall |i:int|
        #[trigger] pool_float_words(b,start,dest,bits,i) ==> x.l.constants@[i]==Value::Opaque(bits))
}

// Executable proof harness: the emitter below is the production
// expression function. It refines both scalar and mixed entries.
fn lower_float_literal(g:&mut Generator<'_>, f:f64, dest:usize) -> (out:Result<()>)
    requires sane(old(g)@), old(g)@.top <= dest,
    ensures out.is_ok() ==> ({
        let start=old(g)@.code.len() as int;
        let b=final(g)@;
        &&& forall |code:Seq<u32>,pool:Seq<Value>,regs:Seq<Value>|
            #[trigger] literal_layout(b,start,dest as int,code,pool,regs) ==>
            crate::trace(code,pool,regs,start,1)==
                Some((regs.update(dest as int,float_result(f.to_bits_spec())),b.code.len() as int))
        &&& forall |x:Ctx,code:Seq<u32>,c:Snapshot|
            #[trigger] float_entry(b,start,dest as int,f.to_bits_spec(),x,code,c) ==>
            lands(b,x,code,c,(float_result(f.to_bits_spec()),store(b,x,c)),
                (c.0.update(dest as int,float_result(f.to_bits_spec())),c.1,c.2,b.code.len() as int),dest as int,255,true)
    }),
{
    expression(g,&Expr::Float(f),dest)?;
    proof {
        let start=old(g)@.code.len() as int;
        assert forall |code:Seq<u32>,pool:Seq<Value>,regs:Seq<Value>|
            #[trigger] literal_layout(g@,start,dest as int,code,pool,regs) implies
            crate::trace(code,pool,regs,start,1)==
                Some((regs.update(dest as int,float_result(f.to_bits_spec())),g@.code.len() as int)) by {
            loaded_float_bits(g@,start,dest as int,f.to_bits_spec(),code,pool,regs);
        }
        let bits=f.to_bits_spec();
        assert forall |x:Ctx,code:Seq<u32>,c:Snapshot|
            #[trigger] float_entry(g@,start,dest as int,bits,x,code,c) implies
            lands(g@,x,code,c,(float_result(bits),store(g@,x,c)),
                (c.0.update(dest as int,float_result(bits)),c.1,c.2,g@.code.len() as int),dest as int,255,true) by {
            literal_in_mixed_frame(g@,start,dest as int,bits,x,code,c);
        }
    }
    Ok(())
}

} // verus!
