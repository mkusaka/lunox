//! Fresh parameter registers and the owned variadic suffix.
use super::*;

verus! {
    fn argument_gap(fixed: usize, holes: usize) -> (gap: std::ops::Range<usize>)
        requires fixed+holes <= usize::MAX,
        ensures gap.start == holes, gap.end == holes+fixed,
    {
        // START RUST
        holes..holes + fixed
        // END RUST
    }

    fn hole_prefix(tail: &[Value]) -> (out: usize)
        ensures
            out <= tail.len(),
            tail.len() < 256 ==> out == 0,
            forall |j:int| 0 <= j < out ==> #[trigger] tail@[j] == Value::Nil,
            tail.len() >= 256 && out < tail.len() ==> tail@[out as int] != Value::Nil,
    {
        // START RUST
        if tail.len() < 256 {
            return 0;
        }
        let mut n = 0;
        while n < tail.len() && matches!(tail[n], Value::Nil)
            invariant n <= tail.len(),
                forall |j:int| 0 <= j < n ==> #[trigger] tail@[j] == Value::Nil,
            decreases tail.len()-n,
        {
            n += 1;
        }
        n
        // END RUST
    }

spec fn cleared(args:Seq<Value>,fixed:int) -> Seq<Value> {
    Seq::new(args.len(), |j:int| if j < fixed { Value::Nil } else { args[j] })
}

// After moving the formals into registers, remove the gap from the
// cleared buffer. The prefix kept before the drain can cross the old
// boundary between formals and extras.
proof fn drain(args:Seq<Value>,fixed:int,holes:int)
    requires
        0 <= fixed, 0 <= holes, fixed+holes <= args.len(),
        forall |i:int| fixed <= i < fixed+holes ==> #[trigger] args[i] == Value::Nil,
    ensures
        cleared(args,fixed).take(holes) + cleared(args,fixed).skip(holes+fixed)
          == args.skip(fixed),
{
    let buf = cleared(args,fixed);
    let out = buf.take(holes)+buf.skip(holes+fixed);
    assert forall |j:int| 0 <= j < out.len() implies #[trigger] out[j] == args.skip(fixed)[j] by {
        if j < holes {
            assert(args[j+fixed] == Value::Nil);
            if j >= fixed { assert(args[j] == Value::Nil); }
        } else {
            assert(out[j] == buf[j+fixed]);
        }
    }
    assert(out =~= args.skip(fixed));
}

spec fn locals(args:Seq<Value>,fixed:usize,size:usize) -> Seq<Value> {
    Seq::new(size as nat,|i:int| if i < fixed { item(args,i) } else { Value::Nil })
}

spec fn extras(args:Seq<Value>,fixed:usize,variadic:bool) -> Seq<Value> {
    if variadic && fixed < args.len() { args.skip(fixed as int) } else { Seq::empty() }
}

fn bind(mut args:Values,fixed:usize,size:usize,variadic:bool) -> (out:(Values,Values))
    requires fixed <= size,
    ensures
        out.0@ == locals(args@,fixed,size),
        out.1@ == extras(args@,fixed,variadic),
{
    let ghost original = args@;
    let mut bound = Vec::new();
    let mut i = 0;
    while i < size
        invariant
            fixed <= size, i <= size, bound.len() == i,
            args.len() == original.len(),
            forall |j:int| 0 <= j < i ==> #[trigger] bound@[j] == locals(original,fixed,size)[j],
            forall |j:int| 0 <= j < args.len() ==> #[trigger] args@[j] ==
                if j < fixed && j < i { Value::Nil } else { original[j] },
        decreases size-i,
    {
        if i < fixed && i < args.len() {
            bound.push(args[i]);
            args.set(i,Value::Nil);
        } else { bound.push(Value::Nil); }
        i += 1;
    }
    assert(bound@ =~= locals(original,fixed,size));
    if !variadic || fixed >= args.len() { return (bound,Vec::new()); }
    assert(args@ =~= cleared(original,fixed as int));
    let tail = &args[fixed..];
    let holes = if fixed > 0 { hole_prefix(tail) } else { 0 };
    let gap = argument_gap(fixed,holes);
    proof {
        assert forall |j:int| fixed <= j < fixed+holes implies #[trigger] original[j] == Value::Nil by {
            assert(tail@[j-fixed] == args@[j]);
        }
        drain(original,fixed as int,holes as int);
    }
    let mut rest = Vec::new();
    let mut j = 0;
    while j < args.len()-fixed
        invariant
            args@ == cleared(original,fixed as int), fixed < args.len(), variadic,
            rest.len() == j <= args.len()-fixed,
            gap.start == holes, gap.end == holes+fixed <= args.len(),
            args@.take(holes as int)+args@.skip(gap.end as int) == original.skip(fixed as int),
            forall |k:int| 0 <= k < j ==> #[trigger] rest@[k] == original[k+fixed],
        decreases args.len()-fixed-j,
    {
        let at = if j < gap.start { j } else { j+fixed };
        assert(args@[at as int] == (args@.take(holes as int)+args@.skip(gap.end as int))[j as int]);
        rest.push(args[at]);
        j += 1;
    }
    assert(rest@ =~= original.skip(fixed as int));
    (bound,rest)
}

fn collect(regs:&[Value],start:usize,end:usize) -> (out:Values)
    requires start <= end <= regs.len(),
    ensures out@ == regs@.subrange(start as int,end as int),
{
    let mut out = Vec::new();
    let mut i = start;
    while i < end
        invariant start <= i <= end <= regs.len(), out.len() == i-start,
            forall |j:int| 0 <= j < out.len() ==> #[trigger] out@[j] == regs@[start+j],
        decreases end-i,
    {
        out.push(regs[i]);
        i += 1;
    }
    assert(out@ =~= regs@.subrange(start as int,end as int));
    out
}

spec fn b(w:u32) -> int { ((w>>16)&255u32) as int }
spec fn c(w:u32) -> int { ((w>>24)&255u32) as int }
spec fn end_of(r:Frame,w:u32) -> int {
    if b(w)==0 { r.top.unwrap() as int } else { base(w)+b(w) }
}
spec fn arguments(r:Frame,w:u32) -> Seq<Value> {
    r.regs@.subrange(base(w)+1,end_of(r,w))
}

spec fn call_site(r:Frame) -> bool {
    let w = r.code@[r.pc as int];
    let ret = r.code@[r.pc+1];
    r.pc+1 < r.code.len() && ((tag(w)==68 && c(w)==0) || tag(w)==69)
    && (b(w)==0 ==> r.top.is_some()) && base(w)+1 <= end_of(r,w) <= r.regs.len()
    && tag(ret)==70 && base(ret)<=base(w) && b(ret)==0
    && (tag(w)==69 ==> base(ret)==base(w))
    && r.suspension.waiting.is_none() && r.suspension.paused_hook.is_none()
}

spec fn forwarding(code:Seq<u32>,fixed:usize,size:usize,n:nat) -> bool {
    code.len()>=3 && tag(code[0])==83 && tag(code[1])==80 && code[1] & 32768u32 == 0
    && b(code[1])==fixed && c(code[1])==0 && fixed <= base(code[1]) < size
    && base(code[1])+n <= size
    && tag(code[2])==70 && base(code[2])==base(code[1]) && b(code[2])==0
}

spec fn prefix(caller:Frame) -> Seq<Value> {
    caller.regs@.subrange(base(caller.code@[caller.pc+1]),base(caller.code@[caller.pc as int]))
}

// A resolved hidden-vararg callee with body "return ...". Fetch the
// caller's CALL or TAILCALL, initialize the callee and execute
// VARARGPREP/VARARG/RETURN. For an ordinary call, deliver the results
// and execute the caller's open RETURN including any leading values.
fn forward(mut caller:Frame,body:Vec<u32>,fixed:usize,size:usize) -> (out:Result<Values>)
    requires
        call_site(caller),
        forwarding(body@,fixed,size,
            extras(arguments(caller,caller.code@[caller.pc as int]),fixed,true).len()),
    ensures
        out.is_ok(),
        out.unwrap()@ == prefix(caller) + extras(arguments(caller,caller.code@[caller.pc as int]),fixed,true),
{
    let ghost original = caller;
    let call = fetch_word(&caller.code,&mut caller.pc).unwrap();
    let a = call.a();
    let end = result_end(&mut caller.top,a+1,call.b()).unwrap();
    let args = collect(&caller.regs,a+1,end);
    assert(args@ == arguments(original,call.0));
    let tail = call.opcode()? == Opcode::Tailcall;
    if !tail { caller.suspension.waiting = Some(Destination::Results(a,call.c())); }
    let (regs,extra) = bind(args,fixed,size,true);
    let mut child = Frame {regs, code:body, top:None,pc:0,
        suspension:Suspension {waiting:None,paused_hook:None}};
    let prep = fetch_word(&child.code,&mut child.pc).unwrap();
    if prep.opcode()? != Opcode::Varargprep { return Err("expected VARARGPREP"); }
    let vararg = fetch_word(&child.code,&mut child.pc).unwrap();
    if vararg.opcode()? != Opcode::Vararg { return Err("expected VARARG"); }
    let dst = vararg.a();
    child.store_results(dst,vararg.c(),&extra)?;
    let ret = fetch_word(&child.code,&mut child.pc).unwrap();
    if ret.opcode()? != Opcode::Return { return Err("expected RETURN"); }
    let limit = result_end(&mut child.top,ret.a(),ret.b()).unwrap();
    let values = collect(&child.regs,ret.a(),limit);
    assert(values@ =~= extra@);
    assert(values.len() <= end-a-1);
    if tail {
        assert(values@ =~= prefix(original) + extra@);
        return Ok(values);
    }
    caller.accept(values)?;
    let final_ret = fetch_word(&caller.code,&mut caller.pc).unwrap();
    if final_ret.opcode()? != Opcode::Return { return Err("expected RETURN"); }
    let last = result_end(&mut caller.top,final_ret.a(),final_ret.b()).unwrap();
    let out = collect(&caller.regs,final_ret.a(),last);
    assert(out@ =~= prefix(original) + extra@);
    Ok(out)
}

    fn abc_bits(op: u8, a: u8, b: u8, c: u8, k: bool) -> (word: u32)
        requires op < 128,
        ensures
            tag(word)==op, base(word)==a,
            ((word>>16)&255u32)==b, ((word>>24)&255u32)==c,
            (word & 32768u32 != 0)==k,
    {
        proof {
            assert(((a as u32)<<7) <= 32640u32 && ((k as u32)<<15) <= 32768u32
                && ((b as u32)<<16) <= 16711680u32 && ((c as u32)<<24) <= 4278190080u32)
                by(bit_vector);
            let w = ((op as u32) + ((a as u32)<<7) + ((k as u32)<<15)
                + ((b as u32)<<16) + ((c as u32)<<24)) as u32;
            assert(w & 127u32 == op as u32 && (w>>7) & 255u32 == a as u32
                && (w>>16) & 255u32 == b as u32 && (w>>24) & 255u32 == c as u32
                && (w & 32768u32 != 0u32) == k) by(bit_vector)
                requires w == ((op as u32) + ((a as u32)<<7) + ((k as u32)<<15)
                    + ((b as u32)<<16) + ((c as u32)<<24)) as u32, op < 128u8;
        }
        // START RUST
        (op as u32) + ((a as u32) << 7) + ((k as u32) << 15) + ((b as u32) << 16) + ((c as u32) << 24)
        // END RUST
    }

// Generate and immediately execute both word streams. The callee is
// already resolved. No output, branch decision or returned count is an
// input of this theorem. The final register of the caller is the final
// argument, or the callee itself in the zero-argument case.
fn emit_forward(regs:Values,a:u8,fixed:u8,size:u8,open:bool,start:u8,tail:bool) -> (out:Result<Values>)
    requires
        start <= a < regs.len() <= 255, fixed+1 < size, tail ==> start == a,
        fixed+1 + extras(regs@.skip(a+1),fixed as usize,true).len() <= size,
    ensures
        out.is_ok(), out.unwrap()@ == regs@.subrange(start as int,a as int)
            + extras(regs@.skip(a+1),fixed as usize,true),
{
    let count = if open { 0u8 } else { (regs.len() - a as usize) as u8 };
    let top = if open { Some(regs.len()) } else { None };
    let mut code = Vec::new();
    code.push(abc_bits(if tail {69} else {68},a,count,0,tail));
    code.push(abc_bits(70,start,0,0,true));
    let caller = Frame {regs,top,code,pc:0,
        suspension:Suspension {waiting:None,paused_hook:None}};
    let mut body = Vec::new();
    body.push(abc_bits(83,0,0,0,false));
    // The compiler reserves one private vararg position after the formals.
    body.push(abc_bits(80,fixed+1,fixed,0,false));
    body.push(abc_bits(70,fixed+1,0,fixed+1,true));
    body.push(abc_bits(70,0,1,fixed+1,true));
    proof {
        assert(call_site(caller));
        assert(arguments(caller,caller.code@[0]) =~= caller.regs@.skip(a+1));
    }
    forward(caller,body,fixed as usize,size as usize)
}
}
