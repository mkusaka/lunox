//! Transfer a straight-line callee through a fixed-arity call.
use super::*;

verus! {
spec fn closer(w:u32) -> bool {
    tag(w)==55 || tag(w)==75
}

    fn has_closer(code: &[u32]) -> (found: bool)
        ensures found == (exists |j:int| 0<=j<code.len() && closer(#[trigger] code@[j])),
    {
        // START RUST
        use crate::opcode::Opcode;
        let mut i = 0;
        while i < code.len()
            invariant
                i <= code.len(),
                forall |j:int| 0<=j<i ==> !closer(#[trigger] code@[j]),
            decreases code.len()-i,
        {
            let op = code[i] & 127;
            if op == Opcode::Tbc as u32 || op == Opcode::Tforprep as u32 {
                return true;
            }
            i += 1;
        }
        false
        // END RUST
    }

spec fn rewritten(w:u32,v:u32) -> bool {
    if tag(w)==70 && c_of(w)==0 && 1<=b_of(w)<=2 {
        tag(v)==70+b_of(w) && a_of(v)==a_of(w) && b_of(v)==b_of(w)
            && c_of(v)==0 && (v&32768u32)==0
    } else if tag(w)==69 || tag(w)==70 {
        tag(v)==tag(w) && a_of(v)==a_of(w) && b_of(v)==b_of(w)
            && c_of(v)==c_of(w) && (v&32768u32)==0
    } else { v==w }
}

proof fn short_fields(word:u32,t:u32)
    requires t<=72,
    ensures ({
        let v = (word & 0x00ff_7f80u32) | t;
        tag(v)==t && a_of(v)==a_of(word) && b_of(v)==b_of(word)
            && c_of(v)==0 && (v&32768u32)==0
    }),
{
    let v = (word & 0x00ff_7f80u32) | t;
    assert((v & 127u32)==t && ((v>>7)&255u32)==((word>>7)&255u32)
        && ((v>>16)&255u32)==((word>>16)&255u32)
        && ((v>>24)&255u32)==0u32 && (v&32768u32)==0u32)
        by(bit_vector) requires t<=72u32,v==(word & 0x00ff_7f80u32) | t;
}

    fn specialize_return(word: u32) -> (out: Option<u32>)
        ensures out.is_some() == (tag(word)<=84),
            out.is_some() ==> rewritten(word,out.unwrap()),
    {
        proof {
            short_fields(word,71);
            short_fields(word,72);
            let v = word & 0xffff_7fffu32;
            assert((word>>24)==((word>>24)&255u32)
                && (v & 127u32)==(word & 127u32)
                && ((v>>7)&255u32)==((word>>7)&255u32)
                && ((v>>16)&255u32)==((word>>16)&255u32)
                && ((v>>24)&255u32)==((word>>24)&255u32)
                && (v&32768u32)==0u32)
                by(bit_vector) requires v==(word & 0xffff_7fffu32);
        }
        // START RUST
        use crate::opcode::Opcode;
        let op = word & 127;
        if op > Opcode::Extraarg as u32 {
            return None;
        }
        if op != Opcode::Return as u32 && op != Opcode::Tailcall as u32 {
            return Some(word);
        }
        let long = word & 0xffff_7fff;
        if op == Opcode::Tailcall as u32 || word >> 24 != 0 {
            return Some(long);
        }
        let short = match (word >> 16) & 255 {
            1 => Opcode::Return0,
            2 => Opcode::Return1,
            _ => return Some(long),
        };
        Some((word & 0x00ff_7f80) | short as u32)
        // END RUST
    }

proof fn same_results(w:u32,v:u32,regs:Seq<Value>,j:int)
    requires j>=0, rewritten(w,v), fixed_return(w,regs.len() as int),
    ensures fixed_return(v,regs.len() as int), result_at(regs,w,j)==result_at(regs,v,j),
{
}

// Only direct children and the in_stack bit affect specialization.
struct Upvalue { in_stack:bool, index:u8, kind:u8 }
struct Proto { upvalues:Vec<Upvalue> }

spec fn uncaptured(slots:Seq<Upvalue>) -> bool {
    forall |j:int| 0<=j<slots.len() ==> !slots[j].in_stack
}

    fn captures_stack(slots: &[Upvalue]) -> (found: bool)
        ensures found == !uncaptured(slots@),
    {
        // START RUST
        let mut i = 0;
        while i < slots.len()
            invariant
                i <= slots.len(),
                forall |j:int| 0<=j<i ==> !slots@[j].in_stack,
            decreases slots.len()-i,
        {
            if slots[i].in_stack {
                return true;
            }
            i += 1;
        }
        false
        // END RUST
    }

spec fn eligible(flags:u8,children:Seq<Proto>,code:Seq<u32>) -> bool {
    flags <= 2
        && (forall |j:int| 0<=j<children.len() ==> uncaptured(children[j].upvalues@))
        && (forall |j:int| 0<=j<code.len() ==> !closer(#[trigger] code[j]))
}

    fn return_rewrite_allowed(flags: u8, children: &[Proto], code: &[u32]) -> (allowed: bool)
        ensures allowed == eligible(flags,children@,code@),
    {
        // START RUST
        if flags > 2 {
            return false;
        }
        let mut i = 0;
        while i < children.len()
            invariant
                i <= children.len(),
                forall |j:int| 0<=j<i ==> uncaptured(children@[j].upvalues@),
            decreases children.len()-i,
        {
            if captures_stack(&children[i].upvalues) {
                return false;
            }
            i += 1;
        }
        !has_closer(code)
        // END RUST
    }

    fn specialize_code(flags: u8, children: &[Proto], code: &mut [u32]) -> (ok: bool)
        ensures
            final(code).len()==old(code).len(),
            !eligible(flags,children@,old(code)@) ==> ok && final(code)@==old(code)@,
            eligible(flags,children@,old(code)@) ==> (
                ok == (forall |j:int| 0<=j<old(code).len() ==> tag(#[trigger] old(code)@[j])<=84)
                && (ok ==> forall |j:int| 0<=j<old(code).len() ==>
                    rewritten(old(code)@[j],#[trigger] final(code)@[j]))
            ),
    {
        // START RUST
        if !return_rewrite_allowed(flags, children, code) {
            return true;
        }
        let mut i = 0;
        while i < code.len()
            invariant
                eligible(flags,children@,old(code)@),
                i <= code.len() == old(code).len(),
                forall |j:int| 0<=j<i ==> tag(#[trigger] old(code)@[j])<=84,
                forall |j:int| 0<=j<i ==> rewritten(old(code)@[j],#[trigger] code@[j]),
                forall |j:int| i<=j<code.len() ==> #[trigger] code@[j]==old(code)@[j],
            decreases code.len()-i,
        {
            let Some(word) = specialize_return(code[i]) else {
                return false;
            };
            code[i] = word;
            i += 1;
        }
        true
        // END RUST
    }

spec fn params(input:Seq<Value>,a:u8,b:u8,n:nat) -> Seq<Value> {
    Seq::new(n,|i:int| if i<b-1 { input[a+1+i] } else { Nil })
}

spec fn result(input:Seq<Value>,a:u8,b:u8,c:u8,output:Seq<Value>,d:u8,r:u8,i:int) -> Value {
    if a <= i < a+c-1 {
        if i-a < r-1 { output[d+i-a] } else { Nil }
    } else if i >= a+b { Nil }
    else { input[i] }
}

proof fn length(program:Seq<Assignment>,regs:Seq<Value>)
    requires eval(program,regs).is_some(),
    ensures eval(program,regs).unwrap().len()==regs.len(),
    decreases program.len(),
{
    if program.len()>0 {
        length(program.drop_first(),assign(program[0],regs));
    }
}

// Arity fields b, c and r include the Lua +1 bias. A return selecting
// multiple values begins at a contiguous window in the lowered body.
fn call(regs:Vec<Value>,a:u8,b:u8,c:u8,slots:Vec<Value>,
        program:&Vec<Assignment>,d:u8,r:u8) -> (out:Result<Vec<Value>>)
    requires
        b>0, c>0, r>0, a+b <= regs.len(), a+c-1 <= regs.len(),
        b-1<=slots.len(), d+r-1<=slots.len(),
        2*program.len()+2<=usize::MAX,
        eval(program@,params(regs@,a,b,slots@.len())).is_some(),
    ensures out.is_ok(), out.unwrap().len()==regs.len(),
        forall |i:int| 0<=i<regs.len() ==> #[trigger] out.unwrap()@[i] ==
            result(regs@,a,b,c,eval(program@,params(regs@,a,b,slots@.len())).unwrap(),d,r,i),
{
    let ghost input = regs@;
    let ghost args = params(input,a,b,slots@.len());
    let mut code = Vec::new();
    let mut i = 0usize;
    while i<program.len()
        invariant
            i<=program.len(), code.len()==2*i,
            2*program.len()+2<=usize::MAX, eval(program@,args).is_some(),
            forall |j:int| 0<=j<i ==> placed(#[trigger] program@[j],code@,2*j),
        decreases program.len()-i,
    {
        let s = program[i];
        proof { events(program@,args,i as int); }
        let ghost prev = code@;
        if !emit_register(&mut code,s.event,s.dest,s.lhs,s.rhs) { return Err(()); }
        assert forall |j:int| 0<=j<=i implies placed(#[trigger] program@[j],code@,2*j) by {
            if j<i { assert(placed(program@[j],prev,2*j)); }
        }
        i+=1;
    }
    let long = encode(70,d,r,0,true);
    let end = encode(70,0,1,0,true);
    let ghost head = code@;
    let pos = code.len();
    code.push(long);
    code.push(end);
    assert forall |j:int| 0<=j<code.len() implies
        tag(#[trigger] code@[j])<=84 && !closer(code@[j])
            && (j<head.len() ==> tag(code@[j])!=70 && tag(code@[j])!=69) by {
        if j<head.len() {
            let k = j/2;
            let s = program@[k];
            events(program@,args,k);
            assert(placed(s,head,2*k));
            fields((s.event+28) as u32,s.dest,s.lhs,s.rhs);
            fields(46,s.lhs,s.rhs,s.event as u8);
            assert(j==2*k || j==2*k+1);
        }
    }
    let children:Vec<Proto> = Vec::new();
    assert(eligible(0,children@,code@));
    if !specialize_code(0,&children,&mut code) { return Err(()); }
    let ret = code[pos];
    let mut body = Frame{regs:slots,constants:Vec::new(),code,pc:0};
    let call = encode(68,a,b,c,false);
    let mut code = Vec::new();
    code.push(call);
    let mut caller = Frame{regs,constants:Vec::new(),code,pc:0};
    proof {
        assert forall |j:int| 0<=j<program.len() implies
            placed(#[trigger] program@[j],body.code@,2*j) by {
            assert(placed(program@[j],head,2*j));
            assert(body.code@[2*j]==head[2*j] && body.code@[2*j+1]==head[2*j+1]);
        }
        length(program@,args);
        assert(args =~= arguments(input,call,body.regs@.len()));
        simulation(program@,args,body.constants@,body.code@,0);
        same_results(long,ret,eval(program@,args).unwrap(),0);
    }
    invoke_fixed(&mut caller,&mut body,i)?;
    let ghost output = eval(program@,args).unwrap();
    assert forall |j:int| 0<=j<input.len() implies #[trigger] caller.regs@[j] ==
        result(input,a,b,c,output,d,r,j) by {
        assert(caller.regs@[j] == crate::placed(input,call,output,ret,j));
    }
    Ok(caller.regs)
}
}

#[path = "upvalues.rs"]
mod upvalues;
