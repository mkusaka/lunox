//! Transfer a straight-line callee through a fixed-arity call.
use super::*;
// Specialization and publication inspect the same model prototype.
pub(crate) use crate::bindings::LoweringProto as Proto;

#[path = "../../src/kernels/sequence.rs"]
mod kernels;
pub(crate) use kernels::*;

verus! {
pub(crate) open spec fn closer(w:u32) -> bool {
    tag(w)==55 || tag(w)==75
}

pub(crate) open spec fn rewritten(w:u32,v:u32) -> bool {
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

proof fn same_results(w:u32,v:u32,regs:Seq<Value>,j:int)
    requires j>=0, rewritten(w,v), fixed_return(w,regs.len() as int),
    ensures fixed_return(v,regs.len() as int), result_at(regs,w,j)==result_at(regs,v,j),
{
}

// Only direct children and the in_stack bit affect specialization.
pub(crate) struct Upvalue { pub(crate) in_stack:bool, pub(crate) index:u8, pub(crate) kind:u8 }

pub(crate) open spec fn uncaptured(slots:Seq<Upvalue>) -> bool {
    forall |j:int| 0<=j<slots.len() ==> !slots[j].in_stack
}

pub(crate) open spec fn eligible(flags:u8,children:Seq<Proto>,code:Seq<u32>) -> bool {
    flags <= 2
        && (forall |j:int| 0<=j<children.len() ==> uncaptured(children[j].upvalues@))
        && (forall |j:int| 0<=j<code.len() ==> !closer(#[trigger] code[j]))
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
pub(crate) mod upvalues;
