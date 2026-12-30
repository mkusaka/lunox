//! Compile a fixed integer binary callee and run it from its caller.
use super::*;

#[path = "abc.rs"]
mod encoding;
use encoding::encode;

verus! {
spec fn admitted(regs:Seq<Value>,a:u8,event:usize,d:u8,count:u8) -> bool {
    &&& d <= 2 && a + 3 <= regs.len()
    &&& count > 0 && a+count-1 <= regs.len()
    &&& 6 <= event <= 17 && event != 10 && event != 11
    &&& regs[a+1] is Int && regs[a+2] is Int
    &&& (event == 9 || event == 12) ==> regs[a+2]->Int_0 != 0
}

// Results can replace the function and either or both arguments.
// Only the first result is present. Other requested slots get nil.
// Even for a discarded return the VM clears dead high temporaries.
spec fn transferred(regs:Seq<Value>,a:u8,event:usize,count:u8,j:int) -> Value {
    if j == a && count > 1 { binary(event,regs[a+1],regs[a+2]) }
    else if j >= a+3 || a <= j < a+count-1 { Nil }
    else { regs[j] }
}

proof fn callee_run(input:Seq<Value>,call:u32,body:&Frame,a:u8,event:usize,d:u8,count:u8)
    requires
        admitted(input,a,event,d,count),
        tag(call)==68, a_of(call)==a, b_of(call)==3, c_of(call)==count,
        body.regs.len()==3, body.code.len()==4,
        placed(Assignment{event,dest:d,lhs:0,rhs:1},body.code@,0),
        tag(body.code@[2])==72, a_of(body.code@[2])==d,
    ensures ({
        let run = after_body(input,call,body,1);
        run.is_some() && run.unwrap().1==2 && run.unwrap().0.len()==3
            && run.unwrap().0[d as int] == binary(event,input[a+1],input[a+2])
    }),
{
    let stmt = Assignment {event,dest:d,lhs:0,rhs:1};
    let args = arguments(input,call,3);
    assert(args[0] == input[a+1] && args[1] == input[a+2]);
    single(stmt,args,body.constants@,body.code@,0);
    reveal_with_fuel(trace,2);
    assert(assign(stmt,args)[d as int] == binary(event,input[a+1],input[a+2]));
}

// d=0 or d=1 implements assignment to a formal before returning it.
// d=2 returns a fresh expression result. No callee result or execution
// trace is supplied to the proof.
fn run(mut caller:Frame,a:u8,event:usize,d:u8,count:u8) -> (out:Result<Frame>)
    requires admitted(caller.regs@,a,event,d,count),
        caller.pc < caller.code.len(),
        ({
            let w = caller.code@[caller.pc as int];
            tag(w)==68 && a_of(w)==a && b_of(w)==3 && c_of(w)==count
        }),
    ensures
        out.is_ok(), out.unwrap().pc==caller.pc+1,
        out.unwrap().regs.len()==caller.regs.len(),
        out.unwrap().constants@==caller.constants@,
        out.unwrap().code@==caller.code@,
        forall |j:int| 0 <= j < caller.regs.len() ==> #[trigger] out.unwrap().regs@[j]
            == transferred(caller.regs@,a,event,count,j),
{
    let ghost input = caller.regs@;
    let call = caller.code[caller.pc];

    let mut code = Vec::new();
    if !emit_register(&mut code,event,d,0,1) { return Err(()); }
    code.push(encode(72,d,2,0,false));
    code.push(encode(71,0,1,0,false));
    let mut regs = Vec::new();
    regs.push(Nil);
    regs.push(Nil);
    regs.push(Nil);
    let mut body = Frame{regs,constants:Vec::new(),code,pc:0};
    proof { callee_run(input,call,&body,a,event,d,count); }
    let ghost ret = body.code@[2];
    let ghost completed = after_body(input,call,&body,1).unwrap().0;
    invoke_fixed(&mut caller,&mut body,1)?;
    assert forall |j:int| 0 <= j < input.len() implies #[trigger] caller.regs@[j]
            == transferred(input,a,event,count,j) by {
        assert(caller.regs@[j] == crate::placed(input,call,completed,ret,j));
    }
    Ok(caller)
}

fn return_one(regs:Vec<Value>,a:u8,event:usize,d:u8) -> (out:Result<Value>)
    requires admitted(regs@,a,event,d,2),
    ensures out==Ok(binary(event,regs@[a+1],regs@[a+2])),
{
    let mut code = Vec::new();
    code.push(encode(68,a,3,2,false));
    code.push(encode(72,a,2,0,false));
    code.push(encode(71,0,1,0,false));
    let caller = Frame{regs,constants:Vec::new(),code,pc:0};
    let mut caller = run(caller,a,event,d,2)?;
    let ret = caller.fetch()?;
    if ret.0 & 127 != 72 { return Err(()); }
    caller.read(ret.a())
}

// The compiled caller is function(f,x,y) x=f(x,y); return x end,
// or the corresponding assignment to y. The function token is resolved
// to one of the three compiled bodies above. Both frames can overwrite
// an input, independently. No result list or execution trace is given.
fn overwrite(token:u64,x:i64,y:i64,event:usize,d:u8,to:u8) -> (out:Result<Value>)
    requires
        1 <= to <= 2, d <= 2,
        6 <= event <= 17 && event != 10 && event != 11,
        (event==9 || event==12) ==> y != 0,
    ensures out==Ok(binary(event,Value::Int(x),Value::Int(y))),
{
    let mut regs = Vec::new();
    regs.push(Value::Opaque(token));
    regs.push(Value::Int(x));
    regs.push(Value::Int(y));
    regs.push(Nil);
    regs.push(Nil);
    regs.push(Nil);
    let mut code = Vec::new();
    code.push(encode(0,3,0,0,false));
    code.push(encode(0,4,1,0,false));
    code.push(encode(0,5,2,0,false));
    code.push(encode(68,3,3,2,false));
    code.push(encode(0,to,3,0,false));
    code.push(encode(72,to,2,0,false));
    code.push(encode(71,0,1,0,false));
    let mut caller = Frame{regs,constants:Vec::new(),code,pc:0};
    step(&mut caller)?;
    step(&mut caller)?;
    step(&mut caller)?;
    assert(caller.regs@[3] == Value::Opaque(token));
    assert(caller.regs@[4] == Value::Int(x) && caller.regs@[5] == Value::Int(y));
    let mut caller = run(caller,3,event,d,2)?;
    assert(caller.regs@[3] == binary(event,Value::Int(x),Value::Int(y)));
    step(&mut caller)?;
    let ret = caller.fetch()?;
    if ret.0 & 127 != 72 { return Err(()); }
    caller.read(ret.a())
}
}
