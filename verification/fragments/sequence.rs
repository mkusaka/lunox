//! Transfer a straight-line callee through a fixed-arity call.
use super::*;

verus! {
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
    let ret = match r {
        1 => encode(71,d,r,0,false),
        2 => encode(72,d,r,0,false),
        _ => encode(70,d,r,0,true),
    };
    let ghost head = code@;
    code.push(ret);
    code.push(encode(71,0,1,0,false));
    let mut body = Frame{regs:slots,constants:Vec::new(),code,pc:0};
    let call = encode(68,a,b,c,false);
    let mut code = Vec::new();
    code.push(call);
    let mut caller = Frame{regs,constants:Vec::new(),code,pc:0};
    proof {
        assert forall |j:int| 0<=j<program.len() implies
            placed(#[trigger] program@[j],body.code@,2*j) by {
            assert(placed(program@[j],head,2*j));
        }
        length(program@,args);
        assert(args =~= arguments(input,call,body.regs@.len()));
        simulation(program@,args,body.constants@,body.code@,0);
        assert(fixed_return(ret,args.len() as int));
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
