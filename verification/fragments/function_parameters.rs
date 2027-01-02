//! Source parameter names and the real frame's value prefix.
use super::*;
use super::statement::{begins, block_run, linear_block_run, parameter_slots};
use super::function_body::{body_adjustment, body_returns, compiled_block_returns, function_body_words};

#[path = "../../src/kernels/function_parameters.rs"]
pub(super) mod kernels;

verus! {

pub(crate) open spec fn min_int(a:int,b:int) -> int { if a<b { a } else { b } }

pub(crate) open spec fn padded_arg(args:Seq<Value>,i:int) -> Value {
    if 0<=i<args.len() { args[i] } else { Value::Nil }
}

closed spec fn parameter_cells(args:Seq<Value>,fixed:nat) -> Seq<Value> {
    Seq::new(fixed,|i:int| padded_arg(args,i))
}

// Frame slots are fresh cells whose initial contents are the values
// passed to the slot constructor. This model uses their contents directly.
fn parameter_window(args:Vec<Value>, params:&[String], sparse:bool) -> (out:Result<(Vec<(String,usize)>,Vec<Value>)>)
    requires sparse ==> params.len()<=args.len(),
    ensures out.is_ok() ==> ({ let (slots,values)=out.unwrap();
        &&& slots@.len()==params.len()
        &&& forall |i:int| 0<=i<params.len() ==> (#[trigger] slots@[i]).0@==params@[i]@ && slots@[i].1==i
        &&& values@==parameter_cells(args@,params@.len())
    }),
{
    let (n,slots)=kernels::parameter_layout(params)?;
    let fixed=n as usize;
    let mut regs=Vec::new();
    let ghost original=args@;
    let identity=|v:Value| -> (r:Value) ensures r==v {v};
    if sparse {
        let mut args=args;
        let frame = args.as_mut_slice();
        assert(frame@ == original);
        kernels::install_fixed_prefix(frame,fixed,&mut regs,&identity);
        assert forall |i:int| 0<=i<fixed implies #[trigger] regs@[i]==padded_arg(original,i) by {
            assert(identity.ensures((original[i],),regs@[i]));
        }
    } else {
        let _tail=kernels::install_fixed_iter(args,fixed,&mut regs,&identity);
        assert forall |i:int| 0<=i<fixed implies #[trigger] regs@[i]==padded_arg(original,i) by {
            assert(identity.ensures((padded_arg(original,i),),regs@[i]));
        }
    }
    reveal(parameter_cells);
    assert(regs@ =~= parameter_cells(original,fixed as nat));
    Ok((slots,regs))
}

proof fn named_parameters(a:Gen,x:Ctx,c:Snapshot,params:Seq<String>,args:Seq<Value>)
    requires a.scope.fixed==params.len(), params.len()<=a.top<=x.l.regs.len()<=c.0.len(),
        forall |i:int| 0<=i<params.len() ==> (#[trigger] a.scope.locals[i]).1==i
            && a.scope.locals[i].0@==params[i]@,
        c.0.take(params.len() as int)==parameter_cells(args,params.len()),
    ensures forall |i:int| 0<=i<params.len() ==> #[trigger] store(a,x,c).locals[a.scope.locals[i].1 as int]==padded_arg(args,i),
{
    reveal(store);
    assert forall |i:int| 0<=i<params.len() implies #[trigger] store(a,x,c).locals[a.scope.locals[i].1 as int]==padded_arg(args,i) by {
        assert(c.0.take(params.len() as int)[i]==c.0[i]);
    }
}

// Once the call route supplies its argument list, the frame initializer
// needs no distinction between an open result list and fixed arguments.
proof fn parameterized_child(a:Gen,b:Gen,x:Ctx,c:Snapshot,body:Block,params:Seq<String>,args:Seq<Value>)
    requires function_body_words(a,b,body,body_adjustment(a),false), begins(a.code.len() as int,b,x,b.code,c),
        a.scope.fixed==params.len(), params.len()<=a.top<=255, a.top<=x.l.regs.len()<=c.0.len(), a.exits==b.exits,
        forall |i:int| 0<=i<params.len() ==> (#[trigger] a.scope.locals[i]).1==i
            && a.scope.locals[i].0@==params[i]@,
        c.0.take(params.len() as int)==parameter_cells(args,params.len()),
        !x.l.hidden && a.scope.flags!=2 || a.code.len()>0 && tag(a.code[0])==83,
        !close_pending(store(a,x,c).log,a.top), super::super::super::capture::open_below(c.1,a.top),
        linear_block_run(body,a.scope,x,store(a,x,c)).is_some(),
    ensures forall |i:int| 0<=i<params.len() ==> #[trigger] store(a,x,c).locals[a.scope.locals[i].1 as int]==padded_arg(args,i),
        body_returns(b,x,c,a.top,block_run(body,a.scope,x,store(a,x,c))),
{
    named_parameters(a,x,c,params,args);
    compiled_block_returns(a,b,body,body_adjustment(a),false,x,c);
}

} // verus!
