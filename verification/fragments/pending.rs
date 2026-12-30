//! Pending CLOSE and RETURN across yielding normal close methods.
use super::{CloseStack,Value};
use crate::{sorted,drained,Slot};
use vstd::prelude::*;

verus! {
type Values = Vec<Value>;
type PendingClose = Option<(usize, Option<Values>)>;

enum CloseAction {
    Continue,
    Call(Slot),
    Return(Values),
}

spec fn roots(pending:PendingClose) -> Seq<Value> {
    match pending {
        Some((_,Some(values))) => values@,
        _ => Seq::empty(),
    }
}

spec fn done(values:Option<Values>) -> CloseAction {
    match values {
        Some(list) => CloseAction::Return(list),
        None => CloseAction::Continue,
    }
}

    fn pending_results(pending: &PendingClose) -> (out: &[Value])
        ensures out@==roots(*pending),
    {
        // START RUST
        match pending {
            Some((_, Some(values))) => values.as_slice(),
            _ => &[],
        }
        // END RUST
    }

    fn advance_close(closers: &mut CloseStack, pending: &mut PendingClose) -> (out: CloseAction)
        requires old(closers).registers.len()==old(closers).values.len(),
        ensures ({
            let regs=old(closers).registers@;
            let vals=old(closers).values@;
            let p=*old(pending);
            if p.is_some() && regs.len()>0 && regs.last()>=p.unwrap().0 {
                &&& out==CloseAction::Call(vals.last())
                &&& final(closers).registers@==regs.drop_last()
                &&& final(closers).values@==vals.drop_last()
                &&& *final(pending)==p
            } else {
                &&& out==if p.is_some() {done(p.unwrap().1)} else {CloseAction::Continue}
                &&& final(closers).registers@==regs
                &&& final(closers).values@==vals
                &&& final(pending).is_none()
            }
        }),
    {
        // START RUST
        let Some((level, _)) = pending.as_ref() else {
            return CloseAction::Continue;
        };
        if let Some(value) = closers.pop_from(*level) {
            return CloseAction::Call(value);
        }
        match pending.take() {
            Some((_, Some(values))) => CloseAction::Return(values),
            _ => CloseAction::Continue,
        }
        // END RUST
    }

// A successful method returns control to this state unchanged, regardless
// of its result list or any mutation of the source registers. At each
// interval the frame presents the initial list to the root scanner.
fn run(stack:&mut CloseStack,base:usize,results:Option<Values>) -> (out:(Vec<Value>,CloseAction))
    requires
        old(stack).registers.len()==old(stack).values.len(), sorted(old(stack).registers@),
        results.is_some() ==> base==0,
    ensures ({
        let n=final(stack).registers.len();
        let vals=old(stack).values@;
        let regs=old(stack).registers@;
        &&& out.0.len()+n==regs.len()
        &&& final(stack).values@==vals.take(n as int)
        &&& final(stack).registers@==regs.take(n as int)
        &&& forall |i:int| 0<=i<n ==> #[trigger] regs[i]<base
        &&& drained(regs,vals,base,out.0@)
        &&& out.1==done(results)
        &&& results.is_some() ==> n==0
    }),
{
    let ghost regs=old(stack).registers@;
    let ghost vals=old(stack).values@;
    let ghost initial=Some((base,results));
    let mut pending=Some((base,results));
    let mut calls=Vec::new();
    loop
        invariant
            pending==initial,
            initial==Some((base,results)),
            initial.is_some(), initial.unwrap().0==base,
            initial.unwrap().1.is_some() ==> base==0,
            regs==old(stack).registers@, vals==old(stack).values@,
            sorted(regs), regs.len()==vals.len(),
            stack.registers.len()+calls.len()==regs.len(),
            stack.registers@==regs.take(stack.registers.len() as int),
            stack.values@==vals.take(stack.registers.len() as int),
            drained(regs,vals,base,calls@),
        decreases stack.registers.len(),
    {
        let ghost n=stack.registers.len();
        let action=advance_close(stack,&mut pending);
        let CloseAction::Call(value)=action else {
            assert(n>0 ==> regs[n-1]<base);
            assert forall |i:int| 0<=i<n implies #[trigger] regs[i]<base by {
                if i<n-1 { assert(regs[i]<regs[n-1]); }
            }
            assert(pending.is_none());
            let next=advance_close(stack,&mut pending);
            assert(next==CloseAction::Continue);
            assert(action==done(results));
            assert(results.is_some() ==> n==0);
            return (calls,action);
        };
        let snapshot=pending_results(&pending);
        assert(snapshot@==roots(initial));
        let ghost prefix=calls@;
        let args=crate::close_arguments(value,None);
        assert(args.len()==1);
        calls.push(args[0]);
        assert forall |j:int| 0<=j<calls.len() implies #[trigger] calls@[j]==vals[regs.len()-1-j]
                && regs[regs.len()-1-j]>=base by {
            if j<prefix.len() { assert(prefix[j]==vals[regs.len()-1-j]); }
        }
        assert(stack.registers@ =~= regs.take(n-1));
        assert(stack.values@ =~= vals.take(n-1));
    }
}
}

verus! {
// Successful ordinary callbacks are followed by one failing callback.
// Its registration has already been consumed when unwinding switches
// to the protected path. The latter must also close any outer entries
// below the CLOSE level. A saved RETURN list can never be delivered.
fn interrupted(prefix:&mut super::Stack,stack:&mut CloseStack,base:usize,
               results:Option<Values>,handler:Option<Value>,depth:Option<usize>,
               failure:super::Failure,reports:&Vec<super::Report>)
    -> (out:Option<(Vec<Value>,Vec<super::Call>,Value)>)
    requires
        old(prefix).len()+2<=usize::MAX,
        old(stack).registers.len()==old(stack).values.len(),
        sorted(old(stack).registers@), results.is_some() ==> base==0,
        reports.len()<old(stack).registers.len(), old(stack).registers@[reports.len() as int]>=base,
    ensures
        out.is_some(), final(prefix)@==old(prefix)@,
        final(stack).values.len()==0 && final(stack).registers.len()==0,
        ({
            let (ordinary,protected,error)=out.unwrap();
            let regs=old(stack).registers@;
            let vals=old(stack).values@;
            &&& ordinary.len()>0 && ordinary.len()+protected.len()==vals.len()
            &&& protected.len()==reports.len()
            &&& drained(regs,vals,base,ordinary@)
            &&& super::ordered(protected@,vals.take(reports.len() as int),reports@,failure,handler)
            &&& error==super::chosen(super::latest(failure,reports@,reports@.len()),handler)
            &&& forall |j:int| 0<=j<protected.len() ==>
                #[trigger] protected@[j].value==vals[vals.len()-1-ordinary.len()-j]
        }),
{
    let ghost regs=stack.registers@;
    let ghost vals=stack.values@;
    let mut ordinary=Vec::new();
    let mut pending=Some((base,results));
    while stack.values.len()>reports.len()
        invariant
            regs==old(stack).registers@, vals==old(stack).values@,
            sorted(regs), vals.len()==regs.len(),
            reports.len()<regs.len(), regs[reports.len() as int]>=base,
            reports.len()<=stack.values.len()==stack.registers.len(),
            pending==Some((base,results)),
            stack.registers.len()+ordinary.len()==regs.len(),
            stack.registers@==regs.take(stack.registers.len() as int),
            stack.values@==vals.take(stack.values.len() as int),
            drained(regs,vals,base,ordinary@),
        decreases stack.values.len(),
    {
        let ghost n=stack.values.len();
        assert(regs[n-1]>=base);
        let CloseAction::Call(value)=advance_close(stack,&mut pending) else {return None;};
        let snapshot=pending_results(&pending);
        assert(snapshot@==roots(Some((base,results))));
        let ghost before=ordinary@;
        let args=crate::close_arguments(value,None);
        assert(args.len()==1);
        ordinary.push(args[0]);
        assert forall |j:int| 0<=j<ordinary.len() implies
            #[trigger] ordinary@[j]==vals[regs.len()-1-j] && regs[regs.len()-1-j]>=base by {
            if j<before.len() { assert(before[j]==vals[regs.len()-1-j]); }
        }
        assert(stack.values@ =~= vals.take(n-1));
        assert(stack.registers@ =~= regs.take(n-1));
    }
    let (calls,error)=super::unwind(prefix,stack,handler,depth,failure,reports)?;
    assert forall |j:int| 0<=j<calls.len() implies
        #[trigger] calls@[j].value==vals[vals.len()-1-ordinary.len()-j] by {
        assert(calls@[j].method==super::target(reports@[j].method));
    }
    Some((ordinary,calls,error))
}
}

verus! {
// Here the Slot projection denotes the current contents of a register
// after all callbacks, independently of the original snapshot.
fn live_result(cell:&Slot) -> (value:Value)
    ensures value==*cell,
{
    *cell
}

    fn commit_return(start: usize, regs: &[Slot], values: &mut [Value]) -> (out: Option<()>)
        ensures
            out.is_some() == (start+old(values).len()<=regs.len()),
            final(values).len()==old(values).len(),
            out.is_none() ==> final(values)@==old(values)@,
            out.is_some() ==> forall |j:int| 0<=j<old(values).len() ==>
                #[trigger] final(values)@[j]==regs@[start+j],
    {
        // START RUST
        let end = start.checked_add(values.len())?;
        if end > regs.len() {
            return None;
        }
        let mut i = 0;
        while i < values.len()
            invariant
                i<=values.len()==old(values).len(),
                start+values.len()==end<=regs.len(),
                forall |j:int| 0<=j<i ==> #[trigger] values@[j]==regs@[start+j],
            decreases values.len()-i,
        {
            values[i] = live_result(&regs[start + i]);
            i += 1;
        }
        Some(())
        // END RUST
    }

// The original return values are roots across the full close sequence.
// The returned arity comes from that sequence, but each position is
// sampled from the register bank after the last successful callback.
fn complete_return(stack:&mut CloseStack,results:Values,start:usize,regs:&[Slot])
    -> (out:Option<(Vec<Value>,Values)>)
    requires
        old(stack).registers.len()==old(stack).values.len(),
        sorted(old(stack).registers@),
        start+results.len()<=regs.len(),
    ensures
        out.is_some(),
        final(stack).registers.len()==0 && final(stack).values.len()==0,
        drained(old(stack).registers@,old(stack).values@,0,out.unwrap().0@),
        out.unwrap().1.len()==results.len(),
        forall |j:int| 0<=j<results.len() ==>
            #[trigger] out.unwrap().1@[j]==regs@[start+j],
{
    let (calls,action)=run(stack,0,Some(results));
    let CloseAction::Return(mut values)=action else {return None;};
    commit_return(start,regs,&mut values)?;
    Some((calls,values))
}
}
