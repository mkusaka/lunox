//! Protected coroutine unwinding. Error values and handler identities are
//! opaque. Unrelated frames neither catch errors nor own a close message.
use super::{CloseStack,Value};
use vstd::prelude::*;

verus! {
// Token 0 projects the literal used for a missing protected object.
// User replies may contain the same string.
fn bytes(text:&str) -> (out:Value)
    requires text@=="<no error object>"@,
    ensures out==Value::Token(0),
{
    Value::Token(0)
}

    fn at(values: &[Value], i: usize) -> (out: Value)
        ensures out==if i<values.len() {values@[i as int]} else {Value::Nil},
    {
        // START RUST
        values.get(i).cloned().unwrap_or(Value::Nil)
        // END RUST
    }

struct Frame {
    closing:Option<usize>,
}
impl Frame {
    fn normal_close(&self) -> (out:bool)
        ensures out==self.closing.is_some(),
    {
        self.closing.is_some()
    }
}

enum Activation {
    Lua(Frame),
    Other,
    Protected(Option<Value>,Option<usize>),
    Closing(Value,String),
}
type Stack=Vec<Activation>;
enum ByteExit { TailCall(Value,Vec<Value>) }

spec fn boundary(stack:Seq<Activation>,n:nat) -> Option<(usize,Option<usize>)>
    decreases n,
{
    if n==0 || n>stack.len() { None }
    else if let Activation::Protected(_,base)=stack[n-1] {
        Some(((n-1) as usize,base))
    } else { boundary(stack,(n-1) as nat) }
}

    fn charged_boundary(index: usize, base: Option<usize>) -> (out: bool)
        ensures out==(index==0 || base.is_none()),
    {
        // START RUST
        index == 0 || base.is_none()
        // END RUST
    }

spec fn charges(stack:Seq<Activation>,n:nat) -> nat
    decreases n,
{
    if n==0 || n>stack.len() {0}
    else {
        let prev=charges(stack,(n-1) as nat);
        if let Activation::Protected(_,base)=stack[n-1] {
            if n==1 || base.is_none() {prev+1} else {prev}
        } else {prev}
    }
}

    fn charged_depth(stack: &[Activation]) -> (out: usize)
        ensures out==charges(stack@,stack@.len()), out<=stack.len(),
    {
        // START RUST
        let mut i = stack.len();
        let mut count = 0;
        while i != 0
            invariant
                count+i<=stack.len(),
                count+charges(stack@,i as nat)==charges(stack@,stack@.len()),
            decreases i,
        {
            i -= 1;
            let Activation::Protected(_, base) = &stack[i] else {
                continue;
            };
            if charged_boundary(i, *base) {
                count += 1;
            }
        }
        count
        // END RUST
    }

// The nearest protected activation is the only one removed when an
// error unwinds a suffix. Its saved C base still catches after a yield,
// but only a fresh request at index zero has a native charge.
proof fn discharge(stack:Seq<Activation>,n:nat)
    requires n<=stack.len(), stack.len()<=usize::MAX,
    ensures match boundary(stack,n) {
        None => charges(stack,n)==0,
        Some((i,base)) => i<n && charges(stack,n)==charges(stack,i as nat)
            + (if i==0 || base.is_none() {1nat} else {0nat}),
    },
    decreases n,
{
    if n>0 {
        if let Activation::Protected(_,base)=stack[n-1] {
            assert(((n-1) as usize) as int==n-1);
        } else {
            discharge(stack,(n-1) as nat);
        }
    }
}

    fn protected_boundary(stack: &[Activation]) -> (out: Option<(usize, Option<usize>)>)
        ensures out==boundary(stack@,stack@.len()),
    {
        // START RUST
        let mut i = stack.len();
        while i != 0
            invariant
                i<=stack.len(),
                boundary(stack@,i as nat)==boundary(stack@,stack@.len()),
            decreases i,
        {
            i -= 1;
            if let Activation::Protected(_, base) = &stack[i] {
                return Some((i, *base));
            }
        }
        None
        // END RUST
    }

// Suspended handlers still catch but cost no native call on resume.
// Only a native call opened above the current floor can discharge a
// count. The normal-return and error paths use this same transition.
fn leave_native_boundary(
    native_depth: &mut usize, floor: usize, index: usize, base: Option<usize>,
)
    requires floor <= *old(native_depth),
    ensures
        floor <= *final(native_depth) <= *old(native_depth),
        *final(native_depth) == if *old(native_depth) > floor && (index == 0 || base.is_none()) {
            *old(native_depth) - 1
        } else {
            *old(native_depth) as int
        },
{
    if *native_depth > floor && charged_boundary(index, base) {
        *native_depth -= 1;
    }
}

// A successful admission increments the live charge. The new boundary
// is charged, so returning or catching at it repays exactly that increment.
fn complete_new_protected_boundary(
    native_depth: &mut usize, floor: usize, index: usize, base: Option<usize>,
) -> (entered: bool)
    requires
        floor <= *old(native_depth) < usize::MAX,
        index == 0 || base.is_none(),
    ensures
        entered == (*old(native_depth) + 1 < 200),
        *final(native_depth) == *old(native_depth),
{
    if *native_depth + 1 >= 200 {
        false
    } else {
        *native_depth += 1;
        leave_native_boundary(native_depth, floor, index, base);
        true
    }
}

// Replaying a parked stack begins at the resume frame's single native
// charge. Unwinding any number of parked handlers at that floor cannot
// reduce it, even for frames that were charged before suspending.
fn unwind_parked_boundaries(
    native_depth: &mut usize, floor: usize, parked: &[(usize, Option<usize>)],
)
    requires *old(native_depth) == floor,
    ensures *final(native_depth) == floor,
{
    let mut i = parked.len();
    while i != 0
        invariant i <= parked.len(), *native_depth == floor,
        decreases i,
    {
        i -= 1;
        let (index, base) = parked[i];
        leave_native_boundary(native_depth, floor, index, base);
    }
}

fn protected_entry_depth(
    native_depth: &mut usize, parked: &[Activation], synchronous: bool,
) -> (floor: usize)
    requires
        synchronous ==> *old(native_depth) + parked@.len() <= usize::MAX,
        !synchronous ==> *old(native_depth) < usize::MAX,
    ensures
        synchronous ==> floor == *old(native_depth)
            && *final(native_depth) == floor + charges(parked@, parked@.len()),
        !synchronous ==> floor == *old(native_depth) + 1
            && *final(native_depth) == floor,
{
    if synchronous {
        let outer = *native_depth;
        *native_depth += charged_depth(parked);
        outer
    } else {
        *native_depth += 1;
        *native_depth
    }
}

// Synchronous handlers project active normal closes into native depth.
// Coroutine dispatch already charged those calls before the failure.
fn protected_recovery_depth(
    native_depth: &mut usize, floor: usize, normal_closes: usize,
    message_handler: bool, coroutine_resume: bool, pending_closer: bool,
) -> (handler_depth: Option<usize>)
    requires
        floor <= *old(native_depth),
        message_handler && !coroutine_resume ==> *old(native_depth) + normal_closes <= usize::MAX,
        coroutine_resume && pending_closer ==> floor < usize::MAX,
    ensures
        message_handler && !coroutine_resume
            ==> handler_depth == Some((*old(native_depth) + normal_closes) as usize),
        message_handler && coroutine_resume ==> handler_depth == Some(*old(native_depth)),
        !message_handler ==> handler_depth.is_none(),
        !coroutine_resume ==> *final(native_depth) == *old(native_depth),
        coroutine_resume && !pending_closer ==> *final(native_depth) == floor,
        coroutine_resume && pending_closer ==> *final(native_depth) == floor + 1,
{
    let handler_depth = if message_handler {
        let failing_depth = *native_depth;
        if !coroutine_resume {
            *native_depth += normal_closes;
        }
        let observed = *native_depth;
        *native_depth = failing_depth;
        Some(observed)
    } else {
        None
    };
    if coroutine_resume {
        *native_depth = floor;
        if pending_closer {
            *native_depth += 1;
        }
    }
    handler_depth
}

// A named call contributes one logical native level only during coroutine
// execution. A caller supplies the frame's single outstanding marker.
fn begin_native_dispatch(
    native_depth: &mut usize, marker: &mut bool, resumed: bool, named: bool,
) -> (admitted: bool)
    requires !*old(marker), *old(native_depth) < usize::MAX,
    ensures
        admitted == (!resumed || !named || *old(native_depth) + 1 < 200),
        *final(marker) == (resumed && named && admitted),
        *final(native_depth) == if *final(marker) {
            *old(native_depth) + 1
        } else {
            *old(native_depth) as int
        },
{
    if resumed && named {
        if *native_depth + 1 >= 200 {
            return false;
        }
        *native_depth += 1;
        *marker = true;
    }
    true
}

fn end_native_dispatch(native_depth: &mut usize, marker: &mut bool, floor: usize)
    requires floor <= *old(native_depth),
    ensures
        !*final(marker),
        floor <= *final(native_depth),
        *final(native_depth) == if *old(marker) && *old(native_depth) > floor {
            *old(native_depth) - 1
        } else {
            *old(native_depth) as int
        },
{
    let pending = *marker;
    *marker = false;
    if pending && *native_depth > floor {
        *native_depth -= 1;
    }
}

// A normal return to this same frame balances the dispatch charge
// when the intervening callee has balanced its own native operations.
fn balanced_native_dispatch(
    native_depth: &mut usize, floor: usize, resumed: bool, named: bool,
) -> (admitted: bool)
    requires floor <= *old(native_depth) < usize::MAX,
    ensures
        admitted == (!resumed || !named || *old(native_depth) + 1 < 200),
        *final(native_depth) == *old(native_depth),
{
    let mut pending = false;
    let admitted = begin_native_dispatch(native_depth, &mut pending, resumed, named);
    if admitted {
        end_native_dispatch(native_depth, &mut pending, floor);
    }
    admitted
}

// A saved continuation can carry markers from many calls on the previous
// native stack. Replaying their returns at the restored floor clears each
// marker without charging or repaying any of those calls a second time.
fn replay_parked_dispatch_returns(native_depth: &mut usize, floor: usize, markers: &mut [bool])
    requires *old(native_depth) == floor,
    ensures
        *final(native_depth) == floor,
        final(markers)@.len() == old(markers)@.len(),
        forall|j: int| 0 <= j < final(markers)@.len() ==> !(#[trigger] final(markers)@[j]),
{
    let mut i = 0;
    while i < markers.len()
        invariant
            i <= markers.len(),
            markers@.len() == old(markers)@.len(),
            *native_depth == floor,
            forall|j: int| 0 <= j < i ==> !(#[trigger] markers@[j]),
        decreases markers.len() - i,
    {
        let mut pending = markers[i];
        end_native_dispatch(native_depth, &mut pending, floor);
        markers[i] = pending;
        i += 1;
    }
}

enum ResumeExit {
    Yield,
    Return,
    Failure,
}

enum DispatchStorage {
    Suspended,
    Discarded,
    Failed,
}

// A stopped resume restores its caller's native depth before publishing
// the coroutine state. Stored markers carry no native charges into it.
fn leave_dispatch_resume(
    native_depth: &mut usize, outer: usize, stop: ResumeExit,
) -> (state: DispatchStorage)
    ensures
        *final(native_depth) == outer,
        matches!(state, DispatchStorage::Suspended) == matches!(stop, ResumeExit::Yield),
        matches!(state, DispatchStorage::Discarded) == matches!(stop, ResumeExit::Return),
        matches!(state, DispatchStorage::Failed) == matches!(stop, ResumeExit::Failure),
{
    *native_depth = outer;
    match stop {
        ResumeExit::Yield => DispatchStorage::Suspended,
        ResumeExit::Return => DispatchStorage::Discarded,
        ResumeExit::Failure => DispatchStorage::Failed,
    }
}

// The budget after resume depends on the floor, not on how many
// suspended pcall/xpcall records are still available to catch errors.
proof fn resumed_native_budget(outer: nat, parked: Seq<Activation>, extra: nat)
    requires outer + 1 < 200,
    ensures
        (outer + 1 + extra < 200) <==> extra <= 198 - outer,
        outer == 1 ==> ((outer + 1 + extra < 200) <==> extra <= 197),
{}

// Count the suffix of active normal closes. A protected failure
// cancels the earlier native charge before any recovery callbacks.
spec fn depth(stack:Seq<Activation>,n:nat) -> nat
    decreases n,
{
    if n==0 || n>stack.len() {0}
    else {
        let prev=depth(stack,(n-1) as nat);
        match stack[n-1] {
            Activation::Closing(..) | Activation::Protected(..) => 0,
            Activation::Lua(frame) => if frame.closing.is_some() {prev+1} else {prev},
            _ => prev,
        }
    }
}

    fn normal_close_depth(stack: &[Activation]) -> (out: usize)
        ensures out==depth(stack@,stack@.len()), out<=stack.len(),
    {
        // START RUST
        let mut i = stack.len();
        let mut count = 0;
        while i != 0
            invariant
                count+i<=stack.len(),
                count+depth(stack@,i as nat)==depth(stack@,stack@.len()),
            decreases i,
        {
            i -= 1;
            match &stack[i] {
                Activation::Closing(..) | Activation::Protected(..) => return count,
                Activation::Lua(frame) if frame.normal_close() => count += 1,
                _ => {}
            }
        }
        count
        // END RUST
    }

    fn recovery_handler(frame: &Activation, resumed: bool) -> (out: Option<Value>)
        ensures out == match *frame {
            Activation::Protected(handler,_) if !resumed => handler,
            _ => None,
        },
    {
        // START RUST
        if resumed {
            return None;
        }
        match frame {
            Activation::Protected(handler, _) => handler.clone(),
            _ => None,
        }
        // END RUST
    }

spec fn target(method:Option<Value>) -> Value {
    match method {Some(f)=>f,None=>Value::Nil}
}

    fn suspend_closer(
        stack: &mut Stack,
        method: Option<Value>,
        value: Value,
        error: Value,
        message: String,
    ) -> (out: ByteExit)
        requires old(stack).len()<usize::MAX,
        ensures
            final(stack)@==old(stack)@.push(Activation::Closing(error,message)),
            out->TailCall_0==target(method), out->TailCall_1@==seq![value,error],
    {
        // START RUST
        stack.push(Activation::Closing(error.clone(), message));
        ByteExit::TailCall(
            method.unwrap_or(Value::Nil),
            super::close_arguments(value, Some(error)),
        )
        // END RUST
    }

    fn resume_closer(
        stack: &mut Stack,
        pending: &mut Option<Value>,
        resumed: &mut bool,
    ) -> (out: Option<String>)
        ensures ({
            let s=old(stack)@;
            if s.len()>0 && s.last() is Closing {
                &&& out==Some(s.last()->Closing_1)
                &&& final(stack)@==s.drop_last()
                &&& *final(pending)==Some(s.last()->Closing_0)
                &&& *final(resumed)
            } else {
                &&& out.is_none() && final(stack)@==s
                &&& *final(pending)==*old(pending) && *final(resumed)==*old(resumed)
            }
        }),
    {
        // START RUST
        if !matches!(stack.last(), Some(Activation::Closing(..))) {
            return None;
        }
        let Activation::Closing(error, message) = stack.pop()? else {
            return None;
        };
        *resumed = true;
        *pending = Some(error);
        Some(message)
        // END RUST
    }
}

verus! {
proof fn nearest(stack:Seq<Activation>,n:nat)
    requires n<=stack.len()<=usize::MAX,
    ensures match boundary(stack,n) {
        None => forall |j:int| 0<=j<n ==> !(stack[j] is Protected),
        Some((i,base)) => i<n && stack[i as int] is Protected
            && stack[i as int]->Protected_1==base
            && (forall |j:int| i<j<n ==> !(stack[j] is Protected)),
    },
    decreases n,
{
    if n>0 && !(stack[n-1] is Protected) { nearest(stack,(n-1) as nat); }
}

proof fn append(s:Seq<Activation>,f:Activation,n:nat)
    requires n<=s.len(),
    ensures boundary(s.push(f),n)==boundary(s,n),
    decreases n,
{
    if n>0 && !(s[n-1] is Protected) { append(s,f,(n-1) as nat); }
}

// Return from a nested closer. Its saved error can be distinct from the
// suspended outer one. Consume both in LIFO order without reapplying the
// protected handler or overwriting the message of the older activation.
fn nested(stack:&mut Stack,first:Value,second:Value,a:String,b:String,pending:&mut Option<Value>)
    -> (out:Option<(String,String)>)
    requires old(stack).len()+2<=usize::MAX,
    ensures out==Some((b,a)), *final(pending)==Some(first), final(stack)@==old(stack)@,
{
    suspend_closer(stack,Some(Value::Token(0)),Value::Token(1),first,a);
    suspend_closer(stack,Some(Value::Token(0)),Value::Token(1),second,b);
    let mut resumed=false;
    let inner=resume_closer(stack,pending,&mut resumed)?;
    assert(resumed && *pending==Some(second));
    resumed=false;
    let outer=resume_closer(stack,pending,&mut resumed)?;
    assert(resumed);
    Some((inner,outer))
}

#[derive(Clone,Copy)]
struct Failure {
    raw:Value,
    handled:Value,
}

#[derive(Clone,Copy)]
struct Report {
    method:Option<Value>,
    replacement:Option<Failure>,
}

struct Call {
    method:Value,
    value:Value,
    error:Value,
    handler:Option<Value>,
}

spec fn chosen(error:Failure,handler:Option<Value>) -> Value {
    if handler.is_some() {error.handled} else {error.raw}
}

spec fn latest(initial:Failure,reports:Seq<Report>,n:nat) -> Failure
    decreases n,
{
    if n==0 { initial }
    else if reports[n-1].replacement.is_some() { reports[n-1].replacement.unwrap() }
    else { latest(initial,reports,(n-1) as nat) }
}

spec fn ordered(calls:Seq<Call>,items:Seq<Value>,reports:Seq<Report>,initial:Failure,handler:Option<Value>) -> bool {
    forall |j:int| 0<=j<calls.len() ==> (
        #[trigger] calls[j].method==target(reports[j].method)
        && calls[j].value==items[items.len()-1-j]
        && calls[j].error==chosen(latest(initial,reports,j as nat),handler)
        && calls[j].handler==(if reports[j].replacement.is_some() {handler} else {None}))
}

// The stack prefix can contain other protected or suspended calls.
// A successful close resumes the saved error even if nested calls
// changed the current pending slot. A fresh error starts recovery again.
fn unwind(prefix:&mut Stack,closers:&mut CloseStack,handler:Option<Value>,base:Option<usize>,
          initial:Failure,reports:&Vec<Report>) -> (out:Option<(Vec<Call>,Value)>)
    requires
        old(prefix).len()+2<=usize::MAX,
        old(closers).values.len()==reports.len()==old(closers).registers.len(),
    ensures
        final(prefix)@==old(prefix)@,
        final(closers).values.len()==0 && final(closers).registers.len()==0,
        out.is_some(), out.unwrap().0.len()==reports.len(),
        ordered(out.unwrap().0@,old(closers).values@,reports@,initial,handler),
        out.unwrap().1==chosen(latest(initial,reports@,reports@.len()),handler),
{
    let marker=Activation::Protected(handler,base);
    let index=prefix.len();
    prefix.push(marker);
    let mut current=chosen_exec(initial,recovery_handler(&prefix[index],false));
    let mut calls=Vec::new();
    let ghost items=closers.values@;
    while calls.len()<reports.len()
        invariant
            prefix@==old(prefix)@.push(Activation::Protected(handler,base)),
            index==old(prefix).len(), index+2<=usize::MAX,
            calls.len()<=reports.len()==items.len(),
            items==old(closers).values@,
            closers.values.len()==closers.registers.len()==reports.len()-calls.len(),
            closers.values@==items.take(closers.values.len() as int),
            ordered(calls@,items,reports@,initial,handler),
            current==chosen(latest(initial,reports@,calls@.len()),handler),
        decreases reports.len()-calls.len(),
    {
        let i=calls.len();
        let report=reports[i];
        let resource=closers.pop_from(0)?;
        assert(resource==items[items.len()-1-i]);
        assert(closers.values@ =~= items.take(closers.values.len() as int));
        let ghost saved=prefix@;
        let request=suspend_closer(prefix,report.method,resource,current,String::new());
        let ByteExit::TailCall(method,args)=request;
        let mut resumed=false;
        let mut pending=None;
        match report.replacement {
            None => {
                resume_closer(prefix,&mut pending,&mut resumed)?;
            }
            Some(_) => {
                // The failed callback was above the original boundary.
                proof { append(saved,prefix@.last(),saved.len()); }
                assert(boundary(prefix@,prefix@.len())==Some((index,base)));
                prefix.pop();
            }
        }
        let (at,_)=protected_boundary(prefix)?;
        assert(at==index);
        let apply=recovery_handler(&prefix[at],resumed);
        current=match report.replacement {
            None => pending?,
            Some(error) => chosen_exec(error,apply),
        };
        let ghost prior=calls@;
        calls.push(Call{method,value:args[0],error:args[1],handler:apply});
        assert forall |j:int| 0<=j<calls.len() implies (
            #[trigger] calls@[j].method==target(reports@[j].method)
            && calls@[j].value==items[items.len()-1-j]
            && calls@[j].error==chosen(latest(initial,reports@,j as nat),handler)
            && calls@[j].handler==(if reports@[j].replacement.is_some() {handler} else {None})) by {
            if j<i { assert(prior[j].method==target(reports@[j].method)); }
        }
    }
    prefix.pop();
    Some((calls,current))
}

fn chosen_exec(error:Failure,handler:Option<Value>) -> (out:Value)
    ensures out==chosen(error,handler),
{
    if handler.is_some() { error.handled } else { error.raw }
}
}

#[path = "pending.rs"]
mod pending;

#[path = "ordinary.rs"]
mod ordinary;

#[path = "retry.rs"]
mod retry;

// Each item describes a protected call made from a suspended close
// callback. The youngest request is first, so a completed trace can be
// compared pointwise to its inputs. Transient errors from nested calls
// may overwrite pending before the next resume.
verus! {
struct Pause {
    resource:Value,
    method:Option<Value>,
    error:Value,
    message:String,
    handler:Option<Value>,
    replacement:Option<Value>,
}

type Reply = (Value,Option<String>,Option<Value>);

spec fn receipt(p:Pause) -> Reply {
    match p.replacement {
        Some(raw)=>(raw,None,p.handler),
        None=>(p.error,Some(p.message),None),
    }
}

fn nested_calls(stack:&mut Stack,pauses:&mut Vec<Pause>,pending:&mut Option<Value>)
    -> (out:Option<Vec<Reply>>)
    requires old(stack).len()+2*old(pauses).len()<=usize::MAX,
    ensures
        final(stack)@==old(stack)@,
        final(pauses).len()==0,
        out.is_some(),out.unwrap().len()==old(pauses).len(),
        forall |i:int| 0<=i<old(pauses).len() ==> #[trigger] out.unwrap()@[i]==receipt(old(pauses)@[i]),
        old(pauses).len()==0 ==> *final(pending)==*old(pending),
        old(pauses).len()>0 ==> *final(pending)==Some(receipt(old(pauses)@.last()).0),
    decreases old(pauses).len(),
{
    if pauses.is_empty() {return Some(Vec::new());}
    let ghost source=pauses@;
    let item=pauses.pop()?;
    let index=stack.len();
    stack.push(Activation::Protected(item.handler,Some(index)));
    let ghost mark=stack@;
    let request=suspend_closer(stack,item.method,item.resource,item.error,item.message);
    let ByteExit::TailCall(method,args)=request;
    assert(method==target(item.method) && args@==seq![item.resource,item.error]);
    let ghost parked=stack@;
    let mut trace=nested_calls(stack,pauses,pending)?;
    assert(stack@==parked);
    proof {append(mark,parked.last(),mark.len());}
    let (at,base)=protected_boundary(stack)?;
    assert(at==index && base==Some(index));
    let mut resumed=false;
    let message=match item.replacement {
        Some(raw)=>{
            stack.pop();
            *pending=Some(raw);
            None
        }
        None=>Some(resume_closer(stack,pending,&mut resumed)?),
    };
    assert(stack@==mark);
    let handler=recovery_handler(&stack[at],resumed);
    stack.pop();
    let error=(*pending)?;
    let ghost before=trace@;
    trace.push((error,message,handler));
    assert forall |i:int| 0<=i<source.len() implies #[trigger] trace@[i]==receipt(source[i]) by {
        if i<before.len() {
            assert(before[i]==receipt(source.drop_last()[i]));
        }
    }
    Some(trace)
}
}

// coroutine.close drops the suspended marker without resuming its
// original error. Assume no younger frame contributes a cleanup error.
// The projected frame has one attempted closer and an arbitrary remainder.
verus! {
fn abandon(stack:&mut Stack,mut closers:CloseStack,old_error:Value,method:Option<Value>,
           reports:&[Option<Value>])
    -> (out:Option<(super::Values,Vec<super::Values>,Option<Value>)>)
    requires
        old(stack).len()<usize::MAX,
        closers.registers.len()==closers.values.len()==reports.len()+1,
    ensures
        out.is_some(),final(stack)@==old(stack)@,
        out.unwrap().0@==seq![closers.values@.last(),old_error],
        out.unwrap().1.len()==reports.len(),
        out.unwrap().2==super::carried(None,reports@,reports.len() as int),
        forall |i:int| 0<=i<reports.len() ==> (#[trigger] out.unwrap().1@[i])@==
            match super::carried(None,reports@,i) {
                Some(e)=>seq![closers.values@[reports.len()-1-i],e],
                None=>seq![closers.values@[reports.len()-1-i]],
            },
{
    let ghost all=closers.values@;
    let resource=closers.pop_from(0)?;
    let action=suspend_closer(stack,method,resource,old_error,String::new());
    let ByteExit::TailCall(_,args)=action;
    let marker=stack.pop()?;
    assert(marker is Closing);
    let (calls,error)=super::unwind_trace(closers.values.as_slice(),reports,None);
    assert forall |i:int| 0<=i<reports.len() implies (#[trigger] calls@[i])@==
        match super::carried(None,reports@,i) {
            Some(e)=>seq![all[reports.len()-1-i],e],
            None=>seq![all[reports.len()-1-i]],
        } by {
        assert(closers.values@[reports.len()-1-i]==all[reports.len()-1-i]);
    }
    Some((args,calls,error))
}
}
