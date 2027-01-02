//! One coroutine as a state machine over its frame stack. The kernels are
//! the functions that src/coroutine.rs calls. Values, slots and frames are
//! projected: a value is an identity token, a frame keeps only its close
//! registrations and native charge, and a cell keeps its contents.
#![feature(proc_macro_hygiene)]
use std::collections::HashMap;
use vstd::prelude::*;
use vstd::std_specs::hash::{builds_valid_hashers, group_hash_axioms, hash_map_inv};

#[path = "../src/kernels/transitions.rs"]
mod kernels;
use kernels::*;

#[path = "../src/kernels/return_route.rs"]
mod return_route;
use return_route::{FrameKind, ReturnTo, return_to};

#[path = "../src/kernels/scoped.rs"]
mod scopes;
use scopes::scoped;

#[path = "../src/scope_slot.rs"]
mod scope_slot;
use scope_slot::{ScopeCall, ScopeSlot};

#[path = "../src/kernels/finalization.rs"]
mod arguments;
use arguments::close_arguments;

#[path = "../src/kernels/protected.rs"]
mod protection;
use protection::*;

#[path = "../src/kernels/accounting.rs"]
mod accounting;
use accounting::*;

#[path = "../src/kernels/handler_frames.rs"]
mod handlers;
use handlers::{native_call_error_at, native_call_full};

mod closing;
use closing::{Closing, close_each, close_register_in_order, push_close_register};

#[path = "fragments/close_slots.rs"]
mod close_slots;
use close_slots::CloseSlots as CloseStack;
#[path = "../src/kernels/pending.rs"]
mod pending_close;
use pending_close::{CloseAction, advance_close};

verus! {
const NATIVE_LIMIT: usize = 200;

spec fn resume_error(id: usize, current: usize, remote: bool, state: Option<State>,
    counted: bool, native: usize) -> Option<&'static str>
{
    if (id == 0 && !remote) || (state matches Some(s) && s is Active) {
        Some("cannot resume non-suspended coroutine")
    } else if !remote && (id == current || !(state matches Some(s) && (s is New || s is Suspended))) {
        Some("cannot resume dead coroutine")
    } else if counted && native >= 200 {
        Some("C stack overflow")
    } else { None }
}

spec fn resume_outcome(id: usize, current: usize, remote: bool, state: Option<State>,
    counted: bool, native: usize, args: Values, out: Result<(Stack, ByteExit), &'static str>) -> bool
{
    match resume_error(id, current, remote, state, counted, native) {
        Some(error) => out == Err::<(Stack, ByteExit), &str>(error),
        None => match state {
            Some(State::New(value)) => out matches Ok((stack, ByteExit::TailCall(target, values)))
                && stack@.len() == 0 && target == value && values == args,
            Some(State::Suspended(stack)) => out == Ok::<(Stack, ByteExit), &str>((stack, ByteExit::Return(args))),
            _ => out == Err::<(Stack, ByteExit), &str>("cannot resume dead coroutine"),
        },
    }
}

// Only native_call_full of that file matters here.
spec fn library_heap_admitted(library: usize, protected: usize, active: bool) -> bool {
    library == protected || !active
}
}

#[path = "fragments/machine.rs"]
mod machine;
use machine::*;

#[path = "fragments/temporal.rs"]
mod temporal;

#[path = "fragments/progress.rs"]
mod progress;

verus! {
#[derive(Clone,Copy,PartialEq,Eq,Structural)]
enum Value { Nil, Token(u64), Bool(bool) }
type Values=Vec<Value>;

type Slot = Value;
type PendingClose = Option<(usize, Option<usize>)>;

spec fn done(values: Option<usize>) -> CloseAction {
    match values { Some(count) => CloseAction::Return(count), None => CloseAction::Continue }
}

fn live_result(cell:&Slot) -> (out:Value)
    ensures out == *cell,
{
    *cell
}

fn take_close_target(cell:Slot) -> (out:Value)
    ensures out == cell,
{
    cell
}

struct Frame {
    closers:CloseStack,
    native_dispatch:bool,
    closing:bool,
}

impl Frame {
    #[verifier::type_invariant]
    spec fn close_registers_match_slots(&self) -> bool {
        &&& self.closers.registers.len() == self.closers.values.len()
        &&& forall |i:int| 0 <= i < self.closers.registers.len() ==> #[trigger] self.closers.registers@[i] == i
    }

    fn normal_close(&self) -> (out:bool)
        ensures out==self.closing,
    {
        self.closing
    }

    // Projects CloseStack::pop_from(0) and the read of the live cell.
    fn next_closer(&mut self) -> (out:Option<Value>)
        ensures
            final(self).native_dispatch==old(self).native_dispatch,
            final(self).closing==old(self).closing,
            old(self).closers.values.len()==0 ==> out.is_none() && final(self).closers.values@==old(self).closers.values@,
            old(self).closers.values.len()>0 ==> out==Some(old(self).closers.values@.last())
                && final(self).closers.values@==old(self).closers.values@.drop_last(),
    {
        proof { use_type_invariant(&*self); }
        let mut closers = CloseStack { registers: Vec::new(), values: Vec::new() };
        std::mem::swap(&mut self.closers, &mut closers);
        let slot = closers.pop_from(0);
        self.closers = closers;
        match slot {
            Some(slot) => Some(live_result(&slot)),
            None => None,
        }
    }
}

// A binding row identity and opaque lookup state surround the native-level charge.
struct PairsSlots(u64, bool, Option<()>);
struct Substitution { charged: bool }
struct ApiContinuation { close:Vec<Slot> }
enum ProtectedHandler { Value(Value), Slot(Slot) }

// Every variant of the runtime's Activation.
enum Activation {
    Pairs(PairsSlots),
    Substitution(Substitution),
    Forward,
    Lua(Frame),
    Api(ApiContinuation),
    Protected(Option<ProtectedHandler>,Option<usize>),
    Call(usize),
    Closing(Value,String),
    Closers(Vec<Slot>, bool),
}
type Stack=Vec<Activation>;
enum ByteExit { Return(Values), TailCall(Value,Values) }

// A metamethod or iterator call carries its name.
type CallName = Option<u8>;
enum Step { HookYield, Call(Value,Values,CallName), End(ByteExit) }

spec fn token(v:Value) -> nat {
    match v { Value::Nil => 0, Value::Token(n) => n as nat + 1,
        Value::Bool(b) => u64::MAX as nat + if b { 2nat } else { 3nat } }
}

spec fn tokens(slots:Seq<Slot>) -> Seq<nat> {
    Seq::new(slots.len(),|i:int| token(slots[i]))
}

spec fn act(a:Activation) -> Act {
    match a {
        Activation::Lua(f) => Act::Frame(tokens(f.closers.values@)),
        Activation::Api(f) => Act::Frame(tokens(f.close@)),
        Activation::Closers(slots, _) => Act::Frame(tokens(slots@)),
        Activation::Protected(_,base) => Act::Protected(base.is_none()),
        Activation::Closing(error,_) => Act::Closing(token(error)),
        Activation::Pairs(_) => Act::Quiet,
        Activation::Substitution(_) => Act::Quiet,
        Activation::Forward => Act::Quiet,
        Activation::Call(_) => Act::Quiet,
    }
}

spec fn acts(s:Seq<Activation>) -> Seq<Act> {
    Seq::new(s.len(),|i:int| act(s[i]))
}

proof fn guards_step(s:Seq<Activation>,i:int)
    requires 0<=i<s.len(),
    ensures guards(acts(s.take(i+1)))==guards(acts(s.take(i)))
        +(if s[i] is Protected {1nat} else {0nat}),
{
    assert(acts(s.take(i+1)).drop_last()=~=acts(s.take(i)));
}

// An API frame closes its own list after it leaves the stack.
spec fn unwound(before:Seq<Activation>,after:Seq<Activation>,out:Unwound) -> bool {
    let last=before.last();
    match out {
        Unwound::Closer(value) => {
            &&& !(last is Api)
            &&& act(last)->Frame_0.len()>0
            &&& act(last) is Frame
            &&& token(value)==act(last)->Frame_0.last()
            &&& after.len()==before.len() && after.drop_last()==before.drop_last()
            &&& match (last,after.last()) {
                (Activation::Lua(a),Activation::Lua(b)) => a.closers.values@.len()>0 && value==a.closers.values@.last()
                    && b.closers.values@==a.closers.values@.drop_last() && b.native_dispatch==a.native_dispatch,
                (Activation::Closers(a, _),Activation::Closers(b, _)) => a@.len()>0 && value==a@.last()
                    && b@==a@.drop_last(),
                _ => false,
            }
            &&& acts(after)==acts(before).drop_last().push(Act::Frame(act(last)->Frame_0.drop_last()))
        },
        Unwound::Frame(frame) => {
            &&& frame==last || (frame is Lua && last is Lua) || (frame is Closers && last is Closers)
            &&& act(frame)==act(last)
            &&& after==before.drop_last()
            &&& last is Lua || last is Closers ==> act(last)->Frame_0.len()==0
        },
    }
}

proof fn kept(before:Seq<Activation>,after:Seq<Activation>)
    requires
        before.len()>0,after.len()==before.len(),
        forall |i:int| 0<=i<before.len()-1 ==> #[trigger] after[i]==before[i],
        match (before.last(),after.last()) {
            (Activation::Lua(a),Activation::Lua(b)) => a.closers.values@.len()==0 && b.closers.values@==a.closers.values@,
            (Activation::Closers(a, _),Activation::Closers(b, _)) => a@.len()==0 && b@==a@,
            (a,b) => a==b && !(a is Lua) && !(a is Closers),
        },
    ensures unwound(before,after.drop_last(),Unwound::Frame(after.last())),
{
    assert(after.drop_last()=~=before.drop_last());
}

proof fn consumed(before:Seq<Activation>,after:Seq<Activation>,value:Value)
    requires
        before.len()>0,after.len()==before.len(),
        forall |i:int| 0<=i<before.len()-1 ==> #[trigger] after[i]==before[i],
        match (before.last(),after.last()) {
            (Activation::Lua(a),Activation::Lua(b)) => a.closers.values.len()>0
                && b.closers.values@==a.closers.values@.drop_last() && value==a.closers.values@.last()
                && b.native_dispatch==a.native_dispatch,
            (Activation::Closers(a, _),Activation::Closers(b, _)) => a.len()>0
                && b@==a@.drop_last() && value==a@.last(),
            _ => false,
        },
    ensures unwound(before,after,Unwound::Closer(value)),
{
    let old=act(before.last())->Frame_0;
    let new=act(after.last())->Frame_0;
    assert(new=~=old.drop_last());
    assert forall |i:int| 0<=i<before.len()-1 implies acts(after)[i]==acts(before)[i] by {
        assert(after[i]==before[i]);
    }
    assert(acts(after)=~=acts(before).drop_last().push(Act::Frame(old.drop_last())));
    assert(after.drop_last()=~=before.drop_last());
}

// Names used by the contracts in protected.rs.
spec fn boundary(s:Seq<Activation>,n:nat) -> Option<(usize,Option<usize>)>
    decreases n,
{
    if n==0 || n>s.len() {None}
    else if let Activation::Protected(_,base)=s[n-1] {Some(((n-1) as usize,base))}
    else {boundary(s,(n-1) as nat)}
}

spec fn charges(s:Seq<Activation>,n:nat) -> nat
    decreases n,
{
    if n==0 || n>s.len() {0}
    else {
        charges(s,(n-1) as nat)+(if let Activation::Protected(_,base)=s[n-1] {
            if n==1 || base.is_none() {1nat} else {0nat}
        } else {0nat})
    }
}

spec fn depth(s:Seq<Activation>,n:nat) -> nat
    decreases n,
{
    if n==0 || n>s.len() || s[n-1] is Closing || s[n-1] is Protected {0}
    else {
        depth(s,(n-1) as nat)+(if s[n-1] is Lua && s[n-1]->Lua_0.closing && !s[n-1]->Lua_0.native_dispatch {1nat} else {0nat})
    }
}

spec fn target(method:Option<Value>) -> Value {
    if let Some(method)=method {method} else {Value::Nil}
}

proof fn same_catcher(s:Seq<Activation>,n:nat)
    requires n<=s.len(),s.len()<=usize::MAX,
    ensures match boundary(s,n) {
        None => catcher(acts(s.take(n as int)))== -1,
        Some((i,base)) => i<n && catcher(acts(s.take(n as int)))==i && s[i as int] is Protected
            && s[i as int]->Protected_1==base,
    },
    decreases n,
{
    if n>0 {
        same_catcher(s,(n-1) as nat);
        assert(acts(s.take(n as int)).drop_last()=~=acts(s.take(n-1)));
        assert(((n-1) as usize) as int==n-1);
    }
}
}

// The kernels composed as in resume_with_depth, resume_traced and
// close_target. Each composition takes exactly one step of the machine.
verus! {
spec fn parked_as(state:State,m:Machine) -> bool {
    match state {
        State::New(_) => m.phase is New && m.stack.len()==0,
        State::Suspended(s) => m.phase is Suspended && m.stack==acts(s@),
        State::Failed(s,e,_) => m.phase==Phase::Failed(token(e)) && m.stack==acts(s@),
        State::Dead => m.phase is Dead && m.stack.len()==0,
        State::Active => !parked(m.phase),
    }
}

fn resume(state:&mut State,args:Values,Ghost(m):Ghost<Machine>) -> (out:Option<(Stack,ByteExit)>)
    requires parked_as(*old(state),m),
    ensures match step(m,Event::Resume) {
        Some(next) => out.is_some() && next.phase is Running && parked_as(*final(state),next)
            && next.stack==acts(out.unwrap().0@),
        None => out.is_none() && *final(state)==*old(state),
    },
{
    let out=begin_resume(state,args);
    proof {if out.is_some() {assert(m.stack=~=acts(out.unwrap().0@));}}
    out
}

fn reset(state:&mut State,shutdown:bool,Ghost(m):Ghost<Machine>) -> (out:Option<(Stack,Option<Value>)>)
    requires parked_as(*old(state),m),!(m.phase is Dropped),
    ensures match step(m,Event::Reset(shutdown)) {
        Some(next) => out.is_some() && parked_as(*final(state),next)
            && next.stack==acts(out.unwrap().0@)
            && next.phase==Phase::Resetting(match out.unwrap().1 {Some(e)=>Some(token(e)),None=>None}),
        None => out.is_none(),
    },
{
    let out=begin_close(state,shutdown);
    proof {if out.is_some() {assert(m.stack=~=acts(out.unwrap().0@));}}
    out
}

// A yield parked and resumed gives back the very stack, so every protected
// call keeps its boundary and handler. The machine takes the same two steps.
fn yield_and_resume(stack: Stack, values: Values, args: Values, Ghost(m): Ghost<Machine>)
    -> (out: (Stack, ByteExit))
    requires m.phase is Running, m.stack == acts(stack@),
    ensures out.0 == stack, out.1 == ByteExit::Return(args),
        step(m, Event::Yield).is_some(),
        step(step(m, Event::Yield).unwrap(), Event::Resume).is_some(),
        step(step(m, Event::Yield).unwrap(), Event::Resume).unwrap().stack == acts(out.0@),
{
    let ghost parked = stack;
    let (mut state, _) = publish(stack, Ok((values, true)));
    proof { assert(parked_as(state, step(m, Event::Yield).unwrap())); }
    let out = begin_resume(&mut state, args);
    out.unwrap()
}

// A directly yielding __pairs method has no Lua frame above the pairs row.
// Resume arguments are the method's reply, and the stopped row still owns
// its operand bindings when the return route removes it.
fn directly_yielding_pairs(mut stack: Stack, native: &mut usize, saved_depth: usize,
    resumer_depth: usize, row: u64, yielded: Values, args: Values)
    -> (out: (Stack, Values, Values))
    requires resumer_depth < usize::MAX, stack@.len() > 0,
        stack@.last() == Activation::Pairs(PairsSlots(row, true, None)),
    ensures *final(native) == resumer_depth + 1, out.0@.len() == stack@.len() - 1,
        forall |i: int| 0 <= i < out.0@.len() ==> match stack@[i] {
            Activation::Pairs(other) => #[trigger] out.0@[i] == Activation::Pairs(PairsSlots(other.0, false, other.2)),
            a => out.0@[i] == a,
        },
        out.1 == yielded, out.2@.len() == 4,
        forall |i: int| 0 <= i < 4 ==> #[trigger] out.2@[i]
            == if i < args@.len() { args@[i] } else { Value::Nil },
{
    let ghost original = stack@;
    rebase_pairs(&mut stack, native, saved_depth);
    let ghost parked = stack@;
    assert(parked.last() == Activation::Pairs(PairsSlots(row, false, None)));
    let (mut state, reply) = publish(stack, Ok((yielded, true)));
    let (mut stack, action) = begin_resume(&mut state, args).unwrap();
    let ByteExit::Return(mut values) = action else {
        assert(false);
        return (stack, Vec::new(), Vec::new());
    };
    exchange(native, resumer_depth);
    enter_resume_level(native);
    let floor = *native;
    let route = return_to(kind(stack.last()));
    assert(route == ReturnTo::Leave);
    let left = leave_frame(&mut stack, native, floor);
    assert(left == Some(Activation::Pairs(PairsSlots(row, false, None))));
    pairs_results(&mut values);
    proof {
        assert forall |i: int| 0 <= i < stack@.len() implies (match original[i] {
            Activation::Pairs(other) => #[trigger] stack@[i] == Activation::Pairs(PairsSlots(other.0, false, other.2)),
            a => stack@[i] == a,
        }) by {
            assert(stack@[i] == parked[i]);
        }
    }
    (stack, reply.ok().unwrap(), values)
}

// A native protected target yields without leaving a Lua callee above
// the protected row. On resume, its arguments become the target's return
// values. The protected return leaves once and forwards the whole vector.
#[verifier::spinoff_prover]
fn directly_yielding_protected_call(stack: Stack, native: &mut usize,
    yielded: Values, args: Values) -> (out: (Stack, Values, Values))
    requires *old(native) < usize::MAX, args.len() < usize::MAX,
        stack@.len() == 2, stack@[0] is Lua,
        stack@[1] matches Activation::Protected(_, None),
    ensures *final(native) == *old(native) + 1,
        out.0@ == stack@.drop_last(),
        out.1 == yielded,
        out.2@ == seq![Value::Bool(true)] + args@,
{
    let ghost stopped = stack@;
    let (mut state, published) = publish(stack, Ok((yielded, true)));
    let (mut resumed, action) = begin_resume(&mut state, args).unwrap();
    let ByteExit::Return(mut values) = action else {
        assert(false);
        unreachable!()
    };
    enter_resume_level(native);
    let floor = *native;
    let route = return_to(kind(resumed.last()));
    assert(route == ReturnTo::Leave);
    let left = leave_frame(&mut resumed, native, floor);
    assert(left == Some(stopped[1]));
    return_success(&mut values);
    let route = return_to(kind(resumed.last()));
    assert(route == ReturnTo::Accept);
    (resumed, published.ok().unwrap(), values)
}

// Nested resume saves each caller's guard count independently.
fn nested_resume_guards(
    active: &mut Option<usize>,
    outer_stack: &[Activation],
    inner_stack: &[Activation],
    outer_after_dispatch: Option<usize>,
    inner_after_dispatch: Option<usize>,
)
    ensures *final(active) == *old(active),
{
    let caller_guards = enter_resume_guards(active, outer_stack);
    assert(*active == Some(guards(acts(outer_stack@)) as usize));
    *active = outer_after_dispatch;
    let outer_guards = enter_resume_guards(active, inner_stack);
    assert(*active == Some(guards(acts(inner_stack@)) as usize));
    *active = inner_after_dispatch;
    exchange(active, outer_guards);
    assert(*active == outer_after_dispatch);
    exchange(active, caller_guards);
}

// Each synchronous adapter restores its own caller's counters. When a
// suspended caller resumes, its guard count comes from the parked frames,
// and a synchronous reentry adds only the supplied stack's native charges.
fn protected_reentry_after_yield(
    native: &mut usize,
    active: &mut Option<usize>,
    stack: Stack,
    reentry: &[Activation],
    finished: &mut Stack,
    values: Values,
    args: Values,
    dispatch_depth: usize,
    dispatch_guards: Option<usize>,
) -> (out: (Stack, ByteExit, usize, Option<usize>))
    requires
        *old(native) + charges(stack@, stack@.len()) <= usize::MAX,
        match *old(active) {
            Some(count) => count + guards(acts(stack@)) <= usize::MAX,
            None => true,
        },
        *old(native) + 1 + charges(reentry@, reentry@.len()) <= usize::MAX,
        guards(acts(stack@)) + guards(acts(reentry@)) <= usize::MAX,
    ensures
        out.0 == stack, out.1 == ByteExit::Return(args),
        out.2 == *old(native) + 1 + charges(reentry@, reentry@.len()),
        out.3 == Some((guards(acts(stack@)) + guards(acts(reentry@))) as usize),
        *final(native) == *old(native), *final(active) == *old(active),
{
    let first = enter_protected_run(native, active, &stack);
    *native = dispatch_depth;
    *active = dispatch_guards;
    leave_protected_run(native, active, first);
    let (mut state, _) = publish(stack, Ok((values, true)));
    let (stack, action) = begin_resume(&mut state, args).unwrap();
    let caller_guards = enter_resume_guards(active, &stack);
    let outer_depth = enter_resume_level(native);
    let resumed_guards = *active;
    let inner = enter_protected_run(native, active, reentry);
    let entered = (*native, *active);
    *native = dispatch_depth;
    *active = dispatch_guards;
    leave_protected_run(native, active, inner);
    assert(*active == resumed_guards);
    exchange(active, caller_guards);
    rebase_pairs(finished, native, outer_depth);
    (stack, action, entered.0, entered.1)
}

// The production stack operations used on the yield path preserve the
// continuation below its peer callee, then restore innermost-first records.
fn parked_api_resume(
    mut stack: Stack,
    continuation: ApiContinuation,
    peer_callee: Stack,
    unwound: Stack,
    values: Values,
    args: Values,
) -> (out: (Stack, ByteExit))
    ensures
        out.0@ == stack@.push(Activation::Api(continuation)) + peer_callee@ + unwound@.reverse(),
        out.1 == ByteExit::Return(args),
{
    let values = park_activation(&mut stack, Activation::Api(continuation), peer_callee, None, values)
        .err().unwrap();
    rejoin_unwound(&mut stack, unwound);
    let (mut state, _) = publish(stack, Ok((values, true)));
    begin_resume(&mut state, args).unwrap()
}

// A failed run retains the same rejoined frames for reset, with its error.
fn rejoined_failure_reset(
    mut stack: Stack,
    unwound: Stack,
    error: Value,
    kind: Failure,
    shutdown: bool,
) -> (out: (Stack, Option<Value>))
    ensures out.0@ == stack@ + unwound@.reverse(),
        out.1 == if shutdown { None } else { Some(error) },
{
    rejoin_unwound(&mut stack, unwound);
    let (mut state, _) = publish(stack, Err((error, kind)));
    begin_close(&mut state, shutdown).unwrap()
}

// Restoring the ordinary spare leaves a separately parked failure
// available for reset with its original activations and error.
fn spare_reentry_before_reset(
    spare: &mut SpareStack,
    native: &mut usize,
    active: &mut Option<usize>,
    parked: Stack,
    error: Value,
    kind: Failure,
    shutdown: bool,
    reserve: usize,
    keep_returned: Option<Stack>,
    after_dispatch: (usize, Option<usize>),
) -> (out: (Stack, Option<Value>, Stack))
    ensures out.0@ == parked@,
        out.1 == if shutdown { None } else { Some(error) },
        out.2@.len() == 0,
        *final(spare) == *old(spare),
        *final(native) == *old(native), *final(active) == *old(active),
{
    let (mut state, _) = publish(parked, Err((error, kind)));
    let saved = exchange(spare, new_spare_stack(reserve));
    let empty = spare.take();
    assert(charges(empty@, empty@.len()) == 0);
    assert(acts(empty@).len() == 0);
    let run = enter_protected_run(native, active, &empty);
    assert(*native == *old(native) && *active == *old(active));
    (*native, *active) = after_dispatch;
    leave_protected_run(native, active, run);
    if let Some(returned) = keep_returned {
        spare.store(returned);
    }
    let reused = spare.take();
    assert(charges(reused@, reused@.len()) == 0);
    exchange(spare, saved);
    let (frames, reason) = begin_close(&mut state, shutdown).unwrap();
    (frames, reason, reused)
}

enum Recovery { Failed, Call(ByteExit), Next, Caught, Api(ApiContinuation) }

fn recover(stack:&mut Stack,method:Option<Value>,error:Value,message:String,Ghost(m):Ghost<Machine>)
    -> (out:Recovery)
    requires m.phase==Phase::Raising(token(error)),m.stack==acts(old(stack)@),
        old(stack).len()<usize::MAX,
    ensures ({
        let next=step(m,Event::Unwind).unwrap();
        &&& step(m,Event::Unwind).is_some()
        &&& !(out is Api) ==> next.stack==acts(final(stack)@)
        &&& match out {
            Recovery::Failed => next.phase==Phase::Failed(token(error)),
            // The method receives the resource that the machine logs.
            Recovery::Call(call) => next.phase is Running && next.log.len()==m.log.len()+1
                && call->TailCall_1@.len()==2
                && token(call->TailCall_1@[0])==next.log.last().id
                && next.log.last().error==Some(token(call->TailCall_1@[1]))
                && call->TailCall_1@[1]==error,
            Recovery::Next => next.phase==m.phase && next.log==m.log,
            Recovery::Caught => next.phase is Running && next.log==m.log,
            // vm.unwind closes the list of an API frame, see base_trace.
            Recovery::Api(frame) => final(stack)@==old(stack)@.drop_last(),
        }
    }),
{
    let ghost before=stack@;
    proof {
        same_catcher(stack@,stack@.len());
        assert(stack@.take(stack@.len() as int)=~=stack@);
        catcher_index(m.stack);
    }
    let Some((index,base))=protected_boundary(stack) else {
        return Recovery::Failed;
    };
    match unwind_step(stack,index+1) {
        Some(Unwound::Closer(value)) => {
            assert(acts(stack@).len()==stack@.len() && acts(before).len()==before.len());
            let call=suspend_closer(stack,method,value,error,message);
            assert(acts(stack@)=~=acts(stack@.drop_last()).push(Act::Closing(token(error))));
            assert(acts(stack@)=~=step(m,Event::Unwind).unwrap().stack);
            Recovery::Call(call)
        },
        Some(Unwound::Frame(Activation::Api(frame))) => Recovery::Api(frame),
        Some(Unwound::Frame(_)) => {
            assert(acts(stack@)=~=m.stack.drop_last());
            Recovery::Next
        },
        None => {
            leave_boundary(stack,base);
            assert(before.last()==before[index as int]);
            assert(acts(stack@)=~=step(m,Event::Unwind).unwrap().stack);
            Recovery::Caught
        },
    }
}

// The result of a close method that returned is discarded for its error.
fn closer_returned(stack:&mut Stack,pending:&mut Option<Value>,resumed:&mut bool,Ghost(m):Ghost<Machine>)
    -> (out:Option<String>)
    requires m.phase is Running,m.stack==acts(old(stack)@),
    ensures
        out.is_some()==(m.stack.len()>0 && m.stack.last() is Closing),
        out.is_some() ==> ({
            let next=step(m,Event::Leave).unwrap();
            step(m,Event::Leave).is_some() && next.stack==acts(final(stack)@)
                && final(pending).is_some() && next.phase==Phase::Raising(token(final(pending).unwrap()))
        }),
{
    let out=resume_closer(stack,pending,resumed);
    proof {if out.is_some() {assert(acts(stack@)=~=m.stack.drop_last());}}
    out
}

fn reset_step(stack:&mut Stack,Ghost(m):Ghost<Machine>) -> (out:Option<Unwound>)
    requires m.phase is Resetting,m.stack==acts(old(stack)@),
    ensures match out {
        None => step(m,Event::Unwind).is_some() && step(m,Event::Unwind).unwrap().phase is Dead,
        Some(Unwound::Closer(value)) => ({
            let next=step(m,Event::CloseNow(Report::Returned)).unwrap();
            step(m,Event::CloseNow(Report::Returned)).is_some()
                && next.log.last().id==token(value) && next.stack==acts(final(stack)@)
        }),
        Some(Unwound::Frame(frame)) => final(stack)@==old(stack)@.drop_last()
            && (!(frame is Api) ==> step(m,Event::Unwind).is_some()
                && step(m,Event::Unwind).unwrap().stack==acts(final(stack)@)),
    },
{
    let out=unwind_step(stack,0);
    proof {if out.is_some() && out.unwrap() is Frame {assert(acts(stack@)=~=m.stack.drop_last());}}
    out
}

// ---- Native depth ----

// The level one activation holds. A protected call above a host boundary
// keeps none.
spec fn held(a: Activation, i: int) -> nat {
    match a {
        Activation::Lua(f) => if f.native_dispatch { 1 } else { 0 },
        Activation::Pairs(row) => if row.1 { 1 } else { 0 },
        Activation::Protected(_, base) => if i == 0 || base.is_none() { 1 } else { 0 },
        _ => 0,
    }
}
spec fn total(s: Seq<Activation>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { total(s.drop_last()) + held(s.last(), s.len() - 1) }
}
// The depth a run keeps: never below the level it entered at and never more
// than its frames hold above it. A thread that yielded keeps stale charges on
// its frames, so the upper bound is not an equality.
spec fn balanced(depth: int, floor: int, s: Seq<Activation>) -> bool {
    floor <= depth <= floor + total(s)
}
spec fn repaid(depth: int, floor: int, charged: bool) -> int {
    if charged && depth > floor { depth - 1 } else { depth }
}
spec fn lowered(depth: int, floor: int, n: int) -> int {
    if depth - n >= floor { depth - n } else { floor }
}
// The depth after the frame on top returned. A host boundary above other
// frames holds no level.
spec fn left_depth(s: Seq<Activation>, depth: int, floor: int) -> int {
    match s.last() {
        Activation::Pairs(row) => repaid(depth, floor, row.1),
        Activation::Protected(_, base) => repaid(depth, floor, s.len() == 1 || base.is_none()),
        _ => depth,
    }
}

// Projection of each production swap adapter: the handler, the handler
// with a close floor, or the busy/yieldable hook flags.
pub(crate) struct ScopeCell<T> { pub(crate) slot: T }

impl<T> ScopeSlot<T> for ScopeCell<T> {
    spec fn installed(&self) -> T { self.slot }

    fn swap_slot(&mut self, value: T) -> T {
        exchange(&mut self.slot, value)
    }
}

struct Callback<T, R> { written: T, exit: R }

impl<T, R> ScopeCall<ScopeCell<T>, R> for Callback<T, R> {
    fn run(self, state: &mut ScopeCell<T>) -> R {
        state.slot = self.written;
        self.exit
    }
}

// Arbitrary outcomes include success, a yield, an error or a self-reset.
// Scope restoration does not depend on the result or the callback's writes.
fn scoped_then_leave<T, R>(slot: &mut ScopeCell<T>, active: T, written: T, exit: R,
    stack: &mut Stack, depth: &mut usize, floor: usize)
    ensures final(slot).slot == old(slot).slot, *final(depth) == floor,
        final(stack)@.len() == old(stack)@.len(),
        forall |i: int| 0 <= i < old(stack)@.len() ==> match old(stack)@[i] {
            Activation::Pairs(_) => #[trigger] final(stack)@[i] is Pairs && !final(stack)@[i]->Pairs_0.1,
            a => final(stack)@[i] == a,
        },
{
    scoped(slot, Some(active), Callback { written, exit });
    rebase_pairs(stack, depth, floor);
}

spec fn levels(s: Seq<Activation>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else {
        levels(s.drop_last()) + match s.last() {
            Activation::Lua(f) => if f.native_dispatch { 1nat } else { 0 },
            Activation::Pairs(row) => if row.1 { 1nat } else { 0 },
            _ => 0,
        }
    }
}
spec fn substitutions(s: Seq<Activation>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else {
        substitutions(s.drop_last()) + if s.last() is Substitution && s.last()->Substitution_0.charged { 1nat } else { 0 }
    }
}
// Only the charge flags change.
spec fn cleared(a: Activation, b: Activation) -> bool {
    match a {
        Activation::Lua(f) => b is Lua && b->Lua_0.closers == f.closers && b->Lua_0.closing == f.closing
            && !b->Lua_0.native_dispatch,
        Activation::Pairs(_) => b is Pairs && !b->Pairs_0.1,
        Activation::Substitution(_) => b is Substitution && !b->Substitution_0.charged,
        _ => b == a,
    }
}
proof fn substitutions_prefix(s: Seq<Activation>, i: int)
    requires 0 <= i <= s.len(),
    ensures substitutions(s.take(i)) <= substitutions(s), levels(s.take(i)) <= levels(s),
    decreases s.len() - i,
{
    if i < s.len() {
        substitutions_prefix(s, i + 1);
        assert(s.take(i + 1).drop_last() =~= s.take(i));
    } else {
        assert(s.take(i) =~= s);
    }
}
proof fn region_step(s: Seq<Activation>, i: int)
    requires 0 <= i < s.len(),
    ensures
        substitutions(s.take(i + 1)) == substitutions(s.take(i))
            + if s[i] is Substitution && s[i]->Substitution_0.charged { 1nat } else { 0 },
        levels(s.take(i + 1)) == levels(s.take(i)) + match s[i] {
            Activation::Lua(f) => if f.native_dispatch { 1nat } else { 0 },
            Activation::Pairs(row) => if row.1 { 1nat } else { 0 },
            _ => 0,
        },
        substitutions(s.take(i + 1)) <= substitutions(s),
{
    assert(s.take(i + 1).drop_last() =~= s.take(i));
    substitutions_prefix(s, i + 1);
}

// ---- Any sequence of entries, exits, errors and resumes ----
//
// Every push and pop that resume_traced and run_stack make for a protected
// call, pairs, an error and a close method goes through a runtime kernel.
// Lua and substitution frames, the API close lists and the resume are
// modeled by the straight-line code they copy.

ghost struct Log {
    // The native level each frame took in this run.
    fresh: Seq<nat>,
    // For a protected call: the levels above the floor and the run when it began.
    began: Seq<(nat, nat)>,
    run: nat,
    // Identities of the frames on the stack, and of those that left.
    live: Seq<nat>,
    entered: nat,
    left: Set<nat>,
    // Close registrations are numbered from one.
    made: nat,
    ran: Seq<nat>,
    // Original payload at recovery entry, before a handler or closer replaces it.
    fault: Option<(Option<usize>, Value)>,
}

spec fn registered(a: Activation) -> Seq<nat> {
    match a {
        Activation::Lua(f) => tokens(f.closers.values@),
        Activation::Api(f) => tokens(f.close@),
        Activation::Closers(slots, _) => tokens(slots@),
        _ => Seq::empty(),
    }
}
spec fn pending(s: Seq<Activation>) -> Seq<nat>
    decreases s.len(),
{
    if s.len() == 0 { Seq::empty() } else { pending(s.drop_last()) + registered(s.last()) }
}

spec fn sum(f: Seq<nat>) -> nat
    decreases f.len(),
{
    if f.len() == 0 { 0 } else { sum(f.drop_last()) + f.last() }
}

// The most a frame can hold. Only a coroutine charges a running close method.
spec fn room(a: Activation, i: int, coroutine: bool) -> nat {
    if a is Closing && coroutine { 1 } else { held(a, i) }
}

// Every frame entered has left or is on the stack, never both.
spec fn matched(live: Seq<nat>, entered: nat, left: Set<nat>) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < live.len() ==> live[i] < live[j]
    &&& forall|i: int| 0 <= i < live.len() ==> #[trigger] live[i] < entered
    &&& forall|k: nat| #[trigger] left.contains(k) <==> k < entered && !live.contains(k)
}

// Every registration is pending or has run, never both and never twice.
spec fn counted(p: Seq<nat>, ran: Seq<nat>, made: nat) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < p.len() ==> p[i] < p[j]
    &&& forall|i: int| 0 <= i < p.len() ==> 1 <= #[trigger] p[i] <= made
    &&& forall|i: int| 0 <= i < ran.len() ==> 1 <= #[trigger] ran[i] <= made
    &&& ran.no_duplicates()
    &&& forall|k: nat| 1 <= k <= made ==> (#[trigger] p.contains(k) <==> !ran.contains(k))
}

// The depth is the floor plus exactly what frames took in this run. A frame
// that holds an older charge has nothing of this run at or below it, so
// repaying it finds the floor.
spec fn exact(depth: int, floor: int, s: Seq<Activation>, g: Log, coroutine: bool) -> bool {
    &&& g.fresh.len() == s.len() && g.began.len() == s.len() && g.live.len() == s.len()
    &&& depth == floor + sum(g.fresh)
    &&& forall|i: int| 0 <= i < s.len() ==> #[trigger] g.fresh[i] <= room(s[i], i, coroutine)
    &&& forall|i: int| 0 <= i < s.len() && held(s[i], i) > #[trigger] g.fresh[i]
            ==> sum(g.fresh.take(i + 1)) == 0
    &&& forall|i: int| 0 <= i < s.len() && #[trigger] s[i] is Protected ==> if g.began[i].1 == g.run { sum(g.fresh.take(i)) == g.began[i].0 }
               else { sum(g.fresh.take(i + 1)) == 0 && g.began[i].1 < g.run }
}

spec fn good(depth: int, floor: int, sync: int, s: Seq<Activation>, g: Log, coroutine: bool) -> bool {
    &&& exact(depth, floor, s, g, coroutine)
    &&& matched(g.live, g.entered, g.left)
    &&& counted(pending(s), g.ran, g.made)
    &&& substitutions(s) <= sync
}

// What a step ran since before, in the order it ran: the newest first, and
// each newer than everything still pending.
spec fn newest_first(before: Log, after: Log, p: Seq<nat>) -> bool {
    &&& before.made == after.made
    &&& before.ran.len() <= after.ran.len()
    &&& after.ran.take(before.ran.len() as int) == before.ran
    &&& forall|j: int, k: int| before.ran.len() <= j < k < after.ran.len() ==> after.ran[k] < after.ran[j]
    &&& forall|j: int, i: int| before.ran.len() <= j < after.ran.len() && 0 <= i < p.len()
            ==> p[i] < #[trigger] after.ran[j] && 0 <= #[trigger] p[i]
}

spec fn entered(g: Log, took: nat) -> Log {
    Log {
        fresh: g.fresh.push(took),
        began: g.began.push((sum(g.fresh), g.run)),
        live: g.live.push(g.entered),
        entered: g.entered + 1,
        ..g
    }
}
spec fn exited(g: Log) -> Log {
    Log {
        fresh: g.fresh.drop_last(),
        began: g.began.drop_last(),
        live: g.live.drop_last(),
        left: g.left.insert(g.live.last()),
        ..g
    }
}

proof fn pending_push(s: Seq<Activation>, a: Activation)
    ensures pending(s.push(a)) == pending(s) + registered(a),
{
    assert(s.push(a).drop_last() =~= s);
}

proof fn sum_push(f: Seq<nat>, x: nat)
    ensures sum(f.push(x)) == sum(f) + x,
{
    assert(f.push(x).drop_last() =~= f);
}

proof fn sum_prefix(f: Seq<nat>, i: int)
    requires 0 <= i <= f.len(),
    ensures sum(f.take(i)) <= sum(f),
    decreases f.len(),
{
    if i < f.len() {
        sum_prefix(f.drop_last(), i);
        assert(f.drop_last().take(i) =~= f.take(i));
    } else {
        assert(f.take(i) =~= f);
    }
}

proof fn match_enter(live: Seq<nat>, entered: nat, left: Set<nat>)
    requires matched(live, entered, left),
    ensures matched(live.push(entered), entered + 1, left),
{
    let next = live.push(entered);
    assert forall|k: nat| #[trigger] left.contains(k) <==> k < entered + 1 && !next.contains(k) by {
        assert(next[live.len() as int] == entered);
        if live.contains(k) {
            let i = choose|i: int| 0 <= i < live.len() && live[i] == k;
            assert(next[i] == k);
        }
        if next.contains(k) && k != entered {
            let i = choose|i: int| 0 <= i < next.len() && next[i] == k;
            assert(live[i] == k);
        }
    }
}

// The top frame leaves. It had not left before, so it leaves exactly once.
proof fn match_exit(live: Seq<nat>, entered: nat, left: Set<nat>)
    requires matched(live, entered, left), live.len() > 0,
    ensures !left.contains(live.last()), matched(live.drop_last(), entered, left.insert(live.last())),
{
    let rest = live.drop_last();
    let top = live.last();
    assert(live[live.len() - 1] == top);
    assert forall|k: nat| #[trigger] left.insert(top).contains(k) <==> k < entered && !rest.contains(k) by {
        if rest.contains(k) {
            let i = choose|i: int| 0 <= i < rest.len() && rest[i] == k;
            assert(live[i] == k);
        }
        if live.contains(k) && k != top {
            let i = choose|i: int| 0 <= i < live.len() && live[i] == k;
            assert(rest[i] == k);
        }
    }
}

proof fn register_one(p: Seq<nat>, ran: Seq<nat>, made: nat)
    requires counted(p, ran, made),
    ensures counted(p.push(made + 1), ran, made + 1),
{
    let q = p.push(made + 1);
    assert forall|k: nat| 1 <= k <= made + 1 implies (#[trigger] q.contains(k) <==> !ran.contains(k)) by {
        assert(q[p.len() as int] == made + 1);
        if ran.contains(k) {
            let i = choose|i: int| 0 <= i < ran.len() && ran[i] == k;
            assert(ran[i] <= made);
        }
        if p.contains(k) {
            let i = choose|i: int| 0 <= i < p.len() && p[i] == k;
            assert(q[i] == k);
        }
        if q.contains(k) && k <= made {
            let i = choose|i: int| 0 <= i < q.len() && q[i] == k;
            assert(p[i] == k);
        }
    }
}

proof fn run_one(p: Seq<nat>, ran: Seq<nat>, made: nat)
    requires counted(p, ran, made), p.len() > 0,
    ensures counted(p.drop_last(), ran.push(p.last()), made),
        forall|i: int| 0 <= i < p.len() - 1 ==> #[trigger] p.drop_last()[i] < p.last(),
{
    let q = p.drop_last();
    let top = p.last();
    let done = ran.push(top);
    assert(p[p.len() - 1] == top);
    assert(p.contains(top));
    assert(!ran.contains(top));
    assert forall|k: nat| 1 <= k <= made implies (#[trigger] q.contains(k) <==> !done.contains(k)) by {
        assert(done[ran.len() as int] == top);
        if q.contains(k) {
            let i = choose|i: int| 0 <= i < q.len() && q[i] == k;
            assert(p[i] == k);
            assert(p.contains(k));
        }
        if p.contains(k) && k != top {
            let i = choose|i: int| 0 <= i < p.len() && p[i] == k;
            assert(q[i] == k);
        }
        if ran.contains(k) {
            let i = choose|i: int| 0 <= i < ran.len() && ran[i] == k;
            assert(done[i] == k);
        }
        if done.contains(k) && k != top {
            let i = choose|i: int| 0 <= i < done.len() && done[i] == k;
            assert(ran[i] == k);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < done.len() implies done[i] != done[j] by {
        if j == ran.len() { assert(ran.contains(done[i])); }
    }
}

proof fn same_below(s: Seq<Activation>, t: Seq<Activation>)
    requires s.len() == t.len(), s.len() > 0, t.drop_last() == s.drop_last(),
    ensures forall|i: int| 0 <= i < s.len() - 1 ==> #[trigger] t[i] == s[i],
{
    assert forall|i: int| 0 <= i < s.len() - 1 implies #[trigger] t[i] == s[i] by {
        assert(t.drop_last()[i] == t[i]);
        assert(s.drop_last()[i] == s[i]);
    }
}

// Push one frame that took took native levels, which depth already counts.
proof fn push_good(depth: int, floor: int, sync: int, s: Seq<Activation>, g: Log, coroutine: bool,
    a: Activation, took: nat)
    requires good(depth, floor, sync, s, g, coroutine), took == room(a, s.len() as int, coroutine),
        took >= held(a, s.len() as int),
        registered(a).len() == 0,
        !(a is Substitution && a->Substitution_0.charged),
    ensures good(depth + took, floor, sync, s.push(a), entered(g, took), coroutine),
{
    assert(pending(s) + registered(a) =~= pending(s));
    push_good_registrations(depth, floor, sync, s, g, coroutine, a, took, g.made);
}

proof fn push_good_registrations(depth: int, floor: int, sync: int, s: Seq<Activation>, g: Log,
    coroutine: bool, a: Activation, took: nat, made: nat)
    requires good(depth, floor, sync, s, g, coroutine), took == room(a, s.len() as int, coroutine),
        took >= held(a, s.len() as int), !(a is Substitution && a->Substitution_0.charged),
        counted(pending(s) + registered(a), g.ran, made),
    ensures good(depth + took, floor, sync, s.push(a), Log { made, ..entered(g, took) }, coroutine),
{
    let h = Log { made, ..entered(g, took) };
    let t = s.push(a);
    sum_push(g.fresh, took);
    match_enter(g.live, g.entered, g.left);
    pending_push(s, a);
    assert(t.drop_last() =~= s);
    assert forall|i: int| 0 <= i <= s.len() implies #[trigger] h.fresh.take(i) =~= g.fresh.take(i) by {}
    assert(h.fresh.take(s.len() + 1 as int) =~= h.fresh);
    assert(g.fresh.take(s.len() as int) =~= g.fresh);
    assert forall|i: int| 0 <= i < t.len() && held(t[i], i) > #[trigger] h.fresh[i]
        implies sum(h.fresh.take(i + 1)) == 0 by {
        assert(i < s.len());
        assert(h.fresh[i] == g.fresh[i] && t[i] == s[i]);
        assert(h.fresh.take(i + 1) =~= g.fresh.take(i + 1));
    }
    assert forall|i: int| 0 <= i < t.len() implies #[trigger] h.fresh[i] <= room(t[i], i, coroutine) by {
        if i < s.len() { assert(h.fresh[i] == g.fresh[i] && t[i] == s[i]); }
    }
    assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] is Protected implies
        if h.began[i].1 == h.run { sum(h.fresh.take(i)) == h.began[i].0 }
           else { sum(h.fresh.take(i + 1)) == 0 && h.began[i].1 < h.run } by {
        if i < s.len() {
            assert(t[i] == s[i] && h.began[i] == g.began[i]);
            assert(h.fresh.take(i) =~= g.fresh.take(i));
            assert(h.fresh.take(i + 1) =~= g.fresh.take(i + 1));
        } else {
            assert(h.fresh.take(i) =~= g.fresh);
        }
    }
}

// The top frame leaves and gives back whatever of this run it holds.
proof fn pop_good(depth: int, floor: int, sync: int, s: Seq<Activation>, g: Log, coroutine: bool)
    requires good(depth, floor, sync, s, g, coroutine), s.len() > 0,
    ensures registered(s.last()).len() == 0
            ==> good(depth - g.fresh.last(), floor, sync, s.drop_last(), exited(g), coroutine),
        exact(depth - g.fresh.last(), floor, s.drop_last(), exited(g), coroutine),
        matched(exited(g).live, g.entered, exited(g).left),
        substitutions(s.drop_last()) <= sync,
        !g.left.contains(g.live.last()),
{
    let h = exited(g);
    let t = s.drop_last();
    match_exit(g.live, g.entered, g.left);
    assert(registered(s.last()).len() == 0 ==> pending(s) =~= pending(t));
    substitutions_prefix(s, t.len() as int);
    assert(s.take(t.len() as int) =~= t);
    assert forall|i: int| 0 <= i <= t.len() implies #[trigger] h.fresh.take(i) =~= g.fresh.take(i) by {}
    assert forall|i: int| 0 <= i < t.len() && held(t[i], i) > #[trigger] h.fresh[i]
        implies sum(h.fresh.take(i + 1)) == 0 by {
        assert(h.fresh[i] == g.fresh[i] && t[i] == s[i]);
        assert(h.fresh.take(i + 1) =~= g.fresh.take(i + 1));
    }
    assert forall|i: int| 0 <= i < t.len() implies #[trigger] h.fresh[i] <= room(t[i], i, coroutine) by {
        assert(h.fresh[i] == g.fresh[i] && t[i] == s[i]);
    }
    assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] is Protected implies if h.began[i].1 == h.run { sum(h.fresh.take(i)) == h.began[i].0 }
           else { sum(h.fresh.take(i + 1)) == 0 && h.began[i].1 < h.run } by {
        assert(t[i] == s[i] && h.began[i] == g.began[i]);
        assert(h.fresh.take(i) =~= g.fresh.take(i));
        assert(h.fresh.take(i + 1) =~= g.fresh.take(i + 1));
    }
}

// The top frame changes without changing what it may hold.
proof fn top_good(depth: int, floor: int, sync: int, s: Seq<Activation>, t: Seq<Activation>, g: Log,
    h: Log, coroutine: bool)
    requires good(depth, floor, sync, s, g, coroutine), s.len() > 0, t.len() == s.len(),
        t.drop_last() == s.drop_last(),
        held(t.last(), s.len() - 1) == held(s.last(), s.len() - 1),
        room(t.last(), s.len() - 1, coroutine) == room(s.last(), s.len() - 1, coroutine),
        t.last() is Protected == s.last() is Protected, !(s.last() is Protected),
        t.last() is Substitution == s.last() is Substitution,
        s.last() is Substitution ==> t.last() == s.last(),
        h == (Log { made: h.made, ran: h.ran, ..g }),
        counted(pending(t), h.ran, h.made),
    ensures good(depth, floor, sync, t, h, coroutine),
{
    same_below(s, t);
    assert(substitutions(t) == substitutions(s));
    assert forall|i: int| 0 <= i < t.len() && held(t[i], i) > #[trigger] h.fresh[i]
        implies sum(h.fresh.take(i + 1)) == 0 by {
        assert(held(t[i], i) == held(s[i], i));
    }
    assert forall|i: int| 0 <= i < t.len() implies #[trigger] h.fresh[i] <= room(t[i], i, coroutine) by {
        assert(room(t[i], i, coroutine) == room(s[i], i, coroutine));
    }
    assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] is Protected implies if h.began[i].1 == h.run { sum(h.fresh.take(i)) == h.began[i].0 }
           else { sum(h.fresh.take(i + 1)) == 0 && h.began[i].1 < h.run } by {
        assert(t[i] == s[i]);
    }
}

// Take one registration from the top frame, which unwind_step and
// next_closer both do.
proof fn take_good(depth: int, floor: int, sync: int, s: Seq<Activation>, t: Seq<Activation>, g: Log,
    coroutine: bool)
    requires good(depth, floor, sync, s, g, coroutine), s.len() > 0, t.len() == s.len(),
        t.drop_last() == s.drop_last(),
        held(t.last(), s.len() - 1) == held(s.last(), s.len() - 1),
        match (s.last(), t.last()) {
            (Activation::Lua(a), Activation::Lua(b)) => a.closers.values@.len() > 0
                && b.closers.values@ == a.closers.values@.drop_last(),
            (Activation::Closers(a, _), Activation::Closers(b, _)) => a@.len() > 0 && b@ == a@.drop_last(),
            _ => false,
        },
    ensures registered(s.last()).len() > 0,
        good(depth, floor, sync, t, Log { ran: g.ran.push(registered(s.last()).last()), ..g }, coroutine),
        newest_first(g, Log { ran: g.ran.push(registered(s.last()).last()), ..g }, pending(t)),
{
    let h = Log { ran: g.ran.push(registered(s.last()).last()), ..g };
    assert(registered(t.last()) =~= registered(s.last()).drop_last());
    assert(pending(t) =~= pending(s).drop_last());
    assert(pending(s).last() == registered(s.last()).last());
    run_one(pending(s), g.ran, g.made);
    top_good(depth, floor, sync, s, t, g, h, coroutine);
    assert(h.ran.take(g.ran.len() as int) =~= g.ran);
}

struct ListTrace(Ghost<Seq<nat>>);

impl Closing<Slot> for ListTrace {
    type Id = nat;
    closed spec fn id(slot: Slot) -> nat { token(slot) }
    open spec fn can_stop() -> bool { false }
    closed spec fn ran(&self) -> Seq<nat> { self.0@ }
    open spec fn kept(&self) -> Seq<nat> { Seq::empty() }
    fn keeps_rest(&mut self) -> bool { false }
    fn exits(&mut self) -> bool { false }
    fn prepare(&mut self) {}
    fn leaves_rest(&mut self) -> bool { false }
    fn failed(&self) -> bool { false }
    fn retain(&mut self, rest: Vec<Slot>) {}
    fn detach(&mut self, rest: &mut Vec<Slot>) {}
    fn call(&mut self, target: Slot) { self.0 = Ghost(self.0@.push(token(target))); }
}

proof fn list_log(list: Seq<nat>, below: Seq<nat>, g: Log) -> (h: Log)
    requires counted(below + list, g.ran, g.made),
    ensures h == (Log { ran: g.ran + list.reverse(), ..g }), counted(below, h.ran, g.made),
        newest_first(g, h, below), drawn(g, h, below + list),
    decreases list.len(),
{
    let p = below + list;
    assert(g.ran.take(g.ran.len() as int) =~= g.ran);
    if list.len() == 0 {
        assert(p =~= below && g.ran + list.reverse() =~= g.ran);
        return g;
    }
    let q = below + list.drop_last();
    assert(p.drop_last() =~= q);
    assert(p.take(q.len() as int) =~= q);
    run_one(p, g.ran, g.made);
    let k = Log { ran: g.ran.push(p.last()), ..g };
    assert(k.ran.take(g.ran.len() as int) =~= g.ran);
    assert(p.contains(p.last()));
    assert(drawn(g, k, p));
    assert forall|i: int| 0 <= i < q.len() implies q[i] < k.ran.last() && 0 <= #[trigger] q[i] by {
        assert(q[i] == p[i]);
    }
    assert(newest_first(g, k, q));
    let h = list_log(list.drop_last(), below, k);
    assert(q.take(below.len() as int) =~= below);
    extend_newest(g, k, h, q, below);
    drawn_more(g, k, h, p, q);
    assert(list.reverse() =~= seq![p.last()] + list.drop_last().reverse());
    assert(k.ran =~= g.ran + seq![p.last()]);
    assert(h.ran =~= g.ran + list.reverse());
    h
}

// A popped API list goes through the same loop as vm.unwind. This trace
// supplies outcomes which do not retain the rest or exit the state.
fn run_list(list: Vec<Slot>, Ghost(below): Ghost<Seq<nat>>, Ghost(g): Ghost<Log>) -> (out: Ghost<Log>)
    requires counted(below + tokens(list@), g.ran, g.made),
    ensures out@ == (Log { ran: out@.ran, ..g }), counted(below, out@.ran, g.made),
        newest_first(g, out@, below), drawn(g, out@, below + tokens(list@)),
{
    let ghost slots = list@;
    let mut effects = ListTrace(Ghost(g.ran));
    let stopped = close_each(&mut effects, list);
    let ghost ids = tokens(slots);
    proof {
        assert(stopped is Done);
        assert(closing::ids::<Slot, ListTrace>(slots) =~= ids);
        assert(ids.skip(0) =~= ids);
        assert(closing::newest_first(ids) =~= ids.reverse());
    }
    let ghost h = list_log(ids, below, g);
    assert(effects.0@ == h.ran);
    Ghost(h)
}

spec fn resumed(g: Log) -> Log {
    Log { fresh: Seq::new(g.fresh.len(), |i: int| 0nat), run: g.run + 1, ..g }
}

proof fn zero_sum(f: Seq<nat>)
    requires forall|i: int| 0 <= i < f.len() ==> #[trigger] f[i] == 0,
    ensures sum(f) == 0,
    decreases f.len(),
{
    if f.len() > 0 {
        assert(f.last() == f[f.len() - 1]);
        zero_sum(f.drop_last());
    }
}

// Rebase at recovery or run exit. A returned closer can have left the
// activation stack before its level leaves the native counter.
fn resume_here(stack: &mut Stack, depth: &mut usize, floor: usize, Ghost(sync): Ghost<int>,
    Ghost(g): Ghost<Log>, Ghost(coroutine): Ghost<bool>, Ghost(retired): Ghost<nat>, clear: bool) -> (out: Ghost<Log>)
    requires good(*old(depth) as int - retired, floor as int, sync, old(stack)@, g, coroutine),
    ensures good(*final(depth) as int, floor as int, sync, final(stack)@, out@, coroutine),
        *final(depth) == floor, out@ == resumed(g), final(stack)@.len() == old(stack)@.len(),
        !clear ==> final(stack)@ == old(stack)@,
        forall|i: int| 0 <= i < old(stack)@.len() ==> match old(stack)@[i] {
            Activation::Pairs(_) => #[trigger] final(stack)@[i] is Pairs,
            a => final(stack)@[i] == a,
        },
{
    let ghost s = stack@;
    if clear { rebase_pairs(stack, depth, floor); }
    else { exchange(depth, floor); }
    proof { rebase_log(s, stack@, *old(depth) as int - retired, floor as int, floor as int, sync, g, coroutine); }
    Ghost(resumed(g))
}

proof fn rebase_log(s: Seq<Activation>, t: Seq<Activation>, depth: int, floor: int, outer: int,
    sync: int, g: Log, coroutine: bool)
    requires good(depth, floor, sync, s, g, coroutine), t.len() == s.len(),
        forall|i: int| 0 <= i < s.len() ==> match s[i] {
            Activation::Pairs(_) => #[trigger] t[i] is Pairs,
            a => t[i] == a,
        },
    ensures good(outer, outer, sync, t, resumed(g), coroutine),
{
    let h = resumed(g);
    assert forall|i: int| 0 <= i <= h.fresh.len() implies sum(#[trigger] h.fresh.take(i)) == 0 by {
        zero_sum(h.fresh.take(i));
    }
    zero_sum(h.fresh);
    assert forall|i: int| 0 <= i < t.len() implies registered(#[trigger] t[i]) == registered(s[i])
        && (t[i] is Protected ==> t[i] == s[i]) && (s[i] is Protected ==> t[i] == s[i]) by {}
    same_pending(s, t);
    same_substitutions(s, t);
    assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] is Protected
        implies g.began[i].1 < h.run by {
        assert(t[i] == s[i]);
    }
    assert forall|i: int| 0 <= i < t.len() && held(t[i], i) > #[trigger] h.fresh[i]
        implies sum(h.fresh.take(i + 1)) == 0 by {}
}

// Publish a suspension before obtaining the very same frames on resume.
fn yield_again(stack: &mut Stack, depth: &mut usize, floor: usize, values: Values,
    Ghost(sync): Ghost<int>, Ghost(g): Ghost<Log>, Ghost(coroutine): Ghost<bool>) -> (out: Ghost<Log>)
    requires good(*old(depth) as int, floor as int, sync, old(stack)@, g, coroutine),
    ensures good(*final(depth) as int, floor as int, sync, final(stack)@, out@, coroutine),
        *final(depth) == floor, final(stack)@.len() == old(stack)@.len(), out@ == resumed(g),
{
    let mut parked = Vec::new();
    std::mem::swap(stack, &mut parked);
    let (mut state, _) = publish(parked, Ok((values, true)));
    let (mut restored, _) = begin_resume(&mut state, Vec::new()).unwrap();
    std::mem::swap(stack, &mut restored);
    resume_here(stack, depth, floor, Ghost(sync), Ghost(g), Ghost(coroutine), Ghost(0nat), true)
}

proof fn same_pending(s: Seq<Activation>, t: Seq<Activation>)
    requires s.len() == t.len(), forall|i: int| 0 <= i < s.len() ==> registered(#[trigger] t[i]) == registered(s[i]),
    ensures pending(t) == pending(s),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(registered(t[s.len() - 1]) == registered(s[s.len() - 1]));
        assert forall|i: int| 0 <= i < s.len() - 1 implies registered(#[trigger] t.drop_last()[i])
            == registered(s.drop_last()[i]) by { assert(registered(t[i]) == registered(s[i])); }
        same_pending(s.drop_last(), t.drop_last());
    }
}

proof fn same_substitutions(s: Seq<Activation>, t: Seq<Activation>)
    requires s.len() == t.len(), forall|i: int| 0 <= i < s.len() ==>
        match s[i] { Activation::Pairs(_) => #[trigger] t[i] is Pairs, a => t[i] == a },
    ensures substitutions(t) == substitutions(s),
    decreases s.len(),
{
    if s.len() > 0 {
        let last = s.len() - 1;
        assert(s[last] is Pairs ==> t[last] is Pairs);
        assert(!(s[last] is Pairs) ==> t[last] == s[last]);
        assert forall|i: int| 0 <= i < last implies match s.drop_last()[i] {
            Activation::Pairs(_) => #[trigger] t.drop_last()[i] is Pairs, a => t.drop_last()[i] == a,
        } by { assert(s[i] is Pairs ==> t[i] is Pairs); assert(!(s[i] is Pairs) ==> t[i] == s[i]); }
        same_substitutions(s.drop_last(), t.drop_last());
    }
}

// The levels repay_region takes above a protected call cover all of this run
// there, and any excess means there is none of this run below either.
proof fn region_fresh(s: Seq<Activation>, f: Seq<nat>, index: int, n: int)
    requires 0 <= index < n <= s.len(), f.len() == s.len(),
        forall|j: int| index < j < s.len() ==> !(#[trigger] s[j] is Protected),
        forall|j: int| 0 <= j < s.len() ==> #[trigger] f[j] <= held(s[j], j),
        forall|j: int| 0 <= j < s.len() && held(s[j], j) > #[trigger] f[j] ==> sum(f.take(j + 1)) == 0,
    ensures ({
        let below = sum(f.take(index + 1));
        let taken = levels(s.take(n).skip(index + 1));
        &&& sum(f.take(n)) - below <= taken
        &&& sum(f.take(n)) - below < taken ==> below == 0
    }),
    decreases n,
{
    let region = s.take(n).skip(index + 1);
    if n == index + 1 {
        assert(region =~= Seq::<Activation>::empty());
    } else {
        let j = n - 1;
        region_fresh(s, f, index, j);
        assert(region.drop_last() =~= s.take(j).skip(index + 1));
        assert(region.last() == s[j]);
        assert(f.take(n).drop_last() =~= f.take(j));
        assert(f.take(n).last() == f[j]);
        assert(!(s[j] is Protected));
        if held(s[j], j) > f[j] {
            sum_prefix(f.take(n), index + 1);
            assert(f.take(n).take(index + 1) =~= f.take(index + 1));
        }
    }
}

proof fn substitutions_split(s: Seq<Activation>, k: int)
    requires 0 <= k <= s.len(),
    ensures substitutions(s) == substitutions(s.take(k)) + substitutions(s.skip(k)),
    decreases s.len(),
{
    if k < s.len() {
        substitutions_split(s.drop_last(), k);
        assert(s.drop_last().take(k) =~= s.take(k));
        assert(s.drop_last().skip(k) =~= s.skip(k).drop_last());
    } else {
        assert(s.take(k) =~= s);
        assert(s.skip(k) =~= Seq::<Activation>::empty());
    }
}

spec fn lowered_to(f: Seq<nat>, k: int) -> Seq<nat> {
    Seq::new(f.len(), |j: int| if j < k { f[j] } else { 0nat })
}

proof fn sum_lowered(f: Seq<nat>, k: int, n: int)
    requires 0 <= k <= f.len(), 0 <= n <= f.len(),
    ensures sum(lowered_to(f, k).take(n)) == sum(f.take(if n < k { n } else { k })),
    decreases n,
{
    let h = lowered_to(f, k);
    if n == 0 {
        assert(h.take(n) =~= f.take(n));
    } else {
        sum_lowered(f, k, n - 1);
        assert(h.take(n).drop_last() =~= h.take(n - 1));
        if n <= k {
            assert(h.take(n) =~= f.take(n));
        } else {
            assert(h.take(n).last() == 0);
        }
    }
}

spec fn unsubstituted(s: Seq<Activation>) -> bool {
    forall |i: int| 0 <= i < s.len() && #[trigger] s[i] is Substitution ==> !s[i]->Substitution_0.charged
}
proof fn no_substitutions(s: Seq<Activation>)
    requires unsubstituted(s),
    ensures substitutions(s) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        assert(unsubstituted(s.drop_last()));
        no_substitutions(s.drop_last());
        assert(s.last() == s[s.len() - 1]);
    }
}

// repay_region leaves exactly the levels of this run at and below the call.
#[verifier::rlimit(20)]
proof fn region_cleared(s: Seq<Activation>, t: Seq<Activation>, g: Log, index: int,
    floor: int, depth: int, sync: int, old_sync: int)
    requires good(floor + sum(g.fresh), floor, old_sync, s, g, false),
        0 <= index < s.len(), s[index] is Protected,
        forall|j: int| index < j < s.len() ==> !(#[trigger] s[j] is Protected),
        t.len() == s.len(), forall|j: int| 0 <= j < index + 1 ==> #[trigger] t[j] == s[j],
        forall|j: int| index < j < s.len() ==> cleared(s[j], #[trigger] t[j]),
        depth == lowered(floor + sum(g.fresh), floor, levels(s.skip(index + 1)) as int),
        sync == old_sync - substitutions(s.skip(index + 1)),
    ensures good(depth, floor, sync, t, Log { fresh: lowered_to(g.fresh, index + 1), ..g }, false),
        pending(t) == pending(s),
{
    let h = Log { fresh: lowered_to(g.fresh, index + 1), ..g };
    assert forall|j: int| 0 <= j < s.len() implies #[trigger] g.fresh[j] <= held(s[j], j) by {
        assert(g.fresh[j] <= room(s[j], j, false));
    }
    region_fresh(s, g.fresh, index, s.len() as int);
    assert(s.take(s.len() as int) =~= s);
    assert(g.fresh.take(s.len() as int) =~= g.fresh);
    sum_prefix(g.fresh, index + 1);
    sum_lowered(g.fresh, index + 1, s.len() as int);
    assert(h.fresh.take(s.len() as int) =~= h.fresh);
    assert forall|j: int| 0 <= j < s.len() implies registered(#[trigger] t[j]) == registered(s[j]) by {
        if j > index { assert(cleared(s[j], t[j])); }
    }
    same_pending(s, t);
    substitutions_split(s, index + 1);
    substitutions_split(t, index + 1);
    assert(t.take(index + 1) =~= s.take(index + 1));
    assert forall|j: int| 0 <= j < t.skip(index + 1).len() && #[trigger] t.skip(index + 1)[j] is Substitution
        implies !t.skip(index + 1)[j]->Substitution_0.charged by {
        assert(cleared(s[index + 1 + j], t[index + 1 + j]));
        assert(t.skip(index + 1)[j] == t[index + 1 + j]);
    }
    assert(unsubstituted(t.skip(index + 1)));
    no_substitutions(t.skip(index + 1));
    assert forall|i: int| 0 <= i < t.len() implies #[trigger] h.fresh[i] <= room(t[i], i, false) by {
        if i <= index { assert(t[i] == s[i] && h.fresh[i] == g.fresh[i]); }
    }
    assert forall|i: int| 0 <= i < t.len() && held(t[i], i) > #[trigger] h.fresh[i]
        implies sum(h.fresh.take(i + 1)) == 0 by {
        if i <= index {
            assert(t[i] == s[i] && h.fresh[i] == g.fresh[i]);
            sum_lowered(g.fresh, index + 1, i + 1);
        } else {
            assert(cleared(s[i], t[i]));
        }
    }
    assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] is Protected implies if h.began[i].1 == h.run { sum(h.fresh.take(i)) == h.began[i].0 }
           else { sum(h.fresh.take(i + 1)) == 0 && h.began[i].1 < h.run } by {
        if i > index { assert(cleared(s[i], t[i])); assert(s[i] is Protected); }
        assert(t[i] == s[i]);
        sum_lowered(g.fresh, index + 1, i);
        sum_lowered(g.fresh, index + 1, i + 1);
    }
}

// What a step ran was pending before it.
spec fn drawn(before: Log, after: Log, p: Seq<nat>) -> bool {
    forall|j: int| before.ran.len() <= j < after.ran.len() ==> p.contains(#[trigger] after.ran[j])
}

proof fn extend_newest(a: Log, b: Log, c: Log, p: Seq<nat>, q: Seq<nat>)
    requires newest_first(a, b, p), newest_first(b, c, q), drawn(b, c, p),
        q.len() <= p.len(), p.take(q.len() as int) == q,
    ensures newest_first(a, c, q),
{
    assert(c.ran.take(a.ran.len() as int) =~= b.ran.take(a.ran.len() as int)) by {
        assert forall|j: int| 0 <= j < a.ran.len() implies c.ran[j] == b.ran[j] by {
            assert(c.ran.take(b.ran.len() as int)[j] == c.ran[j]);
        }
    }
    assert forall|j: int| 0 <= j < b.ran.len() implies c.ran[j] == #[trigger] b.ran[j] by {
        assert(c.ran.take(b.ran.len() as int)[j] == c.ran[j]);
    }
    assert forall|j: int, k: int| a.ran.len() <= j < k < c.ran.len() implies c.ran[k] < c.ran[j] by {
        if k >= b.ran.len() && j < b.ran.len() {
            let x = c.ran[k];
            assert(p.contains(x));
            let i = choose|i: int| 0 <= i < p.len() && p[i] == x;
            assert(p[i] < b.ran[j]);
            assert(c.ran[j] == b.ran[j]);
        } else if k < b.ran.len() {
            assert(c.ran[j] == b.ran[j]);
            assert(c.ran[k] == b.ran[k]);
        }
    }
    assert forall|j: int, i: int| a.ran.len() <= j < c.ran.len() && 0 <= i < q.len()
        implies q[i] < #[trigger] c.ran[j] && 0 <= #[trigger] q[i] by {
        assert(p.take(q.len() as int)[i] == p[i]);
        if j < b.ran.len() { assert(p[i] < b.ran[j]); }
    }
}

// Give back what the frames above the catching call took in this run. A
// coroutine recovers at the resumer's level instead.
fn settle(stack: &mut Stack, depth: &mut usize, floor: usize, sync: &mut usize, index: usize,
    coroutine: bool, Ghost(g): Ghost<Log>, Ghost(retired): Ghost<nat>) -> (out: Ghost<Log>)
    requires good(*old(depth) as int - retired, floor as int, *old(sync) as int, old(stack)@, g, coroutine),
        !coroutine ==> retired == 0,
        index < old(stack)@.len(), old(stack)@[index as int] is Protected,
        forall|j: int| index < j < old(stack)@.len() ==> !(#[trigger] old(stack)@[j] is Protected),
    ensures
        good(*final(depth) as int, floor as int, *final(sync) as int, final(stack)@, out@, coroutine),
        final(stack)@.len() == old(stack)@.len(),
        forall|j: int| 0 <= j <= index ==> match old(stack)@[j] {
            Activation::Pairs(_) => #[trigger] final(stack)@[j] is Pairs,
            a => final(stack)@[j] == a,
        },
        forall|j: int| index < j < final(stack)@.len() ==> !(#[trigger] final(stack)@[j] is Protected),
        forall|j: int| index < j < final(stack)@.len() ==> #[trigger] out@.fresh[j] == 0,
        coroutine ==> *final(depth) == floor && sum(out@.fresh.take(index as int)) == 0,
        !coroutine ==> out@.run == g.run && out@.fresh.take(index + 1) == g.fresh.take(index + 1)
            && final(stack)@.take(index + 1) == old(stack)@.take(index + 1)
            && *final(sync) == *old(sync) - substitutions(old(stack)@.skip(index + 1)),
        out@.began == g.began, out@.ran == g.ran, out@.made == g.made,
        pending(final(stack)@) == pending(old(stack)@),
{
    let ghost whole = stack@;
    let ghost i = index as int;
    if coroutine {
        let h = resume_here(stack, depth, floor, Ghost(*sync as int), Ghost(g), Ghost(coroutine), Ghost(retired), true);
        proof {
            zero_sum(h@.fresh.take(i));
            assert forall|j: int| 0 <= j < stack@.len() implies registered(#[trigger] stack@[j]) == registered(whole[j]) by {
                assert(whole[j] is Pairs ==> stack@[j] is Pairs);
            }
            same_pending(whole, stack@);
            assert forall|j: int| index < j < stack@.len() implies !(#[trigger] stack@[j] is Protected) by {
                assert(!(whole[j] is Protected));
                assert(whole[j] is Pairs ==> stack@[j] is Pairs);
            }
        }
        h
    } else {
        proof {
            substitutions_split(whole, i + 1);
        }
        let len = stack.len();
        assert(index < len);
        repay_region(stack, index + 1, depth, floor, sync);
        let ghost h = Log { fresh: lowered_to(g.fresh, i + 1), ..g };
        proof {
            region_cleared(whole, stack@, g, i, floor as int, *depth as int, *sync as int,
                *old(sync) as int);
            assert(h.fresh.take(i + 1) =~= g.fresh.take(i + 1));
            assert forall|j: int| index < j < stack@.len() implies !(#[trigger] stack@[j] is Protected) by {
                assert(cleared(whole[j], stack@[j]));
                assert(!(whole[j] is Protected));
            }
            assert forall|j: int| 0 <= j <= index implies match whole[j] {
                Activation::Pairs(_) => #[trigger] stack@[j] is Pairs,
                a => stack@[j] == a,
            } by { assert(stack@[j] == whole[j]); }
        }
        Ghost(h)
    }
}

pub(crate) trait RecoveryClosing<T>: Sized {
    type Context;
    spec fn context(&self) -> Self::Context;
    spec fn ready(&self, stack: Seq<Activation>, limit: usize) -> bool;
    spec fn stopped(&self, stack: Seq<Activation>, stop: T) -> bool;

    fn recovery_step(&mut self, stack: &mut Stack, step: Unwound, message: String,
        point: Ghost<(Seq<Activation>, usize)>) -> (out: Result<String, T>)
        requires old(self).ready(point@.0, point@.1), point@.0.len() > point@.1,
            unwound(point@.0, old(stack)@, step),
        ensures final(self).context() == old(self).context(), match out {
            Ok(_) => final(self).ready(final(stack)@, point@.1) && final(stack)@.len() < point@.0.len(),
            Err(stop) => final(self).stopped(final(stack)@, stop),
        };
}

struct RecoverTrace {
    method: Option<Value>,
    error: Value,
    depth: usize,
    floor: usize,
    pending: usize,
    coroutine: bool,
    history: Ghost<(Seq<Activation>, Log)>,
    log: Ghost<Log>,
}

impl RecoveryClosing<()> for RecoverTrace {
    type Context = (usize, usize, bool, Seq<Activation>, Log, Value);
    spec fn context(&self) -> Self::Context {
        (self.floor, self.pending, self.coroutine, self.history@.0, self.history@.1, self.error)
    }
    spec fn ready(&self, stack: Seq<Activation>, limit: usize) -> bool {
        let (whole, g) = self.history@;
        let h = self.log@;
        &&& 0 < limit <= stack.len() <= whole.len() < usize::MAX && self.floor < usize::MAX
        &&& stack == whole.take(stack.len() as int) && whole[limit - 1] is Protected
        &&& forall|j: int| limit <= j < whole.len() ==> !(#[trigger] whole[j] is Protected)
        &&& forall|j: int| limit <= j < stack.len() ==> #[trigger] h.fresh[j] == 0
        &&& h.fresh.take(limit as int) == g.fresh.take(limit as int)
        &&& h.began.take(limit as int) == g.began.take(limit as int)
        &&& h.run == g.run && (self.coroutine ==> self.depth == self.floor)
        &&& good(self.depth as int, self.floor as int, self.pending as int, stack, h, self.coroutine)
        &&& newest_first(g, h, pending(stack)) && drawn(g, h, pending(whole))
        &&& pending(stack).len() <= pending(whole).len()
        &&& pending(whole).take(pending(stack).len() as int) == pending(stack)
    }
    spec fn stopped(&self, stack: Seq<Activation>, stop: ()) -> bool {
        let (whole, g) = self.history@;
        let h = self.log@;
        &&& good(self.depth as int, self.floor as int, self.pending as int, stack, h, self.coroutine)
        &&& newest_first(g, h, pending(stack)) && drawn(g, h, pending(whole))
        &&& stack.len() > 0 && stack.last() is Closing
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(60)]
    fn recovery_step(&mut self, stack: &mut Stack, step: Unwound, message: String,
        Ghost(point): Ghost<(Seq<Activation>, usize)>) -> Result<String, ()>
    {
        let ghost (before, limit) = point;
        let ghost i = limit as int - 1;
        let ghost (whole, g) = self.history@;
        let ghost was = self.log@;
        let ghost mut h = was;
        let depth = self.depth;
        let floor = self.floor;
        let ghost sync = self.pending as int;
        let coroutine = self.coroutine;
        match step {
            Unwound::Closer(value) => {
                proof {
                    take_good(depth as int, floor as int, sync, before, stack@, was, coroutine);
                    h = Log { ran: was.ran.push(registered(before.last()).last()), ..was };
                    assert(pending(before).last() == h.ran.last());
                    assert(pending(before).contains(pending(before).last()));
                    assert(pending(stack@) =~= pending(before).drop_last());
                    assert(pending(before).take(pending(stack@).len() as int) =~= pending(stack@));
                    extend_newest(g, was, h, pending(before), pending(stack@));
                    drawn_more(g, was, h, pending(whole), pending(before));
                }
                let ghost s = stack@;
                let (_action, _refusal) = recover_closer(stack, &mut self.depth, self.pending, coroutine,
                    self.method, value, (self.error, message));
                let ghost took: nat = if coroutine { 1 } else { 0 };
                proof {
                    let closing = stack@.last();
                    assert(closing is Closing && stack@ == s.push(closing));
                    push_good(depth as int, floor as int, sync, s, h, coroutine, closing, took);
                    pending_push(s, closing);
                    assert(pending(stack@) =~= pending(s));
                    h = entered(h, took);
                }
                self.log = Ghost(h);
                return Err(());
            }
            Unwound::Frame(Activation::Api(frame)) => {
                proof {
                    assert(before.len() - 1 > i);
                    assert(was.fresh.last() == 0);
                    pop_good(depth as int, floor as int, sync, before, was, coroutine);
                    assert(pending(before) =~= pending(stack@) + tokens(frame.close@));
                }
                let Ghost(next) = run_list(frame.close, Ghost(pending(stack@)), Ghost(exited(was)));
                proof {
                    h = next;
                    assert(pending(before).take(pending(stack@).len() as int) =~= pending(stack@));
                    extend_newest(g, exited(was), h, pending(before), pending(stack@));
                    drawn_more(g, exited(was), h, pending(whole), pending(before));
                }
            }
            Unwound::Frame(left) => {
                proof {
                    assert(before.len() - 1 > i);
                    assert(registered(before.last()).len() == 0);
                    assert(was.fresh.last() == 0);
                    pop_good(depth as int, floor as int, sync, before, was, coroutine);
                    h = exited(was);
                    assert(pending(stack@) =~= pending(before));
                    assert(pending(before).take(pending(stack@).len() as int) =~= pending(stack@));
                }
            }
        }
        proof {
            assert(stack@ =~= whole.take(stack@.len() as int));
            assert(h.fresh.take(i + 1) =~= was.fresh.take(i + 1));
            assert(h.began.take(i + 1) =~= was.began.take(i + 1));
            prefix_of(pending(whole), pending(before), pending(stack@));
        }
        self.log = Ghost(h);
        Ok(message)
    }
}

// The frames above the catching call, one registration or frame a step, until
// a close method has to run.
fn unwind_above(stack: &mut Stack, depth: &mut usize, floor: usize, pending_depth: usize,
    index: usize, method: Option<Value>, error: Value, message: String, coroutine: bool,
    Ghost(g): Ghost<Log>) -> (out: (bool, Ghost<Log>))
    requires good(*old(depth) as int, floor as int, pending_depth as int, old(stack)@, g, coroutine),
        index < old(stack)@.len() < usize::MAX, floor < usize::MAX,
        old(stack)@[index as int] is Protected,
        forall|j: int| index < j < old(stack)@.len() ==> !(#[trigger] old(stack)@[j] is Protected),
        forall|j: int| index < j < old(stack)@.len() ==> #[trigger] g.fresh[j] == 0,
        coroutine ==> *old(depth) == floor,
    ensures
        good(*final(depth) as int, floor as int, pending_depth as int, final(stack)@, out.1@, coroutine),
        newest_first(g, out.1@, pending(final(stack)@)),
        drawn(g, out.1@, pending(old(stack)@)),
        out.1@.fault == Some((Some(index), error)),
        out.0 ==> final(stack)@.len() > 0 && final(stack)@.last() is Closing,
        !out.0 ==> {
            &&& final(stack)@ == old(stack)@.take(index + 1)
            &&& out.1@.fresh.take(index + 1) == g.fresh.take(index + 1)
            &&& out.1@.began.take(index + 1) == g.began.take(index + 1)
            &&& out.1@.run == g.run
            &&& coroutine ==> *final(depth) == floor
        },
{
    proof {
        assert(g.ran.take(g.ran.len() as int) =~= g.ran);
        assert(stack@.take(stack@.len() as int) =~= stack@);
        assert(pending(stack@).take(pending(stack@).len() as int) =~= pending(stack@));
    }
    let mut effects = RecoverTrace { method, error, depth: *depth, floor, pending: pending_depth,
        coroutine, history: Ghost((stack@, g)), log: Ghost(g) };
    let out = recover_frames(stack, &mut effects, index + 1, message);
    *depth = effects.depth;
    (out.is_err(), Ghost(Log { fault: Some((Some(index), effects.error)), ..effects.log@ }))
}

proof fn prefix_of(p: Seq<nat>, q: Seq<nat>, r: Seq<nat>)
    requires q.len() <= p.len(), r.len() <= q.len(), p.take(q.len() as int) == q, q.take(r.len() as int) == r,
    ensures p.take(r.len() as int) == r,
{
    assert(p.take(r.len() as int) =~= q.take(r.len() as int));
}

proof fn drawn_more(a: Log, b: Log, c: Log, p: Seq<nat>, q: Seq<nat>)
    requires drawn(a, b, p), drawn(b, c, q), a.ran.len() <= b.ran.len() <= c.ran.len(),
        c.ran.take(b.ran.len() as int) == b.ran, q.len() <= p.len(), p.take(q.len() as int) == q,
    ensures drawn(a, c, p),
{
    assert forall|j: int| a.ran.len() <= j < c.ran.len() implies p.contains(#[trigger] c.ran[j]) by {
        if j < b.ran.len() {
            assert(c.ran.take(b.ran.len() as int)[j] == c.ran[j]);
            assert(p.contains(b.ran[j]));
        } else {
            assert(q.contains(c.ran[j]));
            let k = choose|k: int| 0 <= k < q.len() && q[k] == c.ran[j];
            assert(p.take(q.len() as int)[k] == p[k]);
        }
    }
}

spec fn fault_base(s: Seq<Activation>) -> Option<usize> {
    match boundary(s, s.len()) { Some((index, _)) => Some(index), None => None }
}

// An error leaves the run: to the innermost protected call, to a close
// method on the way there, or out of the run when nothing catches it.
fn raise(stack: &mut Stack, depth: &mut usize, floor: usize, sync: &mut usize, method: Option<Value>,
    error: Value, message: String, coroutine: bool, Ghost(g): Ghost<Log>, Ghost(retired): Ghost<nat>) -> (out: Ghost<Log>)
    requires good(*old(depth) as int - retired, floor as int, *old(sync) as int, old(stack)@, g, coroutine),
        !coroutine ==> retired == 0,
        old(stack)@.len() < usize::MAX, floor < usize::MAX, *old(depth) < usize::MAX,
    ensures
        good(*final(depth) as int, floor as int, *final(sync) as int, final(stack)@, out@, coroutine),
        newest_first(g, out@, pending(final(stack)@)),
        out@.fault == Some((fault_base(old(stack)@), error)),
        match boundary(old(stack)@, old(stack)@.len()) {
            Some((index, base)) => !(final(stack)@.len() > 0 && final(stack)@.last() is Closing) ==> {
                // The depth after a catch is the depth when the protected call
                // began, unless its thread was resumed in between. A coroutine
                // recovers at the resumer's level.
                &&& if base is Some { final(stack)@.len() == index } else {
                        final(stack)@.len() == index + 1 && final(stack)@.last() is Forward
                    }
                &&& forall|j: int| 0 <= j < index ==> match old(stack)@[j] {
                        Activation::Pairs(_) => #[trigger] final(stack)@[j] is Pairs,
                        a => final(stack)@[j] == a,
                    }
                &&& !coroutine ==> {
                    &&& final(stack)@ == if base.is_some() { old(stack)@.take(index as int) }
                        else { old(stack)@.take(index as int).push(Activation::Forward) }
                    &&& *final(sync) == *old(sync) - substitutions(old(stack)@.skip(index + 1))
                    &&& balanced(*final(depth) as int, floor as int, final(stack)@)
                }
                &&& *final(depth) == floor
                        + if !coroutine && g.began[index as int].1 == g.run { g.began[index as int].0 } else { 0 }
            },
            None => *final(depth) == floor && (!coroutine ==> final(stack)@ == old(stack)@),
        },
{
    let ghost whole = stack@;
    assert(g.ran.take(g.ran.len() as int) =~= g.ran);
    proof {
        boundary_is_innermost(whole, whole.len());
        assert(whole.take(whole.len() as int) =~= whole);
        same_catcher(whole, whole.len());
    }
    let Some((index, base)) = catching_boundary(stack, false) else {
        // run_thread passes the error out untouched. The enclosing run's
        // exit restores its depth; only leave_resume clears pair flags.
        let Ghost(h) = resume_here(stack, depth, floor, Ghost(*sync as int), Ghost(g), Ghost(coroutine), Ghost(retired), coroutine);
        return Ghost(Log { fault: Some((None, error)), ..h });
    };
    let ghost i = index as int;
    assert(whole[i] is Protected);
    let Ghost(k) = settle(stack, depth, floor, sync, index, coroutine, Ghost(g), Ghost(retired));
    let ghost settled = stack@;
    assert(k.ran.take(k.ran.len() as int) =~= k.ran);
    proof { assert(settled[i] is Protected); }
    let (suspended, Ghost(h)) = unwind_above(stack, depth, floor, *sync, index, method,
        error, message, coroutine, Ghost(k));
    if suspended {
        return Ghost(h);
    }
    let ghost held_stack = stack@;
    leave_boundary(stack, base);
    proof {
        assert(held_stack[i] == settled[i]);
        assert(held_stack.last() == held_stack[i]);
        pop_good(*depth as int, floor as int, *sync as int, held_stack, h, coroutine);
        assert(h.fresh.take(i + 1) =~= h.fresh);
        assert(h.fresh.drop_last() =~= h.fresh.take(i));
        assert(k.fresh.take(i) =~= h.fresh.take(i)) by {
            assert(k.fresh.take(i + 1).take(i) =~= k.fresh.take(i));
            assert(h.fresh.take(i + 1).take(i) =~= h.fresh.take(i));
        }
        assert(h.began[i] == h.began.take(i + 1)[i]);
        assert(k.began[i] == k.began.take(i + 1)[i]);
        assert(h.fresh[i] <= room(held_stack[i], i, coroutine));
        assert(h.fresh.last() == 0 && held(held_stack[i], i) > 0 ==> sum(h.fresh) == 0) by {
            if h.fresh.last() == 0 && held(held_stack[i], i) > 0 { assert(held(held_stack[i], i) > h.fresh[i]); }
        }
    }
    repay_boundary(depth, floor, index, base);
    let ghost s = held_stack.drop_last();
    let ghost end = if base is Some { exited(h) } else { entered(exited(h), 0) };
    proof {
        if base is None {
            assert(stack@ == s.push(Activation::Forward));
            push_good(*depth as int, floor as int, *sync as int, s, exited(h), coroutine,
                Activation::Forward, 0);
            pending_push(s, Activation::Forward);
        }
        assert(pending(stack@) =~= pending(held_stack));
        assert forall|j: int| 0 <= j < i implies match whole[j] {
            Activation::Pairs(_) => #[trigger] stack@[j] is Pairs,
            a => stack@[j] == a,
        } by {
            assert(stack@[j] == held_stack[j]);
            assert(held_stack[j] == settled[j]);
        }
        if !coroutine {
            assert(held_stack =~= whole.take(i + 1));
            assert(s =~= whole.take(i));
            assert(stack@ == if base.is_some() { s } else { s.push(Activation::Forward) });
            good_implies_balanced(*depth as int, floor as int, *sync as int, stack@, end);
            sum_prefix(g.fresh.take(i + 1), i);
            assert(g.fresh.take(i + 1).take(i) =~= g.fresh.take(i));
        }
        assert(end.ran == h.ran);
    }
    Ghost(end)
}

proof fn fresh_le_total(s: Seq<Activation>, fresh: Seq<nat>)
    requires fresh.len() == s.len(),
        forall |i: int| 0 <= i < s.len() ==> #[trigger] fresh[i] <= held(s[i], i),
    ensures sum(fresh) <= total(s),
    decreases s.len(),
{
    if s.len() > 0 {
        fresh_le_total(s.drop_last(), fresh.drop_last());
        assert(fresh.last() == fresh[s.len() - 1]);
    }
}

proof fn good_implies_balanced(depth: int, floor: int, sync: int, s: Seq<Activation>, g: Log)
    requires good(depth, floor, sync, s, g, false),
    ensures balanced(depth, floor, s),
{
    assert forall |i: int| 0 <= i < s.len() implies #[trigger] g.fresh[i] <= held(s[i], i) by {
        assert(room(s[i], i, false) == held(s[i], i));
    }
    fresh_le_total(s, g.fresh);
}

// The top frame changes the level it holds, and depth with it.
proof fn level_good(depth: int, new_depth: int, floor: int, sync: int, s: Seq<Activation>,
    t: Seq<Activation>, g: Log, coroutine: bool, took: nat)
    requires good(depth, floor, sync, s, g, coroutine), s.len() > 0, t.len() == s.len(),
        t.drop_last() == s.drop_last(), s.last() is Lua, t.last() is Lua,
        t.last()->Lua_0.closers.values@ == s.last()->Lua_0.closers.values@,
        took <= held(t.last(), s.len() - 1),
        new_depth == depth - g.fresh.last() + took,
        took < held(t.last(), s.len() - 1) ==> new_depth == floor,
    ensures good(new_depth, floor, sync, t, Log { fresh: g.fresh.update(s.len() - 1, took), ..g }, coroutine),
{
    let h = Log { fresh: g.fresh.update(s.len() - 1, took), ..g };
    let top = s.len() - 1;
    assert(h.fresh =~= g.fresh.drop_last().push(took));
    assert(g.fresh =~= g.fresh.drop_last().push(g.fresh.last()));
    sum_push(g.fresh.drop_last(), took);
    sum_push(g.fresh.drop_last(), g.fresh.last());
    same_below(s, t);
    assert forall|i: int| 0 <= i <= top implies #[trigger] h.fresh.take(i) =~= g.fresh.take(i) by {}
    assert(h.fresh.take(top + 1) =~= h.fresh);
    assert(pending(t) =~= pending(s));
    assert(substitutions(t) == substitutions(s));
    assert forall|i: int| 0 <= i < t.len() && held(t[i], i) > #[trigger] h.fresh[i]
        implies sum(h.fresh.take(i + 1)) == 0 by {
        if i < top {
            assert(t[i] == s[i] && h.fresh[i] == g.fresh[i]);
            assert(h.fresh.take(i + 1) =~= g.fresh.take(i + 1));
        }
    }
    assert forall|i: int| 0 <= i < t.len() implies #[trigger] h.fresh[i] <= room(t[i], i, coroutine) by {
        if i < top { assert(t[i] == s[i] && h.fresh[i] == g.fresh[i]); }
    }
    assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] is Protected implies if h.began[i].1 == h.run { sum(h.fresh.take(i)) == h.began[i].0 }
           else { sum(h.fresh.take(i + 1)) == 0 && h.began[i].1 < h.run } by {
        assert(t[i] == s[i]);
        assert(h.fresh.take(i) =~= g.fresh.take(i));
        assert(h.fresh.take(i + 1) =~= g.fresh.take(i + 1));
    }
}

// Its callee returned. A charge from before a resume finds the floor.
fn move_return(stack: &mut Stack, depth: &mut usize, floor: usize, Ghost(sync): Ghost<int>,
    Ghost(g): Ghost<Log>, Ghost(coroutine): Ghost<bool>) -> (out: Ghost<Log>)
    requires good(*old(depth) as int, floor as int, sync, old(stack)@, g, coroutine),
        old(stack)@.len() > 0, old(stack)@.last() is Lua,
    ensures out@.made == g.made, good(*final(depth) as int, floor as int, sync, final(stack)@, out@, coroutine),
        *final(depth) <= *old(depth), final(stack)@.len() == old(stack)@.len(),
        final(stack)@.last() is Lua && !final(stack)@.last()->Lua_0.native_dispatch,
{
    let ghost s = stack@;
    let Some(Activation::Lua(frame)) = stack.last_mut() else { return Ghost(g); };
    repay_call(depth, floor, &mut frame.native_dispatch);
    proof {
        let top = s.len() - 1;
        assert(g.fresh[top] <= room(s[top], top, coroutine));
        assert(g.fresh =~= g.fresh.drop_last().push(g.fresh.last()));
        sum_push(g.fresh.drop_last(), g.fresh.last());
        if held(s[top], top) > g.fresh[top] {
            assert(g.fresh.take(top + 1) =~= g.fresh);
        }
        assert(stack@.drop_last() =~= s.drop_last());
        level_good(*old(depth) as int, *depth as int, floor as int, sync, s, stack@, g, coroutine, 0);
    }
    Ghost(Log { fresh: g.fresh.update(s.len() - 1, 0), ..g })
}

// A return into pairs, pcall or a forwarding frame.
fn move_leave(stack: &mut Stack, depth: &mut usize, floor: usize, Ghost(sync): Ghost<int>,
    Ghost(g): Ghost<Log>, Ghost(coroutine): Ghost<bool>) -> (out: Ghost<Log>)
    requires good(*old(depth) as int, floor as int, sync, old(stack)@, g, coroutine),
        old(stack)@.len() > 0,
        old(stack)@.last() is Pairs || old(stack)@.last() is Forward || old(stack)@.last() is Protected
            || old(stack)@.last() is Call,
    ensures out@.made == g.made, good(*final(depth) as int, floor as int, sync, final(stack)@, out@, coroutine),
        final(stack)@ == old(stack)@.drop_last(), !g.left.contains(g.live.last()),
        out@.left == g.left.insert(g.live.last()),
{
    let ghost s = stack@;
    proof {
        let top = s.len() - 1;
        assert(g.fresh[top] <= room(s[top], top, coroutine));
        assert(g.fresh =~= g.fresh.drop_last().push(g.fresh.last()));
        sum_push(g.fresh.drop_last(), g.fresh.last());
        if held(s[top], top) > g.fresh[top] {
            assert(g.fresh.take(top + 1) =~= g.fresh);
        }
        pop_good(*depth as int, floor as int, sync, s, g, coroutine);
    }
    let left = leave_frame(stack, depth, floor);
    let mut values = Vec::new();
    match left {
        Some(Activation::Pairs(row)) if row.2.is_none() => pairs_results(&mut values),
        Some(Activation::Protected(..) | Activation::Call(_)) => return_success(&mut values),
        _ => {},
    }
    Ghost(exited(g))
}

// A Lua frame with no close list left, or a finished substitution, leaves.
fn move_end(stack: &mut Stack, depth: &mut usize, floor: usize, Ghost(sync): Ghost<int>,
    Ghost(g): Ghost<Log>, Ghost(coroutine): Ghost<bool>) -> (out: Ghost<Log>)
    requires good(*old(depth) as int, floor as int, sync, old(stack)@, g, coroutine),
        old(stack)@.len() > 0,
        match old(stack)@.last() {
            Activation::Lua(f) => !f.native_dispatch && f.closers.values@.len() == 0,
            Activation::Substitution(f) => !f.charged,
            _ => false,
        },
    ensures out@.made == g.made, good(*final(depth) as int, floor as int, sync, final(stack)@, out@, coroutine),
        final(stack)@ == old(stack)@.drop_last(), !g.left.contains(g.live.last()),
        out@.left == g.left.insert(g.live.last()),
{
    let ghost s = stack@;
    proof {
        let top = s.len() - 1;
        assert(g.fresh[top] <= room(s[top], top, coroutine));
        pop_good(*depth as int, floor as int, sync, s, g, coroutine);
    }
    pop_frame(stack);
    Ghost(exited(g))
}

// The popped frame owns its list until vm.unwind hands its targets to the
// VM. The close-list effects of this trace do not suspend or self-close.
fn move_leave_with_list(stack: &mut Stack, depth: usize, floor: usize, Ghost(sync): Ghost<int>,
    Ghost(g): Ghost<Log>, Ghost(coroutine): Ghost<bool>) -> (out: Ghost<Log>)
    requires good(depth as int, floor as int, sync, old(stack)@, g, coroutine),
        old(stack)@.len() > 0, match old(stack)@.last() {
            Activation::Lua(frame) => !frame.native_dispatch,
            Activation::Api(_) => true,
            _ => false,
        },
    ensures good(depth as int, floor as int, sync, final(stack)@, out@, coroutine),
        final(stack)@ == old(stack)@.drop_last(), out@.left == g.left.insert(g.live.last()), out@.made == g.made,
        out@.live == g.live.drop_last(),
{
    let ghost s = stack@;
    proof {
        let top = s.len() - 1;
        assert(g.fresh[top] <= room(s[top], top, coroutine));
        pop_good(depth as int, floor as int, sync, s, g, coroutine);
    }
    let list = match pop_frame(stack) {
        Some(Activation::Lua(frame)) => frame.closers.values,
        Some(Activation::Api(frame)) => frame.close,
        _ => { assert(false); return Ghost(g); },
    };
    proof {
        assert(registered(s.last()) =~= tokens(list@));
        assert(pending(s) =~= pending(stack@) + tokens(list@));
    }
    run_list(list, Ghost(pending(stack@)), Ghost(exited(g)))
}

// Lua frame entry, substitution entry and the frames that only carry a close
// list (parked API calls and retained slots).
fn move_push(stack: &mut Stack, frame: Activation, depth: usize, floor: usize, Ghost(sync): Ghost<int>,
    Ghost(g): Ghost<Log>, Ghost(coroutine): Ghost<bool>) -> (out: Ghost<Log>)
    requires good(depth as int, floor as int, sync, old(stack)@, g, coroutine),
        old(stack)@.len() < usize::MAX,
        match frame {
            Activation::Lua(f) => !f.native_dispatch && f.closers.values@.len() == 0,
            Activation::Substitution(f) => !f.charged,
            Activation::Api(f) => f.close@.len() == 0,
            Activation::Closers(slots, _) => slots@.len() == 0,
            Activation::Forward => true,
            _ => false,
        },
    ensures out@.made == g.made, good(depth as int, floor as int, sync, final(stack)@, out@, coroutine),
        final(stack)@ == old(stack)@.push(frame), out@.left == g.left, out@.live == g.live.push(g.entered),
{
    proof {
        assert(registered(frame) =~= Seq::<nat>::empty());
        push_good(depth as int, floor as int, sync, stack@, g, coroutine, frame, 0);
    }
    if matches!(&frame, Activation::Api(_)) {
        let _ = park_activation(stack, frame, Vec::new(), Some(Value::Nil), Vec::new());
        assert(stack@ =~= old(stack)@.push(frame));
    } else {
        push_frame(stack, frame);
    }
    Ghost(entered(g, 0))
}

fn move_pairs(stack: &mut Stack, depth: &mut usize, floor: usize, Ghost(sync): Ghost<int>, charged: bool,
    Ghost(g): Ghost<Log>, Ghost(coroutine): Ghost<bool>) -> (out: Ghost<Log>)
    requires good(*old(depth) as int, floor as int, sync, old(stack)@, g, coroutine),
        old(stack)@.len() < usize::MAX, *old(depth) < usize::MAX,
    ensures out@.made == g.made, good(*final(depth) as int, floor as int, sync, final(stack)@, out@, coroutine),
{
    let ghost s = stack@;
    let row = PairsSlots(0, charged, None);
    enter_pairs(stack, depth, row);
    let ghost took: nat = if charged { 1 } else { 0 };
    proof {
        push_good(*old(depth) as int, floor as int, sync, s, g, coroutine, stack@.last(), took);
        assert(stack@ =~= s.push(stack@.last()));
    }
    Ghost(entered(g, took))
}

fn move_protect(stack: &mut Stack, depth: &mut usize, floor: usize, Ghost(sync): Ghost<int>,
    Ghost(g): Ghost<Log>, Ghost(coroutine): Ghost<bool>) -> (out: Ghost<Log>)
    requires good(*old(depth) as int, floor as int, sync, old(stack)@, g, coroutine),
        old(stack)@.len() < usize::MAX, *old(depth) < usize::MAX,
    ensures out@.made == g.made, good(*final(depth) as int, floor as int, sync, final(stack)@, out@, coroutine),
        final(stack)@.len() == old(stack)@.len() + 1, final(stack)@.last() is Protected,
        out@.began.last() == ((*old(depth) - floor) as nat, g.run), out@.run == g.run,
{
    let ghost s = stack@;
    enter_protected(stack, depth, None);
    proof {
        push_good(*old(depth) as int, floor as int, sync, s, g, coroutine, stack@.last(), 1);
        assert(stack@ =~= s.push(stack@.last()));
    }
    Ghost(entered(g, 1))
}

// One extrema scan may repeatedly admit callbacks on the same argument
// window. A previous reply cannot change the next callback's budget.
fn comparison_cycle(depth: usize, floor: usize, sync: usize)
    -> (refusal: Option<&'static str>)
    requires floor <= depth,
    ensures refusal == native_call_error_at(depth as int + sync as int + 1),
{
    let mut live = depth;
    let mut charged = false;
    let refusal = admit_library_callback(&mut live, sync, &mut charged);
    if refusal.is_none() {
        assert(floor < live);
        repay_call(&mut live, floor, &mut charged);
    }
    assert(live == depth && !charged);
    let repeated = admit_library_callback(&mut live, sync, &mut charged);
    assert(repeated == refusal);
    refusal
}

// The synchronous gsub callback counts outside native_depth.
fn move_substitution_call(stack: &mut Stack, depth: usize, floor: usize, sync: &mut usize,
    returning: bool, Ghost(g): Ghost<Log>, Ghost(coroutine): Ghost<bool>) -> (error: Option<&'static str>)
    requires good(depth as int, floor as int, *old(sync) as int, old(stack)@, g, coroutine),
        old(stack)@.len() > 0, old(stack)@.last() is Substitution,
        !returning ==> !old(stack)@.last()->Substitution_0.charged,
    ensures good(depth as int, floor as int, *final(sync) as int, final(stack)@, g, coroutine),
        final(stack)@.len() == old(stack)@.len(), final(stack)@.last() is Substitution,
        final(stack)@.drop_last() == old(stack)@.drop_last(),
        error == (if returning { None } else { native_call_error_at(depth as int + *old(sync) as int + 1) }),
        final(stack)@.last()->Substitution_0.charged == (!returning && error.is_none()),
{
    let ghost s = stack@;
    let Some(Activation::Substitution(frame)) = stack.last_mut() else { return None; };
    let error = if returning {
        assert(frame.charged ==> substitutions(s) > 0);
        repay_substitution(sync, &mut frame.charged);
        None
    } else {
        admit_substitution(depth, sync, &mut frame.charged)
    };
    proof {
        let t = stack@;
        let top = s.len() - 1;
        assert(t.drop_last() =~= s.drop_last());
        same_below(s, t);
        assert(pending(t) =~= pending(s));
        assert forall|i: int| 0 <= i < t.len() && held(t[i], i) > #[trigger] g.fresh[i]
            implies sum(g.fresh.take(i + 1)) == 0 by { assert(held(t[i], i) == held(s[i], i)); }
        assert forall|i: int| 0 <= i < t.len() implies #[trigger] g.fresh[i] <= room(t[i], i, coroutine) by {
            assert(room(t[i], i, coroutine) == room(s[i], i, coroutine));
        }
        assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] is Protected implies if g.began[i].1 == g.run { sum(g.fresh.take(i)) == g.began[i].0 }
               else { sum(g.fresh.take(i + 1)) == 0 && g.began[i].1 < g.run } by { assert(t[i] == s[i]); }
    }
    error
}

// An OP_TBC registration belongs to an active Lua frame.
fn move_register(stack: &mut Stack, depth: usize, floor: usize, Ghost(sync): Ghost<int>, made: &mut u64,
    Ghost(g): Ghost<Log>, Ghost(coroutine): Ghost<bool>) -> (out: Ghost<Log>)
    requires good(depth as int, floor as int, sync, old(stack)@, g, coroutine), g.made == *old(made),
        *old(made) < u64::MAX - 1, old(stack)@.len() > 0,
        old(stack)@.last() is Lua,
    ensures good(depth as int, floor as int, sync, final(stack)@, out@, coroutine),
        out@.made == *final(made), out@.ran == g.ran, pending(final(stack)@) == pending(old(stack)@).push(out@.made),
{
    let ghost s = stack@;
    let slot = Value::Token(*made);
    *made += 1;
    let Some(Activation::Lua(frame)) = stack.last_mut() else { assert(false); return Ghost(g); };
    proof { use_type_invariant(&*frame); }
    let mut closers = CloseStack { registers: Vec::new(), values: Vec::new() };
    std::mem::swap(&mut frame.closers, &mut closers);
    let reg = closers.registers.len();
    let allowed = close_register_in_order(&closers.registers, reg);
    assert(allowed);
    push_close_register(&mut closers.registers, &mut closers.values, reg, slot);
    frame.closers = closers;
    let ghost h = Log { made: g.made + 1, ..g };
    proof {
        let t = stack@;
        assert(t.drop_last() =~= s.drop_last());
        assert(registered(t.last()) =~= registered(s.last()).push(g.made + 1));
        assert(pending(t) =~= pending(s).push(g.made + 1));
        register_one(pending(s), g.ran, g.made);
        top_good(depth as int, floor as int, sync, s, t, g, h, coroutine);
    }
    Ghost(h)
}

// An imported list is already registered in its native caller. Install it
// with the frame; the guest frame cannot append to a parked or retained list.
fn move_import(stack: &mut Stack, depth: usize, floor: usize, Ghost(sync): Ghost<int>, made: &mut u64,
    api: bool, detached: bool, Ghost(g): Ghost<Log>, Ghost(coroutine): Ghost<bool>) -> (out: Ghost<Log>)
    requires good(depth as int, floor as int, sync, old(stack)@, g, coroutine),
        g.made == *old(made), *old(made) < u64::MAX - 1, old(stack)@.len() < usize::MAX,
    ensures good(depth as int, floor as int, sync, final(stack)@, out@, coroutine),
        out@.made == *final(made), out@.ran == g.ran,
        pending(final(stack)@) == pending(old(stack)@).push(out@.made),
{
    let ghost s = stack@;
    let slots = vec![Value::Token(*made)];
    *made += 1;
    let frame = if api { Activation::Api(ApiContinuation { close: slots }) }
        else { Activation::Closers(slots, detached) };
    proof {
        assert(registered(frame) =~= seq![g.made + 1]);
        register_one(pending(s), g.ran, g.made);
        assert(pending(s) + registered(frame) =~= pending(s).push(g.made + 1));
        push_good_registrations(depth as int, floor as int, sync, s, g, coroutine, frame, 0, g.made + 1);
        pending_push(s, frame);
    }
    if api {
        let _ = park_activation(stack, frame, Vec::new(), Some(Value::Nil), Vec::new());
        assert(stack@ =~= s.push(frame));
    } else {
        push_frame(stack, frame);
    }
    Ghost(Log { made: g.made + 1, ..entered(g, 0) })
}

// CLOSE and RETURN take the newest registration of the running frame.
fn move_close(stack: &mut Stack, depth: usize, floor: usize, Ghost(sync): Ghost<int>,
    Ghost(g): Ghost<Log>, Ghost(coroutine): Ghost<bool>) -> (out: Ghost<Log>)
    requires good(depth as int, floor as int, sync, old(stack)@, g, coroutine),
        old(stack)@.len() > 0, old(stack)@.last() is Lua, old(stack)@.last()->Lua_0.closers.values@.len() > 0,
    ensures good(depth as int, floor as int, sync, final(stack)@, out@, coroutine),
        out@.ran.len() == g.ran.len() + 1, newest_first(g, out@, pending(final(stack)@)),
        out@.left == g.left, out@.live == g.live,
        final(stack)@.len() == old(stack)@.len(), final(stack)@.drop_last() == old(stack)@.drop_last(),
        final(stack)@.last() is Lua,
        final(stack)@.last()->Lua_0.native_dispatch == old(stack)@.last()->Lua_0.native_dispatch,
        final(stack)@.last()->Lua_0.closers.values@ == old(stack)@.last()->Lua_0.closers.values@.drop_last(),
{
    let ghost s = stack@;
    let Some(Activation::Lua(frame)) = stack.last_mut() else { return Ghost(g); };
    proof { use_type_invariant(&*frame); }
    let mut closers = CloseStack { registers: Vec::new(), values: Vec::new() };
    std::mem::swap(&mut frame.closers, &mut closers);
    let mut pending = Some((0, None));
    let action = advance_close(&mut closers, &mut pending);
    assert(action == CloseAction::Call(s.last()->Lua_0.closers.values@.last()));
    frame.closers = closers;
    proof {
        assert(stack@.drop_last() =~= s.drop_last());
        take_good(depth as int, floor as int, sync, s, stack@, g, coroutine);
    }
    Ghost(Log { ran: g.ran.push(registered(s.last()).last()), ..g })
}

// A close method returned: its frame leaves and the error goes on.
fn move_closer_returns(stack: &mut Stack, depth: &mut usize, floor: usize, sync: &mut usize,
    method: Option<Value>, coroutine: bool, Ghost(g): Ghost<Log>) -> (out: Ghost<Log>)
    requires good(*old(depth) as int, floor as int, *old(sync) as int, old(stack)@, g, coroutine),
        old(stack)@.len() > 0, old(stack)@.last() is Closing, old(stack)@.len() < usize::MAX,
        floor < usize::MAX, *old(depth) < usize::MAX,
    ensures out@.made == g.made,
        good(*final(depth) as int, floor as int, *final(sync) as int, final(stack)@, out@, coroutine),
{
    let ghost s = stack@;
    let ghost retired = g.fresh.last();
    proof {
        let top = s.len() - 1;
        assert(g.fresh[top] <= room(s[top], top, coroutine));
        pop_good(*depth as int, floor as int, *sync as int, s, g, coroutine);
    }
    let mut pending_error = None;
    let mut resumed_error = false;
    let Some(message) = resume_closer(stack, &mut pending_error, &mut resumed_error) else { return Ghost(g); };
    let Some(error) = pending_error else { return Ghost(g); };
    raise(stack, depth, floor, sync, method, error, message, coroutine, Ghost(exited(g)), Ghost(retired))
}

pub(crate) trait ResetClosing: Sized {
    type Context;
    spec fn context(&self) -> Self::Context;
    spec fn ready(&self, stack: Seq<Activation>) -> bool;

    fn close_step(&mut self, step: Unwound, outcome: Result<(), String>,
        before: Ghost<Seq<Activation>>, after: Ghost<Seq<Activation>>) -> (next: ResetStep)
        requires old(self).ready(before@), before@.len() > 0, unwound(before@, after@, step),
        ensures final(self).context() == old(self).context(), match next {
            ResetStep::Continue(_) => final(self).ready(after@),
            ResetStep::Restart(frames) => final(self).ready(after@ + frames@.reverse()),
        };
}

struct ResetTrace {
    context: Ghost<(usize, int, bool, Log)>,
    log: Ghost<Log>,
    close_level: usize,
    pending: usize,
}

impl ResetClosing for ResetTrace {
    type Context = (usize, int, bool, Log);

    spec fn context(&self) -> Self::Context { self.context@ }

    spec fn ready(&self, stack: Seq<Activation>) -> bool {
        let (floor, sync, coroutine, g) = self.context@;
        let h = self.log@;
        &&& good(floor as int, floor as int, sync, stack, h, coroutine)
        &&& self.close_level == floor + 1 && self.pending == sync
        &&& forall|j: int| 0 <= j < h.fresh.len() ==> #[trigger] h.fresh[j] == 0
        &&& newest_first(g, h, pending(stack))
    }

    #[verifier::rlimit(30)]
    fn close_step(&mut self, step: Unwound, mut outcome: Result<(), String>,
        Ghost(before): Ghost<Seq<Activation>>, Ghost(after): Ghost<Seq<Activation>>) -> ResetStep
    {
        let ghost (floor, sync, coroutine, g) = self.context@;
        let ghost was = self.log@;
        let ghost mut h = was;
        match step {
            Unwound::Closer(value) => {
                if close_refusal(self.close_level, self.pending).is_some() {
                    outcome = Err(String::new());
                }
                proof {
                    take_good(floor as int, floor as int, sync, before, after, was, coroutine);
                    h = Log { ran: was.ran.push(registered(before.last()).last()), ..was };
                    assert(pending(before).last() == h.ran.last());
                    assert(pending(before).contains(pending(before).last()));
                    assert(pending(after) =~= pending(before).drop_last());
                    assert(pending(before).take(pending(after).len() as int) =~= pending(after));
                    extend_newest(g, was, h, pending(before), pending(after));
                }
            }
            Unwound::Frame(Activation::Api(frame)) => {
                proof {
                    assert(was.fresh.last() == 0);
                    pop_good(floor as int, floor as int, sync, before, was, coroutine);
                    assert(pending(before) =~= pending(after) + tokens(frame.close@));
                }
                let Ghost(next) = run_list(frame.close, Ghost(pending(after)), Ghost(exited(was)));
                proof {
                    h = next;
                    assert(pending(before).take(pending(after).len() as int) =~= pending(after));
                    extend_newest(g, exited(was), h, pending(before), pending(after));
                }
            }
            Unwound::Frame(left) => {
                proof {
                    assert(registered(before.last()).len() == 0);
                    assert(was.fresh.last() == 0);
                    pop_good(floor as int, floor as int, sync, before, was, coroutine);
                    h = exited(was);
                    assert(pending(after) =~= pending(before));
                }
            }
        }
        self.log = Ghost(h);
        ResetStep::Continue(outcome)
    }
}

// coroutine.close or lua_close, and the end of a thread that closed itself:
// every frame leaves and every registration is handed to a closer.
fn move_reset(stack: &mut Stack, depth: &mut usize, floor: usize, sync: usize,
    Ghost(g): Ghost<Log>, Ghost(coroutine): Ghost<bool>) -> (out: (Result<(), String>, Ghost<Log>))
    requires good(*old(depth) as int, floor as int, sync as int, old(stack)@, g, coroutine),
        floor < usize::MAX,
    ensures good(*final(depth) as int, floor as int, sync as int, final(stack)@, out.1@, coroutine),
        final(stack)@.len() == 0, *final(depth) == floor, newest_first(g, out.1@, Seq::empty()),
{
    let found = catching_boundary(stack, true);
    assert(found is None);
    let Ghost(h) = resume_here(stack, depth, floor, Ghost(sync as int), Ghost(g), Ghost(coroutine), Ghost(0nat), true);
    assert(h.ran.take(g.ran.len() as int) =~= g.ran);
    let mut close_level = floor;
    enter_run(&mut close_level, 1);
    let mut effects = ResetTrace { context: Ghost((floor, sync as int, coroutine, g)), log: Ghost(h),
        close_level, pending: sync };
    let (outcome, _interrupted) = reset_frames(stack, &mut effects, Ok(()), None);
    assert(pending(stack@) =~= Seq::<nat>::empty());
    (outcome, effects.log)
}

// Frames of a call inside a C function, which lua_pcallk or lua_callk keeps
// when it yields: park_api appends them and the thread suspends, so every
// charge on them is older than the next resume.
fn move_parked(stack: &mut Stack, depth: &mut usize, floor: usize, Ghost(sync): Ghost<int>,
    frame: Activation, Ghost(g): Ghost<Log>, Ghost(coroutine): Ghost<bool>) -> (out: Ghost<Log>)
    requires good(*old(depth) as int, floor as int, sync, old(stack)@, g, coroutine),
        old(stack)@.len() < usize::MAX, registered(frame).len() == 0,
        !(frame is Substitution) && !(frame is Closing),
    ensures out@.made == g.made, good(*final(depth) as int, floor as int, sync, final(stack)@, out@, coroutine),
        *final(depth) == floor, final(stack)@.len() == old(stack)@.len() + 1,
{
    let h = resume_here(stack, depth, floor, Ghost(sync), Ghost(g), Ghost(coroutine), Ghost(0nat), true);
    let ghost s = stack@;
    let ghost k = h@;
    proof {
        assert forall|i: int| 0 <= i < k.fresh.len() implies #[trigger] k.fresh[i] == 0 by {}
        push_stale(*depth as int, floor as int, sync, s, k, coroutine, frame);
    }
    rejoin_unwound(stack, vec![frame]);
    assert(stack@ =~= s.push(frame));
    Ghost(entered(k, 0))
}

proof fn push_stale(depth: int, floor: int, sync: int, s: Seq<Activation>, g: Log, coroutine: bool,
    a: Activation)
    requires good(depth, floor, sync, s, g, coroutine),
        forall|i: int| 0 <= i < g.fresh.len() ==> #[trigger] g.fresh[i] == 0,
        registered(a).len() == 0, !(a is Substitution), !(a is Closing),
    ensures good(depth, floor, sync, s.push(a), entered(g, 0), coroutine),
{
    let h = entered(g, 0);
    let t = s.push(a);
    sum_push(g.fresh, 0);
    match_enter(g.live, g.entered, g.left);
    pending_push(s, a);
    assert(pending(t) =~= pending(s));
    assert(t.drop_last() =~= s);
    assert forall|i: int| 0 <= i <= h.fresh.len() implies sum(#[trigger] h.fresh.take(i)) == 0 by {
        zero_sum(h.fresh.take(i));
    }
    zero_sum(g.fresh);
    assert forall|i: int| 0 <= i < t.len() implies #[trigger] h.fresh[i] <= room(t[i], i, coroutine) by {}
    assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] is Protected implies
        if h.began[i].1 == h.run { sum(h.fresh.take(i)) == h.began[i].0 }
        else { sum(h.fresh.take(i + 1)) == 0 && h.began[i].1 < h.run } by {
        if i < s.len() {
            assert(t[i] == s[i] && h.began[i] == g.began[i]);
            zero_sum(g.fresh.take(i));
        } else {
            zero_sum(g.fresh);
        }
    }
}

// Compose the kernels used by run_stack and its surrounding resume and
// recovery scopes. Enter and tail-call inputs here supply a Lua callee;
// target resolution and close-callback outcomes are external to the trace.
fn follow_step(stack: &mut Stack, depth: &mut usize, floor: usize, sync: &mut usize, method: Option<Value>,
    error: u64, step: Result<Step,u64>, Ghost(g): Ghost<Log>, coroutine: bool) -> (out: Ghost<Log>)
    requires good(*old(depth) as int, floor as int, *old(sync) as int, old(stack)@, g, coroutine),
        // The running frame is on top and holds no level while it runs.
        old(stack)@.len() > 0, old(stack)@.last() is Lua, !old(stack)@.last()->Lua_0.native_dispatch,
        old(stack)@.len() < usize::MAX - 1, floor < usize::MAX, *old(depth) < usize::MAX,
        step matches Ok(Step::HookYield) ==> coroutine,
    ensures
        out@.made == g.made,
        good(*final(depth) as int, floor as int, *final(sync) as int, final(stack)@, out@, coroutine),
        step matches Err(e) ==> out@.fault == Some((fault_base(old(stack)@), Value::Token(e))),
        match step {
            // The callee enters. A metamethod or iterator call leaves its
            // level on the caller, unless no level is left: then it raises.
            Ok(Step::Call(_, _, name)) if !(name.is_some()
                && native_call_error_at(*old(depth) as int + *old(sync) as int + 1).is_some()) => {
                &&& final(stack)@.len() == old(stack)@.len() + 1 && final(stack)@.last() is Lua
                &&& final(stack)@[old(stack)@.len() - 1]->Lua_0.native_dispatch == name.is_some()
                &&& *final(depth) == *old(depth) + if name.is_some() { 1int } else { 0int }
            },
            // The frame leaves, after every close variable left in it ran.
            Ok(Step::End(ByteExit::Return(_))) =>
                final(stack)@ == old(stack)@.drop_last() && out@.left == g.left.insert(g.live.last())
                    && out@.live == g.live.drop_last(),
            Ok(Step::End(ByteExit::TailCall(..))) => final(stack)@.len() == old(stack)@.len()
                && final(stack)@.last() is Lua && !final(stack)@.last()->Lua_0.native_dispatch
                && final(stack)@.drop_last() == old(stack)@.drop_last()
                && out@.live.drop_last() == g.live.drop_last()
                && out@.left == g.left.insert(g.live.last()) && *final(depth) == *old(depth),
            Ok(Step::HookYield) => final(stack)@.len() == old(stack)@.len() && *final(depth) == floor,
            // A failed step or a call without a level is raised; raise
            // states where it stops.
            _ => match boundary(old(stack)@, old(stack)@.len()) {
                Some((index, base)) => !(final(stack)@.len() > 0 && final(stack)@.last() is Closing)
                    ==> final(stack)@.len() == index + if base is Some { 0int } else { 1int },
                None => *final(depth) == floor,
            },
        },
{
    let ghost s = stack@;
    let ghost before = *depth as int;
    let Some(Activation::Lua(frame)) = stack.last_mut() else { return Ghost(g); };
    let next = follow(step, depth, *sync, &mut frame.native_dispatch);
    let charged = frame.native_dispatch;
    let mut h = Ghost(g);
    proof { assert(stack@.drop_last() =~= s.drop_last()); }
    if charged {
        proof {
            assert(g.fresh[s.len() - 1] <= room(s[s.len() - 1], s.len() - 1, coroutine));
            level_good(before, *depth as int, floor as int, *sync as int, s, stack@, g, coroutine, 1);
        }
        h = Ghost(Log { fresh: g.fresh.update(s.len() - 1, 1), ..g });
    } else {
        proof { assert(stack@ =~= s); }
    }
    match next {
        Follow::Park(values) => yield_again(stack, depth, floor, values, Ghost(*sync as int), h, Ghost(coroutine)),
        Follow::InvalidCharge => { assert(false); h },
        Follow::Raise(payload) => raise(stack, depth, floor, sync, method, Value::Token(payload),
            String::new(), coroutine, h, Ghost(0nat)),
        Follow::Overflow(..) => raise(stack, depth, floor, sync, method, Value::Token(error),
            String::new(), coroutine, h, Ghost(0nat)),
        Follow::Enter(action, _) => {
            assert(action is TailCall);
            let ghost called = stack@;
            let frame = Frame { closers: CloseStack { registers: Vec::new(), values: Vec::new() }, native_dispatch: false, closing: false };
            let h = move_push(stack, Activation::Lua(frame), *depth, floor, Ghost(*sync as int), h, Ghost(coroutine));
            assert(stack@.drop_last() == called);
            h
        },
        Follow::Leave(exit) => {
            let h = move_leave_with_list(stack, *depth, floor, Ghost(*sync as int), h, Ghost(coroutine));
            if matches!(exit, ByteExit::TailCall(..)) {
                let ghost below = stack@;
                let frame = Frame { closers: CloseStack { registers: Vec::new(), values: Vec::new() }, native_dispatch: false, closing: false };
                let h = move_push(stack, Activation::Lua(frame), *depth, floor, Ghost(*sync as int), h, Ghost(coroutine));
                assert(stack@.drop_last() == below);
                return h;
            }
            h
        },
    }
}

spec fn frame_kind(frame: Option<&Activation>) -> FrameKind {
    match frame {
        None => FrameKind::Empty,
        Some(a) => match *a {
            Activation::Lua(_) => FrameKind::Lua,
            Activation::Substitution(_) => FrameKind::Substitution,
            Activation::Api(_) => FrameKind::Api,
            Activation::Call(_) => FrameKind::Call,
            Activation::Pairs(_) => FrameKind::Pairs,
            Activation::Protected(..) => FrameKind::Protected,
            Activation::Forward => FrameKind::Forward,
            Activation::Closing(..) => FrameKind::Closing,
            Activation::Closers(..) => FrameKind::Closers,
        },
    }
}

// Route the caller's result through the same decision as run_stack. The
// register unit proves accept_return; here its error is an input, as are
// the effects of the API continuation and substitution runner.
fn after_return(stack: &mut Stack, depth: &mut usize, floor: usize, sync: &mut usize,
    method: Option<Value>, error: u64, rejected: bool, repeat: bool, coroutine: bool, Ghost(g): Ghost<Log>) -> (out: Ghost<Log>)
    requires good(*old(depth) as int, floor as int, *old(sync) as int, old(stack)@, g, coroutine),
        old(stack)@.len() < usize::MAX - 1, *old(depth) < usize::MAX - 1,
    ensures good(*final(depth) as int, floor as int, *final(sync) as int, final(stack)@, out@, coroutine),
        out@.made == g.made,
        old(stack)@.len() > 0 && old(stack)@.last() is Lua && !rejected ==>
            final(stack)@.last() is Lua && !final(stack)@.last()->Lua_0.native_dispatch
            && final(stack)@.len() == old(stack)@.len() && *final(depth) <= *old(depth),
        old(stack)@.len() > 0 && (old(stack)@.last() is Pairs || old(stack)@.last() is Forward
            || old(stack)@.last() is Protected || old(stack)@.last() is Call) ==>
            final(stack)@ == old(stack)@.drop_last() && out@.left == g.left.insert(g.live.last()),
        old(stack)@.len() > 0 && !rejected && !repeat
            && (old(stack)@.last() is Substitution || old(stack)@.last() is Api) ==>
            final(stack)@ == old(stack)@.drop_last() && out@.left == g.left.insert(g.live.last()),
{
    match return_to(kind(stack.last())) {
        ReturnTo::Done => Ghost(g),
        ReturnTo::Accept => {
            let h = move_return(stack, depth, floor, Ghost(*sync as int), Ghost(g), Ghost(coroutine));
            if rejected {
                raise(stack, depth, floor, sync, method, Value::Token(error), String::new(), coroutine, h, Ghost(0nat))
            } else {
                h
            }
        },
        ReturnTo::Leave | ReturnTo::HostCall =>
            move_leave(stack, depth, floor, Ghost(*sync as int), Ghost(g), Ghost(coroutine)),
        ReturnTo::RaiseClose => move_closer_returns(stack, depth, floor, sync, method, coroutine, Ghost(g)),
        ReturnTo::RaiseMissing => raise(stack, depth, floor, sync, method, Value::Token(error),
            String::new(), coroutine, Ghost(g), Ghost(0nat)),
        ReturnTo::Substitute => {
            let _ = move_substitution_call(stack, *depth, floor, sync, true, Ghost(g), Ghost(coroutine));
            if rejected {
                raise(stack, depth, floor, sync, method, Value::Token(error), String::new(), coroutine, Ghost(g), Ghost(0nat))
            } else if repeat {
                if move_substitution_call(stack, *depth, floor, sync, false, Ghost(g), Ghost(coroutine)).is_some() {
                    raise(stack, depth, floor, sync, method, Value::Token(error), String::new(), coroutine, Ghost(g), Ghost(0nat))
                } else {
                    Ghost(g)
                }
            } else {
                move_end(stack, depth, floor, Ghost(*sync as int), Ghost(g), Ghost(coroutine))
            }
        },
        ReturnTo::Api => {
            if repeat && !rejected && coroutine {
                // This continuation yields again with its same close list.
                let ghost s = stack@;
                let Some(api @ Activation::Api(_)) = pop_frame(stack) else { assert(false); return Ghost(g); };
                let Err(values) = park_activation(stack, api, Vec::new(), None, Vec::new()) else {
                    assert(false); return Ghost(g);
                };
                assert(stack@ =~= s);
                yield_again(stack, depth, floor, values, Ghost(*sync as int), Ghost(g), Ghost(coroutine))
            } else {
                let h = move_leave_with_list(stack, *depth, floor, Ghost(*sync as int), Ghost(g), Ghost(coroutine));
                if rejected {
                    raise(stack, depth, floor, sync, method, Value::Token(error), String::new(), coroutine, h, Ghost(0nat))
                } else { h }
            }
        },
    }
}

// The fetched TAILCALL has already selected the exiting branch. Supply the
// Lua callee's entire reply at its boundary; its execution is not modeled
// by this proof. The replacement and its return must leave the same caller.
#[verifier::spinoff_prover]
fn replaced_tail_reply(stack: &mut Stack, depth: &mut usize, floor: usize,sync: &mut usize,
    target: Value,args: Values,reply: Values,coroutine: bool,Ghost(g): Ghost<Log>) -> (out: (ReturnTo,Values,Ghost<Log>))
    requires good(*old(depth) as int,floor as int,*old(sync) as int,old(stack)@,g,coroutine),
        0 < old(stack)@.len() < usize::MAX-1, floor < usize::MAX,
        old(stack)@.last() is Lua && !old(stack)@.last()->Lua_0.native_dispatch,
        *old(depth) < usize::MAX,
    ensures good(*final(depth) as int,floor as int,*final(sync) as int,final(stack)@,out.2@,coroutine),
        final(stack)@ == old(stack)@.drop_last(), out.2@.live == g.live.drop_last(),
        out.2@.left.contains(g.live.last()), out.1@ == reply@,
        (out.0 is Done) == (old(stack)@.len() == 1),
        old(stack)@.len() > 1 && old(stack)@[old(stack)@.len()-2] is Lua ==> out.0 is Accept,
{
    let ghost s = stack@;
    let h = follow_step(stack,depth,floor,sync,None,0,Ok(Step::End(ByteExit::TailCall(target,args))),Ghost(g),coroutine);
    assert(stack@.drop_last() =~= s.drop_last());
    let returned = reply.clone();
    assert(returned@ == reply@);
    let k = follow_step(stack,depth,floor,sync,None,0,Ok(Step::End(ByteExit::Return(returned))),h,coroutine);
    proof { if s.len() > 1 { assert(stack@.last() == s[s.len()-2]); } }
    (return_to(kind(stack.last())),reply,k)
}

// Returning to a Lua caller repays its charge before the next register
// dispatch. A fresh Lua activation starts in the same clear state.
fn accept_then_follow(stack: &mut Stack, depth: &mut usize, floor: usize, sync: &mut usize,
    method: Option<Value>, error: u64, step: Result<Step,u64>, coroutine: bool, Ghost(g): Ghost<Log>) -> (out: Ghost<Log>)
    requires good(*old(depth) as int, floor as int, *old(sync) as int, old(stack)@, g, coroutine),
        0 < old(stack)@.len() < usize::MAX - 1, old(stack)@.last() is Lua,
        *old(depth) < usize::MAX - 1, step matches Ok(Step::HookYield) ==> coroutine,
    ensures good(*final(depth) as int, floor as int, *final(sync) as int, final(stack)@, out@, coroutine),
{
    let h = after_return(stack, depth, floor, sync, method, error, false, false, coroutine, Ghost(g));
    follow_step(stack, depth, floor, sync, method, error, step, h, coroutine)
}

#[derive(Clone,Copy)]
enum Move {
    Forward, Parked(u8),
    Enter, Call, Return(bool), ReturnAgain, Pairs(bool), Protect, Leave, End, Substitute, SubstitutionCall,
    ApiPark(bool), Retain(bool), Register, Close, Raise, CloserReturns, Yield, SelfClose,
}

// Any sequence of the steps above from an empty thread or from the one frame
// host_nested_call hands to run_protected_stack, then its reset.
// Steps that do not apply are skipped. Every frame that entered left exactly
// once, every registration ran exactly once and the depth is the floor.
fn any_sequence(moves: &Vec<Move>, floor: usize, method: Option<Value>, error: u64, coroutine: bool,
    host: Option<bool>) -> (out: Ghost<Log>)
    requires floor < usize::MAX - 1,
    ensures completed_run(out@),
{
    let mut stack: Stack = Vec::new();
    let mut depth = floor;
    let mut sync = 0usize;
    let ghost mut g = empty_log();
    proof {
        assert(pending(stack@) =~= Seq::<nat>::empty());
        assert(g.ran.no_duplicates());
    }
    // Some(true) is the protected entry, which charged_depth counts, and
    // Some(false) the open one, whose level is already in the floor.
    if let Some(protected) = host {
        let entry = host_entry(!protected, None, 0);
        let took = charged_depth(&entry);
        proof {
            let frame = entry@.last();
            reveal_with_fuel(charges, 2);
            assert(took == if protected { 1usize } else { 0usize });
            assert(registered(frame) =~= Seq::<nat>::empty());
            push_good(depth as int, floor as int, 0, stack@, g, coroutine, frame, took as nat);
            assert(entry@ =~= stack@.push(frame));
        }
        stack = entry;
        let entered_floor = enter_run(&mut depth, took);
        assert(entered_floor == floor && floor <= depth);
        proof { g = entered(g, took as nat); }
    } else {
        let entered_floor = enter_run(&mut depth, 0);
        assert(entered_floor == floor && floor <= depth);
    }
    let run = FrameRun { stack, depth, ledger: FrameLedger { sync, made: 0, log: Ghost(g) } };
    let mut run = run_moves(moves, run, floor, method, error, coroutine);
    let (_outcome, Ghost(done)) = move_reset(&mut run.stack, &mut run.depth, floor, run.ledger.sync,
        run.ledger.log, Ghost(coroutine));
    proof { completed_reset(run.stack@, done); }
    Ghost(done)
}

spec fn empty_log() -> Log {
    Log { fresh: Seq::empty(), began: Seq::empty(), run: 0, live: Seq::empty(),
        entered: 0, left: Set::empty(), made: 0, ran: Seq::empty(), fault: None }
}

#[derive(Clone, Copy)]
struct FrameLedger {
    sync: usize,
    made: u64,
    log: Ghost<Log>,
}

struct FrameRun {
    stack: Stack,
    depth: usize,
    ledger: FrameLedger,
}

spec fn frames_good(run: FrameRun, floor: usize, coroutine: bool) -> bool {
    run.ledger.made == run.ledger.log@.made
        && good(run.depth as int, floor as int, run.ledger.sync as int, run.stack@, run.ledger.log@, coroutine)
}

// Unlike any_sequence, this boundary returns live frames without resetting
// them, so a scheduler outcome can publish or reset that same stack.
fn run_moves(moves: &Vec<Move>, run: FrameRun, floor: usize, method: Option<Value>, error: u64,
    coroutine: bool) -> (out: FrameRun)
    requires floor < usize::MAX - 1, frames_good(run, floor, coroutine),
    ensures frames_good(out, floor, coroutine),
{
    let FrameRun { mut stack, mut depth,
        ledger: FrameLedger { mut sync, mut made, log: Ghost(mut g) } } = run;
    let mut i = 0;
    while i < moves.len()
        invariant i <= moves.len(), floor < usize::MAX - 1, g.made == made,
            good(depth as int, floor as int, sync as int, stack@, g, coroutine),
        decreases moves.len() - i,
    {
        let len = stack.len();
        let room_left = len < usize::MAX - 1 && depth < usize::MAX - 1;
        let mut next = Ghost(g);
        match moves[i] {
            Move::Forward => if room_left {
                next = move_push(&mut stack, Activation::Forward, depth, floor, Ghost(sync as int), next, Ghost(coroutine));
            },
            Move::Parked(kind) => if coroutine && room_left {
                let frame = if kind == 0 {
                    Activation::Lua(Frame { closers: CloseStack { registers: Vec::new(), values: Vec::new() }, native_dispatch: true, closing: false })
                } else if kind == 1 {
                    Activation::Pairs(PairsSlots(0, true, None))
                } else if kind == 2 {
                    Activation::Protected(None, None)
                } else if kind == 3 {
                    Activation::Protected(None, Some(0))
                } else {
                    Activation::Call(0)
                };
                assert(registered(frame) =~= Seq::<nat>::empty());
                next = move_parked(&mut stack, &mut depth, floor, Ghost(sync as int), frame, next, Ghost(coroutine));
            },
            Move::Enter => if room_left {
                let frame = Frame { closers: CloseStack { registers: Vec::new(), values: Vec::new() }, native_dispatch: false, closing: false };
                next = move_push(&mut stack, Activation::Lua(frame), depth, floor, Ghost(sync as int), next, Ghost(coroutine));
            },
            Move::Substitute => if room_left {
                next = move_push(&mut stack, Activation::Substitution(Substitution { charged: false }), depth, floor, Ghost(sync as int), next, Ghost(coroutine));
            },
            Move::ApiPark(with_close) => if room_left {
                if with_close && made < u64::MAX - 1 {
                    next = move_import(&mut stack, depth, floor, Ghost(sync as int), &mut made, true, false, next, Ghost(coroutine));
                } else {
                    next = move_push(&mut stack, Activation::Api(ApiContinuation { close: Vec::new() }), depth, floor, Ghost(sync as int), next, Ghost(coroutine));
                }
            },
            Move::Retain(detached) => if room_left && made < u64::MAX - 1 {
                next = move_import(&mut stack, depth, floor, Ghost(sync as int), &mut made, false, detached, next, Ghost(coroutine));
            },
            Move::Pairs(charged) => if room_left {
                next = move_pairs(&mut stack, &mut depth, floor, Ghost(sync as int), charged, next, Ghost(coroutine));
            },
            Move::Protect => if room_left {
                next = move_protect(&mut stack, &mut depth, floor, Ghost(sync as int), next, Ghost(coroutine));
            },
            Move::Call => if room_left && len > 0 && matches!(&stack[len - 1], Activation::Lua(f) if !f.native_dispatch) {
                let step = Step::Call(Value::Token(0), Vec::new(), Some(0));
                next = follow_step(&mut stack, &mut depth, floor, &mut sync, method, error, Ok(step), next, coroutine);
            },
            Move::Return(rejected) => if room_left {
                next = after_return(&mut stack, &mut depth, floor, &mut sync, method, error, rejected, false, coroutine, next);
            },
            Move::ReturnAgain => if room_left {
                next = after_return(&mut stack, &mut depth, floor, &mut sync, method, error, false, true, coroutine, next);
            },
            Move::Leave => if len > 0 && matches!(&stack[len - 1], Activation::Pairs(_) | Activation::Forward | Activation::Protected(_, _) | Activation::Call(_)) {
                next = move_leave(&mut stack, &mut depth, floor, Ghost(sync as int), next, Ghost(coroutine));
            },
            Move::End => if len > 0 && match &stack[len - 1] {
                Activation::Lua(f) => !f.native_dispatch && f.closers.values.len() == 0,
                Activation::Substitution(f) => !f.charged,
                _ => false,
            } {
                next = move_end(&mut stack, &mut depth, floor, Ghost(sync as int), next, Ghost(coroutine));
            },
            Move::SubstitutionCall => if len > 0 && matches!(&stack[len - 1], Activation::Substitution(_)) {
                let returning = matches!(&stack[len - 1], Activation::Substitution(f) if f.charged);
                let _ = move_substitution_call(&mut stack, depth, floor, &mut sync, returning, next, Ghost(coroutine));
            },
            Move::Register => if made < u64::MAX - 1 && len > 0 && matches!(&stack[len - 1], Activation::Lua(_)) {
                next = move_register(&mut stack, depth, floor, Ghost(sync as int), &mut made, next, Ghost(coroutine));
            },
            Move::Close => if len > 0 && matches!(&stack[len - 1], Activation::Lua(f) if f.closers.values.len() > 0) {
                next = move_close(&mut stack, depth, floor, Ghost(sync as int), next, Ghost(coroutine));
            },
            Move::Raise => if room_left {
                next = raise(&mut stack, &mut depth, floor, &mut sync, method, Value::Token(error), String::new(), coroutine, next, Ghost(0nat));
            },
            Move::CloserReturns => if room_left && len > 0 && matches!(&stack[len - 1], Activation::Closing(..)) {
                next = move_closer_returns(&mut stack, &mut depth, floor, &mut sync, method, coroutine, next);
            },
            Move::Yield => if coroutine {
                next = yield_again(&mut stack, &mut depth, floor, Vec::new(), Ghost(sync as int), next, Ghost(coroutine));
            },
            Move::SelfClose => {
                let (_outcome, drained) = move_reset(&mut stack, &mut depth, floor, sync, next, Ghost(coroutine));
                next = drained;
            },
        }
        proof { g = next@; }
        i += 1;
    }
    FrameRun { stack, depth, ledger: FrameLedger { sync, made, log: Ghost(g) } }
}

proof fn completed_reset(stack: Seq<Activation>, done: Log)
    requires stack.len() == 0, matched(done.live, done.entered, done.left), done.live.len() == 0,
        counted(pending(stack), done.ran, done.made),
    ensures completed_run(done),
{
    assert(forall|k: nat| k < done.entered ==> #[trigger] done.left.contains(k));
    assert(done.ran.no_duplicates());
    assert(pending(stack) =~= Seq::<nat>::empty());
    assert forall|k: nat| 1 <= k <= done.made implies #[trigger] done.ran.contains(k) by {
        assert(!pending(stack).contains(k));
    }
    reveal(completed_run);
}

#[verifier::opaque]
spec fn completed_run(g: Log) -> bool {
    &&& forall|k: nat| k < g.entered ==> #[trigger] g.left.contains(k)
    &&& g.ran.no_duplicates()
    &&& forall|k: nat| 1 <= k <= g.made ==> #[trigger] g.ran.contains(k)
}

// Ledger fields are proof instrumentation, not part of the runtime table.
spec fn saved_frame_log(state: Option<State>, ledger: Option<FrameLedger>) -> bool {
    match state {
        Some(State::Suspended(stack) | State::Failed(stack, ..)) => ledger matches Some(l)
            && l.made == l.log@.made && good(0, 0, l.sync as int, stack@, l.log@, true),
        _ => ledger.is_none(),
    }
}

#[verifier::opaque]
spec fn saved_frame_logs(states: Map<usize, State>, ledgers: Map<usize, FrameLedger>) -> bool {
    forall|id: usize| saved_frame_log(#[trigger] states.get(id), #[trigger] ledgers.get(id))
}

proof fn saved_log_at(states: Map<usize, State>, ledgers: Map<usize, FrameLedger>, id: usize)
    requires saved_frame_logs(states, ledgers),
    ensures saved_frame_log(states.get(id), ledgers.get(id)),
{
    reveal(saved_frame_logs);
}

proof fn saved_log_update(states: Map<usize, State>, ledgers: Map<usize, FrameLedger>, id: usize,
    state: State, ledger: Option<FrameLedger>)
    requires saved_frame_logs(states, ledgers), saved_frame_log(Some(state), ledger),
    ensures saved_frame_logs(states.insert(id, state), match ledger {
        Some(l) => ledgers.insert(id, l), None => ledgers.remove(id),
    }),
{
    reveal(saved_frame_logs);
    let t = states.insert(id, state);
    let u = match ledger { Some(l) => ledgers.insert(id, l), None => ledgers.remove(id) };
    assert forall|j: usize| saved_frame_log(#[trigger] t.get(j), #[trigger] u.get(j)) by {
        if j != id {
            assert(t.get(j) == states.get(j) && u.get(j) == ledgers.get(j));
        }
    }
}

// Heap scheduler projection. The table contains the runtime State tags and
// parked frame stacks; debug rows, roots, and the work of installing hooks
// are not in this projection. Each start gets a fresh ticket (its index),
// independently of the identity of the coroutine, which may resume again.
struct Waiting {
    id: usize,
    ticket: Ghost<nat>,
    caller: usize,
    saved_yield: Option<usize>,
    saved_depth: DispatchDepth,
    outer: usize,
    floor: usize,
    frames: FrameRun,
}

enum HeapMove {
    New(usize),
    Resume(usize, Vec<Move>),
    // Counters left by the projected in-thread run before another resume.
    Run(usize, usize, usize),
    Yield(Value),
    Return(Value),
    Raise(Value),
    Reset(usize),
}

spec fn current_of(s: Seq<Waiting>, root: usize) -> usize {
    if s.len() == 0 { root } else { s.last().id }
}

spec fn yield_of(s: Seq<Waiting>, base: Option<usize>, here: usize) -> Option<usize> {
    if s.len() == 0 { base } else { Some(here) }
}

#[verifier::opaque]
spec fn parked_children(s: Seq<Waiting>, states: Map<usize, State>, root: usize,
    base: (usize, usize), base_yield: Option<usize>, here: usize) -> bool {
    &&& forall |j: int| 0 <= j < s.len() ==> {
        let c = #[trigger] s[j];
        &&& c.id != root
        &&& states.dom().contains(c.id) && states[c.id] is Active
        &&& c.caller == current_of(s.take(j), root)
        &&& c.saved_yield == yield_of(s.take(j), base_yield, here)
        &&& c.outer + 1 == c.floor
        &&& c.floor == c.saved_depth.depth + c.saved_depth.pending + 1
        &&& c.floor <= 200
        &&& frames_good(c.frames, c.floor, true)
        &&& if j == 0 {
            (c.saved_depth.depth, c.saved_depth.pending) == base && c.saved_depth.close_floor == 0
        } else { c.saved_depth.depth >= s[j - 1].floor }
    }
    &&& forall |j: int, k: int| 0 <= j < k < s.len() ==> (#[trigger] s[j]).id != (#[trigger] s[k]).id
}

#[verifier::opaque]
spec fn lifecycle(s: Seq<Waiting>, started: Set<nat>, left: Set<nat>, i: nat) -> bool {
    &&& forall |j: int| 0 <= j < s.len() ==> {
        let c = #[trigger] s[j];
        &&& started.contains(c.ticket@) && !left.contains(c.ticket@) && c.ticket@ < i
    }
    &&& forall |j: int, k: int| 0 <= j < k < s.len() ==> (#[trigger] s[j]).ticket@ < (#[trigger] s[k]).ticket@
    &&& forall |k: nat| #[trigger] left.contains(k) ==> started.contains(k)
    &&& forall |k: nat| #[trigger] started.contains(k) ==> k < i
    &&& forall |k: nat| #[trigger] started.contains(k) && !left.contains(k)
        ==> exists |j: int| 0 <= j < s.len() && (#[trigger] s[j]).ticket@ == k
}

proof fn parked_at(s: Seq<Waiting>, states: Map<usize, State>, root: usize,
    base: (usize, usize), base_yield: Option<usize>, here: usize, j: int)
    requires parked_children(s, states, root, base, base_yield, here), 0 <= j < s.len(),
    ensures
        states.dom().contains(s[j].id), states[s[j].id] is Active,
        s[j].caller == current_of(s.take(j), root),
        s[j].saved_yield == yield_of(s.take(j), base_yield, here),
        s[j].outer + 1 == s[j].floor,
        s[j].floor == s[j].saved_depth.depth + s[j].saved_depth.pending + 1,
        s[j].floor <= 200,
        frames_good(s[j].frames, s[j].floor, true),
        if j == 0 {
            (s[j].saved_depth.depth, s[j].saved_depth.pending) == base && s[j].saved_depth.close_floor == 0
        } else { s[j].saved_depth.depth >= s[j - 1].floor },
{
    reveal(parked_children);
}

proof fn parked_update(s: Seq<Waiting>, states: Map<usize, State>, root: usize,
    base: (usize, usize), base_yield: Option<usize>, here: usize, id: usize, state: State)
    requires parked_children(s, states, root, base, base_yield, here),
        states.dom().contains(id) && states[id] is Active ==> state is Active,
    ensures parked_children(s, states.insert(id, state), root, base, base_yield, here),
{
    reveal(parked_children);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
proof fn parked_push(s: Seq<Waiting>, states: Map<usize, State>, root: usize,
    base: (usize, usize), base_yield: Option<usize>, here: usize, c: Waiting)
    requires parked_children(s, states, root, base, base_yield, here),
        c.id != root, !(states.dom().contains(c.id) && states[c.id] is Active),
        c.caller == current_of(s, root), c.saved_yield == yield_of(s, base_yield, here),
        c.outer + 1 == c.floor, c.floor == c.saved_depth.depth + c.saved_depth.pending + 1, c.floor <= 200,
        frames_good(c.frames, c.floor, true),
        c.saved_depth.depth >= if s.len() > 0 { s.last().floor as int } else { 0int },
        s.len() == 0 ==> (c.saved_depth.depth, c.saved_depth.pending) == base && c.saved_depth.close_floor == 0,
    ensures parked_children(s.push(c), states.insert(c.id, State::Active), root, base, base_yield, here),
{
    hide(frames_good);
    reveal(parked_children);
    let t = s.push(c);
    assert forall |j: int| 0 <= j < s.len() implies (#[trigger] s[j]).id != c.id by {
        if s[j].id == c.id { assert(states[c.id] is Active); }
    }
    assert forall |j: int| 0 <= j <= s.len() implies #[trigger] t.take(j) =~= s.take(j) by {};
    assert(s.take(s.len() as int) =~= s);
    assert forall |j: int| 0 <= j < t.len() implies ({
        let row = #[trigger] t[j];
        let updated = states.insert(c.id, State::Active);
        &&& row.id != root
        &&& updated.dom().contains(row.id) && updated[row.id] is Active
        &&& row.caller == current_of(t.take(j), root)
        &&& row.saved_yield == yield_of(t.take(j), base_yield, here)
        &&& row.outer + 1 == row.floor
        &&& row.floor == row.saved_depth.depth + row.saved_depth.pending + 1
        &&& row.floor <= 200
        &&& frames_good(row.frames, row.floor, true)
        &&& if j == 0 {
            (row.saved_depth.depth, row.saved_depth.pending) == base && row.saved_depth.close_floor == 0
        } else { row.saved_depth.depth >= t[j - 1].floor }
    }) by {
        if j < s.len() {
            assert(t[j] == s[j]);
            assert(s[j].id != c.id);
        } else {
            assert(j == s.len());
            assert(t[j] == c);
        }
        if j > 0 { assert(t[j - 1] == s[j - 1]); }
    }
    assert forall |j: int, k: int| 0 <= j < k < t.len() implies
        (#[trigger] t[j]).id != (#[trigger] t[k]).id by {
        assert(t[j] == s[j]);
        if k < s.len() { assert(t[k] == s[k]); }
    }
}

proof fn parked_pop(s: Seq<Waiting>, states: Map<usize, State>, root: usize,
    base: (usize, usize), base_yield: Option<usize>, here: usize, state: State)
    requires s.len() > 0, parked_children(s, states, root, base, base_yield, here),
    ensures parked_children(s.drop_last(), states.insert(s.last().id, state), root, base, base_yield, here),
{
    reveal(parked_children);
    let t = s.drop_last();
    assert forall |j: int| 0 <= j < t.len() implies #[trigger] t.take(j) =~= s.take(j) by {};
    assert forall |j: int| 0 <= j < t.len() implies (#[trigger] t[j]).id != s.last().id by {
        assert(t[j] == s[j]);
    }
}

proof fn ticket_push(s: Seq<Waiting>, c: Waiting, started: Set<nat>, left: Set<nat>, i: nat)
    requires lifecycle(s, started, left, i), c.ticket@ == i,
    ensures lifecycle(s.push(c), started.insert(i), left, i + 1),
{
    reveal(lifecycle);
    let t = s.push(c);
    assert forall |k: nat| #[trigger] started.insert(i).contains(k) && !left.contains(k)
        implies exists |j: int| 0 <= j < t.len() && (#[trigger] t[j]).ticket@ == k by {
        if k == i { assert(t[s.len() as int].ticket@ == k); }
        else {
            let j = choose |j: int| 0 <= j < s.len() && (#[trigger] s[j]).ticket@ == k;
            assert(t[j] == s[j]);
        }
    }
}

proof fn ticket_pop(s: Seq<Waiting>, started: Set<nat>, left: Set<nat>, i: nat)
    requires s.len() > 0, lifecycle(s, started, left, i),
    ensures !left.contains(s.last().ticket@),
        lifecycle(s.drop_last(), started, left.insert(s.last().ticket@), i),
{
    reveal(lifecycle);
    let t = s.drop_last();
    assert forall |k: nat| #[trigger] started.contains(k) && !left.insert(s.last().ticket@).contains(k)
        implies exists |j: int| 0 <= j < t.len() && (#[trigger] t[j]).ticket@ == k by {
        let j = choose |j: int| 0 <= j < s.len() && (#[trigger] s[j]).ticket@ == k;
        assert(j < t.len());
        assert(t[j] == s[j]);
    }
}

proof fn ticket_advance(s: Seq<Waiting>, started: Set<nat>, left: Set<nat>, i: nat)
    requires lifecycle(s, started, left, i),
    ensures lifecycle(s, started, left, i + 1),
{
    reveal(lifecycle);
}

pub(crate) trait ChildLoop<C, A, R, S>: Sized {
    type Context;
    spec fn context(&self) -> Self::Context;
    spec fn ready(&self, children: Seq<C>) -> bool;
    spec fn action_ready(&self, action: A) -> bool;
    spec fn done(&self) -> bool;

    fn step(&mut self, children: &mut Vec<C>, action: A) -> (next: ChildStep<R, S>)
        requires old(self).ready(old(children)@), old(self).action_ready(action),
        ensures final(self).ready(final(children)@), final(self).context() == old(self).context(),
            next is Stop && final(children)@.len() == 0 ==> final(self).done();
    fn push_child(&mut self, children: &mut Vec<C>, request: R) -> (action: A)
        requires old(self).ready(old(children)@),
        ensures final(self).ready(final(children)@), final(self).action_ready(action),
            final(self).context() == old(self).context();
    fn resume_parent(&mut self, child: C, stop: S, remaining: Ghost<Seq<C>>) -> (action: A)
        requires old(self).ready(remaining@.push(child)),
        ensures final(self).ready(remaining@), final(self).action_ready(action),
            final(self).context() == old(self).context();
}

// The request index is also the child ticket on success. The observation
// carries the inputs to admission before that request changes the table.
struct ResumeObservation {
    caller: usize,
    state: Option<State>,
    native: usize,
    args: Values,
    outcome: Result<(Stack, ByteExit), &'static str>,
}

spec fn observed_resume(events: Seq<HeapMove>, root: usize, started: Set<nat>,
    index: nat, receipt: ResumeObservation) -> bool
{
    match events[index as int] {
        HeapMove::Resume(id, _) => {
            &&& receipt.outcome.is_ok() == started.contains(index)
            &&& root == 0
            &&& receipt.args@.len() == 0
            &&& resume_outcome(id, receipt.caller, false, receipt.state, true, receipt.native,
                receipt.args, receipt.outcome)
            &&& (receipt.outcome.is_ok() <==>
                id != root && id != receipt.caller && receipt.native < 200
                    && (receipt.state matches Some(state) && (state is New || state is Suspended)))
        },
        _ => false,
    }
}

#[verifier::opaque]
spec fn observed_resumes(events: Seq<HeapMove>, root: usize, started: Set<nat>,
    observations: Map<nat, ResumeObservation>, i: nat) -> bool
{
    &&& forall |k: nat| #[trigger] observations.contains_key(k)
        <==> k < i && events[k as int] is Resume
    &&& forall |k: nat| #[trigger] observations.contains_key(k)
        ==> observed_resume(events, root, started, k, observations[k])
}

proof fn observe_resume(events: Seq<HeapMove>, root: usize, started: Set<nat>,
    observations: Map<nat, ResumeObservation>, i: nat, receipt: Option<ResumeObservation>)
    requires observed_resumes(events, root, started, observations, i),
        i < events.len(), receipt.is_some() == (events[i as int] is Resume),
        receipt matches Some(out) ==> observed_resume(events, root,
            if out.outcome.is_ok() { started.insert(i) } else { started }, i, out),
    ensures observed_resumes(events, root,
        if receipt matches Some(out) && out.outcome.is_ok() { started.insert(i) } else { started },
        match receipt { Some(out) => observations.insert(i, out), None => observations }, i + 1),
{
    reveal(observed_resumes);
}

struct HeapTrace<'a> {
    events: &'a Vec<HeapMove>,
    i: usize,
    states: HashMap<usize, State>,
    frame_logs: HashMap<usize, FrameLedger>,
    root: usize,
    base: (usize, usize),
    base_yield: Option<usize>,
    here: usize,
    current: usize,
    native: usize,
    sync: usize,
    close_floor: usize,
    yield_depth: Option<usize>,
    started: Ghost<Set<nat>>,
    left: Ghost<Set<nat>>,
    observations: Ghost<Map<nat, ResumeObservation>>,
    replies: Ghost<Map<nat, ChildReply>>,
    next_reply: Ghost<Option<nat>>,
}

enum HeapStop { Yield(Value), Return(Value), Raise(Value), Reset }

struct ChildReply {
    caller: usize,
    raw: Result<Values, Value>,
    values: Values,
}

spec fn reply_values(raw: Result<Values, Value>) -> Seq<Value> {
    match raw {
        Ok(values) => seq![Value::Bool(true)] + values@,
        Err(error) => seq![Value::Bool(false), error],
    }
}

#[verifier::opaque]
spec fn observed_replies(left: Set<nat>, replies: Map<nat, ChildReply>) -> bool {
    &&& replies.dom() == left
    &&& forall |k: nat| #[trigger] replies.contains_key(k)
        ==> replies[k].values@ == reply_values(replies[k].raw)
}

proof fn observe_reply(left: Set<nat>, replies: Map<nat, ChildReply>, ticket: nat, receipt: ChildReply)
    requires observed_replies(left, replies), !left.contains(ticket),
        receipt.values@ == reply_values(receipt.raw),
    ensures observed_replies(left.insert(ticket), replies.insert(ticket, receipt)),
{
    reveal(observed_replies);
}

impl<'a> ChildLoop<Waiting, Option<ByteExit>, (), HeapStop> for HeapTrace<'a> {
    type Context = (Seq<HeapMove>, usize, (usize, usize), Option<usize>, usize);
    spec fn context(&self) -> Self::Context {
        (self.events@, self.root, self.base, self.base_yield, self.here)
    }
    spec fn done(&self) -> bool { self.i == self.events.len() }
    spec fn action_ready(&self, action: Option<ByteExit>) -> bool {
        match self.next_reply@ {
            None => action.is_none(),
            Some(ticket) => self.replies@.contains_key(ticket)
                && self.replies@[ticket].caller == self.current
                && action == Some(ByteExit::Return(self.replies@[ticket].values)),
        }
    }
    spec fn ready(&self, children: Seq<Waiting>) -> bool {
        &&& self.root == 0
        &&& self.i <= self.events.len() < usize::MAX / 2 && children.len() <= self.i
        &&& hash_map_inv(&self.states) && self.states@.dom().len() <= self.i
        &&& hash_map_inv(&self.frame_logs) && saved_frame_logs(self.states@, self.frame_logs@)
        &&& parked_children(children, self.states@, self.root, self.base, self.base_yield, self.here)
        &&& lifecycle(children, self.started@, self.left@, self.i as nat)
        &&& observed_resumes(self.events@, self.root, self.started@, self.observations@, self.i as nat)
        &&& observed_replies(self.left@, self.replies@)
        &&& self.current == current_of(children, self.root)
        &&& self.yield_depth == yield_of(children, self.base_yield, self.here)
        &&& children.len() == 0 ==> (self.native, self.sync) == self.base && self.close_floor == 0
        &&& children.len() > 0 ==> self.native >= children.last().floor
        &&& (self.native as int + self.sync as int) < usize::MAX
        &&& (self.base.0 as int + self.base.1 as int) < usize::MAX
    }

    fn step(&mut self, children: &mut Vec<Waiting>, _: Option<ByteExit>) -> ChildStep<(), HeapStop> {
        if self.i == self.events.len() {
            // Explicitly drain the input trace, not a fairness claim.
            return ChildStep::Stop(HeapStop::Reset);
        }
        let event = &self.events[self.i];
        if children.is_empty() {
            return ChildStep::Resume(());
        }
        match event {
            HeapMove::Yield(value) => ChildStep::Stop(HeapStop::Yield(*value)),
            HeapMove::Return(value) => ChildStep::Stop(HeapStop::Return(*value)),
            HeapMove::Raise(error) => ChildStep::Stop(HeapStop::Raise(*error)),
            HeapMove::Reset(id) if *id == self.current => ChildStep::Stop(HeapStop::Reset),
            _ => ChildStep::Resume(()),
        }
    }

    #[verifier::rlimit(60)]
    fn push_child(&mut self, children: &mut Vec<Waiting>, _: ()) -> Option<ByteExit> {
        broadcast use {group_hash_axioms, vstd::laws_eq::group_laws_eq};
        self.next_reply = Ghost(None);
        if self.i == self.events.len() { return None; }
        let i = self.i;
        let event = &self.events[i];
        let (root, here) = (self.root, self.here);
        let ghost (base, base_yield) = (self.base, self.base_yield);
        let ghost s = children@;
        let ghost table = self.states@;
        let ghost logs = self.frame_logs@;
        let ghost started = self.started@;
        let ghost mut receipt: Option<ResumeObservation> = None;
        assert(*event == self.events@[i as int]);
        let ghost mut added = false;
        match event {
            HeapMove::New(id) => {
                if *id != root && !self.states.contains_key(id) {
                    store_state(&mut self.states, *id, State::New(Value::Nil));
                    proof {
                        parked_update(s, table, root, base, base_yield, here, *id, State::New(Value::Nil));
                        saved_log_at(table, logs, *id);
                        assert(logs.remove(*id) =~= logs);
                        saved_log_update(table, logs, *id, State::New(Value::Nil), None);
                    }
                }
            },
            HeapMove::Resume(id, moves) => {
                let saved_depth = enter_dispatch_depth(&mut self.native, &mut self.sync, &mut self.close_floor);
                let args = Vec::new();
                let resumed = resume_thread_state(&mut self.states, args, *id, self.current, false, true, self.native);
                assert(resumed is Ok ==> *id != root && table.contains_key(*id)
                    && !(table[*id] is Active) && self.native < 200);
                proof {
                    let out = ResumeObservation {
                        caller: self.current, state: table.get(*id), native: self.native, args, outcome: resumed,
                    };
                    assert(observed_resume(self.events@, root,
                        if resumed.is_ok() { started.insert(i as nat) } else { started }, i as nat, out)) by {
                        reveal(lifecycle);
                    }
                    receipt = Some(out);
                }
                if let Ok((stack, action)) = resumed {
                    assert(self.states@ == table.insert(*id, State::Active));
                    let caller = exchange(&mut self.current, *id);
                    let saved_yield = exchange(&mut self.yield_depth, Some(here));
                    let outer = enter_resume_level(&mut self.native);
                    let error = resume_body_error(true, matches!(action, ByteExit::TailCall(..)), self.native);
                    let saved = self.frame_logs.remove(id);
                    proof {
                        saved_log_at(table, logs, *id);
                        saved_log_update(table, logs, *id, State::Active, None);
                        assert(self.frame_logs@ =~= logs.remove(*id));
                        assert(saved == logs.get(*id));
                    }
                    let ledger = saved.unwrap_or(FrameLedger { sync: 0, made: 0, log: Ghost(empty_log()) });
                    proof {
                        if saved.is_none() {
                            assert(stack@ =~= Seq::<Activation>::empty());
                            assert(pending(stack@) =~= Seq::<nat>::empty());
                        }
                    }
                    let initial = FrameRun { stack, depth: self.native, ledger };
                    assert(frames_good(initial, self.native, true));
                    let frames = if error.is_none() {
                        run_moves(moves, initial, self.native, None, 0, true)
                    } else { initial };
                    let waiting = Waiting { id: *id, ticket: Ghost(i as nat), caller,
                        saved_yield, saved_depth, outer, floor: self.native, frames };
                    proof {
                        parked_push(s, table, root, base, base_yield, here, waiting);
                        ticket_push(s, waiting, self.started@, self.left@, i as nat);
                        added = true;
                    }
                    self.started = Ghost(self.started@.insert(i as nat));
                    park_child(children, waiting, ());
                } else {
                    leave_dispatch_depth(&mut self.native, &mut self.sync, &mut self.close_floor, saved_depth);
                }
            },
            HeapMove::Run(depth, pending, close) => {
                if children.len() > 0 && *depth >= children[children.len() - 1].floor
                    && *depth < usize::MAX - *pending
                {
                    self.native = *depth;
                    self.sync = *pending;
                    self.close_floor = *close;
                }
            },
            HeapMove::Reset(id) if children.len() == 0 || *id != self.current => {
                // An ancestor remains Active; the reset kernel refuses it.
                if self.states.contains_key(id) {
                    if let Some((mut stack, _error)) = begin_thread_close(&mut self.states, *id, false) {
                        let saved = self.frame_logs.remove(id);
                        proof {
                            saved_log_at(table, logs, *id);
                            assert(saved == logs.get(*id));
                            assert(self.frame_logs@ =~= logs.remove(*id));
                        }
                        let ledger = saved.unwrap_or(FrameLedger { sync: 0, made: 0, log: Ghost(empty_log()) });
                        proof {
                            if saved.is_none() {
                                assert(stack@ =~= Seq::<Activation>::empty());
                                assert(pending(stack@) =~= Seq::<nat>::empty());
                            }
                        }
                        let mut close_depth = 0;
                        let (_outcome, Ghost(done)) = move_reset(&mut stack, &mut close_depth, 0, ledger.sync, ledger.log, Ghost(true));
                        proof { completed_reset(stack@, done); }
                        store_state(&mut self.states, *id, State::Dead);
                        assert(self.states@ =~= table.insert(*id, State::Dead));
                        proof {
                            parked_update(s, table, root, base, base_yield, here, *id, State::Dead);
                            saved_log_update(table, logs, *id, State::Dead, None);
                        }
                    } else {
                        assert(self.states@ =~= table);
                    }
                }
            },
            _ => {},
        }
        assert(children@.len() <= i + 1);
        assert(self.states@.dom().len() <= i + 1);
        assert(saved_frame_logs(self.states@, self.frame_logs@));
        assert(parked_children(children@, self.states@, root, base, base_yield, here));
        assert(self.current == current_of(children@, root));
        assert(self.yield_depth == yield_of(children@, base_yield, here));
        proof { if !added { ticket_advance(children@, self.started@, self.left@, i as nat); } }
        proof {
            observe_resume(self.events@, root, started, self.observations@, i as nat, receipt);
            if let Some(out) = receipt {
                self.observations = Ghost(self.observations@.insert(i as nat, out));
            }
        }
        self.i += 1;
        None
    }

    fn resume_parent(&mut self, child: Waiting, stop: HeapStop,
        Ghost(remaining): Ghost<Seq<Waiting>>) -> Option<ByteExit> {
        broadcast use {group_hash_axioms, vstd::laws_eq::group_laws_eq};
        let ghost s = remaining.push(child);
        let ghost table = self.states@;
        let ghost logs = self.frame_logs@;
        proof {
            ticket_pop(s, self.started@, self.left@, self.i as nat);
            parked_at(s, table, self.root, self.base, self.base_yield, self.here, s.len() - 1);
            saved_log_at(table, logs, child.id);
        }
        let FrameRun { mut stack, depth, ledger } = child.frames;
        let outer = child.outer;
        let ghost before = stack@;
        rebase_pairs(&mut stack, &mut self.native, outer);
        let ghost rebased = resumed(ledger.log@);
        proof { rebase_log(before, stack@, depth as int, child.floor as int, outer as int, ledger.sync as int, ledger.log@, true); }
        let ghost mut publication = rebased;
        let result = match stop {
            HeapStop::Yield(value) => Ok((vec![value], true)),
            HeapStop::Return(value) if stack.is_empty() => {
                proof { completed_reset(stack@, rebased); }
                Ok((vec![value], false))
            },
            // A return with a remaining continuation is not a terminal
            // outcome. Only a supplied reset drains frames here.
            HeapStop::Return(_) => Err((Value::Nil, Failure::Runtime)),
            HeapStop::Raise(error) => Err((error, Failure::Runtime)),
            HeapStop::Reset => {
                let (outcome, Ghost(done)) = move_reset(&mut stack, &mut self.native, outer, ledger.sync,
                    Ghost(rebased), Ghost(true));
                proof {
                    completed_reset(stack@, done);
                    publication = done;
                }
                match outcome {
                    Ok(()) => Ok((Vec::new(), false)),
                    Err(_) => Err((Value::Nil, Failure::Runtime)),
                }
            },
        };
        let (state, raw) = publish(stack, result);
        let saved = if matches!(&state, State::Suspended(_) | State::Failed(..)) {
            let saved = FrameLedger { log: Ghost(publication), ..ledger };
            self.frame_logs.insert(child.id, saved);
            assert(self.frame_logs@ =~= logs.insert(child.id, saved));
            Some(saved)
        } else {
            assert(self.frame_logs@ =~= logs.remove(child.id));
            None
        };
        proof {
            assert(saved_frame_log(Some(state), saved));
            saved_log_update(table, logs, child.id, state, saved);
            parked_pop(s, table, self.root, self.base, self.base_yield, self.here, state);
        }
        store_state(&mut self.states, child.id, state);
        assert(saved_frame_logs(self.states@, self.frame_logs@));
        exchange(&mut self.yield_depth, child.saved_yield);
        exchange(&mut self.current, child.caller);
        let ghost saved = child.saved_depth;
        leave_dispatch_depth(&mut self.native, &mut self.sync, &mut self.close_floor, child.saved_depth);
        proof {
            assert((self.native, self.sync, self.close_floor, self.current, self.yield_depth) ==
                (saved.depth, saved.pending, saved.close_floor, child.caller, child.saved_yield));
            assert(remaining =~= s.take((s.len() - 1) as int));
            assert(remaining =~= s.drop_last());
            assert(self.current == current_of(remaining, self.root));
            assert(self.yield_depth == yield_of(remaining, self.base_yield, self.here));
            assert(parked_children(remaining, self.states@, self.root, self.base, self.base_yield, self.here));
        }
        assert(raw matches Ok(values) ==> values.len() <= 1);
        let values = resume_reply(raw);
        let ghost receipt = ChildReply { caller: self.current, raw, values };
        proof { observe_reply(self.left@, self.replies@, child.ticket@, receipt); }
        self.replies = Ghost(self.replies@.insert(child.ticket@, receipt));
        self.left = Ghost(self.left@.insert(child.ticket@));
        self.next_reply = Ghost(Some(child.ticket@));
        if self.i < self.events.len() && !matches!(&self.events[self.i], HeapMove::Resume(..)) {
            proof {
                ticket_advance(remaining, self.started@, self.left@, self.i as nat);
                observe_resume(self.events@, self.root, self.started@, self.observations@, self.i as nat, None);
            }
            self.i += 1;
        }
        Some(ByteExit::Return(values))
    }
}

fn heap_sequence(events: &Vec<HeapMove>, root: usize, base: (usize, usize),
    base_yield: Option<usize>, here: usize)
    -> (result: Ghost<(Set<nat>, Map<nat, ResumeObservation>, Map<nat, ChildReply>)>)
    requires root == 0, events.len() < usize::MAX / 2, (base.0 as int + base.1 as int) < usize::MAX,
    ensures observed_resumes(events@, root, result@.0, result@.1, events.len() as nat),
        observed_replies(result@.0, result@.2),
{
    broadcast use {group_hash_axioms, vstd::laws_eq::group_laws_eq};
    let mut trace = HeapTrace { events, i: 0, states: HashMap::new(), frame_logs: HashMap::new(),
        root, base, base_yield, here, current: root, native: base.0, sync: base.1, close_floor: 0,
        yield_depth: base_yield, started: Ghost(Set::empty()), left: Ghost(Set::empty()),
        observations: Ghost(Map::empty()), replies: Ghost(Map::empty()), next_reply: Ghost(None) };
    proof {
        reveal(parked_children);
        reveal(lifecycle);
        reveal(saved_frame_logs);
        reveal(observed_resumes);
        reveal(observed_replies);
    }
    drive_children(&mut trace, None);
    assert((trace.native, trace.sync, trace.current, trace.yield_depth) == (base.0, base.1, root, base_yield));
    assert(forall |ticket: nat| #[trigger] trace.started@.contains(ticket) ==> trace.left@.contains(ticket));
    assert(trace.started@ =~= trace.left@);
    Ghost((trace.started@, trace.observations@, trace.replies@))
}

proof fn boundary_is_innermost(s: Seq<Activation>, n: nat)
    requires n <= s.len(), s.len() <= usize::MAX,
    ensures boundary(s, n) is Some ==> {
        let found = boundary(s, n)->0;
        let index = found.0 as int;
        &&& index < n && s[index] is Protected
        &&& forall |j: int| index < j < n ==> !(#[trigger] s[j] is Protected)
    },
    decreases n,
{
    if n > 0 {
        boundary_is_innermost(s, (n - 1) as nat);
        assert(((n - 1) as usize) as int == n - 1);
    }
}

// The two exits of a protected call on the two-sided bound, including a
// host boundary (base set), which any_sequence leaves out.
proof fn total_split(s: Seq<Activation>)
    requires s.len() > 0,
    ensures total(s) == total(s.drop_last()) + held(s.last(), s.len() - 1),
{
}
// A protected call that returns leaves once and gives its level back.
fn boundary_returns(stack: &mut Stack, depth: &mut usize, floor: usize)
    requires old(stack)@.len() > 0, old(stack)@.last() is Protected,
        balanced(*old(depth) as int, floor as int, old(stack)@),
    ensures final(stack)@ == old(stack)@.drop_last(),
        balanced(*final(depth) as int, floor as int, final(stack)@),
{
    proof { total_split(stack@); }
    let Some(Activation::Protected(_, base)) = pop_frame(stack) else { return; };
    repay_boundary(depth, floor, stack.len(), base);
}

// The resume that restores a parked stack charges only its protected calls,
// and a run whose frames are all gone is back at its floor.
proof fn resumed_and_finished(s: Seq<Activation>, depth: int, floor: int)
    requires depth == floor + charges(s, s.len()),
    ensures balanced(depth, floor, s),
        forall |d: int| balanced(d, floor, Seq::<Activation>::empty()) ==> d == floor,
{
    charges_total(s, s.len());
    assert(s.take(s.len() as int) =~= s);
}
proof fn charges_total(s: Seq<Activation>, n: nat)
    requires n <= s.len(),
    ensures charges(s, n) <= total(s.take(n as int)),
    decreases n,
{
    if n > 0 {
        charges_total(s, (n - 1) as nat);
        assert(s.take(n as int).drop_last() =~= s.take(n - 1));
    }
}
}

fn main() {}
