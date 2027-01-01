//! One coroutine as a state machine over its frame stack. The kernels are
//! the functions that src/coroutine.rs calls. Values, slots and frames are
//! projected: a value is an identity token, a frame keeps only its close
//! registrations and native charge, and a cell keeps its contents.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/transitions.rs"]
mod kernels;
use kernels::*;

#[path = "../src/kernels/finalization.rs"]
mod arguments;
use arguments::close_arguments;

#[path = "../src/kernels/protected.rs"]
mod protection;
use protection::*;

#[path = "../src/kernels/accounting.rs"]
mod accounting;
use accounting::*;

#[path = "fragments/machine.rs"]
mod machine;
use machine::*;

#[path = "fragments/temporal.rs"]
mod temporal;

#[path = "fragments/progress.rs"]
mod progress;

verus! {
#[derive(Clone,Copy,PartialEq,Eq,Structural)]
enum Value { Nil, Token(u64) }
type Values=Vec<Value>;

struct Slot(Value);

fn live_result(cell:&Slot) -> (out:Value)
    ensures out==cell.0,
{
    cell.0
}

struct Frame {
    closers:Vec<Slot>,
    native_dispatch:bool,
    closing:bool,
}

impl Frame {
    fn normal_close(&self) -> (out:bool)
        ensures out==self.closing,
    {
        self.closing
    }

    // Projects CloseStack::pop_from(0) and the read of the live cell.
    fn next_closer(&mut self) -> (out:Option<Value>)
        ensures
            final(self).native_dispatch==old(self).native_dispatch,
            old(self).closers.len()==0 ==> out.is_none() && final(self).closers@==old(self).closers@,
            old(self).closers.len()>0 ==> out==Some(old(self).closers@.last().0)
                && final(self).closers@==old(self).closers@.drop_last(),
    {
        match self.closers.pop() {
            Some(slot) => Some(live_result(&slot)),
            None => None,
        }
    }
}

// Bindings, then whether the frame holds a native level.
struct PairsSlots((), bool);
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
    Closers(Vec<Slot>),
}
type Stack=Vec<Activation>;
enum ByteExit { Return(Values), TailCall(Value,Values) }

spec fn token(v:Value) -> nat {
    match v {Value::Nil => 0,Value::Token(n) => n as nat+1}
}

spec fn tokens(slots:Seq<Slot>) -> Seq<nat> {
    Seq::new(slots.len(),|i:int| token(slots[i].0))
}

spec fn act(a:Activation) -> Act {
    match a {
        Activation::Lua(f) => Act::Frame(tokens(f.closers@)),
        Activation::Api(f) => Act::Frame(tokens(f.close@)),
        Activation::Closers(slots) => Act::Frame(tokens(slots@)),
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
            (Activation::Lua(a),Activation::Lua(b)) => a.closers@.len()==0 && b.closers@==a.closers@,
            (Activation::Closers(a),Activation::Closers(b)) => a@.len()==0 && b@==a@,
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
            (Activation::Lua(a),Activation::Lua(b)) => a.closers.len()>0
                && b.closers@==a.closers@.drop_last() && value==a.closers@.last().0,
            (Activation::Closers(a),Activation::Closers(b)) => a.len()>0
                && b@==a@.drop_last() && value==a@.last().0,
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

// Installing a handler and putting the previous one back leaves the slot as
// it was, whatever the protected call wrote to it.
fn exchange_round_trip(slot: &mut Option<u64>, active: Option<u64>, written: Option<u64>)
    ensures *final(slot) == *old(slot),
{
    let previous = exchange(slot, active);
    *slot = written;
    exchange(slot, previous);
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

proof fn total_split(s: Seq<Activation>)
    requires s.len() > 0,
    ensures total(s) == total(s.drop_last()) + held(s.last(), s.len() - 1),
{
}
// Frames that hold nothing leave the total at that of the prefix below them.
proof fn total_uncharged(s: Seq<Activation>, n: int)
    requires 0 <= n <= s.len(), forall |j: int| n <= j < s.len() ==> held(#[trigger] s[j], j) == 0,
    ensures total(s) == total(s.take(n)),
    decreases s.len(),
{
    if s.len() == n {
        assert(s.take(n) =~= s);
    } else {
        total_uncharged(s.drop_last(), n);
        assert(s.drop_last().take(n) =~= s.take(n));
    }
}

// A metamethod call on the frame on top takes one native level, and the
// callee's return gives it back.
fn frame_calls(stack: &mut Stack, depth: &mut usize, floor: usize)
    requires old(stack)@.len() > 0, old(stack)@.last() is Lua, !old(stack)@.last()->Lua_0.native_dispatch,
        balanced(*old(depth) as int, floor as int, old(stack)@), *old(depth) < usize::MAX,
    ensures final(stack)@.len() == old(stack)@.len(), final(stack)@.drop_last() == old(stack)@.drop_last(),
        final(stack)@.last() is Lua, final(stack)@.last()->Lua_0.native_dispatch,
        final(stack)@.last()->Lua_0.closers == old(stack)@.last()->Lua_0.closers,
        final(stack)@.last()->Lua_0.closing == old(stack)@.last()->Lua_0.closing,
        *final(depth) == *old(depth) + 1,
        balanced(*final(depth) as int, floor as int, final(stack)@),
{
    let ghost whole = stack@;
    let Some(Activation::Lua(mut frame)) = stack.pop() else { return; };
    charge_call(depth, &mut frame.native_dispatch);
    stack.push(Activation::Lua(frame));
    proof {
        total_split(whole);
        total_split(stack@);
        assert(stack@.drop_last() =~= whole.drop_last());
    }
}

fn frame_returns(stack: &mut Stack, depth: &mut usize, floor: usize)
    requires old(stack)@.len() > 0, old(stack)@.last() is Lua,
        balanced(*old(depth) as int, floor as int, old(stack)@),
    ensures final(stack)@.len() == old(stack)@.len(), final(stack)@.drop_last() == old(stack)@.drop_last(),
        final(stack)@.last() is Lua, !final(stack)@.last()->Lua_0.native_dispatch,
        final(stack)@.last()->Lua_0.closers == old(stack)@.last()->Lua_0.closers,
        final(stack)@.last()->Lua_0.closing == old(stack)@.last()->Lua_0.closing,
        *final(depth) == repaid(*old(depth) as int, floor as int, old(stack)@.last()->Lua_0.native_dispatch),
        balanced(*final(depth) as int, floor as int, final(stack)@),
{
    let ghost whole = stack@;
    let Some(Activation::Lua(mut frame)) = stack.pop() else { return; };
    repay_call(depth, floor, &mut frame.native_dispatch);
    stack.push(Activation::Lua(frame));
    proof {
        total_split(whole);
        total_split(stack@);
        assert(stack@.drop_last() =~= whole.drop_last());
    }
}

// One call and its return restore the depth and the stack's shape.
fn call_and_return(stack: &mut Stack, depth: &mut usize, floor: usize)
    requires old(stack)@.len() > 0, old(stack)@.last() is Lua, !old(stack)@.last()->Lua_0.native_dispatch,
        balanced(*old(depth) as int, floor as int, old(stack)@), *old(depth) < usize::MAX,
    ensures final(stack)@.len() == old(stack)@.len(), final(stack)@.drop_last() == old(stack)@.drop_last(),
        *final(depth) == *old(depth),
{
    frame_calls(stack, depth, floor);
    frame_returns(stack, depth, floor);
}

// ---- Any sequence of charging steps ----

#[derive(Clone,Copy)]
enum Move { Enter, Call, Return, Protect, Leave, Catch }

// The synchronous substitution count is left out.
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

// Frame entry, metamethod call and return, protected call, its return and a
// caught error, in any order. Steps that do not apply are skipped. The depth
// stays balanced, so it is the floor again whenever no frame remains.
fn depth_trace(stack: &mut Stack, depth: &mut usize, floor: usize, moves: &Vec<Move>)
    requires balanced(*old(depth) as int, floor as int, old(stack)@), unsubstituted(old(stack)@),
    ensures balanced(*final(depth) as int, floor as int, final(stack)@),
        final(stack)@.len() == 0 ==> *final(depth) == floor,
{
    let mut i = 0;
    let mut sync = 0;
    while i < moves.len()
        invariant i <= moves.len(), balanced(*depth as int, floor as int, stack@), unsubstituted(stack@),
        decreases moves.len() - i,
    {
        let ghost before = stack@;
        let len = stack.len();
        match moves[i] {
            Move::Enter => {
                stack.push(Activation::Lua(Frame { closers: Vec::new(), native_dispatch: false, closing: false }));
                proof { total_split(stack@); assert(stack@.drop_last() =~= before); }
            }
            Move::Call => {
                if len > 0 && *depth < usize::MAX {
                    if matches!(&stack[len - 1], Activation::Lua(f) if !f.native_dispatch) {
                        frame_calls(stack, depth, floor);
                        proof { assert forall |j: int| 0 <= j < stack@.len() && #[trigger] stack@[j] is Substitution
                            implies !stack@[j]->Substitution_0.charged by {
                            assert(stack@.drop_last()[j] == before.drop_last()[j]);
                        } }
                    }
                }
            }
            Move::Return => {
                if len > 0 && matches!(&stack[len - 1], Activation::Lua(_)) {
                    frame_returns(stack, depth, floor);
                    proof { assert forall |j: int| 0 <= j < stack@.len() && #[trigger] stack@[j] is Substitution
                        implies !stack@[j]->Substitution_0.charged by {
                        assert(stack@.drop_last()[j] == before.drop_last()[j]);
                    } }
                }
            }
            Move::Protect => {
                if *depth < usize::MAX {
                    *depth += 1;
                    stack.push(Activation::Protected(None, None));
                    proof { total_split(stack@); assert(stack@.drop_last() =~= before); }
                }
            }
            Move::Leave => {
                if len > 0 && matches!(&stack[len - 1], Activation::Protected(_, _)) {
                    boundary_returns(stack, depth, floor);
                }
            }
            Move::Catch => {
                if let Some((index, _)) = protected_boundary(stack) {
                    proof {
                        boundary_is_innermost(before, before.len());
                        assert(unsubstituted(before.skip(index + 1))) by {
                            assert forall |j: int| 0 <= j < before.skip(index + 1).len()
                                && #[trigger] before.skip(index + 1)[j] is Substitution
                                implies !before.skip(index + 1)[j]->Substitution_0.charged by {
                                assert(before.skip(index + 1)[j] == before[index + 1 + j]);
                            }
                        }
                        no_substitutions(before.skip(index + 1));
                    }
                    boundary_catches(stack, index, depth, floor, &mut sync);
                }
            }
        }
        i += 1;
    }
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

// A protected call that returns leaves once and gives its level back.
fn boundary_returns(stack: &mut Stack, depth: &mut usize, floor: usize)
    requires old(stack)@.len() > 0, old(stack)@.last() is Protected,
        balanced(*old(depth) as int, floor as int, old(stack)@),
    ensures final(stack)@ == old(stack)@.drop_last(),
        balanced(*final(depth) as int, floor as int, final(stack)@),
{
    proof { total_split(stack@); }
    let Some(Activation::Protected(_, base)) = stack.pop() else { return; };
    repay_boundary(depth, floor, stack.len(), base);
}

// An error caught at the protected call at index: every frame above it
// leaves, it leaves, and the depth is balanced for what remains below. A
// Lua caller resumes through the Forward a host boundary leaves behind.
fn boundary_catches(stack: &mut Stack, index: usize, depth: &mut usize, floor: usize,
    sync: &mut usize)
    requires index < old(stack)@.len(), old(stack)@[index as int] is Protected,
        forall |j: int| index < j < old(stack)@.len() ==> !(#[trigger] old(stack)@[j] is Protected),
        balanced(*old(depth) as int, floor as int, old(stack)@),
        substitutions(old(stack)@.skip(index + 1)) <= *old(sync),
    ensures
        balanced(*final(depth) as int, floor as int, final(stack)@),
        final(stack)@ == if old(stack)@[index as int]->Protected_1.is_some() {
            old(stack)@.take(index as int)
        } else {
            old(stack)@.take(index as int).push(Activation::Forward)
        },
        *final(sync) == *old(sync) - substitutions(old(stack)@.skip(index + 1)),
{
    let ghost whole = stack@;
    let ghost below = whole.take(index + 1);
    let base = match &stack[index] { Activation::Protected(_, base) => *base, _ => None };
    let len = stack.len();
    assert(index < len);
    repay_region(stack, index + 1, depth, floor, sync);
    // unwind_step takes the frames above, one at a time.
    proof { assert(stack@.take(index as int) =~= whole.take(index as int));
        assert(stack@[index as int] == whole[index as int]); }
    stack.truncate(index + 1);
    proof {
        region_total(whole, index as int);
        total_split(below);
        assert(below.drop_last() =~= whole.take(index as int));
    }
    proof { assert(stack@ =~= below); }
    leave_boundary(stack, base);
    repay_boundary(depth, floor, index, base);
    proof {
        let kept = whole.take(index as int);
        assert(below.drop_last() =~= kept);
        if base.is_none() {
            assert(stack@.drop_last() =~= kept);
            total_split(stack@);
        } else {
            assert(stack@ =~= kept);
        }
    }
}
// The charges above a protected call are exactly the flags repay_region takes.
proof fn region_total(s: Seq<Activation>, index: int)
    requires 0 <= index < s.len(),
        forall |j: int| index < j < s.len() ==> !(#[trigger] s[j] is Protected),
    ensures total(s) == total(s.take(index + 1)) + levels(s.skip(index + 1)),
    decreases s.len(),
{
    if s.len() == index + 1 {
        assert(s.take(index + 1) =~= s);
        assert(s.skip(index + 1) =~= Seq::<Activation>::empty());
    } else {
        region_total(s.drop_last(), index);
        assert(s.drop_last().take(index + 1) =~= s.take(index + 1));
        assert(s.drop_last().skip(index + 1) =~= s.skip(index + 1).drop_last());
    }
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
