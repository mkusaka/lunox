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

struct Pairs(bool);
struct Substitution(bool);
struct ApiContinuation { close:Vec<Slot> }
enum ProtectedHandler { Value(Value), Slot(Slot) }

// Every variant of the runtime's Activation.
enum Activation {
    Pairs(Pairs),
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
}
