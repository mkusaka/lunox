//! Call and hook continuation delivery in a register window.
use super::*;

#[path = "../../src/kernels/continuation.rs"]
mod kernels;
pub(crate) use kernels::*;
#[path = "../../src/kernels/at.rs"]
mod at_kernel;
pub(crate) use at_kernel::*;

verus! {
#[derive(Clone,Copy,PartialEq,Eq,Structural)]
pub(super) enum Value { Nil, Bool(bool), Token(u64) }
type Values = Vec<Value>;
pub(super) enum ByteExit {
    Return(Values),
    TailCall(Value, Values),
}
#[derive(Clone,Copy)]
pub(crate) enum Destination {
    Results(usize, usize),
    NativeTail(usize),
    Register(usize),
    Test(bool),
    Discard,
}

pub(super) enum Step {
    HookYield,
    Call(Value, Values, Option<(&'static str, &'static str)>),
    End(ByteExit),
}

#[derive(Clone,Copy)]
enum Pause {
    Instruction,
    Arithmetic(Instruction, usize),
}

struct Suspension {
    waiting: Option<Destination>,
    paused_hook: Option<Pause>,
}

impl Suspension {
    fn pause_hook(&mut self, point: Pause) -> (out: Step)
        ensures
            out is HookYield, final(self).paused_hook == Some(point),
            final(self).waiting == Some(Destination::Discard),
    {
        // START RUST
        self.paused_hook = Some(point);
        self.waiting = Some(Destination::Discard);
        Step::HookYield
        // END RUST
    }

    fn take_destination(&mut self) -> (out: Result<Destination>)
        ensures
            out.is_ok() == old(self).waiting.is_some(),
            out.is_ok() ==> Some(out.unwrap()) == old(self).waiting,
            final(self).paused_hook == old(self).paused_hook,
            final(self).waiting.is_none(),
    {
        // START RUST
        self.waiting
            .take()
            .ok_or_else(|| "no suspended call".into())
        // END RUST
    }
}

pub(super) enum Operation {
    Ready(Value),
    Call(Value, Vec<Value>, &'static str),
}

pub(crate) open spec fn item(v:Seq<Value>,i:int) -> Value {
    if 0 <= i < v.len() { v[i] } else { Value::Nil }
}

spec fn live(v:Value) -> bool { v != Value::Nil && v != Value::Bool(false) }
fn truth(v:&Value) -> (out:bool)
    ensures out == live(*v),
{
    !matches!(v,Value::Nil | Value::Bool(false))
}

pub(super) struct Frame {
    regs:Vec<Value>, top:Option<usize>, pc:usize, code:Vec<u32>, suspension:Suspension,
}

spec fn width(count:usize,values:Seq<Value>) -> int {
    if count == 0 { values.len() as int } else { count-1 }
}

spec fn fits(r:Frame,d:Destination,values:Seq<Value>) -> bool {
    match d {
        Destination::Discard => true,
        Destination::NativeTail(a) => a+values.len() <= r.regs.len(),
        Destination::Register(i) => i < r.regs.len(),
        Destination::Results(a,c) => a+width(c,values) <= r.regs.len(),
        Destination::Test(expected) =>
            r.pc+1 < r.code.len() && tag(r.code@[r.pc as int]) == 56
            && 0 <= r.pc+1+delta(r.code@[r.pc as int]) < r.code.len(),
    }
}

spec fn placed(regs:Seq<Value>,a:int,n:int,values:Seq<Value>) -> Seq<Value> {
    Seq::new(regs.len(),|i:int| if a <= i < a+n { item(values,i-a) } else { regs[i] })
}

type State = (Seq<Value>,int,Option<usize>);
spec fn state(r:Frame) -> State { (r.regs@,r.pc as int,r.top) }

spec fn result(r:Frame,d:Destination,values:Seq<Value>) -> State {
    let x = item(values,0);
    match d {
        Destination::Discard => state(r),
        Destination::Register(i) => (r.regs@.update(i as int,x),r.pc as int,r.top),
        Destination::Test(expected) => (r.regs@,r.pc+1+
            if live(x)==expected {delta(r.code@[r.pc as int])} else {0int},r.top),
        Destination::NativeTail(a) => (
            placed(r.regs@,a as int,values.len() as int,values),r.pc as int,
            Some((a+values.len()) as usize),
        ),
        Destination::Results(a,c) => (
            placed(r.regs@,a as int,width(c,values),values),r.pc as int,
            if c == 0 { Some((a+values.len()) as usize) } else { None },
        ),
    }
}

pub(super) closed spec fn can_accept(r:Frame,v:Seq<Value>) -> bool {
    r.suspension.waiting.is_some() ==> fits(r,r.suspension.waiting.unwrap(),v)
}

pub(super) closed spec fn delivered(r:Frame,next:Frame,v:Seq<Value>,out:Result<()>) -> bool {
    &&& out.is_ok() == r.suspension.waiting.is_some()
    &&& out.is_ok() ==> state(next) == result(r,r.suspension.waiting.unwrap(),v)
    &&& out.is_err() ==> state(next) == state(r)
    &&& next.suspension.waiting.is_none()
    &&& next.suspension.paused_hook == r.suspension.paused_hook
    &&& next.code@ == r.code@
}

pub(super) closed spec fn call_delivered(r:Frame,next:Frame,v:Values,out:Result<Option<Values>>) -> bool {
    &&& delivered(r,next,v@,if out is Ok { Ok(()) } else { Err(out->Err_0) })
    &&& (out is Ok ==> out->Ok_0 == if r.suspension.waiting matches Some(Destination::NativeTail(_)) {
        Some(v)
    } else { None })
}

impl Frame {
    fn write(&mut self,i:usize,x:Value) -> (out:Result<()>)
        requires i < old(self).regs.len(),
        ensures out.is_ok(),
            state(*final(self)) == (old(self).regs@.update(i as int,x),old(self).pc as int,old(self).top),
            final(self).code@ == old(self).code@, final(self).suspension == old(self).suspension,
    {
        self.regs.set(i,x);
        Ok(())
    }

    fn next_jump(&mut self) -> (out:Result<()>)
        requires old(self).pc < old(self).code.len(),tag(old(self).code@[old(self).pc as int])==56,
            0 <= old(self).pc+1+delta(old(self).code@[old(self).pc as int]) < old(self).code.len(),
        ensures out.is_ok(), final(self).pc == old(self).pc+1+delta(old(self).code@[old(self).pc as int]),
            final(self).regs@ == old(self).regs@, final(self).top == old(self).top,
            final(self).code@ == old(self).code@, final(self).suspension == old(self).suspension,
    {
        paired_jump(&self.code,&mut self.pc)
    }

    fn jump(&mut self,n:i64) -> (out:Result<()>)
        requires 0 <= old(self).pc+n < old(self).code.len(),
        ensures out.is_ok(), final(self).pc == old(self).pc+n,
            final(self).regs@ == old(self).regs@, final(self).top == old(self).top,
            final(self).code@ == old(self).code@, final(self).suspension == old(self).suspension,
    {
        jump_pc(&mut self.pc,self.code.len(),n)
    }

    fn store_results(&mut self,a:usize,c:usize,v:&[Value]) -> (out:Result<()>)
        requires fits(*old(self),Destination::Results(a,c),v@),
        ensures out.is_ok(), state(*final(self)) == result(*old(self),Destination::Results(a,c),v@),
            final(self).code@ == old(self).code@, final(self).suspension == old(self).suspension,
    {
        let n = if c == 0 {
            self.top=Some(a+v.len());
            v.len()
        } else {
            self.top=None;
            c-1
        };
        let mut i=0;
        while i<n
            invariant
                i <= n, n == width(c,v@), a+n <= self.regs.len(),
                self.regs.len()==old(self).regs.len(),
                self.code@ == old(self).code@, self.suspension == old(self).suspension,
                self.pc == old(self).pc,
                self.top == if c==0 { Some((a+v.len()) as usize) } else {None},
                forall |j:int| 0 <= j < self.regs.len() ==> #[trigger] self.regs@[j] ==
                    if a <= j < a+i { item(v@,j-a) } else { old(self).regs@[j] },
            decreases n-i,
        {
            self.regs.set(a+i,at(v,i));
            i+=1;
        }
        assert(self.regs@ =~= placed(old(self).regs@,a as int,n as int,v@));
        Ok(())
    }

    fn store_owned(&mut self,a:usize,c:usize,v:Values) -> (out:Result<()>)
        requires fits(*old(self),Destination::Results(a,c),v@),
        ensures out.is_ok(), state(*final(self)) == result(*old(self),Destination::Results(a,c),v@),
            final(self).code@ == old(self).code@, final(self).suspension == old(self).suspension,
    {
        self.store_results(a,c,&v)
    }

    fn complete(&mut self, dest: Destination, value: Value) -> (out: Result<()>)
        requires fits(*old(self),dest,seq![value]),
        ensures out.is_ok(), state(*final(self)) == result(*old(self),dest,seq![value]),
            final(self).code@ == old(self).code@, final(self).suspension == old(self).suspension,
    {
        // START RUST
        match dest {
            Destination::Register(reg) => self.write(reg, value),
            Destination::Test(expected) if truth(&value) != expected => self.jump(1),
            Destination::Test(_) => self.next_jump(),
            Destination::Discard => Ok(()),
            Destination::Results(start, count) => self.store_results(start, count, &[value]),
            Destination::NativeTail(start) => self.store_results(start, 0, &[value]),
        }
        // END RUST
    }

}

fn complete(r: &mut Frame, dest: Destination, value: Value) -> (out: Result<()>)
    requires fits(*old(r), dest, seq![value]),
    ensures out.is_ok(), state(*final(r)) == result(*old(r), dest, seq![value]),
        final(r).code@ == old(r).code@, final(r).suspension == old(r).suspension,
{
    r.complete(dest, value)
}

impl Frame {
    fn evaluate(&mut self, op: Operation, dest: Destination) -> (out: Result<Option<Step>>)
        requires op is Ready ==> fits(*old(self),dest,seq![op->Ready_0]),
        ensures
            final(self).code@ == old(self).code@,
            final(self).suspension.paused_hook == old(self).suspension.paused_hook,
            match op {
                Operation::Ready(v) => {
                    out == Ok(None) && final(self).suspension.waiting == old(self).suspension.waiting
                    && state(*final(self)) == result(*old(self),dest,seq![v])
                },
                Operation::Call(f,args,event) => {
                    out == Ok(Some(Step::Call(f,args,Some((event,"metamethod")))))
                    && state(*final(self)) == state(*old(self))
                    && final(self).suspension.waiting == Some(dest)
                },
            },
    {
        // START RUST
        match op {
            Operation::Ready(v) => {
                self.complete(dest, v)?;
                Ok(None)
            }
            Operation::Call(f, args, event) => {
                self.suspension.waiting = Some(dest);
                Ok(Some(Step::Call(f, args, Some((event, "metamethod")))))
            }
        }
        // END RUST
    }
}

// An arbitrary result vector may represent a direct return or a resumed
// call. Deliver exactly once. A second delivery fails without side effects.
fn named(r:&mut Frame,f:Value,args:Values,name:&'static str,d:Destination,
         values:Values,second:Values) -> (issued:Step)
    requires old(r).suspension.waiting.is_none(), fits(*old(r),d,values@),
    ensures
        issued == Step::Call(f,args,Some((name,"metamethod"))),
        state(*final(r)) == result(*old(r),d,values@),
        final(r).suspension == old(r).suspension,
        final(r).code@ == old(r).code@,
{
    let issued = r.evaluate(Operation::Call(f,args,name),d).unwrap().unwrap();
    accept_return(r, values).unwrap();
    let rejected = accept_return(r, second);
    assert(rejected.is_err());
    issued
}

// Consume a paired arithmetic helper, yield the hook, then suspend again
// in its named metamethod. The hook's values and an extra resume cannot
// overwrite the chosen register. No intervening refetch changes the PC.
fn arithmetic(r:&mut Frame,hook:Values,f:Value,args:Values,name:&'static str,
              returned:Values,extra:Values) -> (issued:Step)
    requires
        old(r).pc+1 < old(r).code.len(),
        21 <= tag(old(r).code@[old(r).pc as int]) <= 45,
        46 <= tag(old(r).code@[old(r).pc+1]) <= 48,
        base(old(r).code@[old(r).pc as int]) < old(r).regs.len(),
        old(r).suspension.waiting.is_none(), old(r).suspension.paused_hook.is_none(),
    ensures
        issued == Step::Call(f,args,Some((name,"metamethod"))),
        final(r).pc == old(r).pc+2, final(r).code@ == old(r).code@,
        final(r).suspension == old(r).suspension, final(r).top == old(r).top,
        final(r).regs@ == old(r).regs@.update(base(old(r).code@[old(r).pc as int]),item(returned@,0)),
{
    let target = fetch_word(&r.code,&mut r.pc).unwrap().a();
    let suffix = fetch_arithmetic(&r.code,&mut r.pc).unwrap();
    let step = r.suspension.pause_hook(Pause::Arithmetic(suffix,target));
    assert(step is HookYield);
    accept_return(r, hook).unwrap();
    let pause = r.suspension.paused_hook.take().unwrap();
    assert(pause is Arithmetic);
    let slot = match pause {
        Pause::Arithmetic(saved,slot) => {
            assert(saved.0 == old(r).code@[old(r).pc+1]);
            slot
        },
        Pause::Instruction => target,
    };
    named(r,f,args,name,Destination::Register(slot),returned,extra)
}

// Replacing immediate completion with a suspension and the same single
// result preserves the entire projected frame, including branch choices.
fn deferred(a:&mut Frame,b:&mut Frame,d:Destination,x:Value,
            f:Value,args:Values,name:&'static str)
    requires
        state(*old(a)) == state(*old(b)), old(a).code@ == old(b).code@,
        old(a).suspension == old(b).suspension, old(b).suspension.waiting.is_none(),
        fits(*old(a),d,seq![x]),
    ensures
        state(*final(a)) == state(*final(b)), final(a).code@ == final(b).code@,
        final(a).suspension == final(b).suspension,
{
    let ready = a.evaluate(Operation::Ready(x),d).unwrap();
    assert(ready.is_none());
    let mut values = Vec::new();
    values.push(x);
    assert(values@ =~= seq![x]);
    named(b,f,args,name,d,values,Vec::new());
}

// Ordinary hook pauses leave the instruction unconsumed. After the
// discard the retained PC still points at the same instruction.
fn instruction_hook(r:&mut Frame,values:Values) -> (word:Instruction)
    requires
        old(r).pc < old(r).code.len(),
        old(r).suspension.waiting.is_none(), old(r).suspension.paused_hook.is_none(),
    ensures
        word.0 == old(r).code@[old(r).pc as int], final(r).pc == old(r).pc+1,
        final(r).regs@ == old(r).regs@, final(r).top == old(r).top,
        final(r).suspension == old(r).suspension,
{
    let step = r.suspension.pause_hook(Pause::Instruction);
    assert(step is HookYield);
    accept_return(r, values).unwrap();
    assert(r.suspension.paused_hook is Some);
    let point = r.suspension.paused_hook.take().unwrap();
    assert(point is Instruction);
    fetch_word(&r.code,&mut r.pc).unwrap()
}
}

#[path = "arguments.rs"]
mod arguments;

verus! {
pub(crate) open spec fn direct_error(waiting:Option<Destination>,callee:usize,operands:usize,len:usize) -> bool {
    match waiting {
        Some(Destination::Results(start,_) | Destination::NativeTail(start))=>start==callee && operands!=1 && start+1<len,
        _=>false,
    }
}

// The pending object lives independently after a native error. Clear
// just the hidden argument copy in a direct suspended CALL or TAILCALL.
fn release(frame:&mut Frame,callee:usize,operands:usize,error:Value,pending:Value) -> (out:Value)
    ensures
        out==pending,
        final(frame).suspension==old(frame).suspension,
        final(frame).top==old(frame).top && final(frame).pc==old(frame).pc,
        final(frame).regs@==if direct_error(old(frame).suspension.waiting,callee,operands,old(frame).regs.len())
                && old(frame).regs@[callee as int]==error {
            old(frame).regs@.update(callee+1,Value::Nil)
        } else {old(frame).regs@},
{
    if let Some(arg)=error_argument(&frame.suspension.waiting,callee,operands,frame.regs.len()) {
        if frame.regs[arg-1]==error {
            frame.regs.set(arg,Value::Nil);
        }
    }
    pending
}
}

verus! {
// A validated comparison has both usable successors, even if its
// metamethod suspends. Start immediately after fetching the comparison.
// No hypothesis about the JMP, destination or returned arity is needed.
fn compare_after_call(node:&Node,start:usize,r:&mut Frame,f:Value,args:Values,
                      name:&'static str,values:Values) -> (issued:Step)
    requires
        body_ok(node), start<node.code.len(), old(r).code@==node.code@,
        57<=tag(node.code@[start as int])<=65, old(r).pc==start+1,
        old(r).suspension.waiting.is_none(),
    ensures
        issued==Step::Call(f,args,Some((name,"metamethod"))),
        final(r).code@==node.code@, final(r).regs@==old(r).regs@,
        final(r).top==old(r).top, final(r).suspension==old(r).suspension,
        final(r).pc<node.code.len() && entry(node.code@[final(r).pc as int]),
        transfers(node.code@,start as int,final(r).pc as int),
        final(r).pc==start+2+(if live(item(values@,0))==
            ((node.code@[start as int]&32768u32)!=0) {
                delta(node.code@[start+1])
            } else { 0int }),
{
    let ghost c=node.code@;
    let ghost i=start as int;
    let expected=node.code[start]&32768!=0;
    let dest=Destination::Test(expected);
    assert(local_edges(c,i));
    assert(safe_edges(c,i));
    assert(transfers(c,i,i+2));
    assert(transfers(c,i,i+2+delta(c[i+1])));
    assert(fits(*r,dest,values@));
    let issued=named(r,f,args,name,dest,values,Vec::new());
    assert(transfers(c,i,r.pc as int));
    issued
}
}

verus! {
spec fn call_site(w:u32) -> Destination {
    Destination::Results(base(w) as usize,if tag(w)==69 { 0 } else { ((w>>24)&255u32) as usize })
}

// The continuation starts at the post-fetch PC. Decode the result
// placement from the actual CALL word. An open consumer may also take
// a prefix of fixed arguments, which the store must leave unchanged.
fn resume_call(node:&Node,start:usize,r:&mut Frame,values:Values)
    requires
        body_ok(node), start<node.code.len(), old(r).code@==node.code@,
        tag(node.code@[start as int])==68 || (tag(node.code@[start as int])==69 && start+1<node.code.len()),
        old(r).pc==start+1,
        old(r).suspension.waiting==Some(if tag(node.code@[start as int])==69 {
                Destination::NativeTail(base(node.code@[start as int]) as usize)
            } else { call_site(node.code@[start as int]) }),
        fits(*old(r),call_site(node.code@[start as int]),values@),
    ensures
        final(r).pc==start+1, final(r).pc<node.code.len(),
        !suffix(node.code@[start+1]), edge(node.code@,start as int,final(r).pc as int),
        final(r).code@==node.code@, final(r).suspension.waiting.is_none(),
        state(*final(r))==result(*old(r),call_site(node.code@[start as int]),values@),
        final(r).top.is_some()==input(node.code@[start+1]).is_some(),
        final(r).top.is_some() ==> {
            let a=base(node.code@[start as int]);
            let lo=input(node.code@[start+1]).unwrap() as int;
            &&& lo<=a
            &&& final(r).top.unwrap()==a+values.len()
            &&& final(r).top.unwrap()<=final(r).regs.len()
            &&& forall |j:int| lo<=j<a ==> #[trigger] final(r).regs@[j]==old(r).regs@[j]
            &&& forall |j:int| 0<=j<values.len() ==> #[trigger] final(r).regs@[a+j]==values@[j]
        },
{
    let ghost c=node.code@;
    let ghost i=start as int;
    let ghost a=base(c[i]);
    let ghost vs=values@;
    let ghost old_frame=*r;
    assert(sequential(c,i));
    assert(paired(c,i+1));
    assert(linked(c,i+1));
    resume_native_tail(&mut r.suspension.waiting);
    assert(r.suspension.waiting==Some(call_site(c[i])));
    assert(can_accept(*r,values@));
    accept_return(r, values).unwrap();
    if let Some(end)=r.top {
        assert(output(c[i]).is_some());
        let (consumer,_)=top_flow(Instruction(node.code[r.pc])).unwrap();
        let lo=consumer.unwrap();
        assert(lo<=a);
        let mut top=r.top;
        let limit=result_end(&mut top,lo,0).unwrap();
        assert(limit==end && end-lo==a-lo+vs.len());
        assert(r.regs@==placed(old_frame.regs@,a,vs.len() as int,vs));
        assert forall |j:int| lo<=j<a implies #[trigger] r.regs@[j]==old_frame.regs@[j] by {}
        assert forall |j:int| 0<=j<vs.len() implies #[trigger] r.regs@[a+j]==vs[j] by {}
    }
}
}
