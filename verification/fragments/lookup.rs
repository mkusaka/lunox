//! Raw metatable transport across mutable close snapshots. Object classes
//! project to token-indexed entries, which may share a table.
use super::*;
use crate::live_close::{sample,ready,covers};
use crate::{Slot,CloseStack,sorted};

verus! {
struct Table {
    close:Option<Value>,
    call:Option<Value>,
}
struct Lua {
    objects:Vec<Option<usize>>,
    nil:Option<usize>,
    boolean:Option<usize>,
    tables:Vec<Table>,
}

spec fn owner(lua:Lua,value:Value) -> Option<usize> {
    match value {
        Value::Nil=>lua.nil,
        Value::Bool(_)=>lua.boolean,
        Value::Token(id)=>if id<lua.objects.len() {lua.objects@[id as int]} else {None},
    }
}

spec fn field_at(lua:Lua,value:Value,close:bool) -> Option<Value> {
    match owner(lua,value) {
        Some(i)=>if i<lua.tables.len() {
            if close {lua.tables@[i as int].close} else {lua.tables@[i as int].call}
        } else {None},
        None=>None,
    }
}

spec fn normal(lua:Lua,value:Value) -> Option<Value> {
    let close=field_at(lua,value,true);
    if close.is_some() {close}
    else if field_at(lua,Value::Nil,false).is_some() {Some(Value::Nil)}
    else {None}
}

impl Lua {
    fn metamethod(&self,v:&Value,field:&'static str) -> (out:Option<Value>)
        requires field@=="__close"@ || field@=="__call"@,
        ensures out==field_at(*self,*v,field@=="__close"@),
    {
        let mt=match v {
            Value::Nil=>self.nil,
            Value::Bool(_)=>self.boolean,
            Value::Token(id)=>{
                if *id as u128>=self.objects.len() as u128 { return None; }
                self.objects[*id as usize]
            }
        }?;
        let t=self.tables.get(mt)?;
        if field=="__close" { t.close } else { t.call }
    }

    fn close_metamethod(&self, value: &Value) -> (out: Option<Value>)
        ensures out==normal(*self,*value),
    {
        // START RUST
        match self.metamethod(value, "__close") {
            Some(method) => Some(method),
            None if self.metamethod(&Value::Nil, "__call").is_some() => Some(Value::Nil),
            None => None,
        }
        // END RUST
    }
}

// An absent method dispatches nil in protected recovery. The normal
// path can report the type error early only if nil is not callable.
fn lookup(lua:&Lua,v:Value) -> (out:Option<Value>)
    ensures
        out==field_at(*lua,v,true),
        super::super::target(out)==super::super::target(normal(*lua,v)),
        normal(*lua,v).is_none()==(out.is_none() && field_at(*lua,Value::Nil,false).is_none()),
{
    let decision=lua.close_metamethod(&v);
    let method=lua.metamethod(&v,"__close");
    method
}
}

verus! {
spec fn resolves(ms:Seq<Method>,regs:Seq<usize>,current:Seq<Slot>,heaps:Seq<Vec<Value>>,
                 states:Seq<Lua>,faults:Seq<Option<Fault>>) -> bool {
    forall |j:int| 0<=j<ms.len() ==> (
        #[trigger] ms[j].target==field_at(states[j],sample(regs,current,heaps,j),true)
        && ms[j].fault==faults[j])
}

fn derive(regs:&[usize],current:&[Slot],heaps:&[Vec<Value>],states:&[Lua],mut faults:Vec<Option<Fault>>)
    -> (out:Option<Vec<Method>>)
    requires
        regs.len()==states.len()==faults.len()<=heaps.len(),
        ready(current@,heaps@),
        forall |j:int| 0<=j<regs.len() ==> #[trigger] regs@[j]<current.len(),
    ensures
        out.is_some(),out.unwrap().len()==regs.len(),
        resolves(out.unwrap()@,regs@,current@,heaps@,states@,faults@),
{
    let ghost original=faults@;
    let mut ms=Vec::new();
    while ms.len()<regs.len()
        invariant
            ms.len()<=regs.len()==states.len()==faults.len()==original.len()<=heaps.len(),
            ready(current@,heaps@),
            forall |j:int| 0<=j<regs.len() ==> #[trigger] regs@[j]<current.len(),
            forall |j:int| ms.len()<=j<regs.len() ==> #[trigger] faults@[j]==original[j],
            resolves(ms@,regs@,current@,heaps@,states@,original),
        decreases regs.len()-ms.len(),
    {
        let i=ms.len();
        let reg=regs[regs.len()-1-i];
        assert(covers(heaps@[i as int]@,current@[reg as int]));
        let Value::Token(id)=current[reg] else { return None; };
        let value=heaps[i][id as usize];
        let target=lookup(&states[i],value);
        let fault=faults.get_mut(i)?.take();
        let ghost before=ms@;
        ms.push(Method{target,fault});
        assert(value==sample(regs@,current@,heaps@,i as int));
        assert forall |j:int| 0<=j<ms.len() implies (
            #[trigger] ms@[j].target==field_at(states@[j],sample(regs@,current@,heaps@,j),true)
            && ms@[j].fault==original[j]) by {
            if j<i {
                assert(before[j].target==ms@[j].target);
            }
        }
    }
    Some(ms)
}
}

verus! {
// Walk backwards from a close step to the most recent failed method.
// The failure's first successful callback determines the next argument.
spec fn current_error(initial:Value,faults:Seq<Option<Fault>>,d:usize,
                      exhausted:Value,n:nat) -> Value
    decreases n,
{
    if n==0 {initial}
    else if let Some(f)=faults[n-1] {handled(f,d,exhausted).handled}
    else {current_error(initial,faults,d,exhausted,(n-1) as nat)}
}

proof fn transferred(initial:Failure,ms:Seq<Method>,faults:Seq<Option<Fault>>,d:usize,
                     exhausted:Value,n:nat)
    requires
        n<=ms.len()==faults.len(),
        forall |j:int| 0<=j<ms.len() ==> #[trigger] ms[j].fault==faults[j],
    ensures
        super::super::latest(initial,plan(ms,d,exhausted,ms.len()),n).handled==
            current_error(initial.handled,faults,d,exhausted,n),
    decreases n,
{
    if n!=0 {
        at(ms,d,exhausted,n-1,ms.len());
        assert(ms[n-1].fault==faults[n-1]);
        if faults[n-1].is_none() {
            transferred(initial,ms,faults,d,exhausted,(n-1) as nat);
        }
    }
}

spec fn dispatch(events:Seq<(bool,Value)>,calls:Seq<super::super::Call>,regs:Seq<usize>,
                 current:Seq<Slot>,heaps:Seq<Vec<Value>>,states:Seq<Lua>,first:Value,
                 faults:Seq<Option<Fault>>,recovery:usize,exhausted:Value) -> bool {
    forall |j:int| 0<=j<states.len() ==> (
        #[trigger] calls[j].value==sample(regs,current,heaps,j)
        && calls[j].method==super::super::target(field_at(states[j],calls[j].value,true))
        && calls[j].error==current_error(first,faults,recovery,exhausted,j as nat)
        && events[j].1==calls[j].error
        && events[j+1].0==faults[j].is_some())
}

fn recover_tables(stack:&mut CloseStack,current:&[Slot],heaps:&[Vec<Value>],
                  handler:Value,initial:&Fault,states:&[Lua],faults:Vec<Option<Fault>>,
                  entry:usize,recovery:usize,thread:usize,finalizing:bool,
                  overflow:Value,exhausted:Value)
    -> (out:Option<(Vec<(bool,Value)>,Vec<super::super::Call>,Value)>)
    requires
        old(stack).registers.len()==old(stack).values.len()==states.len()==faults.len()<usize::MAX,
        states.len()<=heaps.len(),
        sorted(old(stack).registers@),ready(current@,heaps@),
        forall |j:int| 0<=j<old(stack).registers.len() ==>
            #[trigger] old(stack).registers@[j]<current.len(),
        initial.replies.len()>=capacity(entry as int),
        forall |j:int| 0<=j<states.len() && (#[trigger] faults@[j]).is_some() ==>
            faults@[j].unwrap().replies.len()>=capacity(recovery as int),
    ensures
        out.is_some(), final(stack).registers.len()==0, final(stack).values.len()==0,
        ({
            let first=handled(*initial,entry,exhausted).handled;
            let (events,calls,result)=out.unwrap();
            &&& events.len()==states.len()+1 && calls.len()==states.len()
            &&& events@.last().1==result && events@[0].0
            &&& result==current_error(first,faults@,recovery,exhausted,states@.len())
            &&& dispatch(events@,calls@,old(stack).registers@,current@,heaps@,states@,first,
                          faults@,recovery,exhausted)
        }),
{
    let ghost original=faults@;
    let ms=derive(&stack.registers,current,heaps,states,faults)?;
    assert forall |j:int| 0<=j<ms.len() implies #[trigger] ms@[j].fault==original[j] by {
        assert(ms@[j].target==field_at(states@[j],sample(old(stack).registers@,current@,heaps@,j),true));
    }
    let (events,calls,result)=recover_live(stack,current,heaps,handler,initial,&ms,entry,recovery,
                                           thread,finalizing,overflow,exhausted)?;
    let ghost start=handled(*initial,entry,exhausted);
    proof {
        if ms.len()>0 { at(ms@,recovery,exhausted,0,ms@.len()); }
        else { assert(plan(ms@,recovery,exhausted,0).len()==0); }
        assert(plan(ms@,recovery,exhausted,ms@.len()).len()==states.len());
        transferred(start,ms@,original,recovery,exhausted,states@.len());
    }
    assert forall |j:int| 0<=j<states.len() implies (
        #[trigger] calls@[j].value==sample(old(stack).registers@,current@,heaps@,j)
        && calls@[j].method==super::super::target(field_at(states@[j],calls@[j].value,true))
        && calls@[j].error==current_error(start.handled,original,recovery,exhausted,j as nat)
        && events@[j].1==calls@[j].error
        && events@[j+1].0==original[j].is_some()) by {
        assert(ms@[j].target==field_at(states@[j],sample(old(stack).registers@,current@,heaps@,j),true));
        transferred(start,ms@,original,recovery,exhausted,j as nat);
    }
    assert(dispatch(events@,calls@,old(stack).registers@,current@,heaps@,states@,start.handled,
                    original,recovery,exhausted));
    assert(result==current_error(start.handled,original,recovery,exhausted,states@.len()));
    assert(events.len()==states.len()+1 && calls.len()==states.len());
    assert(events@.last().1==result && events@[0].0);
    Some((events,calls,result))
}
}

#[path = "registration.rs"]
mod registration;
