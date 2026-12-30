//! Lua stack levels count from the newest frame. The host stores
//! one-based tokens from the opposite end so nested calls preserve them.
use vstd::prelude::*;

pub(crate) mod lookup {
use super::*;
verus! {
    pub(super) fn frame_index(depth: usize, level: i64) -> (out: Option<usize>)
        ensures
            out.is_some() == (0<=level<depth),
            match out {
                Some(i)=>i<depth && i+level+1==depth,
                None=>true,
            },
    {
        // START RUST
        if level < 0 || level as u64 >= depth as u64 {
            None
        } else {
            Some(depth - 1 - level as usize)
        }
        // END RUST
    }

    fn frame_level(depth: usize, token: usize) -> (out: Option<usize>)
        ensures
            out.is_some() == (0<token<=depth),
            match out {
                Some(n)=>n<depth && token+n==depth,
                None=>true,
            },
    {
        // START RUST
        if token == 0 || token > depth {
            None
        } else {
            Some(depth - token)
        }
        // END RUST
    }

    fn exposed_local(top: usize, ordinal: i64) -> (out: Option<usize>)
        ensures
            out.is_some() == (0<ordinal<=top),
            match out {
                Some(i)=>i<top && i+1==ordinal,
                None=>true,
            },
    {
        // START RUST
        if ordinal <= 0 || ordinal as u64 > top as u64 {
            None
        } else {
            Some(ordinal as usize - 1)
        }
        // END RUST
    }

    // Representation identities include nil. Reads copy the selected
    // slot; a successful write pops its replacement even when the
    // selected slot was the replacement itself.
    fn access_exposed(slots:&mut Vec<u64>,ordinal:i64,write:bool) -> (ok:bool)
        requires !write ==> old(slots).len()<usize::MAX,
        ensures ({
            let before=old(slots)@;
            let after=final(slots)@;
            &&& ok==(0<ordinal<=before.len())
            &&& !ok ==> after==before
            &&& ok && !write ==> after==before.push(before[ordinal-1])
            &&& ok && write ==> after.len()+1==before.len()
            &&& ok && write ==> forall |j:int| 0<=j<after.len() ==>
                (#[trigger] after[j])==if j+1==ordinal {before.last()} else {before[j]}
        }),
    {
        let Some(index)=exposed_local(slots.len(),ordinal) else {return false;};
        if write {
            let replacement=slots.pop().unwrap();
            if index<slots.len() {
                slots.set(index,replacement);
            }
        } else {
            let value=slots[index];
            slots.push(value);
        }
        true
    }

    // The client supplies a frame token rather than a function.
    // None stops at token rejection or before delegating to debug_local.
    pub(crate) fn exposed_request(depth:usize,token:usize,current:bool,visible:bool,
                       failed_lua:bool,hook:bool,ordinal:i64,write:bool,
                       slots:&mut Vec<u64>) -> (reply:Option<bool>)
        requires !write ==> old(slots).len()<usize::MAX,
        ensures ({
            let before=old(slots)@;
            let after=final(slots)@;
            let exposed=current || visible || (failed_lua && ordinal>0);
            let direct=token>0 && token==depth && exposed && !hook;
            &&& reply.is_some()==direct
            &&& (reply==Some(true))==(direct && 0<ordinal<=before.len())
            &&& reply!=Some(true) ==> after==before
            &&& reply==Some(true) && !write ==> after==before.push(before[ordinal-1])
            &&& reply==Some(true) && write ==> after.len()+1==before.len()
            &&& reply==Some(true) && write ==> forall |j:int| 0<=j<after.len() ==>
                (#[trigger] after[j])==if j+1==ordinal {before.last()} else {before[j]}
        }),
    {
        let Some(level)=frame_level(depth,token) else { return None; };
        let failed=level==0 && ordinal>0 && failed_lua;
        if (current || visible || failed) && level==0 && !hook {
            Some(access_exposed(slots,ordinal,write))
        } else {
            None
        }
    }

    // The same activation can be inspected from a deeper callback.
    fn rebound(depth:usize,level:i64,now:usize) -> (out:Option<usize>)
        requires 0<=level<depth, now<=i32::MAX,
        ensures
            out.is_some() == (depth-level<=now),
            match out {
                Some(i)=>i+level+1==depth,
                None=>true,
            },
    {
        let i=frame_index(depth,level).unwrap();
        let token=i+1;
        match frame_level(now,token) {
            Some(n)=>frame_index(now,n as i64),
            None=>None,
        }
    }
}
}

verus! {
    enum TraceRow {
        Gap(usize),
        Host,
        Failed(usize),
        Live(usize),
    }

    // host? ++ live[..start] ++ reverse(failed) ++ live[start..]
    // is the bottom-up sequence before the caller drops leading levels.
    spec fn denotes(row:TraceRow,index:int,host:usize,start:usize,failed:usize) -> bool {
        match row {
            TraceRow::Host=>index<host,
            TraceRow::Failed(i)=>i<failed && index+i+1==host+start+failed,
            TraceRow::Live(i)=>index==host+i+(if i<start {0int} else {failed as int}),
            TraceRow::Gap(_)=>false,
        }
    }

    fn trace_row(count: usize, n: usize, host: usize, start: usize, failed: usize) -> (out: TraceRow)
        requires n<count, start+failed<=usize::MAX,
        ensures
            match out {
                TraceRow::Gap(skip)=> count>22 && n==10 && skip>0
                    && n+1+skip==count-11,
                _=> !(count>22 && n==10) && denotes(out,count-1-n,host,start,failed),
            },
    {
        // START RUST
        if count > 22 && n == 10 {
            return TraceRow::Gap(count - 22);
        }
        let index = count - 1 - n;
        if index < host {
            return TraceRow::Host;
        }
        let i = index - host;
        if i < start {
            TraceRow::Live(i)
        } else if i < start + failed {
            TraceRow::Failed(start + failed - i - 1)
        } else {
            TraceRow::Live(i - failed)
        }
        // END RUST
    }

    // For every iteration, the result is an in-range row or precisely
    // the C skip marker. The next iteration stays in range and advances.
    proof fn projection(row:TraceRow,host:usize,start:usize,failed:usize,live:usize,
                        level:usize,n:usize,count:usize)
        requires
            host<=1, start<=live, host+failed+live<=usize::MAX,
            count+level==host+failed+live, n<count,
            match row {
                TraceRow::Gap(skip)=> count>22 && n==10 && skip>0
                    && n+1+skip==count-11,
                _=> !(count>22 && n==10) && denotes(row,count-1-n,host,start,failed),
            },
            count<=22 || n<=10 || n>=count-11,
        ensures ({
            let next=n+1+match row { TraceRow::Gap(skip)=>skip as int,_=>0int };
            &&& n<next<=count
            &&& count<=22 || next<=10 || next>=count-11
            &&& match row {
                TraceRow::Host=>host==1 && n+1==count,
                TraceRow::Failed(i)=>i<failed,
                TraceRow::Live(i)=>i<live,
                TraceRow::Gap(skip)=>skip==count-22 && next==count-11,
            }
        }),
    {
        match row {
            TraceRow::Live(_) | TraceRow::Failed(_) | TraceRow::Host=>{},
            TraceRow::Gap(_)=>{},
        }
    }
    spec fn row_at(r:TraceRow,j:int,count:usize,host:usize,start:usize,failed:usize) -> bool {
        if count>22 && j==10 {
            r==TraceRow::Gap((count-22) as usize)
        } else {
            let n=if count>22 && j>10 {j+count-22} else {j};
            denotes(r,count-1-n,host,start,failed)
        }
    }

    // Project each emitted line to its originating frame. The renderer
    // writes bytes instead of allocating this proof-only list.
    fn project(host:usize,live:usize,start:usize,failed:usize,level:usize) -> (out:Vec<TraceRow>)
        requires host<=1, start<=live, host+failed+live<=usize::MAX,
        ensures ({
            let count=if level>=host+failed+live {0int} else {host+failed+live-level};
            &&& out.len()==if count>22 {22int} else {count}
            &&& forall |j:int| 0<=j<out.len() ==>
                row_at(#[trigger] out@[j],j,count as usize,host,start,failed)
        }),
    {
        let count=(host+failed+live).saturating_sub(level);
        let mut out=Vec::<TraceRow>::new();
        let mut n=0usize;
        while n<count
            invariant
                host<=1, start<=live, host+failed+live<=usize::MAX,
                count==if level>=host+failed+live {0int} else {host+failed+live-level},
                n<=count, count<=22 || n<=10 || n>=count-11,
                out.len()==if count>22 && n>10 {n+22-count} else {n as int},
                forall |j:int| 0<=j<out.len() ==>
                    row_at(#[trigger] out@[j],j,count,host,start,failed),
            decreases count-n,
        {
            let row=trace_row(count,n,host,start,failed);
            proof { projection(row,host,start,failed,live,level,n,count); }
            let ghost j=out.len() as int;
            if let TraceRow::Gap(skip)=row {
                n+=skip;
            }
            assert(row_at(row,j,count,host,start,failed));
            out.push(row);
            n+=1;
        }
        out
    }
}

// Independent register cells. Tags denote representation identities,
// which distinguish signed zero and externally owned byte strings.
mod hook_slots {
use super::*;
verus! {
    spec fn chosen(old_value:u64, local:u64, stack:u64) -> u64 {
        if stack!=old_value {stack} else {local}
    }

    // A child callback may use setlocal while a host request is active.
    // An actual API overwrite wins. A second sync has no further effect.
    proof fn priority(before:u64,local:u64,stack:u64)
        ensures
            stack!=before ==> chosen(before,local,stack)==stack,
            stack==before ==> chosen(before,local,stack)==local,
            ({
                let x=chosen(before,local,stack);
                chosen(x,x,x)==x
            }),
    {}

    fn sync(before:&mut Vec<u64>,local:&mut Vec<u64>,stack:&mut Vec<u64>)
        requires old(before).len()==old(local).len(),
        ensures
            final(before).len()==old(before).len(),
            final(local).len()==old(local).len(),
            final(stack).len()==old(stack).len(),
            forall |j:int| 0<=j<old(local).len() && j<old(stack).len() ==> {
                let x=chosen(old(before)@[j],old(local)@[j],old(stack)@[j]);
                &&& #[trigger] final(local)@[j]==x
                &&& final(stack)@[j]==x
                &&& final(before)@[j]==x
            },
            forall |j:int| old(stack).len()<=j<old(local).len() ==> (
                #[trigger] final(local)@[j]==old(local)@[j] &&
                final(before)@[j]==old(before)@[j]),
            forall |j:int| old(local).len()<=j<old(stack).len() ==>
                #[trigger] final(stack)@[j]==old(stack)@[j],
    {
        let mut i=0usize;
        while i<local.len() && i<stack.len()
            invariant
                i<=local.len()==before.len(),
                i<=stack.len(),
                local.len()==old(local).len(),
                before.len()==old(before).len(),
                stack.len()==old(stack).len(),
                forall |j:int| 0<=j<before.len() ==> #[trigger] before@[j]==
                    if j<i {chosen(old(before)@[j],old(local)@[j],old(stack)@[j])}
                    else {old(before)@[j]},
                forall |j:int| 0<=j<local.len() ==> #[trigger] local@[j]==
                    if j<i {chosen(old(before)@[j],old(local)@[j],old(stack)@[j])}
                    else {old(local)@[j]},
                forall |j:int| 0<=j<stack.len() ==> #[trigger] stack@[j]==
                    if j<i {chosen(old(before)@[j],old(local)@[j],old(stack)@[j])}
                    else {old(stack)@[j]},
            decreases local.len()-i,
        {
            assert(local@[i as int]==old(local)@[i as int]);
            assert(before@[i as int]==old(before)@[i as int]);
            assert(stack@[i as int]==old(stack)@[i as int]);
            if before[i]!=stack[i] {
                local.set(i,stack[i]);
                before.set(i,stack[i]);
            } else if before[i]!=local[i] {
                stack.set(i,local[i]);
                before.set(i,local[i]);
            }
            i+=1;
        }
    }
}
}

// BEGIN HookSlots
// pub(in super::super) fn unchanged(left: &Value, right: &Value) -> bool {
//     match (left, right) {
//         (Float(a), Float(b)) => a.to_bits() == b.to_bits(),
//         (Bytes(a), Bytes(b)) => Rc::ptr_eq(a, b),
//         _ => left == right,
//     }
// }
//
// pub(super) struct HookSlots(Vec<(super::super::Slot, Value)>);
//
// impl HookSlots {
//     pub(super) fn capture(vm: &Lua, stack: &ApiStack) -> Option<Self> {
//         // Call and return hooks can edit transfers through the API
//         // stack too. Only the separate yield operation needs permission.
//         if stack.status != "HOOK" {
//             return None;
//         }
//         let frame = vm.debug_state.locals.last()?;
//         let slots = frame
//             .bindings
//             .iter()
//             .map(|(_, slot)| (slot.clone(), slot.borrow().clone()));
//         Some(Self(slots.collect()))
//     }
//
//     pub(super) fn sync(&mut self, stack: &mut ApiStack) {
//         for ((slot, before), value) in self.0.iter_mut().zip(&mut stack.values) {
//             if !unchanged(before, value) {
//                 slot.replace(value.clone());
//                 *before = value.clone();
//             } else if !unchanged(before, &slot.borrow()) {
//                 *value = slot.borrow().clone();
//                 *before = value.clone();
//             }
//         }
//     }
// }
// END HookSlots
