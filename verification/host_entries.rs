//! The C host reserves negative handles for static trampoline addresses.
//! A closure's entry and its mutable upvalue cell are separate identities.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;
#[path = "loaded_name.rs"]
mod loaded_name;

verus! {
    // C's point2uint discards high bits before the remainder.
    fn label_row(address: u32) -> (i: usize)
        ensures i < 53, i == (address as int) % 53,
    {
        // START RUST
        (address as usize) % 53
        // END RUST
    }

    // Store a content token and an owner identity per weak handle.
    // Liveness is sampled independently at the next access.
    type LabelSlot=Option<(u64,u64)>;
    type LabelPair=(LabelSlot,LabelSlot);

    spec fn label_hit(slot:LabelSlot,alive:bool,key:u64) -> Option<u64> {
        match slot {
            Some((k,id)) if alive && k==key=>Some(id),
            _=>None,
        }
    }

    spec fn label_access(row:LabelPair,live:(bool,bool),key:u64,new_id:u64)
        -> (LabelPair,u64,bool)
    {
        match label_hit(row.0,live.0,key) {
            Some(id)=>(row,id,true),
            None=>match label_hit(row.1,live.1,key) {
                Some(id)=>(row,id,true),
                None=>((Some((key,new_id)),row.0),new_id,false),
            }
        }
    }

    fn pick_label(row:LabelPair,live:(bool,bool),key:u64,new_id:u64)
        -> (out:(LabelPair,u64,bool))
        ensures
            out==label_access(row,live,key,new_id),
            out.2 ==> out.0==row,
            !out.2 ==> out.1==new_id && out.0.1==row.0,
    {
        if let Some((k,id))=row.0 {
            if live.0 && k==key {return (row,id,true);}
        }
        if let Some((k,id))=row.1 {
            if live.1 && k==key {return (row,id,true);}
        }
        ((Some((key,new_id)),row.0),new_id,false)
    }

    fn cache_label(rows:&mut Vec<LabelPair>,address:u32,live:(bool,bool),key:u64,new_id:u64)
        -> (out:(u64,bool))
        requires old(rows).len()==53,
        ensures ({
            let i=(address as int)%53;
            let next=label_access(old(rows)@[i],live,key,new_id);
            &&& out==(next.1,next.2)
            &&& final(rows)@==old(rows)@.update(i,next.0)
            &&& out.1 ==> final(rows)@==old(rows)@
            &&& !out.1 ==> out.0==new_id && final(rows)@[i].1==old(rows)@[i].0
        }),
    {
        let i=label_row(address);
        let row=rows[i];
        let (next,id,hit)=pick_label(row,live,key,new_id);
        if hit {
            assert(rows@.update(i as int,row) =~= rows@);
        } else {
            rows.set(i,next);
        }
        (id,hit)
    }

    // Byte constants and debug names project to content tokens and the
    // low address bits of their retained allocation. A non-byte constant
    // projects to None. The optional long source precedes all debug names.
    type OwnerSlot=Option<(u64,u32)>;

    spec fn owner_prefix(slots:Seq<OwnerSlot>,skip:bool,key:u64,n:int) -> Option<u32>
        decreases n
    {
        if n<=0 || (skip && n==1) {None}
        else {
            let before=owner_prefix(slots,skip,key,n-1);
            if before.is_some() {before}
            else {
                match slots[n-1] {
                    Some((token,address)) if token==key=>Some(address),
                    _=>None,
                }
            }
        }
    }

    fn lookup_owner(slots:&[OwnerSlot],skip:bool,key:u64) -> (out:Option<u32>)
        ensures out==owner_prefix(slots@,skip,key,slots.len() as int),
    {
        let mut found=None;
        let mut i=0usize;
        while i<slots.len()
            invariant
                i<=slots.len(),
                found==owner_prefix(slots@,skip,key,i as int),
            decreases slots.len()-i,
        {
            if found.is_none() && (!skip || i!=0) {
                if let Some((token,address))=slots[i] {
                    if token==key {found=Some(address);}
                }
            }
            assert(found==owner_prefix(slots@,skip,key,i+1));
            i+=1;
        }
        found
    }

    fn publish_name(rows:&mut Vec<LabelPair>,constants:&[OwnerSlot],names:&[OwnerSlot],
                    field:bool,long_source:bool,key:u64,new_id:u64,live:(bool,bool))
        -> (out:(u64,bool))
        requires old(rows).len()==53,
        ensures ({
            let owner=if field {owner_prefix(constants@,false,key,constants.len() as int)}
                      else {owner_prefix(names@,long_source,key,names.len() as int)};
            match owner {
                None=>final(rows)@==old(rows)@ && out==(new_id,false),
                Some(address)=>{
                    let i=(address as int)%53;
                    let next=label_access(old(rows)@[i],live,key,new_id);
                    final(rows)@==old(rows)@.update(i,next.0) && out==(next.1,next.2)
                },
            }
        }),
    {
        let address=if field {lookup_owner(constants,false,key)}
                    else {lookup_owner(names,long_source,key)};
        match address {
            Some(a)=>cache_label(rows,a,live,key,new_id),
            None=>(new_id,false),
        }
    }

    proof fn repeat_name(row:LabelPair,live:(bool,bool),key:u64,id:u64,spare:u64)
        ensures ({
            let first=label_access(row,live,key,id);
            // A miss put the retained result in slot zero. A hit leaves
            // both owners and their sampled liveness unchanged.
            let after=if first.2 {live} else {(true,live.0)};
            label_access(first.0,after,key,spare)==(first.0,first.1,true)
        }),
    {}

    fn label_equal(bytes:&[u8],n:usize,slot:&[u8]) -> (out:bool)
        requires n<=bytes.len(),
        ensures out==(bytes@.take(n as int)==slot@),
    {
        if n!=slot.len() {return false;}
        let mut i=0usize;
        while i<n
            invariant
                i<=n<=bytes.len(),n==slot.len(),
                forall |j:int| 0<=j<i ==> #[trigger] bytes@[j]==slot@[j],
            decreases n-i
        {
            if bytes[i]!=slot[i] {
                assert(bytes@.take(n as int)[i as int]==bytes@[i as int]);
                return false;
            }
            i+=1;
        }
        assert(bytes@.take(n as int) =~= slot@);
        true
    }

    // A lookup only observes equality with this one visible prefix.
    // Encode it as one and every unequal slot as zero for this probe.
    spec fn slot_view(visible:Seq<u8>,bytes:Seq<u8>,id:Option<u64>) -> LabelSlot {
        match id {
            Some(owner)=>Some((if visible==bytes {1u64} else {0u64},owner)),
            None=>None,
        }
    }

    fn label_slot(bytes:&[u8],n:usize,slot:&[u8],id:Option<u64>) -> (out:LabelSlot)
        requires n<=bytes.len(),
        ensures out==slot_view(bytes@.take(n as int),slot@,id),
    {
        if let Some(owner)=id {
            Some((if label_equal(bytes,n,slot) {1u64} else {0u64},owner))
        } else {None}
    }

    fn probe_label(bytes:&[u8],direct:u64,new_id:u64,first:&[u8],second:&[u8],
                   ids:(Option<u64>,Option<u64>),live:(bool,bool))
        -> (out:(usize,Option<LabelPair>,u64,bool))
        ensures ({
            let n=out.0 as int;
            let prefix=bytes@.take(n);
            let row=(slot_view(prefix,first@,ids.0),slot_view(prefix,second@,ids.1));
            let next=label_access(row,live,1u64,new_id);
            &&& loaded_name::c_length(bytes@,n)
            &&& n<=40 ==> out.1.is_none() && !out.3
                && out.2==(if n==bytes.len() {direct} else {new_id})
            &&& n>40 ==> out.1==Some(next.0) && out.2==next.1 && out.3==next.2
        }),
    {
        let n=loaded_name::visible_len(bytes);
        if n<=40 {
            return (n,None,if n==bytes.len() {direct} else {new_id},false);
        }
        let a=label_slot(bytes,n,first,ids.0);
        let b=label_slot(bytes,n,second,ids.1);
        let (row,id,hit)=pick_label((a,b),live,1u64,new_id);
        (n,Some(row),id,hit)
    }

    // Two live owners share a row. Looking up the older one must
    // leave it in the eviction slot when a third distinct label arrives.
    proof fn label_eviction(a:u64,b:u64,c:u64,x:u64,y:u64,z:u64)
        requires a!=b,a!=c,b!=c,
        ensures ({
            let live=(true,true);
            let first=label_access((None,None),live,a,x);
            let second=label_access(first.0,live,b,y);
            let hit=label_access(second.0,live,a,z);
            let miss=label_access(hit.0,live,c,z);
            &&& hit==(second.0,x,true)
            &&& miss==((Some((c,z)),Some((b,y))),z,false)
            &&& !label_access(miss.0,live,a,x).2
            &&& label_access(miss.0,(false,true),b,x)==(miss.0,y,true)
            &&& !label_access(miss.0,(false,true),c,x).2
        }),
    {}

    fn short_span(source: &[u8]) -> (out: (usize, usize, bool))
        ensures ({
            let n=source.len();
            let (a,b,dots)=out;
            &&& a<=b<=n
            &&& b-a+(if dots {3int} else {0int})+(if a==0 {11int} else {0int})<=59
            &&& if n>0 && source@[0]==61 {
                a==1 && b==(if n<60 {n as int} else {60int}) && !dots
            } else if n>0 && source@[0]==64 {
                b==n && dots==(n>60) && a==(if dots {n-56} else {1int})
            } else {
                &&& a==0 && b<=45 && dots==(b<n || b==45)
                &&& b<n && b<45 ==> source@[b as int]==10
                &&& forall |j:int| 0<=j<b ==> #[trigger] source@[j]!=10
            }
        }),
    {
        // START RUST
        let n = source.len();
        if !source.is_empty() && source[0] == b'=' {
            return (1, n.min(60), false);
        }
        if !source.is_empty() && source[0] == b'@' {
            if n > 60 {
                return (n - 56, n, true);
            }
            return (1, n, false);
        }
        let mut end = 0;
        while end < n && end < 45 && source[end] != b'\n'
            invariant
                n==source.len(),end<=n,end<=45,
                forall |j:int| 0<=j<end ==> #[trigger] source@[j]!=10,
            decreases n-end,
        {
            end += 1;
        }
        (0, end, end < n || end == 45)
        // END RUST
    }

    fn object_reply(wire: i64, accepted: i64, ready: bool, empty: bool) -> (out: Option<bool>)
        ensures
            (out == Some(true)) == (ready && empty && accepted == wire && wire != 0),
            (out == Some(false)) == (ready && empty && accepted == 0),
            out.is_some() == (ready && empty && (accepted == 0 || accepted == wire)),
    {
        // START RUST
        if !ready || !empty || (accepted != 0 && accepted != wire) {
            None
        } else {
            Some(accepted != 0)
        }
        // END RUST
    }

    // Compose both replies for a well-formed C approval or refusal.
    fn resize_exchange(wire:i64, approved:bool, reserved:bool) -> (out:Option<i64>)
        requires wire>0,
        ensures
            out.is_some()==approved,
            approved ==> (out.unwrap()>0)==reserved,
            approved ==> (out.unwrap()==wire || out.unwrap()== -wire),
    {
        let echo=if approved {wire} else {0i64};
        if let Some(true)=object_reply(wire,echo,true,true) {
            Some(resize_token(wire,reserved))
        } else {None}
    }

    fn resize_token(wire: i64, committed: bool) -> (value: i64)
        requires wire > 0,
        ensures
            value == wire || value == -wire,
            (value > 0) == committed,
            (value < 0) == !committed,
            value != i64::MIN,
    {
        // START RUST
        if committed { wire } else { -wire }
        // END RUST
    }

    // A receiver with any different outstanding id rejects this reply.
    proof fn resize_pair(wire:i64,pending:i64,value:i64,ok:bool)
        requires wire>0,pending>0,value==wire || value== -wire,(value>0)==ok,
        ensures
            (value==pending || value== -pending)==(pending==wire),
            (value==pending)==(pending==wire && ok),
            (value== -pending)==(pending==wire && !ok),
    {}

    fn native_handle(index: usize) -> (out: Option<i64>)
        ensures
            out.is_some() == (index < 256),
            out.is_some() ==> -256 <= out.unwrap() < 0,
            out.is_some() ==> -(out.unwrap() + 1) == index,
    {
        // START RUST
        if index < 256 {
            Some(-(index as i64 + 1))
        } else {
            None
        }
        // END RUST
    }

    // The Rust dispatcher uses !handle. C pointer_index uses -(handle+1).
    proof fn decode(handle: i64, callback: i64)
        requires -256 <= handle < 0, callback > 0,
        ensures
            handle != callback,
            0 <= !handle < 256,
            !handle == -(handle + 1),
    {
        assert(!handle == -(handle + 1)) by(bit_vector)
            requires -256 <= handle < 0;
    }

    // A cell is identified by its fresh function index. No sequence index
    // is reused during this history. A rebuilt alias owns a new cell.
    struct Capture {
        entry: i64,
        target: usize,
    }

    spec fn install(previous: Seq<Capture>, addresses: Seq<i64>, package: usize)
        -> Seq<Capture>
    {
        previous + Seq::new(addresses.len(), |i:int| Capture { entry: addresses[i], target: package })
    }

    proof fn reopen(previous: Seq<Capture>, addresses: Seq<i64>, a:usize, b:usize, offset:int)
        requires addresses.len()==5, 0<=offset<addresses.len(),
        ensures ({
            let new=install(install(previous,addresses,a),addresses,b);
            let first=previous.len()+offset;
            let second=first+5;
            &&& first!=second
            &&& new[first].entry==addresses[offset]
            &&& new[second].entry==addresses[offset]
            &&& new[first].target==a
            &&& new[second].target==b
            &&& forall |i:int| 0<=i<previous.len() ==> #[trigger] new[i]==previous[i]
        }),
    {
        let first=install(previous,addresses,a);
        let second=install(first,addresses,b);
        assert(first[previous.len()+offset]==second[previous.len()+offset]);
        assert forall |i:int| 0<=i<previous.len() implies #[trigger] second[i]==previous[i] by {
            assert(first[i]==previous[i]);
        }
    }

    spec fn redirect(cells: Seq<Capture>, index:int, target:usize) -> Seq<Capture>
        recommends 0<=index<cells.len(),
    {
        cells.update(index, Capture {entry:cells[index].entry, target})
    }

    proof fn clone_then_redirect(cells: Seq<Capture>, i:int, target:usize)
        requires 0<=i<cells.len(),
        ensures ({
            let last=cells.len() as int;
            let after=redirect(cells.push(cells[i]),i,target);
            &&& after.len()==cells.len()+1
            &&& after[i].entry==cells[i].entry
            &&& after[last].entry==cells[i].entry
            &&& after[i].target==target
            &&& after[last].target==cells[i].target
            &&& forall |j:int| 0<=j<cells.len() && i!=j ==> #[trigger] after[j]==cells[j]
        }),
    {
        let cloned=cells.push(cells[i]);
        let after=redirect(cloned,i,target);
        assert forall |j:int| 0<=j<cells.len() && i!=j implies #[trigger] after[j]==cells[j] by {
            assert(cloned[j]==cells[j]);
        }
    }

    // Project the live cell table after the registry and cache lookups.
    // A truthy cache hit bypasses the package table completely.
    spec fn search_table(after: Seq<Capture>, caller:int, hit:bool) -> Option<usize>
        recommends 0<=caller<after.len(),
    {
        if hit {None} else {Some(after[caller].target)}
    }

    spec fn captured(cells: Seq<Capture>, package:usize) -> bool {
        exists |j:int| 0<=j<cells.len() && (#[trigger] cells[j]).target==package
    }

    // The cache metamethod can update the active cell or another one.
    // A clone with the same C entry still owns a distinct cell.
    proof fn cache_update(cells:Seq<Capture>, caller:int, changed:int,
                          target:usize, hit:bool)
        requires 0<=caller<cells.len(), 0<=changed<cells.len(),
        ensures ({
            let after=redirect(cells,changed,target);
            let selected=search_table(after,caller,hit);
            &&& selected.is_none()==hit
            &&& !hit ==> selected==Some(if caller==changed {target} else {cells[caller].target})
            &&& !hit ==> captured(after,selected.unwrap())
            &&& after[caller].entry==cells[caller].entry
        }),
    {
        let after=redirect(cells,changed,target);
        if !hit {
            let package=search_table(after,caller,hit).unwrap();
            assert(after[caller].target==package);
            assert(captured(after,package));
        }
    }

    // If the replaced value was unique, no capture keeps the old package
    // alive. Other roots and the timing of a collection are separate.
    proof fn last_capture(cells:Seq<Capture>, caller:int,target:usize)
        requires
            0<=caller<cells.len(), cells[caller].target!=target,
            forall |j:int| 0<=j<cells.len() && j!=caller ==>
                (#[trigger] cells[j]).target!=cells[caller].target,
        ensures
            !captured(redirect(cells,caller,target),cells[caller].target),
    {
        let after=redirect(cells,caller,target);
        assert forall |j:int| 0<=j<after.len() implies
            (#[trigger] after[j]).target!=cells[caller].target by {
            if j!=caller {assert(after[j]==cells[j]);}
        }
    }

    // A line iterator reads from the entry target. EOF cleanup instead
    // uses the current owner and auto-close flag after a stdio callback.
    spec fn cleanup(cells:Seq<Capture>, i:int, auto:bool, eof:bool) -> Option<usize>
        recommends 0<=i<cells.len(),
    {
        if auto && eof {Some(cells[i].target)} else {None}
    }

    proof fn iterator_update(cells:Seq<Capture>, i:int, target:usize,
                             auto:bool, eof:bool)
        requires 0<=i<cells.len(),
        ensures ({
            let closed=cleanup(redirect(cells,i,target),i,auto,eof);
            &&& closed.is_some()==(auto && eof)
            &&& closed.is_some() ==> closed.unwrap()==target
            &&& cells[i].target!=target ==> closed!=Some(cells[i].target)
        }),
    {}

    fn search_thread(thread: usize) -> (out: Option<i64>)
        ensures
            out.is_some() == (thread <= i64::MAX),
            out.is_some() ==> 0 <= out.unwrap() == thread,
            out.is_some() ==> out.unwrap() as usize == thread,
    {
        // START RUST
        if thread as u64 > i64::MAX as u64 {
            None
        } else {
            Some(thread as i64)
        }
        // END RUST
    }

    // Values are opaque tokens. A searcher sees four slots. The loader
    // also sees a copy of its second argument in slot five. A debug write
    // targets one-based live cells, never the captured lookup key.
    struct Request {
        key: usize,
        slots: Seq<usize>,
    }

    spec fn write(frame: Request, slot: int, value: usize) -> Request {
        if 1 <= slot <= frame.slots.len() {
            Request { key: frame.key, slots: frame.slots.update(slot-1,value) }
        } else {
            frame
        }
    }

    spec fn after(writes: Seq<(int,usize)>, frame: Request) -> Request
        decreases writes.len()
    {
        if writes.len()==0 { frame } else {
            let pair=writes.last();
            write(after(writes.drop_last(),frame),pair.0,pair.1)
        }
    }

    spec fn select(writes: Seq<(int,usize)>, slot:int, entry:usize) -> usize
        decreases writes.len()
    {
        if writes.len()==0 { entry }
        else if writes.last().0==slot { writes.last().1 }
        else { select(writes.drop_last(),slot,entry) }
    }

    proof fn edits(writes: Seq<(int,usize)>, frame: Request, i:int)
        requires 0 <= i < frame.slots.len(),
        ensures ({
            let result=after(writes,frame);
            &&& result.key==frame.key
            &&& result.slots.len()==frame.slots.len()
            &&& result.slots[i]==select(writes,i+1,frame.slots[i])
        }),
        decreases writes.len(),
    {
        if writes.len()>0 {
            edits(writes.drop_last(),frame,i);
        }
    }

    proof fn loader(frame:Request, search:Seq<(int,usize)>, data:usize,
                    calls:Seq<(int,usize)>)
        requires frame.slots.len()==4,
        ensures ({
            let found=after(search,frame);
            let entry=Request{key:found.key,slots:found.slots.push(data)};
            let exit=after(calls,entry);
            &&& found.slots[2]==select(search,3,frame.slots[2])
            &&& entry.slots[0]==select(search,1,frame.slots[0])
            &&& entry.slots[4]==data
            &&& exit.slots.len()==5
            &&& exit.key==frame.key
            &&& exit.slots[1]==select(calls,2,select(search,2,frame.slots[1]))
            &&& exit.slots[4]==select(calls,5,data)
        }),
    {
        edits(search,frame,0);
        edits(search,frame,1);
        edits(search,frame,2);
        let found=after(search,frame);
        let entry=Request{key:found.key,slots:found.slots.push(data)};
        edits(calls,entry,1);
        edits(calls,entry,4);
    }

    // An arbitrary sequence of writes to an inner activation followed
    // by its pop leaves every suspended activation intact.
    proof fn nested_search(outer:Seq<Request>, inner:Request, changes:Seq<(int,usize)>)
        ensures ({
            let active=outer.push(inner);
            let done=active.update(outer.len() as int,after(changes,active.last()));
            done.drop_last()==outer
        }),
    {
        let done=outer.push(inner).update(outer.len() as int,after(changes,inner));
        assert(done.drop_last() =~= outer);
    }
}
