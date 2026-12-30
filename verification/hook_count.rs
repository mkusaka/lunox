//! Count hook countdown, including instructions executed by the callback.
use vstd::prelude::*;

verus! {
    fn count_event(remaining: &mut u32, period: u32, busy: bool) -> (fire: bool)
        ensures
            fire == (*old(remaining)==1 && !busy),
            *final(remaining) == (if *old(remaining)==0 { 0int }
                else if *old(remaining)==1 { period as int }
                else { *old(remaining)-1 }),
    {
        // START RUST
        if *remaining == 0 {
            return false;
        }
        *remaining -= 1;
        if *remaining != 0 {
            return false;
        }
        *remaining = period;
        !busy
        // END RUST
    }

    // Mask and period stay fixed during this segment. A callback can
    // install a new period, starting a new segment at the next instruction.
    fn segment(period:u32,busy:&[bool]) -> (out:(u32,Vec<bool>))
        ensures
            out.1@.len()==busy.len(),
            period==0 ==> out.0==0,
            period>0 ==> out.0==period-(busy.len() as int % period as int),
            forall |j:int| 0<=j<busy.len() ==> (#[trigger] out.1@[j] ==
                (period>0 && !busy@[j] && (j+1)%(period as int)==0)),
    {
        let mut remaining=period;
        let mut events=Vec::new();
        let mut i=0usize;
        while i<busy.len()
            invariant
                i<=busy.len(),events@.len()==i,
                period==0 ==> remaining==0,
                period>0 ==> remaining==period-(i as int % period as int),
                forall |j:int| 0<=j<i ==> (#[trigger] events@[j] ==
                    (period>0 && !busy@[j] && (j+1)%(period as int)==0)),
            decreases busy.len()-i,
        {
            let fire=count_event(&mut remaining,period,busy[i]);
            if period>0 {
                proof {
                    let p=period as int;
                    let j=i as int;
                    vstd::arithmetic::div_mod::lemma_add_mod_noop(j,1,p);
                    if p==1 { assert((j+1)%p==0); } else {
                        vstd::arithmetic::div_mod::lemma_small_mod(1,p as nat);
                        assert(1int%p==1);
                        assert((j+1)%p==(j%p+1)%p);
                        if j%p==p-1 { assert(p%p==0); }
                        else { vstd::arithmetic::div_mod::lemma_small_mod((j%p+1) as nat,p as nat); }
                    }
                    assert((j+1)%p==(if j%p==p-1 {0int} else {j%p+1}));
                }
            }
            events.push(fire);
            i+=1;
        }
        (remaining,events)
    }
}

verus! {
    spec fn has(s:Seq<u8>,i:int,b:u8) -> bool
        decreases s.len()-i,
    {
        0<=i<s.len() && s[i]!=0 && (s[i]==b || has(s,i+1,b))
    }

    fn hook_flags(mask: &[u8]) -> (flags: u8)
        ensures
            flags <= 7,
            flags == has(mask@,0,b'c') as int + 2*(has(mask@,0,b'r') as int)
                + 4*(has(mask@,0,b'l') as int),
    {
        // START RUST
        let mut call = false;
        let mut ret = false;
        let mut line = false;
        let mut i = 0usize;
        while i < mask.len() && mask[i] != 0
            invariant
                i<=mask.len(),
                (call || has(mask@,i as int,b'c'))==has(mask@,0,b'c'),
                (ret || has(mask@,i as int,b'r'))==has(mask@,0,b'r'),
                (line || has(mask@,i as int,b'l'))==has(mask@,0,b'l'),
            decreases mask.len()-i,
        {
            match mask[i] {
                b'c' => call = true,
                b'r' => ret = true,
                b'l' => line = true,
                _ => {}
            }
            i += 1;
        }
        (call as u8) + 2 * (ret as u8) + 4 * (line as u8)
        // END RUST
    }
}

verus! {
    struct DebugState {
        hook_token:i64,
        hook_mask:u8,
        hook_count:i32,
        mask:Vec<u8>,
        count:u32,
        remaining:u32,
        hook_enabled:bool,
    }

    spec fn letters(m:u8) -> Seq<u8> {
        let a=if m&1u8 !=0 {seq![b'c']} else {Seq::empty()};
        let b=if m&2u8 !=0 {a.push(b'r')} else {a};
        if m&4u8 !=0 {b.push(b'l')} else {b}
    }

impl DebugState {
    fn set_host_hook(&mut self, token: i64, mask: u8, count: i32) -> (out: ())
        ensures
            final(self).hook_token==token, final(self).hook_mask==mask,
            final(self).hook_count==count, final(self).mask@==letters(mask),
            final(self).hook_enabled==(mask!=0),
            final(self).remaining==final(self).count,
            final(self).count==if mask&8u8!=0 && count>0 {count as int} else {0int},
    {
        // START RUST
        // C disables a hook before narrowing the mask to a byte. The
        // retained pointer may thus be non-null with no enabled events.
        self.hook_token = token;
        self.hook_mask = mask;
        self.hook_count = count;
        self.mask.clear();
        if mask & 1 != 0 {
            self.mask.push(b'c');
        }
        if mask & 2 != 0 {
            self.mask.push(b'r');
        }
        if mask & 4 != 0 {
            self.mask.push(b'l');
        }
        self.count = if mask & 8 != 0 {
            count.max(0) as u32
        } else {
            0
        };
        self.remaining = self.count;
        self.hook_enabled = mask != 0;
        // END RUST
    }
}
}

verus! {
    fn hook_top(live: usize, registers: usize, args: usize, fixed: bool) -> (top: usize)
        ensures
            top >= live, top >= registers, fixed ==> top >= args,
            top == live || top == registers || (fixed && top == args),
    {
        // START RUST
        let protected = if fixed && args > registers {
            args
        } else {
            registers
        };
        live.max(protected)
        // END RUST
    }

    // After arbitrary hook edits, a transfer can read only actual values,
    // never protected spare registers or the hook-table temporary. The
    // caller's suffix (including varargs) keeps its original identities.
    fn writeback(values:&mut Vec<usize>,edited:&Vec<usize>,base:usize,
                 count:usize,registers:usize,fixed:bool)
        requires
            count<=old(values).len(),
            base+count<=usize::MAX,
            base+count<edited.len(),
            registers<edited.len(),
            fixed ==> old(values).len()<edited.len(),
        ensures
            final(values).len()==old(values).len(),
            forall |i:int| 0<=i<final(values).len() ==> #[trigger] final(values)@[i]==
                if i<count {edited@[base+i]} else {old(values)@[i]},
    {
        let top=hook_top(base+count,registers,values.len(),fixed);
        assert(top<edited.len());
        let mut i=0usize;
        while i<count
            invariant
                i<=count<=values.len(),values.len()==old(values).len(),
                base+count<=top<edited.len(),
                forall |j:int| 0<=j<values.len() ==> #[trigger] values@[j]==
                    if j<i {edited@[base+j]} else {old(values)@[j]},
            decreases count-i,
        {
            assert(base+i<top);
            values.set(i,edited[base+i]);
            i+=1;
        }
    }
}

verus! {
    // A source hook lazily creates spare cells only on the first miss.
    // The caller appends the saved registry table after that padding.
    fn hook_gap(registers: u8, live: usize) -> (gap: usize)
        ensures
            gap <= u8::MAX, gap<usize::MAX,
            live+gap==if registers>live { registers as int } else { live as int },
    {
        // START RUST
        usize::from(registers).saturating_sub(live)
        // END RUST
    }

    fn hook_cell(stack: usize, level: usize, depth: usize, live: usize, index: usize) -> (cell: Option<usize>)
        ensures
            cell.is_some() == (level+depth==stack && live<=index),
            match cell {
                Some(i) => live+i==index,
                None => true,
            },
    {
        // START RUST
        if stack.checked_sub(level) == Some(depth) {
            index.checked_sub(live)
        } else {
            None
        }
        // END RUST
    }

    // Additional calls move the relative level only. A different
    // activation, even with the same slot number, is never selected.
    proof fn nested(stack:nat,level:nat,depth:nat,extra:nat,other:nat)
        requires level+depth==stack, other!=level+extra,
        ensures (level+extra)+depth==stack+extra, other+depth!=stack+extra,
    {}
}

verus! {
    // A separate negative-index edit can affect the variable suffix
    // only. This is independent of spare registers and the registry table.
    fn extra_writeback(values:&mut Vec<usize>,count:usize,extra:&Vec<usize>)
        requires count+extra.len()==old(values).len(),
        ensures
            final(values).len()==old(values).len(),
            forall |j:int| 0<=j<final(values).len() ==> #[trigger] final(values)@[j]==
                if j<count {old(values)@[j]} else {extra@[j-count]},
    {
        let mut i=0usize;
        while i<extra.len()
            invariant
                i<=extra.len(), count+extra.len()==values.len()==old(values).len(),
                forall |j:int| 0<=j<values.len() ==> #[trigger] values@[j]==
                    if count<=j<count+i {extra@[j-count]} else {old(values)@[j]},
            decreases extra.len()-i,
        {
            values.set(count+i,extra[i]);
            i+=1;
        }
    }
}

verus! {
    // Names and values are opaque identities. Some(nil) is a real write.
    type Value = u64;
    type Values = Vec<Value>;

    fn edit_local(name: Value, slot: &mut Value, replacement: Option<Value>) -> (out: Values)
        ensures
            match replacement {
                Some(v) => *final(slot)==v && out@==seq![name],
                None => *final(slot)==*old(slot) && out@==seq![name,*old(slot)],
            },
    {
        // START RUST
        if let Some(v) = replacement {
            *slot = v;
            vec![name]
        } else {
            vec![name, slot.clone()]
        }
        // END RUST
    }

    // The selected frame after C int narrowing. Each address is a cell
    // identity, so a captured binding and its aliases observe one write.
    struct Window {
        stack:usize, level:usize, depth:usize,
        live:Vec<(usize,Value)>, extra:Vec<usize>, suffix:Vec<usize>,
        vararg:Value, temporary:Value,
    }

    spec fn address(w:&Window,n:i64) -> Option<(usize,Value)> {
        let i=n-1;
        let j=i-w.live.len();
        if 1<=-n<=w.extra.len() {Some((w.extra@[-n-1],w.vararg))}
        else if 0<=i<w.live.len() {Some(w.live@[i])}
        else if w.level+w.depth==w.stack && 0<=j<w.suffix.len() {
            Some((w.suffix@[j],w.temporary))
        } else {None}
    }

    fn locate(w:&Window,n:i64) -> (at:Option<(usize,Value)>)
        requires i32::MIN<=n<=i32::MAX,
        ensures at==address(w,n),
    {
        if n<0 {
            let i=(-n-1) as usize;
            if i<w.extra.len() {return Some((w.extra[i],w.vararg));}
        } else if n>0 {
            let i=(n-1) as usize;
            if i<w.live.len() {return Some(w.live[i]);}
            if let Some(j)=hook_cell(w.stack,w.level,w.depth,w.live.len(),i) {
                if j<w.suffix.len() {return Some((w.suffix[j],w.temporary));}
            }
        }
        None
    }

    // The outer None projects the absent-local result, distinct from a
    // successful lookup of a slot containing the Lua nil value.
    fn access(w:&Window,n:i64,heap:&mut [Value],replacement:Option<Value>)
        -> (out:Option<Values>)
        requires
            i32::MIN<=n<=i32::MAX,
            forall |i:usize,label:Value| address(w,n)==Some((i,label)) ==> i<old(heap).len(),
        ensures
            final(heap).len()==old(heap).len(),
            match address(w,n) {
                None => out.is_none() && final(heap)@==old(heap)@,
                Some((i,label)) => out.is_some() && match replacement {
                    None => out.unwrap()@==seq![label,old(heap)@[i as int]] &&
                            final(heap)@==old(heap)@,
                    Some(v) => out.unwrap()@==seq![label] &&
                               final(heap)@==old(heap)@.update(i as int,v),
                },
            },
    {
        match locate(w,n) {
            None => None,
            Some((i,label)) => {
                assert(i<heap.len());
                let mut slot=heap[i];
                let result=edit_local(label,&mut slot,replacement);
                heap[i]=slot;
                if replacement.is_none() {
                    assert(heap@ =~= old(heap)@);
                }
                Some(result)
            },
        }
    }
}

// A mutable vararg table may be edited or replaced by its call hook.
// Both executors must consume that same identity, at most once.
mod named_hook {
use vstd::prelude::*;
verus! {
    type Value=u64;

    fn take_named(pending: &mut Option<(usize, Value)>, depth: usize) -> (out: Option<Value>)
        ensures
            match *old(pending) {
                Some((owner,value)) if owner==depth =>
                    out==Some(value) && final(pending).is_none(),
                _ => out.is_none() && *final(pending)==*old(pending),
            },
    {
        // START RUST
        match pending.take() {
            Some((owner, value)) if owner == depth => Some(value),
            other => {
                *pending = other;
                None
            }
        }
        // END RUST
    }

    fn handoff(owner:usize,value:Value,others:&[usize]) -> (result:Option<Value>)
        requires forall |i:int| 0<=i<others.len() ==> #[trigger] others@[i]!=owner,
        ensures result==Some(value),
    {
        let mut pending=Some((owner,value));
        let mut i=0usize;
        while i<others.len()
            invariant
                i<=others.len(), pending==Some((owner,value)),
                forall |j:int| 0<=j<others.len() ==> #[trigger] others@[j]!=owner,
            decreases others.len()-i,
        {
            let missed=take_named(&mut pending,others[i]);
            assert(missed.is_none());
            i+=1;
        }
        let result=take_named(&mut pending,owner);
        let duplicate=take_named(&mut pending,owner);
        assert(duplicate.is_none());
        result
    }
}
}

// Status edits are independent of the actual success/failure decision.
// Value::Other is an opaque token including nil, numbers and identities.
mod status_transfer {
use vstd::prelude::*;
verus! {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Value { Bool(bool), Other(u64) }

    fn transfer_status(status: &mut Value, success: Value) -> (out: Option<Value>)
        ensures
            *old(status) == Value::Bool(false) ==> *final(status) == Value::Bool(false) && out == Some(success),
            *old(status) != Value::Bool(false) ==> *final(status) == success && out.is_none(),
    {
        // START RUST
        if matches!(status, Value::Bool(false)) {
            Some(success)
        } else {
            *status = success;
            None
        }
        // END RUST
    }

    // Start with the protected call's actual status and an arbitrary
    // debugger replacement. Failures append the saved status and error
    // below a fresh false/error transfer. Success uses the edited slot.
    fn finish(extended: bool, target: Value, handler: Value, replacement: Value,
              failed: bool, payload: Value) -> (out: (Vec<Value>, usize))
        ensures
            out.1 == (if extended {2int} else {0int}) + (if failed {2int} else {0int}),
            out.0.len() == out.1 + 2,
            extended ==> out.0@[0] == target && out.0@[1] == handler,
            out.0@[if extended {2int} else {0int}] == replacement,
            out.0@[out.1 as int + 1] == payload,
            failed ==> out.0@[out.1 as int] == Value::Bool(false)
                       && out.0@[out.1 as int - 1] == payload,
            !failed ==> out.0@[out.1 as int] == replacement,
    {
        let mut slots = Vec::new();
        if extended {
            slots.push(target);
            slots.push(handler);
        }
        let mut status = Value::Bool(!failed);
        if let Some(saved) = transfer_status(&mut status, replacement) {
            slots.push(saved);
            slots.push(payload);
        }
        let base = slots.len();
        slots.push(status);
        slots.push(payload);
        (slots, base)
    }
}
}
