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
