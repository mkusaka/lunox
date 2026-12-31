//! Explicit C API stack requests. Count one private function position
//! in addition to the visible values. MAX matches the default 5.5 ABI.
use vstd::prelude::*;

verus! {
    const MAX: usize = 1_000_000;

    // This arithmetic guard does not establish the true frame cost or
    // the validity of the stack interval supplied by pthreads.
    fn worker_room(low: usize, high: usize, here: usize) -> (ok: bool)
        ensures
            ok == (0 < low && low + 4_194_304 <= here < high),
            ok ==> low + 4_194_304 < high,
    {
        // START RUST
        low != 0 && low <= here && here < high && here - low >= 4_194_304
        // END RUST
    }

    const NORMAL_DEPTH: usize = 64;
    const NATIVE_LIMIT: usize = 200;
    const MIXED_DEPTH: usize = NATIVE_LIMIT * 2 + NORMAL_DEPTH;

    // The extra logical slots are separate from the native call budget.
    fn library_worker_limit(libraries: usize) -> (limit: usize)
        ensures
            MIXED_DEPTH <= limit <= 864,
            limit == 464 + 2 * (if libraries < 200 { libraries as int } else { 200int }),
    {
        // START RUST
        let live = libraries.min(NATIVE_LIMIT);
        NATIVE_LIMIT * 2 + 64 + live * 2
        // END RUST
    }

    fn library_worker_admission(low: usize, high: usize, here: usize,
        depth: usize, libraries: usize) -> (allowed: bool)
        requires depth >= NORMAL_DEPTH,
        ensures
            allowed == (0 < low && low + 4_194_304 <= here < high
                && depth < 464 + 2 * (if libraries < 200 { libraries as int } else { 200int })),
            allowed ==> depth < 864,
    {
        worker_room(low, high, here) && depth < library_worker_limit(libraries)
    }

    spec fn reentered(bases: Seq<(usize, usize)>, current: usize) -> bool {
        bases.len() > 1 && bases.last().0 == current
    }

    fn host_call_reentered(bases: &[(usize, usize)], current: usize) -> (out: bool)
        ensures out == reentered(bases@, current),
    {
        bases.len() > 1 && bases[bases.len() - 1].0 == current
    }

    spec fn worker_admits(bounds: Option<(usize, usize)>, here: usize) -> bool {
        bounds.is_some() && 0 < bounds.unwrap().0
            && bounds.unwrap().0 + 4_194_304 <= here < bounds.unwrap().1
    }

    spec fn lua_frame_exists(frames: Seq<bool>) -> bool {
        exists |i:int| 0 <= i < frames.len() && #[trigger] frames[i]
    }

    fn stack_has_lua_frame(frames: &[bool]) -> (found: bool)
        ensures found == lua_frame_exists(frames@),
    {
        let mut i = frames.len();
        while i > 0
            invariant
                i <= frames@.len(),
                forall |j:int| i <= j < frames@.len() ==> !#[trigger] frames@[j],
            decreases i,
        {
            i -= 1;
            if frames[i] { return true; }
        }
        false
    }

    spec fn mixed_entry(
        vm_depth: usize, native_depth: usize, callback: bool, lua_closure: bool,
        frames: Seq<bool>, bases: Seq<(usize, usize)>, current: usize,
    ) -> bool {
        native_depth < NATIVE_LIMIT && reentered(bases, current)
            && (lua_closure || (callback && vm_depth >= NATIVE_LIMIT && lua_frame_exists(frames)))
    }

    // The predicates over dispatch tables and live frames project the
    // function classifications in host_worker_call_limit. Library functions
    // exposed through negative handles count as lua_closure here.
    fn host_worker_call_limit(
        vm_depth: usize, native_depth: usize, is_function: bool, peer_enabled: bool,
        callback: bool, lua_closure: bool, frames: &[bool],
        bases: &[(usize, usize)], current: usize, bounds: Option<(usize, usize)>, here: usize,
    ) -> (limit: Option<usize>)
        ensures
            limit == if !is_function || !peer_enabled || !worker_admits(bounds, here) {
                None
            } else if mixed_entry(vm_depth, native_depth, callback, lua_closure, frames@,
                bases@, current) {
                Some(MIXED_DEPTH)
            } else if callback {
                Some(NATIVE_LIMIT)
            } else {
                None
            },
    {
        let room = match bounds {
            Some((low, high)) => worker_room(low, high, here),
            None => false,
        };
        if !is_function || !peer_enabled || !room { return None; }
        let mixed = host_call_reentered(bases, current)
            && (lua_closure || (callback && vm_depth >= NATIVE_LIMIT && stack_has_lua_frame(frames)));
        if mixed && native_depth < NATIVE_LIMIT {
            Some(MIXED_DEPTH)
        } else if callback {
            Some(NATIVE_LIMIT)
        } else {
            None
        }
    }

    #[derive(Clone, Copy)]
    enum CallEndpoint {
        Receiver,
        Function(usize),
        Native,
        Missing,
    }

    spec fn remaining_redirect_target(path: Seq<CallEndpoint>, i: int) -> Option<usize>
        decreases 16 - i,
    {
        if i < 0 || i > 15 || i >= path.len() {
            None
        } else {
            match path[i] {
                CallEndpoint::Function(id) => Some(id),
                CallEndpoint::Receiver => remaining_redirect_target(path, i + 1),
                _ => None,
            }
        }
    }

    // The path is the snapshot of successive raw __call lookups. Its
    // first entry is the original target, before any redirects.
    fn worker_redirect_target(path: &[CallEndpoint]) -> (target: Option<usize>)
        ensures target == remaining_redirect_target(path@, 0),
    {
        let mut i = 0;
        while i < path.len() && i <= 15
            invariant
                i <= 16,
                remaining_redirect_target(path@, 0) == remaining_redirect_target(path@, i as int),
            decreases 16 - i,
        {
            match path[i] {
                CallEndpoint::Function(id) => return Some(id),
                CallEndpoint::Native | CallEndpoint::Missing => return None,
                CallEndpoint::Receiver => i += 1,
            }
        }
        None
    }

    spec fn worker_limit_for_target(
        target: Option<usize>, callback: Set<usize>, closures: Set<usize>,
        peer: bool, room: bool, reentry: bool, lua_frame: bool, depth: usize, native: usize,
    ) -> Option<usize> {
        if !peer || !room {
            None
        } else if let Some(id) = target {
            let is_callback = callback.contains(id);
            let mixed = reentry && (closures.contains(id)
                || (is_callback && depth >= NATIVE_LIMIT && lua_frame));
            if mixed && native < NATIVE_LIMIT {
                Some(MIXED_DEPTH)
            } else if is_callback {
                Some(NATIVE_LIMIT)
            } else {
                None
            }
        } else {
            None
        }
    }

    fn projected_redirect_limit(
        path: &[CallEndpoint], vm_depth: usize, native_depth: usize, peer: bool,
        callback: bool, closure: bool, frames: &[bool], bases: &[(usize, usize)],
        current: usize, bounds: Option<(usize, usize)>, here: usize,
        Ghost(callbacks): Ghost<Set<usize>>, Ghost(closures): Ghost<Set<usize>>,
    ) -> (limit: Option<usize>)
        requires
            remaining_redirect_target(path@, 0).is_some() ==> {
                let id = remaining_redirect_target(path@, 0).unwrap();
                callback == callbacks.contains(id) && closure == closures.contains(id)
            },
        ensures limit == worker_limit_for_target(remaining_redirect_target(path@, 0),
            callbacks, closures, peer, worker_admits(bounds, here),
            reentered(bases@, current), lua_frame_exists(frames@), vm_depth, native_depth),
    {
        let target = worker_redirect_target(path);
        host_worker_call_limit(vm_depth, native_depth, target.is_some(), peer,
            callback, closure, frames, bases, current, bounds, here)
    }

    proof fn redirect_limits_preserve_classification(
        path: Seq<CallEndpoint>, id: usize, callback: Set<usize>, closures: Set<usize>,
        peer: bool, room: bool, reentry: bool, lua_frame: bool, depth: usize, native: usize,
    )
        requires remaining_redirect_target(path, 0) == Some(id),
        ensures ({
            let redirected = worker_limit_for_target(remaining_redirect_target(path, 0),
                callback, closures, peer, room, reentry, lua_frame, depth, native);
            let direct = worker_limit_for_target(Some(id),
                callback, closures, peer, room, reentry, lua_frame, depth, native);
            &&& redirected == direct
            &&& redirected.is_some() ==> peer && room
            &&& redirected == Some(MIXED_DEPTH) ==> reentry && native < NATIVE_LIMIT
            &&& redirected == Some(NATIVE_LIMIT) ==> callback.contains(id)
        }),
    {}

    fn begin_guarded(depth: usize, limit: usize) -> (entered: Option<usize>)
        ensures
            entered.is_some() == (depth < limit),
            entered.is_some() ==> entered.unwrap() == depth + 1 && entered.unwrap() <= limit,
    {
        if depth >= limit { None } else { Some(depth + 1) }
    }

    // Direct standard-library conversion entries are separate from the
    // receiver-chain model below. The helper's boolean input classifies
    // the three native identities which use the editable tostring slots.
    fn admit_conversion(
        vm_depth: usize, native_depth: usize, conversion: bool, peer: bool,
        bases: &[(usize, usize)], current: usize, bounds: Option<(usize, usize)>, here: usize,
    ) -> (entered: Option<usize>)
        ensures
            entered.is_some() == (vm_depth < NORMAL_DEPTH ||
                (conversion && peer && worker_admits(bounds, here) &&
                reentered(bases@, current) && native_depth < NATIVE_LIMIT && vm_depth < MIXED_DEPTH)),
            entered.is_some() ==> entered.unwrap() == vm_depth + 1 && entered.unwrap() <= MIXED_DEPTH,
    {
        let room = match bounds {
            Some((low, high)) => worker_room(low, high, here),
            None => false,
        };
        let limit = if vm_depth >= NORMAL_DEPTH && peer && room && conversion
            && host_call_reentered(bases, current) && native_depth < NATIVE_LIMIT {
            MIXED_DEPTH
        } else {
            NORMAL_DEPTH
        };
        begin_guarded(vm_depth, limit)
    }

    fn enter_conversion_callback(native: usize, dispatches: usize) -> (out: Option<usize>)
        requires native <= NATIVE_LIMIT, dispatches <= NATIVE_LIMIT,
        ensures
            out.is_some() == (native + dispatches + 1 < NATIVE_LIMIT),
            out.is_some() ==> out.unwrap() == native + 1 && out.unwrap() + dispatches < NATIVE_LIMIT,
    {
        if native + dispatches + 1 >= NATIVE_LIMIT { None } else { Some(native + 1) }
    }

    // Count at peer entry, before that callback calls Lua again. The
    // initial outer protection pays one level. Each later round keeps
    // the prior frames live and adds reentry, conversion and, optionally,
    // its own protection. Earlier guards in the round see smaller depths.
    spec fn conversion_peer_depth(entry: int, protected: bool) -> int {
        if protected { 3 * entry } else { 2 * entry }
    }

    proof fn repeated_conversion_peer_bound(entry: int, protected: bool)
        requires entry >= 1,
        ensures
            conversion_peer_depth(1, protected) == if protected { 3int } else { 2int },
            conversion_peer_depth(entry + 1, protected) - conversion_peer_depth(entry, protected)
                == if protected { 3int } else { 2int },
            (conversion_peer_depth(entry, protected) < NATIVE_LIMIT)
                == (entry <= if protected { 66int } else { 99int }),
    {
        assert(NATIVE_LIMIT == 200);
    }

    // The worker check never consumes a native-depth allowance. Its two
    // numeric limits bound the VM counter, independently of the
    // native protected-call counter.
    fn admit_mixed_call(
        vm_depth: usize, native_depth: usize, is_function: bool, peer_enabled: bool,
        callback: bool, lua_closure: bool, frames: &[bool],
        bases: &[(usize, usize)], current: usize, bounds: Option<(usize, usize)>, here: usize,
    ) -> (entered: Option<usize>)
        ensures
            entered.is_some() == (vm_depth < NORMAL_DEPTH
                || (NORMAL_DEPTH <= vm_depth && is_function && peer_enabled
                    && worker_admits(bounds, here) && (
                    (callback && vm_depth < NATIVE_LIMIT)
                    || (vm_depth < MIXED_DEPTH
                        && mixed_entry(vm_depth, native_depth, callback, lua_closure,
                            frames@, bases@, current))))),
            entered.is_some() ==> entered.unwrap() == vm_depth + 1
                && entered.unwrap() <= MIXED_DEPTH,
            entered.is_some() && vm_depth >= NORMAL_DEPTH ==> worker_admits(bounds, here),
            entered.is_some() && vm_depth >= NATIVE_LIMIT ==>
                native_depth < NATIVE_LIMIT
                    && mixed_entry(vm_depth, native_depth, callback, lua_closure,
                        frames@, bases@, current),
    {
        let limit = if vm_depth >= NORMAL_DEPTH {
            match host_worker_call_limit(vm_depth, native_depth, is_function, peer_enabled,
                callback, lua_closure, frames, bases, current, bounds, here) {
                Some(limit) => limit,
                None => NORMAL_DEPTH,
            }
        } else {
            NORMAL_DEPTH
        };
        begin_guarded(vm_depth, limit)
    }

    // This projects entry to the protected target. At level 200 the
    // target is skipped. The protected frame model accounts separately
    // for the charge held while handling that admission error.
    fn begin_protected_native(native_depth: usize) -> (entered: Option<usize>)
        requires native_depth < usize::MAX,
        ensures
            entered.is_some() == (native_depth + 1 != NATIVE_LIMIT && native_depth + 1 < 220),
            entered.is_some() ==> entered.unwrap() == native_depth + 1
                && entered.unwrap() < 220,
    {
        let next = native_depth + 1;
        if next == NATIVE_LIMIT || next >= NATIVE_LIMIT / 10 * 11 { None } else { Some(next) }
    }

    fn stack_target(top: usize, n: usize, capacity: usize) -> (result: Option<usize>)
        ensures
            result.is_some() == (top + n + 1 <= MAX && capacity <= MAX),
            result.is_some() ==> top + n + 1 <= result.unwrap() <= MAX,
            result.is_some() ==> capacity <= result.unwrap(),
            result.is_some() && top + n + 1 < capacity ==> result.unwrap() == capacity,
            result.is_some() && top + n + 1 >= capacity ==> result.unwrap()
                == if capacity + capacity / 2 > MAX {
                    MAX as int
                } else if capacity + capacity / 2 >= top + n + 1 {
                    capacity + capacity / 2
                } else {
                    top + n + 1
                },
            result.is_some() ==> (result.unwrap() + 5) * 16 <= u32::MAX,
    {
        // START RUST
        if top >= MAX || n >= MAX - top || capacity > MAX {
            return None;
        }
        let needed = top + 1 + n;
        if needed < capacity {
            Some(capacity)
        } else {
            Some((capacity + capacity / 2).min(MAX).max(needed))
        }
        // END RUST
    }

    fn transfer_prefix(top: usize, count: usize) -> (start: Option<usize>)
        ensures
            start.is_some() == (count<=top),
            start.is_some() ==> start.unwrap()+count==top,
            start.is_some() && top<=MAX ==> 1<=start.unwrap()+1<=i32::MAX,
    {
        // START RUST
        top.checked_sub(count)
        // END RUST
    }

    // Slot numbers exposed to lua_getlocal and ftransfer are one-based.
    // Suspend with a suffix, append resumed arguments to the saved prefix,
    // and expose the final result suffix without disturbing earlier slots.
    proof fn transfer_resume(stack:Seq<int>, yielded:nat, args:Seq<int>, results:nat)
        requires
            yielded<=stack.len(),
            results<=stack.len()-yielded+args.len(),
        ensures ({
            let saved=stack.take(stack.len()-yielded);
            let resumed=saved+args;
            let base=resumed.len()-results;
            &&& saved+stack.skip(stack.len()-yielded)==stack
            &&& resumed.skip(base).len()==results
            &&& resumed.take(base)+resumed.skip(base)==resumed
            &&& forall |slot:int| 1<=slot<=saved.len() ==>
                #[trigger] resumed[slot-1]==stack[slot-1]
            &&& forall |slot:int| saved.len()<slot<=resumed.len() ==>
                #[trigger] resumed[slot-1]==args[slot-saved.len()-1]
            &&& forall |i:int| 0<=i<results ==>
                #[trigger] resumed.skip(base)[i]==resumed[(base+1+i)-1]
        }),
    {
        let saved=stack.take(stack.len()-yielded);
        let resumed=saved+args;
        let base=resumed.len()-results;
        assert(saved+stack.skip(stack.len()-yielded) =~= stack);
        assert(resumed.take(base)+resumed.skip(base) =~= resumed);
        assert forall |slot:int| 1<=slot<=saved.len() implies
            #[trigger] resumed[slot-1]==stack[slot-1] by {
            assert(resumed[slot-1]==saved[slot-1]);
        }
    }

    fn thread_prefix(bases: &[(usize, usize)], id: usize) -> (out: usize)
        ensures
            (forall |j:int| 0<=j<bases.len() ==> (#[trigger] bases@[j]).0 != id) ==> out==0,
            forall |j:int| 0<=j<bases.len() && (#[trigger] bases@[j]).0==id &&
                (forall |k:int| j<k<bases.len() ==> (#[trigger] bases@[k]).0!=id)
                ==> out==bases@[j].1,
    {
        // START RUST
        let mut i = bases.len();
        while i > 0
            invariant
                i<=bases.len(),
                forall |j:int| i<=j<bases.len() ==> (#[trigger] bases@[j]).0!=id,
            decreases i,
        {
            i -= 1;
            if bases[i].0 == id {
                return bases[i].1;
            }
        }
        0
        // END RUST
    }

    spec fn direct_calls(bases:Seq<(usize,usize)>,id:usize,n:int) -> int
        decreases n
    {
        if n<=0 {0} else {direct_calls(bases,id,n-1)+if bases[n-1].0==id {1int} else {0int}}
    }

    fn caller_slots(bases: &[(usize, usize)], id: usize, prefix: usize, frames: usize) -> (out: usize)
        ensures ({
            let calls=direct_calls(bases@,id,bases.len() as int);
            let shared=if calls<frames {calls} else {frames as int};
            &&& 0<=calls<=bases.len()
            &&& out<=prefix
            &&& out==if shared<=prefix {prefix-shared} else {0}
        }),
    {
        // START RUST
        let mut overlap = 0usize;
        let mut i = 0usize;
        while i < bases.len()
            invariant i<=bases.len(),overlap<=i,overlap==direct_calls(bases@,id,i as int),
            decreases bases.len()-i,
        {
            if bases[i].0 == id {
                overlap += 1;
            }
            i += 1;
        }
        prefix.saturating_sub(overlap.min(frames))
        // END RUST
    }

    fn call_prefix(prefix: usize, slots: usize, nargs: usize) -> (base: usize)
        requires
            nargs + 2 <= slots,
            prefix + slots <= MAX,
        ensures
            prefix < base < prefix + slots,
            base + nargs + 1 == prefix + slots,
    {
        // START RUST
        let skip = slots.saturating_sub(nargs.saturating_add(1));
        prefix.saturating_add(skip)
        // END RUST
    }

    // The private base position precedes the visible prefix (which
    // already includes the function). At exactly 20 free slots, Lua
    // enters the growth path before installing a new CallInfo.
    fn callback_target(prefix: usize, values: usize, capacity: usize) -> (out: Option<usize>)
        ensures
            out.is_some() == (prefix+values+21<=MAX && capacity<=MAX),
            out.is_some() ==> prefix+values+21<=out.unwrap()<=MAX,
            out.is_some() ==> capacity<=out.unwrap(),
            out.is_some() && 21<=capacity<MAX ==>
                (out.unwrap()>capacity)==(prefix+values+21>=capacity),
            prefix==1 && values==0 && capacity==21 ==> out==Some(31usize),
            prefix+values==19 && capacity==40 ==> out==Some(60usize),
            prefix+values==18 && capacity==40 ==> out==Some(40usize),
    {
        // START RUST
        stack_target(prefix.saturating_add(values), 20, capacity)
        // END RUST
    }

    fn direct_entry(prefix:usize, slots:usize, nargs:usize, capacity:usize)
        -> (target:Option<usize>)
        requires nargs+2<=slots, prefix+slots<=MAX, 21<=capacity<MAX,
        ensures
            target.is_some()==(prefix+slots+20<=MAX),
            target.is_some() ==> (target.unwrap()>capacity)==(prefix+slots+20>=capacity),
    {
        let base=call_prefix(prefix,slots,nargs);
        callback_target(base,nargs,capacity)
    }

    struct PrefixRows {
        peer_prefix:std::collections::HashMap<usize,Vec<u64>>,
    }

    spec fn visible(rows:&PrefixRows,id:usize) -> nat {
        if rows.peer_prefix@.dom().contains(id) {
            rows.peer_prefix@[id].len() as nat
        } else { 0 }
    }

    impl PrefixRows {
        fn resumed_prefix(&self, id: usize) -> (out: usize)
            requires
                vstd::std_specs::hash::hash_map_inv(&self.peer_prefix),
                visible(self,id)<usize::MAX,
            ensures out==visible(self,id)+1,
        {
            broadcast use {vstd::std_specs::hash::group_hash_axioms,vstd::laws_eq::group_laws_eq};
            // START RUST
            match self.peer_prefix.get(&id) {
                Some(row) => row.len() + 1,
                None => 1,
            }
            // END RUST
        }
    }

    // A resumed callback publishes its hidden function position before
    // a direct nested call. This includes the case of zero earlier rows.
    fn resumed_call(rows:&PrefixRows,bases:&mut Vec<(usize,usize)>,id:usize,
                    slots:usize,nargs:usize,capacity:usize) -> (out:Option<usize>)
        requires
            vstd::std_specs::hash::hash_map_inv(&rows.peer_prefix),
            nargs+2<=slots,visible(rows,id)+1+slots<=MAX,21<=capacity<MAX,
            old(bases).len()<usize::MAX,
        ensures
            final(bases)@==old(bases)@,
            out.is_some()==(visible(rows,id)+slots+21<=MAX),
            out.is_some() ==> (out.unwrap()>capacity)==(visible(rows,id)+slots+21>=capacity),
    {
        let caller=rows.resumed_prefix(id);
        let at=bases.len();
        bases.push((id,caller));
        let active=thread_prefix(bases.as_slice(),id);
        assert(bases@[at as int]==(id,caller));
        assert(active==caller);
        let result=direct_entry(active,slots,nargs,capacity);
        bases.pop();
        assert(bases@ =~= old(bases)@);
        result
    }

    // The allocator's refusal leaves both the caller's stack prefix and
    // the unentered function visible. Only the diagnostic is appended.
    proof fn rejected_entry(before:Seq<int>, nargs:int, message:int)
        requires 0<=nargs<before.len(),before.len()<MAX,
        ensures ({
            let i=before.len()-nargs;
            let slots=before.take(i);
            let args=before.skip(i);
            let after=slots+args.push(message);
            &&& after==before.push(message)
            &&& after.len()<=MAX
            &&& after[i-1]==before[i-1]
            &&& after.last()==message
        }),
    {
        let i=before.len()-nargs;
        assert(before.take(i)+before.skip(i).push(message) =~= before.push(message));
    }

    fn frame_target(prefix: usize, values: usize, extra: usize, capacity: usize) -> (target: Option<usize>)
        ensures
            target.is_some() == (prefix + values + 1 + extra <= MAX && capacity <= MAX),
            target.is_some() ==> prefix + values + 1 + extra <= target.unwrap() <= MAX,
            target.is_some() ==> capacity <= target.unwrap(),
    {
        // START RUST
        stack_target(prefix.saturating_add(values), extra, capacity)
        // END RUST
    }

    // The trailing handler is a wire argument. The function itself
    // becomes a private slot below the callee's visible arguments.
    fn enter_and_reserve(prefix: usize, slots: usize, nargs: usize,
                         extra: usize, capacity: usize) -> (target: Option<usize>)
        requires nargs + 2 <= slots, prefix + slots <= MAX,
        ensures
            target.is_some() == (prefix + slots + extra <= MAX && capacity <= MAX),
            target.is_some() ==> prefix + slots + extra <= target.unwrap() <= MAX,
            target.is_some() ==> capacity <= target.unwrap(),
    {
        let base = call_prefix(prefix, slots, nargs);
        frame_target(base, nargs, extra, capacity)
    }

    // A successful first allocation commits its new capacity even
    // when the client rejects the second. No allocator success assumed.
    fn line_reservations(prefix: usize, count: usize, capacity: usize,
                         allow_formats: bool, allow_results: bool) -> (out: (usize, bool))
        requires 21 <= capacity <= MAX, count <= (MAX-22)/2,
        ensures
            capacity <= out.0 <= MAX,
            out.1 ==> prefix+2+count <= out.0,
            out.1 && count>0 ==> prefix+22+2*count <= out.0,
            allow_formats && allow_results ==> (out.1 == (if count==0 {
                prefix+2<=MAX
            } else {
                prefix+22+2*count<=MAX
            })),
            out.0 > capacity ==> allow_formats || allow_results,
            !allow_formats && !allow_results ==> out.0 == capacity,
            ({
                let first=prefix+2+count;
                first > capacity && out.0>capacity ==> allow_formats && out.0>=first
            }),
    {
        let Some(first) = frame_target(prefix,1,count,capacity) else {
            return (capacity,false);
        };
        if first>capacity && !allow_formats {
            return (capacity,false);
        }
        if count==0 { return (first,true); }
        let Some(second) = frame_target(prefix,count+1,count+20,first) else {
            return (first,false);
        };
        if second>first && !allow_results {
            return (first,false);
        }
        (second,true)
    }

    fn thread_baseline(children: usize) -> (total: u128)
        requires children <= u64::MAX,
        ensures total == children * 216 + (children + 1) * ((40 + 5) * 16),
    {
        assert((40int + 5) * 16 == 720);
        assert(children * 216 + (children + 1) * 720 == 720 + children * 936) by(nonlinear_arith);
        // START RUST
        720 + children as u128 * 936
        // END RUST
    }

    fn replace_stack(total: u128, bytes: usize) -> (out: u128)
        requires
            720 <= total,
            total <= u128::MAX - u64::MAX,
            bytes <= u64::MAX,
        ensures out + 720 == total + bytes,
    {
        // START RUST
        total - 720 + bytes as u128
        // END RUST
    }

    fn replace_thread(total: u128, bytes: usize, frames: usize) -> (out: u128)
        requires
            720 <= total,
            total <= u128::MAX - 2 * u64::MAX,
            bytes <= u64::MAX,
            frames <= u64::MAX,
        ensures out + 720 == total + bytes + frames,
    {
        // START RUST
        replace_stack(total, bytes) + frames as u128
        // END RUST
    }

    // One unique, live override consumes one not-yet-replaced default
    // stack. The bound permits either growth or shrinkage.
    fn replace_live_stack(children: usize, done: usize, charged: u128,
                          total: u128, slots: usize) -> (next: u128)
        requires
            children <= u64::MAX,
            done <= children,
            charged <= done * 16000080,
            total == children * 216 + (children + 1 - done) * 720 + charged,
            1 <= slots <= MAX,
        ensures
            next == children * 216 + (children - done) * 720
                    + charged + (slots + 5) * 16,
            charged + (slots + 5) * 16 <= (done + 1) * 16000080,
    {
        replace_stack(total, (slots + 5) * 16)
    }

    proof fn quota_bytes(target: int)
        requires 1 <= target <= MAX,
        ensures
            ((target + 5) * 16) / 16 - 5 == target,
            0 < (target + 5) * 16 <= u32::MAX,
    {}
}

// The filtered census visits each override once. An entry for a dead
// thread consumes no default. The main thread is always live.
verus! {
    // Wire frame charges are nonnegative i64 values. Each live row
    // is bounded by i64::MAX + 16,000,080, including its stack.
    type Entries=Seq<(usize,usize,usize)>;

    spec fn charged(xs:Entries,live:Set<usize>) -> nat
        decreases xs.len(),
    {
        if xs.len()==0 { 0 }
        else {
            charged(xs.drop_last(),live)+if live.contains(xs.last().0) { xs.last().1 as nat + xs.last().2 as nat } else { 0 }
        }
    }

    spec fn remaining(xs:Entries,live:Set<usize>) -> Set<usize>
        decreases xs.len(),
    {
        if xs.len()==0 { live }
        else { remaining(xs.drop_last(),live).remove(xs.last().0) }
    }

    proof fn stays(xs:Entries,live:Set<usize>,id:usize)
        requires forall |j:int| 0<=j<xs.len() ==> (#[trigger] xs[j]).0!=id,
        ensures remaining(xs,live).contains(id)==live.contains(id),
        decreases xs.len(),
    {
        if xs.len()>0 {
            assert(xs[xs.len()-1].0!=id);
            stays(xs.drop_last(),live,id);
        }
    }

    fn census(children:usize,entries:&[(usize,usize,usize)],present:&[bool],Ghost(live):Ghost<Set<usize>>)
        -> (total:u128)
        requires
            live.contains(0), live.len()==children+1, children<=u64::MAX,
            entries.len()==present.len(),
            forall |j:int| 0<=j<entries.len() ==> (#[trigger] entries@[j]).1<=16000080 && entries@[j].2<=i64::MAX,
            forall |j:int| 0<=j<entries.len() ==> #[trigger] present@[j]==live.contains(entries@[j].0),
            forall |i:int,j:int| 0<=i<j<entries.len() ==>
                (#[trigger] entries@[i]).0!=(#[trigger] entries@[j]).0,
        ensures
            total==children*216 + remaining(entries@,live).len()*720 + charged(entries@,live),
            total<=children*216+(children+1)*9223372036870775887,
    {
        let mut total=thread_baseline(children);
        let mut i=0usize;
        while i<entries.len()
            invariant
                i<=entries.len(),entries.len()==present.len(),
                children<=u64::MAX,live.len()==children+1,
                forall |j:int| 0<=j<entries.len() ==> (#[trigger] entries@[j]).1<=16000080 && entries@[j].2<=i64::MAX,
                forall |j:int| 0<=j<entries.len() ==> #[trigger] present@[j]==live.contains(entries@[j].0),
                forall |a:int,b:int| 0<=a<b<entries.len() ==>
                    (#[trigger] entries@[a]).0!=(#[trigger] entries@[b]).0,
                remaining(entries@.take(i as int),live).len()<=children+1,
                total==children*216+remaining(entries@.take(i as int),live).len()*720
                    +charged(entries@.take(i as int),live),
                charged(entries@.take(i as int),live)<=
                    (children+1-remaining(entries@.take(i as int),live).len())*9223372036870775887,
            decreases entries.len()-i,
        {
            let ghost prior=entries@.take(i as int);
            let ghost next=entries@.take(i+1);
            let (id,bytes,frames)=entries[i];
            proof {
                assert(next.drop_last() =~= prior);
                assert(next.last()==(id,bytes,frames));
                assert forall |j:int| 0<=j<prior.len() implies (#[trigger] prior[j]).0!=id by {
                    assert(prior[j]==entries@[j]);
                }
                stays(prior,live,id);
                assert(remaining(next,live)==remaining(prior,live).remove(id));
            }
            if present[i] {
                total=replace_thread(total,bytes,frames);
            }
            i+=1;
        }
        assert(entries@.take(i as int) =~= entries@);
        total
    }
    // The inventory is used only to specify the count and the presence
    // flags. The charge loop reads just the child count and overrides.
    pub(crate) struct StackSnapshot {
        children:usize,
        entries:Vec<(usize,usize,usize)>,
        present:Vec<bool>,
        inventory:Vec<usize>,
    }

    pub(crate) closed spec fn stack_ok(s:&StackSnapshot) -> bool {
        let live=s.inventory@.to_set();
        &&& live.contains(0)
        &&& live.len()==s.children+1
        &&& s.children<=u64::MAX
        &&& s.entries.len()==s.present.len()
        &&& forall |j:int| 0<=j<s.entries.len() ==> (#[trigger] s.entries@[j]).1<=16000080
            && s.entries@[j].2<=i64::MAX
        &&& forall |j:int| 0<=j<s.entries.len() ==>
            #[trigger] s.present@[j]==live.contains(s.entries@[j].0)
        &&& forall |i:int,j:int| 0<=i<j<s.entries.len() ==>
            (#[trigger] s.entries@[i]).0!=(#[trigger] s.entries@[j]).0
    }

    pub(crate) closed spec fn stack_cost(s:&StackSnapshot) -> int {
        let live=s.inventory@.to_set();
        s.children*216+remaining(s.entries@,live).len()*720+charged(s.entries@,live)
    }

    pub(crate) fn charge_stacks(s:&StackSnapshot) -> (total:u128)
        requires stack_ok(s),
        ensures total==stack_cost(s),
    {
        let ghost live=s.inventory@.to_set();
        census(s.children,s.entries.as_slice(),s.present.as_slice(),Ghost(live))
    }

}

// Model Vec's fallible reservation by an arbitrary success flag. The
// attempted count is observable even when allocation fails.
verus! {
    struct Storage {
        count:usize,
        accepts:bool,
        request:Option<usize>,
    }
    struct ApiStack { values:Storage }

    impl Storage {
        fn len(&self) -> (n:usize)
            ensures n==self.count,
        { self.count }

        fn try_reserve_exact(&mut self,extra:usize) -> (r:Result<(),()>)
            ensures
                final(self).request==Some(extra),
                final(self).count==old(self).count,
                final(self).accepts==old(self).accepts,
                r.is_ok()==old(self).accepts,
        {
            self.request=Some(extra);
            if self.accepts {Ok(())} else {Err(())}
        }
    }

    fn reserve_stack(s: &mut ApiStack, prefix: usize, n: i64, capacity: i64) -> (out: i64)
        requires
            old(s).values.request.is_none(), 21<=capacity<=MAX,
        ensures
            final(s).values.count==old(s).values.count,
            ({
                let need=prefix+old(s).values.count+1+n;
                let valid=n>=0 && need<=MAX;
                &&& final(s).values.request.is_some()==valid
                &&& valid ==> final(s).values.request.unwrap()==n
                &&& (out!=0)==(valid && old(s).values.accepts)
                &&& out==1 ==> need<=capacity
                &&& out!=0 && out!=1 ==> capacity<out<=MAX && need<=out
            }),
        {
        // START RUST
        let (Ok(extra), Ok(capacity)) = (usize::try_from(n), usize::try_from(capacity)) else {
            return 0;
        };
        let Some(target) = frame_target(prefix, s.values.len(), extra, capacity) else {
            return 0;
        };
        if s.values.try_reserve_exact(extra).is_err() {
            0
        } else if target > capacity {
            target as i64
        } else {
            1
        }
        // END RUST
    }

    // A child reserves space through the parent's C pointer. Intervening
    // calls on other threads cannot displace the last parent prefix.
    fn reserve_parent(s: &mut ApiStack, bases: &[(usize, usize)], parent: usize,
                      n: i64, capacity: i64, Ghost(last): Ghost<int>) -> (out: i64)
        requires
            0<=last<bases.len(),
            bases@[last].0==parent,
            forall |i:int| last<i<bases.len() ==> (#[trigger] bases@[i]).0!=parent,
            old(s).values.request.is_none(), 21<=capacity<=MAX,
        ensures
            final(s).values.count==old(s).values.count,
            ({
                let need=bases@[last].1+old(s).values.count+1+n;
                let valid=n>=0 && need<=MAX;
                &&& final(s).values.request.is_some()==valid
                &&& valid ==> final(s).values.request.unwrap()==n
                &&& (out!=0)==(valid && old(s).values.accepts)
                &&& out==1 ==> need<=capacity
                &&& out!=0 && out!=1 ==> capacity<out<=MAX && need<=out
            }),
    {
        let prefix = thread_prefix(bases, parent);
        assert(prefix==bases@[last].1);
        reserve_stack(s,prefix,n,capacity)
    }
}

// Transfer a visible suffix between distinct API stacks. A parked
// parent's private prefix stays separate from its active API row.
verus! {
    type ApiRows = Map<usize, Seq<int>>;

    spec fn transfer_rows(rows: ApiRows, from: usize, to: usize, n: int) -> ApiRows {
        if from == to || n <= 0 || n > rows[from].len() {
            rows
        } else {
            let start = rows[from].len() - n;
            rows.insert(from, rows[from].take(start))
                .insert(to, rows[to] + rows[from].skip(start))
        }
    }

    fn checked_transfer(len: usize, n: usize, from: usize, to: usize, present: bool, room: bool)
        -> (result: Option<usize>)
        ensures
            from == to || n == 0 ==> result == Some(len),
            from != to && n != 0 ==> result.is_some() == (n <= len && present && room),
            from != to && result.is_some() ==> result.unwrap() + n == len,
    {
        if from == to || n == 0 {
            return Some(len);
        }
        let start = transfer_prefix(len, n);
        if !present || !room { None } else { start }
    }

    // Before its first API request a new coroutine can still store the
    // bottom slot separately. Zero denotes absence of that dormant body.
    spec fn visible_entry(body:u64,slots:Seq<u64>) -> Seq<u64> {
        if body==0 {slots} else {slots.insert(0,body)}
    }

    fn materialize_entry(body:&mut u64,slots:&mut Vec<u64>)
        requires visible_entry(*old(body),old(slots)@).len()<=usize::MAX,
        ensures *final(body)==0,final(slots)@==visible_entry(*old(body),old(slots)@),
    {
        if *body!=0 {
            let value=*body;
            *body=0;
            slots.insert(0,value);
        }
    }

    // Project drain/extend to a split and append on identity tokens.
    // Refusal can materialize the target's dormant body but cannot
    // change the visible contents of either row.
    fn move_values(src:&mut Vec<u64>,dst:&mut Vec<u64>,body:&mut u64,n:usize,
                   from:usize,to:usize,present:bool,room:bool) -> (ok:bool)
        requires
            visible_entry(*old(body),old(dst)@).len()<=usize::MAX,
            from!=to && n<=old(src).len() && present && room ==>
                visible_entry(*old(body),old(dst)@).len()+n<=usize::MAX,
        ensures ({
            let original=visible_entry(*old(body),old(dst)@);
            let visible=visible_entry(*final(body),final(dst)@);
            let noop=from==to || n==0;
            let eligible=!noop && n<=old(src).len() && present;
            &&& ok==(noop || (eligible && room))
            &&& (!eligible ==> *final(body)==*old(body) && final(dst)@==old(dst)@)
            &&& (eligible ==> *final(body)==0)
            &&& if ok && !noop {
                let start=old(src).len()-n;
                &&& final(src)@==old(src)@.take(start)
                &&& visible==original+old(src)@.skip(start)
                &&& final(src)@+visible.skip(original.len() as int)==old(src)@
                &&& visible.take(original.len() as int)==original
            } else {
                final(src)@==old(src)@ && visible==original
            }
        }),
    {
        let allowed=checked_transfer(src.len(),n,from,to,present,room);
        if from==to || n==0 {return true;}
        if n>src.len() || !present {return false;}
        materialize_entry(body,dst);
        let Some(start)=allowed else {return false;};
        let ghost original=dst@;
        let mut moved=src.split_off(start);
        assert(src@ =~= old(src)@.take(start as int));
        assert(moved@ =~= old(src)@.skip(start as int));
        dst.append(&mut moved);
        assert(dst@.take(original.len() as int) =~= original);
        assert(dst@.skip(original.len() as int) =~= old(src)@.skip(start as int));
        assert(src@+dst@.skip(original.len() as int) =~= old(src)@);
        true
    }

    proof fn move_suffix(rows: ApiRows, from: usize, to: usize, n: int)
        requires
            rows.dom().contains(from), rows.dom().contains(to),
            from != to, 0 <= n <= rows[from].len(),
        ensures ({
            let out = transfer_rows(rows, from, to, n);
            let src = rows[from];
            let dst = rows[to];
            &&& out.dom() == rows.dom()
            &&& out[from].len() + n == src.len()
            &&& out[to].len() == dst.len() + n
            &&& out[from] + out[to].skip(dst.len() as int) == src
            &&& out[to].take(dst.len() as int) == dst
            &&& forall|i:int| 0 <= i < n ==>
                #[trigger] out[to][dst.len()+i] == src[src.len()-n+i]
            &&& forall|id:usize| id != from && id != to && rows.dom().contains(id) ==>
                #[trigger] out[id] == rows[id]
            &&& transfer_rows(out, to, from, n) == rows
        }),
    {
        let out = transfer_rows(rows, from, to, n);
        let src = rows[from];
        let dst = rows[to];
        assert(out.dom() =~= rows.dom());
        assert(out[to].take(dst.len() as int) =~= dst);
        assert(out[to].skip(dst.len() as int) =~= src.skip(src.len()-n));
        assert(out[from] + out[to].skip(dst.len() as int) =~= src);
        assert(transfer_rows(out, to, from, n) =~= rows);
    }

    // The VM takes the source row out of the map. A distinct active
    // caller has been parked there before the move. The caller can be
    // either endpoint or neither, including a sibling-to-sibling move.
    proof fn parked_move(rows: ApiRows, active: Seq<int>, caller: usize,
                         from: usize, to: usize, n: int)
        requires
            rows.dom().contains(caller), rows.dom().contains(from), rows.dom().contains(to),
            from != to, 0 < n <= (if from == caller { active } else { rows[from] }).len(),
        ensures ({
            let parked = if from == caller { rows } else { rows.insert(caller, active) };
            let src = if from == caller { active } else { parked[from] };
            let start = src.len() - n;
            let delivered = parked.insert(to, parked[to] + src.skip(start));
            let stored = if from == caller { delivered }
                else { delivered.insert(from, src.take(start)) };
            let resumed = if from == caller { src.take(start) } else { stored[caller] };
            let final_rows = if from == caller { stored }
                else { stored.insert(caller, rows[caller]) };
            let visible = transfer_rows(rows.insert(caller, active), from, to, n);
            &&& final_rows[caller] == rows[caller]
            &&& final_rows.insert(caller, resumed) == visible
            &&& caller != from && caller != to ==> resumed == active
        }),
    {
        let parked = if from == caller { rows } else { rows.insert(caller, active) };
        let src = if from == caller { active } else { parked[from] };
        let start = src.len() - n;
        let delivered = parked.insert(to, parked[to] + src.skip(start));
        let stored = if from == caller { delivered }
            else { delivered.insert(from, src.take(start)) };
        let resumed = if from == caller { src.take(start) } else { stored[caller] };
        let final_rows = if from == caller { stored }
            else { stored.insert(caller, rows[caller]) };
        assert(final_rows.insert(caller, resumed) =~=
            transfer_rows(rows.insert(caller, active), from, to, n));
    }
}
