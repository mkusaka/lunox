//! A single published C userdata block, automatic GC admission, and
//! reclamation at the client boundary. The allocator and collector
//! supply outcomes; these projections track the surrounding protocol.
use vstd::prelude::*;

verus! {
    // retry_resize retries once after an emergency request. The C
    // handle counter advances only after a backing allocation succeeds.
    fn allocate_userdata(
        counter: &mut i64, valid_size: bool, first_ok: bool, retry_ok: bool,
    ) -> (out: (Option<i64>, bool))
        requires 0 <= *old(counter),
        ensures
            out.1 == (valid_size && *old(counter) < i64::MAX && !first_ok),
            out.0.is_some() == (
                valid_size && *old(counter) < i64::MAX && (first_ok || retry_ok)
            ),
            out.0.is_some() ==> out.0.unwrap() == *final(counter)
                && *final(counter) == *old(counter) + 1,
            out.0.is_none() ==> *final(counter) == *old(counter),
    {
        if !valid_size || *counter == i64::MAX {
            return (None, false);
        }
        if !first_ok && !retry_ok {
            return (None, true);
        }
        *counter += 1;
        (Some(*counter), !first_ok)
    }

    fn userdata_charge(payload: usize, slots: usize) -> (bytes: usize)
        requires slots <= 65_535,
        ensures bytes == if payload + slots * 16 <= usize::MAX {
            payload + slots * 16
        } else {
            usize::MAX as int
        },
    {
        payload.saturating_add(slots * 16)
    }

    spec fn charged_debt(debt: usize, bytes: usize) -> int {
        if debt + bytes <= usize::MAX { debt + bytes } else { usize::MAX as int }
    }

    fn host_allocation_due(
        paused: bool, finalizing: bool, channel: bool, debt: &mut usize,
        bytes: usize, threshold: usize,
    ) -> (due: bool)
        ensures
            due == (!paused && !finalizing && channel
                && charged_debt(*old(debt), bytes) >= threshold),
            !paused && !finalizing && channel ==> *final(debt) == charged_debt(*old(debt), bytes),
            paused || finalizing || !channel ==> *final(debt) == *old(debt),
    {
        if paused || finalizing || !channel {
            return false;
        }
        *debt = debt.saturating_add(bytes);
        *debt >= threshold
    }

    // Tables return a negative, still-valid identity when an automatic
    // step is due. The client first publishes the positive identity,
    // and requests tablegc only if that registration succeeds.
    fn table_wire_identity(identity: i64, due: bool) -> (wire: i64)
        requires identity >= 3,
        ensures wire != i64::MIN, wire == if due { -identity } else { identity as int },
    {
        if due { -identity } else { identity }
    }

    fn table_identity(wire: i64) -> (key: i64)
        ensures key == if wire == i64::MIN {
            0int
        } else if wire < 0 {
            -(wire as int)
        } else {
            wire as int
        },
    {
        if wire == i64::MIN { 0 } else if wire < 0 { -wire } else { wire }
    }

    fn table_gc_followup(wire: i64, registration_accepted: bool) -> (out: (i64, bool))
        requires wire != i64::MIN, wire <= -3 || wire >= 3,
        ensures
            out.0 >= 3,
            out.0 == if wire < 0 { -wire } else { wire as int },
            out.1 == (registration_accepted && wire < 0),
    {
        let id = table_identity(wire);
        (id, registration_accepted && wire < 0)
    }

    // Expose the compact stack prefix and the already-published
    // userdata to the collector. A collection may change the debt;
    // it does not own the caller's root prefix or previous GC top.
    fn automatic_checkpoint(
        ordinary: bool, paused: bool, finalizing: bool, channel: bool,
        prefix: usize, stack: &[u64], published: u64,
        roots: &mut Vec<u64>, top: &mut Option<(usize, bool)>,
        debt: &mut usize, bytes: usize, threshold: usize, post_step_debt: usize,
    ) -> (planned_top: Option<usize>)
        requires
            stack@.len() > 0, stack@.last() == published,
            prefix + 1 + stack@.len() <= usize::MAX,
            old(roots)@.len() + stack@.len() <= usize::MAX,
        ensures ({
            let enabled = ordinary && !paused && !finalizing && channel;
            let charged = charged_debt(*old(debt), bytes);
            &&& final(roots)@ == old(roots)@
            &&& *final(top) == *old(top)
            &&& planned_top.is_some() == (enabled && charged >= threshold)
            &&& planned_top.is_some() ==> planned_top.unwrap() == prefix + 1 + stack@.len()
                && *final(debt) == post_step_debt
            &&& enabled && planned_top.is_none() ==> *final(debt) == charged
            &&& !enabled ==> *final(debt) == *old(debt)
        }),
    {
        if !ordinary || !host_allocation_due(paused, finalizing, channel, debt, bytes, threshold) {
            return None;
        }
        let top_for_step = prefix + 1 + stack.len();
        let previous = *top;
        *top = Some((top_for_step, false));
        let mark = roots.len();
        let mut i = 0;
        while i < stack.len()
            invariant
                i <= stack@.len(), mark == old(roots)@.len(),
                mark + stack@.len() <= usize::MAX,
                roots@ == old(roots)@ + stack@.take(i as int),
            decreases stack.len() - i,
        {
            roots.push(stack[i]);
            assert(stack@.take(i as int).push(stack@[i as int]) =~= stack@.take(i as int + 1));
            i += 1;
        }
        assert(stack@.take(i as int) =~= stack@);
        assert(roots@.last() == published);
        // Model host_gc_step(0) as an arbitrary resulting debt.
        *debt = post_step_debt;
        roots.truncate(mark);
        assert(roots@ =~= old(roots)@);
        *top = previous;
        Some(top_for_step)
    }

    // The zero-byte followup recomputes due; it cannot charge the
    // table twice. It also cannot step after a rejected identity.
    fn confirm_table_checkpoint(
        id: i64, initial_due: bool, registration_accepted: bool, paused: bool,
        finalizing: bool, channel: bool, debt: &mut usize, threshold: usize,
    ) -> (step: bool)
        requires id >= 3,
        ensures
            *final(debt) == *old(debt),
            step == (initial_due && registration_accepted && !paused && !finalizing
                && channel && *old(debt) >= threshold),
    {
        let wire = table_wire_identity(id, initial_due);
        let (_, request) = table_gc_followup(wire, registration_accepted);
        request && host_allocation_due(paused, finalizing, channel, debt, 0, threshold)
    }

    // For custom allocators, zero-length reservations are skipped.
    // A refused part or worker commit prevents the automatic step.
    fn custom_table_checkpoint(
        identity_accepted: bool, array_bytes: usize, hash_bytes: usize,
        array_accepted: bool, hash_accepted: bool, committed: bool,
        paused: bool, finalizing: bool, channel: bool, debt: &mut usize, threshold: usize,
    ) -> (out: (bool, bool))
        ensures ({
            let ready = identity_accepted && (array_bytes == 0 || array_accepted)
                && (hash_bytes == 0 || hash_accepted);
            let bytes = if array_bytes + hash_bytes <= usize::MAX {
                array_bytes + hash_bytes
            } else {
                usize::MAX as int
            };
            let charged = if *old(debt) + bytes <= usize::MAX {
                *old(debt) + bytes
            } else {
                usize::MAX as int
            };
            &&& out.0 == ready
            &&& out.1 == (ready && committed && !paused && !finalizing && channel
                && charged >= threshold)
            &&& !(ready && committed) ==> *final(debt) == *old(debt)
        }),
    {
        let ready = identity_accepted && (array_bytes == 0 || array_accepted)
            && (hash_bytes == 0 || hash_accepted);
        let due = ready && committed && host_allocation_due(paused, finalizing, channel,
            debt, array_bytes.saturating_add(hash_bytes), threshold);
        (ready, due)
    }

    enum ReservationReply {
        Reserved,
        Deferred,
        Invalid,
    }

    spec fn valid_reservation(reply: ReservationReply, stack: i64, frames: i64, empty: bool)
        -> bool
    {
        !matches!(reply, ReservationReply::Invalid) && empty && 720 <= stack <= 16_000_080
            && stack % 16 == 0 && frames >= 0 && frames % 64 == 0
    }

    // Automatic collection uses a negative wire top; the client does
    // not run the enclosing lua_gc stack shrink in that case.
    fn accept_finalizer_reply(
        top: usize, reply: ReservationReply, stack: i64, frames: i64, empty: bool,
        ledger: &mut (i64, i64),
    ) -> (accepted: (Option<i64>, Result<bool, ()>))
        requires 0 < top,
        ensures
            accepted.0.is_some() == (top <= 1_000_000),
            accepted.0.is_some() ==> accepted.0.unwrap() == -(top as int),
            top > 1_000_000 ==> accepted.1 == Ok(false) && *final(ledger) == *old(ledger),
            top <= 1_000_000 && !valid_reservation(reply, stack, frames, empty) ==>
                accepted.1 == Err(()) && *final(ledger) == *old(ledger),
            top <= 1_000_000 && valid_reservation(reply, stack, frames, empty) ==>
                accepted.1 == Ok(matches!(reply, ReservationReply::Reserved))
                    && *final(ledger) == (stack, frames),
    {
        if top > 1_000_000 {
            return (None, Ok(false));
        }
        let wire = Some(-(top as i64));
        if matches!(reply, ReservationReply::Invalid) || !empty || stack < 720
            || stack > 16_000_080 || stack % 16 != 0 || frames < 0 || frames % 64 != 0
        {
            return (wire, Err(()));
        }
        *ledger = (stack, frames);
        (wire, Ok(matches!(reply, ReservationReply::Reserved)))
    }

    fn finalize_reservation(
        mut fresh: Vec<usize>, deferred: &mut Vec<usize>, accepted: Result<bool, ()>,
    ) -> (ready: Vec<usize>)
        requires fresh@.len() + old(deferred)@.len() <= usize::MAX,
        ensures
            accepted == Ok(true) ==> ready@ == fresh@ + old(deferred)@ && final(deferred)@.len() == 0,
            accepted != Ok(true) ==> ready@.len() == 0 && final(deferred)@ == fresh@ + old(deferred)@,
    {
        if fresh.is_empty() {
            std::mem::swap(&mut fresh, deferred);
        } else {
            fresh.append(deferred);
        }
        if accepted != Ok(true) {
            *deferred = fresh;
            Vec::new()
        } else {
            fresh
        }
    }

    fn retain_refused_finalizer(
        fresh: Vec<usize>, deferred: &mut Vec<usize>, object: usize, top: usize,
        reply: ReservationReply, stack: i64, frames: i64, empty: bool,
        ledger: &mut (i64, i64),
    )
        requires
            0 < top,
            fresh@.len() + old(deferred)@.len() <= usize::MAX,
            fresh@.contains(object) || old(deferred)@.contains(object),
            top > 1_000_000 || !valid_reservation(reply, stack, frames, empty)
                || matches!(reply, ReservationReply::Deferred),
        ensures final(deferred)@ == fresh@ + old(deferred)@
            && final(deferred)@.contains(object),
    {
        let (_, accepted) = accept_finalizer_reply(top, reply, stack, frames, empty, ledger);
        let ghost incoming = fresh@;
        let ghost saved = deferred@;
        let pending = finalize_reservation(fresh, deferred, accepted);
        assert(pending@.len() == 0);
        proof {
            if incoming.contains(object) {
                let ghost i = choose |i:int| 0 <= i < incoming.len() && #[trigger] incoming[i] == object;
                assert(deferred@[i] == object);
            } else {
                let ghost i = choose |i:int| 0 <= i < saved.len() && #[trigger] saved[i] == object;
                assert(deferred@[incoming.len() + i] == object);
            }
            assert(deferred@.contains(object));
        }
    }

    // A sweep removes one worker mapping before enqueueing the wire
    // handle. Eligibility comes from marking and pending finalizers.
    fn retire_userdata(
        worker: &mut Option<i64>, queue: &mut Vec<i64>,
        eligible: bool,
    )
        requires old(queue)@.len() < usize::MAX,
        ensures
            eligible ==> final(worker).is_none(),
            !eligible ==> *final(worker) == *old(worker),
            eligible && old(worker).is_some() ==>
                final(queue)@ == old(queue)@.push((*old(worker)).unwrap()),
            !(eligible && old(worker).is_some()) ==> final(queue)@ == old(queue)@,
    {
        if eligible {
            if let Some(handle) = worker.take() {
                queue.push(handle);
            }
        }
    }

    // The pointer token and original size are client-side. Both normal
    // disposal and rollback of a rejected publication unlink first.
    struct Block {
        handle: i64,
        address: usize,
        bytes: usize,
    }

    fn unlink_userdata(client: &mut Option<Block>, handle: i64) -> (release: (usize, usize))
        requires old(client).is_some(), (*old(client)).unwrap().handle == handle, handle > 0,
        ensures
            final(client).is_none(),
            release == ((*old(client)).unwrap().address, (*old(client)).unwrap().bytes),
    {
        let obj = client.take().unwrap();
        (obj.address, obj.bytes)
    }

    // Rejecting the unpublished worker request and collecting an already
    // published object are distinct routes. After an admitted sweep,
    // draining a completed request releases exactly this backing block.
    fn settle_userdata(
        client: &mut Option<Block>, worker: &mut Option<i64>,
        published: bool, eligible: bool, request_completed: bool, swept: bool,
    ) -> (release: Option<(usize, usize)>)
        requires
            old(client).is_some(), (*old(client)).unwrap().handle > 0,
            published ==> *old(worker) == Some((*old(client)).unwrap().handle),
            !published ==> old(worker).is_none(),
            published && eligible ==> request_completed && swept,
        ensures
            release.is_some() == (!published || eligible),
            release.is_some() ==> final(client).is_none() && final(worker).is_none()
                && release.unwrap() == ((*old(client)).unwrap().address, (*old(client)).unwrap().bytes),
            release.is_none() ==> *final(client) == *old(client) && *final(worker) == *old(worker),
    {
        if !published {
            let handle = client.as_ref().unwrap().handle;
            return Some(unlink_userdata(client, handle));
        }
        let mut released = Vec::new();
        retire_userdata(worker, &mut released, eligible);
        if request_completed && swept {
            if let Some(handle) = released.pop() {
                return Some(unlink_userdata(client, handle));
            }
        }
        None
    }

    const SHORT_STRING: usize = 40;

    spec fn abi_string_charge(len: usize, fresh: bool) -> int {
        if !fresh {
            0
        } else {
            let bytes = len as int + if len <= SHORT_STRING { 25int } else { 33int };
            if bytes <= usize::MAX { bytes } else { usize::MAX as int }
        }
    }

    fn string_charge(len: usize, published: bool, memory_error: bool) -> (bytes: usize)
        requires usize::BITS <= 64,
        ensures bytes == abi_string_charge(len, !published && !memory_error),
    {
        let fresh = !published && !memory_error;
        let bytes = if !fresh {
            0u128
        } else {
            let offset = if len <= 40 { 24 } else { 32 };
            offset + len as u128 + 1
        };
        match usize::try_from(bytes) {
            Ok(size) => size,
            Err(_) => usize::MAX,
        }
    }

    enum StringPush {
        Binary,
        CString,
        NullCString,
        FieldKey,
    }

    spec fn push_bytes(mode: StringPush, len: usize, published: bool, memory_error: bool) -> int {
        match mode {
            StringPush::Binary | StringPush::CString => abi_string_charge(len, !published && !memory_error),
            StringPush::NullCString | StringPush::FieldKey => 0,
        }
    }

    // Public pushes ask for an admission hint; a private field key
    // disables the charge and the hint. A null C string pushes nil
    // and checks existing debt without creating a string.
    fn plan_string_push(
        mode: StringPush, len: usize, published: bool, memory_error: bool,
        paused: bool, finalizing: bool, channel: bool, debt: &mut usize, threshold: usize,
    ) -> (hint: bool)
        requires usize::BITS <= 64,
        ensures ({
            let enabled = !matches!(mode, StringPush::FieldKey) && !paused && !finalizing && channel;
            let bytes = push_bytes(mode, len, published, memory_error);
            let sum = *old(debt) + bytes;
            let charged = if sum <= usize::MAX { sum } else { usize::MAX as int };
            &&& hint == (enabled && charged >= threshold)
            &&& *final(debt) == if enabled { charged } else { *old(debt) as int }
        }),
    {
        let bytes = match mode {
            StringPush::FieldKey => return false,
            StringPush::NullCString => 0,
            StringPush::Binary | StringPush::CString => string_charge(len, published, memory_error),
        };
        host_allocation_due(paused, finalizing, channel, debt, bytes, threshold)
    }

    // An ordinary new export can fail in the C allocator. The client
    // drains the payload and forgets the failing copy ID before a
    // single emergency retry. A cached or permanent copy needs neither.
    fn accept_string_export(
        existing: bool, first_ok: bool, retry_ok: bool,
    ) -> (out: (bool, bool, usize))
        ensures
            out.0 == (existing || first_ok || retry_ok),
            out.1 == (!existing && !first_ok),
            out.2 == if existing || first_ok { 0int } else if retry_ok { 1int } else { 2int },
    {
        if existing || first_ok {
            (true, false, 0)
        } else if retry_ok {
            (true, true, 1)
        } else {
            (false, true, 2)
        }
    }

    // lua_tostring must finish publishing the pointer before the
    // allocationgc request. That request charges zero and checks
    // whether the collector is still due after intervening work.
    fn confirm_string_checkpoint(
        mode: StringPush, hint: bool, export_ok: bool, paused: bool, finalizing: bool,
        channel: bool, debt: &mut usize, threshold: usize,
    ) -> (step: bool)
        ensures
            *final(debt) == *old(debt),
            step == (hint && !matches!(mode, StringPush::FieldKey)
                && (matches!(mode, StringPush::NullCString) || export_ok)
                && !paused && !finalizing && channel && *old(debt) >= threshold),
    {
        let request = match mode {
            StringPush::FieldKey => false,
            StringPush::NullCString => hint,
            StringPush::Binary | StringPush::CString => hint && export_ok,
        };
        request && host_allocation_due(paused, finalizing, channel, debt, 0, threshold)
    }

    fn finish_string_push(
        mode: StringPush, hint: bool, existing: bool, first_ok: bool, retry_ok: bool,
        paused: bool, finalizing: bool, channel: bool, debt: &mut usize, threshold: usize,
    ) -> (out: (bool, bool))
        requires !matches!(mode, StringPush::FieldKey),
        ensures
            *final(debt) == *old(debt),
            out.0 == (matches!(mode, StringPush::NullCString)
                || existing || first_ok || retry_ok),
            out.1 == (out.0 && hint && !matches!(mode, StringPush::FieldKey)
                && !paused && !finalizing && channel && *old(debt) >= threshold),
    {
        let exported = match mode {
            StringPush::NullCString => true,
            StringPush::FieldKey => false,
            StringPush::Binary | StringPush::CString =>
                accept_string_export(existing, first_ok, retry_ok).0,
        };
        let step = confirm_string_checkpoint(mode, hint, exported, paused, finalizing, channel,
            debt, threshold);
        (exported, step)
    }


    fn restart_host_gc(
        host: bool, paused: &mut bool, debt: &mut usize,
        credit: &mut Option<u64>, threshold: usize,
    )
        ensures
            !*final(paused),
            *final(debt) == if host { threshold } else { *old(debt) },
            *final(credit) == if host && old(credit).is_some() { Some(0) } else { *old(credit) },
    {
        *paused = false;
        if host {
            *debt = threshold;
            if credit.is_some() {
                *credit = Some(0);
            }
        }
    }

    // Wrapper allocation is independent of the external payload. A
    // rejected request frees an owned payload once and leaves a
    // borrowed payload untouched, without a publication checkpoint.
    fn publish_external(
        owned: bool, header_ok: bool, worker_accepted: bool, len: usize,
    ) -> (out: (Option<usize>, Option<usize>))
        requires len < usize::MAX,
        ensures
            out.0.is_some() == (header_ok && worker_accepted),
            out.0.is_some() ==> out.0.unwrap() == if owned { 48int } else { 32int },
            out.1.is_some() == (owned && !(header_ok && worker_accepted)),
            out.1.is_some() ==> out.1.unwrap() == len + 1,
            out.0.is_some() ==> out.1.is_none(),
    {
        if header_ok && worker_accepted {
            (Some(if owned { 48 } else { 32 }), None)
        } else if owned {
            (None, Some(len + 1))
        } else {
            (None, None)
        }
    }

    fn external_allocation_due(
        owned: bool, header_ok: bool, worker_accepted: bool, len: usize,
        paused: bool, finalizing: bool, channel: bool, debt: &mut usize, threshold: usize,
    ) -> (due: bool)
        requires len < usize::MAX,
        ensures
            due == (header_ok && worker_accepted && !paused && !finalizing && channel
                && charged_debt(*old(debt), if owned { 48usize } else { 32usize }) >= threshold),
            !header_ok || !worker_accepted ==> *final(debt) == *old(debt),
    {
        let (charge, _) = publish_external(owned, header_ok, worker_accepted, len);
        if let Some(bytes) = charge {
            host_allocation_due(paused, finalizing, channel, debt, bytes, threshold)
        } else {
            false
        }
    }

    enum ConvertibleSlot {
        Int(u64),
        Float(u64),
        Export(u64),
    }

    fn number_reply_flags(kind: u64, step: u64) -> (flags: u64)
        requires kind <= 1, step <= 1,
        ensures flags == kind + 2 * step,
    {
        let flags = kind | (step << 1);
        assert(kind <= 1 && step <= 1 ==> flags == kind + 2 * step) by (bit_vector)
            requires flags == (kind | (step << 1));
        flags
    }

    fn decode_number_reply(flags: u64, payload_len: usize) -> (out: Option<(bool, bool)>)
        ensures
            out.is_some() == (flags <= 3 && payload_len == 8),
            out.is_some() ==> out.unwrap().0 == (flags == 1 || flags == 3)
                && out.unwrap().1 == (flags >= 2),
    {
        if flags > 3 || payload_len != 8 {
            return None;
        }
        let float = flags & 1 != 0;
        let due = flags & 2 != 0;
        assert(flags <= 3 ==> ((flags & 1 != 0) == (flags == 1 || flags == 3))
            && ((flags & 2 != 0) == (flags >= 2))) by (bit_vector);
        Some((float, due))
    }

    // The eight-byte reply carries the original number unchanged. Only
    // a confirmed export commits its temporary string to the target.
    fn settle_numeric_string(
        bits: u64, float: bool, due: bool, text: u64,
        existing: bool, first_ok: bool, retry_ok: bool,
    ) -> (out: (ConvertibleSlot, bool))
        ensures
            existing || first_ok || retry_ok ==> out == (ConvertibleSlot::Export(text), due),
            !existing && !first_ok && !retry_ok ==> out == (
                if float { ConvertibleSlot::Float(bits) } else { ConvertibleSlot::Int(bits) },
                false
            ),
    {
        let flags = number_reply_flags(if float { 1 } else { 0 }, if due { 1 } else { 0 });
        let (original_float, checkpoint) = decode_number_reply(flags, 8).unwrap();
        let accepted = accept_string_export(existing, first_ok, retry_ok).0;
        if accepted {
            (ConvertibleSlot::Export(text), checkpoint)
        } else if original_float {
            (ConvertibleSlot::Float(bits), false)
        } else {
            (ConvertibleSlot::Int(bits), false)
        }
    }


    fn complete_numeric_checkpoint(
        bits: u64, float: bool, due: bool, text: u64,
        existing: bool, first_ok: bool, retry_ok: bool,
        paused: bool, finalizing: bool, channel: bool, debt: &mut usize, threshold: usize,
    ) -> (out: (ConvertibleSlot, bool))
        ensures
            *final(debt) == *old(debt),
            out.1 == ((existing || first_ok || retry_ok) && due && !paused
                && !finalizing && channel && *old(debt) >= threshold),
            !existing && !first_ok && !retry_ok ==> out.0 ==
                if float { ConvertibleSlot::Float(bits) } else { ConvertibleSlot::Int(bits) },
    {
        let (slot, checkpoint) =
            settle_numeric_string(bits, float, due, text, existing, first_ok, retry_ok);
        let step = checkpoint && host_allocation_due(paused, finalizing, channel, debt, 0, threshold);
        (slot, step)
    }


    const REGISTRY_INDEX: i64 = -(i32::MAX as i64 / 2 + 1000);

    spec fn absolute_stack_index(index: i64, top: nat) -> int {
        if index < 0 {
            if top + index + 1 > 0 { top + index + 1 } else { 0 }
        } else {
            index as int
        }
    }

    // Ordinary API indices use the current top for negative entries.
    // Upvalue pseudo-indices resolve separately through shared cells.
    fn numeric_restore_index(index: i64, top: usize) -> (slot: Option<usize>)
        requires index > REGISTRY_INDEX, top <= i64::MAX,
        ensures ({
            let absolute = absolute_stack_index(index, top as nat);
            &&& slot.is_some() == (1 <= absolute <= top)
            &&& slot.is_some() ==> slot.unwrap() == absolute - 1
        }),
    {
        let absolute = if index < 0 { (top as i64 + index + 1).max(0) } else { index };
        if absolute < 1 || absolute > top as i64 {
            None
        } else {
            Some((absolute - 1) as usize)
        }
    }

    // Wire bytes have already been read. The length and kind checks
    // precede ApiStack::put; resolution failure is also non-mutating.
    fn restore_number_slot(
        stack: &mut Vec<ConvertibleSlot>, index: i64, kind: i64, payload_len: usize, bits: u64,
    ) -> (restored: bool)
        requires index > REGISTRY_INDEX, old(stack)@.len() <= i64::MAX,
        ensures ({
            let absolute = absolute_stack_index(index, old(stack)@.len());
            &&& restored == ((kind == 0 || kind == 1) && payload_len == 8
                && 1 <= absolute <= old(stack)@.len())
            &&& final(stack)@.len() == old(stack)@.len()
            &&& !restored ==> final(stack)@ == old(stack)@
            &&& restored ==> final(stack)@ == old(stack)@.update(absolute - 1,
                if kind == 0 { ConvertibleSlot::Int(bits) } else { ConvertibleSlot::Float(bits) })
        }),
    {
        if payload_len != 8 {
            return false;
        }
        let number = match kind {
            0 => ConvertibleSlot::Int(bits),
            1 => ConvertibleSlot::Float(bits),
            _ => return false,
        };
        let Some(slot) = numeric_restore_index(index, stack.len()) else {
            return false;
        };
        stack.set(slot, number);
        true
    }

    // Emergency collection runs with finalizers busy. Its heap changes
    // and post-collection threshold are inputs to the debt transition.
    // A due checkpoint with deferred work is primed at the new threshold.
    fn emergency_preserve_checkpoint(
        peer: bool, paused: bool, debt: &mut usize, before_threshold: usize,
        after_debt: usize, after_threshold: usize, deferred: bool,
    ) -> (preserved: bool)
        ensures
            preserved == (peer && !paused && *old(debt) >= before_threshold && deferred),
            *final(debt) == if preserved { after_threshold } else { after_debt },
    {
        let checkpoint_due = peer && !paused && *debt >= before_threshold;
        *debt = after_debt;
        if checkpoint_due && deferred {
            *debt = after_threshold;
            true
        } else {
            false
        }
    }

    // An ordinary numeric conversion produces an admission hint before
    // the first export. A refused copy can consume that debt while
    // collecting. Retaining the checkpoint allows a successful retry
    // to take the zero-charge checkpoint; a terminal failure cannot.
    fn retry_numeric_checkpoint(
        hint: bool, peer: bool, paused: bool, debt: &mut usize, before_threshold: usize,
        after_debt: usize, after_threshold: usize, deferred: bool,
        retry_accepted: bool, channel: bool,
    ) -> (step: bool)
        ensures ({
            let kept = peer && !paused && *old(debt) >= before_threshold && deferred;
            let expected_debt = if kept { after_threshold } else { after_debt };
            &&& *final(debt) == expected_debt
            &&& step == (hint && retry_accepted && channel && !paused && expected_debt >= after_threshold)
            &&& kept && hint && retry_accepted && channel ==> step
            &&& !retry_accepted ==> !step
        }),
    {
        emergency_preserve_checkpoint(peer, paused, debt, before_threshold, after_debt,
            after_threshold, deferred);
        hint && retry_accepted && host_allocation_due(paused, false, channel, debt, 0, after_threshold)
    }

    fn restore_failed_numeric_retry(
        stack: &mut Vec<ConvertibleSlot>, index: i64, bits: u64, float: bool, text: u64,
        due: bool, retry_accepted: bool,
    ) -> (step_hint: bool)
        requires
            index > REGISTRY_INDEX, old(stack)@.len() <= i64::MAX,
            1 <= absolute_stack_index(index, old(stack)@.len()) <= old(stack)@.len(),
            old(stack)@[absolute_stack_index(index, old(stack)@.len()) - 1] == ConvertibleSlot::Export(text),
        ensures ({
            let slot = absolute_stack_index(index, old(stack)@.len()) - 1;
            &&& step_hint == (due && retry_accepted)
            &&& retry_accepted ==> final(stack)@ == old(stack)@
            &&& !retry_accepted ==> final(stack)@ == old(stack)@.update(slot,
                if float { ConvertibleSlot::Float(bits) } else { ConvertibleSlot::Int(bits) })
        }),
    {
        if retry_accepted {
            due
        } else {
            let kind = if float { 1 } else { 0 };
            let restored = restore_number_slot(stack, index, kind, 8, bits);
            assert(restored);
            false
        }
    }


    // Pseudo-indices name closure slots, which can alias a shared cell.
    // A failed numeric upvalue export restores that cell directly.
    fn restore_number_upvalue(
        upvalues: &[usize], cells: &mut Vec<ConvertibleSlot>, index: i64,
        kind: i64, payload_len: usize, bits: u64,
    ) -> (restored: bool)
        requires
            index < REGISTRY_INDEX,
            forall |i:int| 0 <= i < upvalues@.len() ==> #[trigger] upvalues@[i] < old(cells)@.len(),
        ensures ({
            let pos = REGISTRY_INDEX - 1 - index;
            let number = if kind == 0 { ConvertibleSlot::Int(bits) } else { ConvertibleSlot::Float(bits) };
            &&& restored == ((kind == 0 || kind == 1) && payload_len == 8 && pos < upvalues@.len())
            &&& !restored ==> final(cells)@ == old(cells)@
            &&& restored ==> final(cells)@ == old(cells)@.update(upvalues@[pos] as int, number)
            &&& restored ==> forall |i:int| 0 <= i < upvalues@.len() ==>
                #[trigger] final(cells)@[upvalues@[i] as int] ==
                    if upvalues@[i] == upvalues@[pos] { number } else { old(cells)@[upvalues@[i] as int] }
        }),
    {
        if payload_len != 8 {
            return false;
        }
        let number = match kind {
            0 => ConvertibleSlot::Int(bits),
            1 => ConvertibleSlot::Float(bits),
            _ => return false,
        };
        let offset = REGISTRY_INDEX - 1 - index;
        let count = upvalues.len();
        assert(offset >= 0);
        assert(count == upvalues@.len());
        let Ok(pos) = usize::try_from(offset) else {
            assert(offset >= upvalues@.len());
            return false;
        };
        if pos >= count {
            return false;
        }
        let cell = upvalues[pos];
        cells.set(cell, number);
        assert forall |i:int| 0 <= i < upvalues@.len() implies
            #[trigger] cells@[upvalues@[i] as int] ==
                if upvalues@[i] == cell { number } else { old(cells)@[upvalues@[i] as int] } by {
            assert(upvalues@[i] < old(cells)@.len());
        }
        true
    }

    fn settle_upvalue_number_retry(
        upvalues: &[usize], cells: &mut Vec<ConvertibleSlot>, index: i64,
        original_bits: u64, float: bool, due: bool, text: u64, retry_ok: bool,
    ) -> (followup: bool)
        requires
            index < REGISTRY_INDEX, REGISTRY_INDEX - 1 - index < upvalues@.len(),
            forall |i:int| 0 <= i < upvalues@.len() ==> #[trigger] upvalues@[i] < old(cells)@.len(),
            old(cells)@[upvalues@[REGISTRY_INDEX - 1 - index] as int] == ConvertibleSlot::Export(text),
        ensures ({
            let pos = REGISTRY_INDEX - 1 - index;
            let original = if float { ConvertibleSlot::Float(original_bits) }
                else { ConvertibleSlot::Int(original_bits) };
            &&& followup == (due && retry_ok)
            &&& retry_ok ==> final(cells)@ == old(cells)@
            &&& !retry_ok ==> final(cells)@ == old(cells)@.update(upvalues@[pos] as int, original)
        }),
    {
        if retry_ok {
            due
        } else {
            let kind = if float { 1 } else { 0 };
            let restored = restore_number_upvalue(upvalues, cells, index, kind, 8, original_bits);
            assert(restored);
            false
        }
    }

    struct ExportedBytes {
        identity: i64,
        address: usize,
        length: usize,
    }

    enum ReacquiredSlot {
        Bytes(ExportedBytes),
        Other,
    }

    // Once a callback can replace the value, the old buffer is no longer
    // used for the result. The post-GC type check avoids coercing a number
    // written by a finalizer a second time.
    fn copy_result_after_gc(
        previous: ExportedBytes, collect: bool, current: ReacquiredSlot, export_ok: bool,
    ) -> (returned: Result<Option<ExportedBytes>, ()>)
        ensures
            !collect ==> returned == Ok(Some(previous)),
            collect ==> returned == match current {
                ReacquiredSlot::Bytes(text) => if export_ok { Ok(Some(text)) } else { Err(()) },
                ReacquiredSlot::Other => Ok(None),
            },
    {
        if !collect {
            return Ok(Some(previous));
        }
        match current {
            ReacquiredSlot::Bytes(text) => if export_ok { Ok(Some(text)) } else { Err(()) },
            ReacquiredSlot::Other => Ok(None),
        }
    }


    enum PreallocationRequest {
        NewThread,
        ExistingThread,
        LoadTop,
        StackTop,
        ParserAnchor,
    }

    // Only these public operations request the zero-charge checkpoint.
    // Looking up an existing thread or publishing the private parser
    // anchor must not start a second automatic collection.
    fn check_preallocation(
        op: PreallocationRequest, paused: bool, finalizing: bool, channel: bool,
        debt: &mut usize, threshold: usize,
    ) -> (step: bool)
        ensures
            *final(debt) == *old(debt),
            step == (
                matches!(op, PreallocationRequest::NewThread | PreallocationRequest::LoadTop)
                && !paused && !finalizing && channel && *old(debt) >= threshold
            ),
    {
        if matches!(op, PreallocationRequest::NewThread | PreallocationRequest::LoadTop) {
            host_allocation_due(paused, finalizing, channel, debt, 0, threshold)
        } else {
            false
        }
    }

    // Use the post-checkpoint thread counter and caller stack. A
    // refused worker allocation never publishes a new thread ID.
    fn allocate_thread_after_step(
        stack: &mut Vec<u64>, next: &mut u64, accepted: bool,
    ) -> (child: Option<u64>)
        requires old(stack)@.len() < usize::MAX,
        ensures
            child.is_some() == (accepted && *old(next) < u64::MAX),
            child.is_some() ==> child.unwrap() == *final(next)
                && *final(next) == *old(next) + 1 && final(stack)@ == old(stack)@.push(child.unwrap()),
            child.is_none() ==> *final(next) == *old(next) && final(stack)@ == old(stack)@,
    {
        if !accepted {
            return None;
        }
        let id = next.checked_add(1)?;
        *next = id;
        stack.push(id);
        Some(id)
    }

    // The C wrapper and its initial stack allocate separately.
    // If the second operation is refused, the unpublished wrapper
    // is freed; the worker's rooted thread identity has not changed.
    fn finish_new_thread(
        worker_id: Option<u64>, wrapper_ok: bool, initial_stack_ok: bool,
    ) -> (out: (Option<u64>, bool))
        ensures
            out.0.is_some() == (worker_id.is_some() && wrapper_ok && initial_stack_ok),
            out.0.is_some() ==> out.0 == worker_id,
            out.1 == (worker_id.is_some() && wrapper_ok && !initial_stack_ok),
    {
        if worker_id.is_none() || !wrapper_ok {
            return (None, false);
        }
        if !initial_stack_ok {
            return (None, true);
        }
        (worker_id, false)
    }

    enum PreallocationEvent {
        Checkpoint,
        WorkerThread,
        CThreadWrapper,
        CThreadStack,
        FreeThreadWrapper,
        ProtectedParser,
        ParserAnchor,
        Reader,
    }

    fn newthread_preallocation(
        stack: &mut Vec<u64>, next: &mut u64, paused: bool, finalizing: bool,
        channel: bool, debt: &mut usize, threshold: usize,
        worker_ok: bool, wrapper_ok: bool, initial_stack_ok: bool,
    ) -> (out: (Option<u64>, Vec<PreallocationEvent>))
        requires old(stack)@.len() < usize::MAX,
        ensures ({
            let step = !paused && !finalizing && channel && *old(debt) >= threshold;
            let before = if step { seq![PreallocationEvent::Checkpoint] } else { Seq::empty() };
            let worker = worker_ok && *old(next) < u64::MAX;
            let wrapper = worker && wrapper_ok;
            &&& *final(debt) == *old(debt)
            &&& out.0.is_some() == (wrapper && initial_stack_ok)
            &&& worker ==> final(stack)@ == old(stack)@.push(*final(next))
                && *final(next) == *old(next) + 1
            &&& !worker ==> final(stack)@ == old(stack)@ && *final(next) == *old(next)
            &&& out.1@ == before + seq![PreallocationEvent::WorkerThread]
                + (if worker { seq![PreallocationEvent::CThreadWrapper] } else { Seq::empty() })
                + (if wrapper { seq![PreallocationEvent::CThreadStack] } else { Seq::empty() })
                + (if wrapper && !initial_stack_ok { seq![PreallocationEvent::FreeThreadWrapper] }
                   else { Seq::empty() })
        }),
    {
        let mut events = Vec::new();
        if check_preallocation(PreallocationRequest::NewThread, paused, finalizing, channel, debt, threshold) {
            events.push(PreallocationEvent::Checkpoint);
        }
        events.push(PreallocationEvent::WorkerThread);
        let worker_id = allocate_thread_after_step(stack, next, worker_ok);
        if worker_id.is_some() {
            events.push(PreallocationEvent::CThreadWrapper);
            if wrapper_ok {
                events.push(PreallocationEvent::CThreadStack);
            }
        }
        let (result, free) = finish_new_thread(worker_id, wrapper_ok, initial_stack_ok);
        if free {
            events.push(PreallocationEvent::FreeThreadWrapper);
        }
        (result, events)
    }

    // The load base comes from the current stack after loadtop has
    // completed. Opening the protected parser and reserving its anchor
    // happen later, and a refusal cannot reach the first reader.
    fn begin_protected_load(
        previous_top: usize, post_step_top: usize, paused: bool, finalizing: bool,
        channel: bool, debt: &mut usize, threshold: usize, anchor_ok: bool, reader: bool,
    ) -> (out: (usize, Vec<PreallocationEvent>))
        ensures ({
            let step = !paused && !finalizing && channel && *old(debt) >= threshold;
            let before = if step { seq![PreallocationEvent::Checkpoint] } else { Seq::empty() };
            &&& *final(debt) == *old(debt)
            &&& out.0 == if step { post_step_top } else { previous_top }
            &&& out.1@ == before + seq![PreallocationEvent::ProtectedParser, PreallocationEvent::ParserAnchor]
                + (if anchor_ok && reader { seq![PreallocationEvent::Reader] } else { Seq::empty() })
        }),
    {
        let mut events = Vec::new();
        let step = check_preallocation(PreallocationRequest::LoadTop, paused, finalizing, channel, debt, threshold);
        let base = if step {
            events.push(PreallocationEvent::Checkpoint);
            post_step_top
        } else {
            previous_top
        };
        events.push(PreallocationEvent::ProtectedParser);
        let repeat = check_preallocation(PreallocationRequest::ParserAnchor, paused, finalizing,
            channel, debt, threshold);
        assert(!repeat);
        events.push(PreallocationEvent::ParserAnchor);
        if anchor_ok && reader {
            events.push(PreallocationEvent::Reader);
        }
        (base, events)
    }

    // Keep one function or diagnostic immediately above the captured
    // post-checkpoint base, discarding any parser-owned excess slots.
    fn finish_protected_load(stack: &mut Vec<u64>, base: usize)
        requires base < old(stack)@.len(),
        ensures final(stack)@ == old(stack)@.take(base as int).push(old(stack)@.last()),
    {
        if stack.len() > base + 1 {
            let last = stack[stack.len() - 1];
            stack.set(base, last);
            stack.truncate(base + 1);
        }
        assert(stack@ =~= old(stack)@.take(base as int).push(old(stack)@.last()));
    }


    fn plan_closure_checkpoint(
        upvalues: usize, identity: i64, paused: bool, finalizing: bool,
        channel: bool, debt: &mut usize, threshold: usize,
    ) -> (wire: i64)
        requires upvalues <= 255, identity > 0, usize::MAX >= 4112,
        ensures
            upvalues == 0 ==> wire == 0 && *final(debt) == *old(debt),
            upvalues != 0 ==> (wire == identity || wire == -identity),
            upvalues != 0 ==> (wire < 0) == (!paused && !finalizing && channel
                && *final(debt) >= threshold),
            upvalues != 0 && !paused && !finalizing && channel
                ==> *final(debt) == charged_debt(*old(debt), (32 + upvalues * 16) as usize),
            upvalues != 0 && (paused || finalizing || !channel)
                ==> *final(debt) == *old(debt),
    {
        if upvalues == 0 {
            0
        } else if host_allocation_due(paused, finalizing, channel, debt,
            32 + upvalues * 16, threshold) {
            -identity
        } else {
            identity
        }
    }

    fn finish_closure_checkpoint(upvalues: usize, wire: i64, allocated: bool)
        -> (out: (Option<i64>, bool))
        ensures
            out.0.is_some() == (upvalues > 0 && allocated && wire != 0 && wire != i64::MIN),
            out.0.is_some() ==> out.0.unwrap() > 0,
            out.0.is_some() && wire < 0 ==> out.0.unwrap() as int == -(wire as int),
            out.0.is_some() && wire > 0 ==> out.0.unwrap() == wire,
            out.1 == (out.0.is_some() && wire < 0),
    {
        if upvalues == 0 || !allocated || wire == 0 || wire == i64::MIN {
            (None, false)
        } else {
            let published = if wire < 0 { -wire } else { wire };
            (Some(published), wire < 0)
        }
    }

    enum ClosureReservation {
        Refused,
        WorkerError,
        Published(i64),
    }

    // Once client storage is reserved, the protected worker request
    // either transfers it to the published C mapping or frees it.
    fn reserved_closure_checkpoint(
        upvalues: usize, first_ok: bool, retry_ok: bool, worker_error: bool, wire: i64,
    ) -> (out: (ClosureReservation, bool, usize, bool))
        requires
            0 < upvalues <= 255,
            !worker_error ==> wire != 0 && wire != i64::MIN,
        ensures
            out.1 == (first_ok || retry_ok),
            out.2 == if (first_ok || retry_ok) && worker_error { 1int } else { 0int },
            matches!(out.0, ClosureReservation::Refused) == (!first_ok && !retry_ok),
            matches!(out.0, ClosureReservation::WorkerError)
                == ((first_ok || retry_ok) && worker_error),
            matches!(out.0, ClosureReservation::Published(_))
                == ((first_ok || retry_ok) && !worker_error),
            out.3 == ((first_ok || retry_ok) && !worker_error && wire < 0),
    {
        if !first_ok && !retry_ok {
            // The worker does not receive the closure request, so it
            // cannot drain the upvalues on this edge.
            return (ClosureReservation::Refused, false, 0, false);
        }
        if worker_error {
            return (ClosureReservation::WorkerError, true, 1, false);
        }
        let (identity, step) = finish_closure_checkpoint(upvalues, wire, true);
        match identity {
            Some(identity) => (ClosureReservation::Published(identity), true, 0, step),
            None => unreachable!(),
        }
    }

    // Operand and result paths debit only after successfully publishing a
    // string at the active C concat scope's depth. The returned hint is ignored.
    fn concat_publication_debt(
        scope: Option<usize>, depth: usize, is_string: bool, published: bool,
        bytes: usize, paused: bool, finalizing: bool, channel: bool, debt: &mut usize,
        threshold: usize,
    )
        ensures
            *final(debt) == if scope == Some(depth) && is_string && published
                && bytes != 0 && !paused && !finalizing && channel {
                charged_debt(*old(debt), bytes)
            } else {
                *old(debt) as int
            },
    {
        let charge = if scope == Some(depth) && is_string { bytes } else { 0 };
        if published && charge != 0 {
            host_allocation_due(paused, finalizing, channel, debt, charge, threshold);
        }
    }

    fn finish_concat_checkpoint(
        scope: &mut Option<usize>, saved: Option<usize>, count: usize, succeeded: bool,
        paused: bool, finalizing: bool, channel: bool, debt: &mut usize, threshold: usize,
    ) -> (step: bool)
        ensures
            *final(scope) == saved,
            *final(debt) == *old(debt),
            step == (succeeded && count > 0 && !paused && !finalizing && channel
                && *old(debt) >= threshold),
    {
        *scope = saved;
        succeeded && count > 0
            && host_allocation_due(paused, finalizing, channel, debt, 0, threshold)
    }

    struct FormatScope {
        scratch_live: bool,
        local_handler: bool,
        local_varargs: bool,
        top: usize,
    }

    // The protected helper releases scratch and reinstates the enclosing
    // handler before either wrapper can request GC or propagate refusal.
    fn finish_format_checkpoint(
        scope: &mut FormatScope, saved_top: usize, exported: bool, hint: bool, copy_started: bool, variadic: bool,
    ) -> (out: (bool, bool))
        requires old(scope).local_varargs == variadic,
        ensures
            !final(scope).scratch_live && !final(scope).local_handler && !final(scope).local_varargs,
            !exported ==> final(scope).top == saved_top,
            exported ==> final(scope).top == old(scope).top,
            out.0 == ((exported && hint) || (!exported && !copy_started && !variadic)),
            out.1 == (!exported && variadic),
    {
        scope.local_handler = false;
        scope.scratch_live = false;
        if !exported {
            scope.top = saved_top;
        }
        if variadic {
            scope.local_varargs = false;
        }
        ((exported && hint) || (!exported && !copy_started && !variadic),
            !exported && variadic)
    }

}

// BEGIN userdata_create
// void *lua_newuserdatauv(lua_State *L,size_t size,int slots) {
//     lua_State *main=owner(L);
//     if (slots<0 || slots>65535 || shared(main)->next_object==INT64_MAX) {
//         lua_pushliteral(L,"invalid userdata size");lua_error(L);
//     }
//     size_t offset=userdata_offset((uint16_t)slots,_Alignof(HostAlign));
//     size_t bytes=userdata_bytes((uint16_t)slots,_Alignof(HostAlign),size);
//     if (!bytes) {
//         lua_pushliteral(L,"memory allocation error: block too big");lua_error(L);
//     }
//     HostObject *obj=retry_resize(L,NULL,LUA_TUSERDATA,bytes);
//     if (!obj) client_oom(L);
//     int64_t id=publish_userdata(L,obj,bytes,offset);
//     void *p=(unsigned char *)obj+offset;
//     if (size) memset(p,0,size);
//     request(L,"ud",size,slots,(const char *)&id,sizeof(id));
//     return p;
// }
// END userdata_create

// BEGIN userdata_publish
// static int64_t publish_userdata(lua_State *L,HostObject *obj,size_t bytes,size_t offset) {
//     lua_State *main=owner(L);
//     int64_t id=++shared(main)->next_object;
//     HostObject **head=&shared(main)->objects[id%HOST_BUCKETS];
//     *obj=(HostObject){*head,id,bytes,offset};
//     *head=obj;
//     return id;
// }
// END userdata_publish

// BEGIN allocation_retry
// static void *retry_resize(lua_State *L,void *ptr,size_t old,size_t bytes) {
//     void *result=client_resize(L,ptr,old,bytes);
//     if (!result && bytes) {
//         request(L,"emergency",0,0,NULL,0);
//         result=client_resize(L,ptr,old,bytes);
//     }
//     return result;
// }
// END allocation_retry

// BEGIN worker_userdata
// "ud" | "readud" => {
//     let slots = count(b)?;
//     if slots > 65535 {
//         return Err("invalid userdata slot count".into());
//     }
//     let size = usize::try_from(a).map_err(|_| "invalid userdata size")?;
//     // A single frame keeps an unpublished handle off the Lua
//     // stack. The standalone driver also accepts the old form.
//     let raw = if data.is_empty() {
//         integer(&s.pop()?)?
//     } else {
//         let bytes = data.try_into().map_err(|_| "invalid userdata handle")?;
//         i64::from_le_bytes(bytes)
//     };
//     let handle = Handle::new(raw).ok_or("invalid userdata handle")?;
//     let id = self.guest_table()?;
//     #[cfg(target_os = "linux")]
//     if op == "ud" && size >= std::mem::size_of::<[usize; 2]>() {
//         self.peer
//             .as_mut()
//             .ok_or("no host")?
//             .caller_userdata
//             .insert(raw);
//     }
//     self.peer
//         .as_mut()
//         .ok_or("no host")?
//         .objects
//         .insert(id, (handle, size, slots));
//     s.values.push(Userdata(id));
//     #[cfg(target_os = "linux")]
//     if op == "ud" {
//         // The arena already accounts for the backing slot.
//         // Check GC only after the C block is visible and rooted.
//         let payload = size.saturating_add(slots * 16);
//         if self.host_allocation_due(payload) {
//             self.host_allocation_step(s)?;
//         }
//     }
// }
// END worker_userdata

// BEGIN allocation_checkpoint
// #[cfg(target_os = "linux")]
// pub(super) fn host_allocation_due(&mut self, bytes: usize) -> bool {
//     if self.gc_paused
//         || self.finalizing()
//         || !super::CHANNEL.with(|channel| channel.get().is_some())
//     {
//         return false;
//     }
//     self.collector.charge(bytes);
//     self.collector.due()
// }
//
// #[cfg(target_os = "linux")]
// pub(super) fn host_string_allocation_bytes(&self, text: &std::rc::Rc<Vec<u8>>) -> usize {
//     let fresh = text.as_slice() != b"not enough memory"
//         && self.peer.as_ref().unwrap().copies.published(text).is_none();
//     usize::try_from(crate::vm::gc::string_bytes(text.len(), fresh)).unwrap_or(usize::MAX)
// }
//
// #[cfg(target_os = "linux")]
// pub(super) fn host_string_allocation_due(&mut self, text: &std::rc::Rc<Vec<u8>>) -> bool {
//     self.host_allocation_due(self.host_string_allocation_bytes(text))
// }
//
// #[cfg(target_os = "linux")]
// pub(super) fn host_allocation_step(&mut self, caller: &mut ApiStack) -> Result<()> {
//     let stack = &caller.values;
//     let thread = self.threads.current;
//     let peer = self.peer.as_mut().unwrap();
//     let prefix = super::thread_prefix(&peer.call_bases, thread);
//     let previous = peer.gc_top.replace((prefix + 1 + stack.len(), false));
//     let mark = self.roots.mark();
//     self.roots.host_stack(caller);
//     self.plan_host_step(stack);
//     // The finalizer can inspect and replace temporaries in the
//     // allocating C frame, including the newly published result.
//     let result = self.with_host_caller_slots(caller, |vm| {
//         vm.host_gc_step(0);
//         Ok(())
//     });
//     self.roots.restore(mark);
//     self.peer.as_mut().unwrap().gc_top = previous;
//     result
// }
// END allocation_checkpoint

// BEGIN reservation_protocol
// pub(in crate::vm) fn reserve_host_finalizers(&mut self) -> Result<bool> {
//     if self.peer.as_ref().is_none_or(|peer| peer.gc_top.is_none()) {
//         return Ok(true);
//     }
//     #[cfg(target_os = "linux")]
//     self.host_reserve_frames()?;
//     let [levels, _] = self.host_call_levels();
//     let Some(peer) = &mut self.peer else {
//         return Ok(true);
//     };
//     let Some((top, c_collection)) = peer.gc_top else {
//         return Ok(true);
//     };
//     if top > 1_000_000 {
//         return Ok(false);
//     }
//     let top = top as i64;
//     send(
//         Reply::ReserveFinalizers,
//         if c_collection { top } else { -top },
//         &(levels as i64).to_le_bytes(),
//     )?;
//     let (op, stack, frames, data) = super::receive().map_err(|e| e.to_string())?;
//     if !matches!(op.as_str(), "reserved" | "deferred")
//         || !data.is_empty()
//         || !(720..=16_000_080).contains(&stack)
//         || stack % 16 != 0
//         || frames < 0
//         || frames % 64 != 0
//     {
//         return Err("invalid finalizer reservation".into());
//     }
//     peer.stack_bytes
//         .insert(self.threads.current, (stack as usize, frames as usize));
//     Ok(op == "reserved")
// }
// END reservation_protocol

// BEGIN finalize_refusal
// let pending = combine_finalizers(pending, &mut self.finalizers.deferred);
// if pending.is_empty() {
//     return;
// }
// let Some(pending) = offer(self, pending) else {
//     return;
// };
// END finalize_refusal

// BEGIN deferred_root
// let deferred = lua.finalizers.deferred.iter();
// admit_cells(
//     &mut Items(deferred.map(|&id| Some(Object::Table(id)))),
//     queue,
// );
// END deferred_root

// BEGIN userdata_retire
// #[cfg(feature = "c-host")]
// if let Some(peer) = &mut self.peer
//     && let Some((handle, _, _)) = peer.objects.remove(&id)
// {
//     peer.disposed
//         .push(handle.wire(super::host_lifetime::Kind::Userdata));
// }
// END userdata_retire

// BEGIN userdata_delivery
// fn host_dispose_swept(&mut self) -> Result<()> {
//     let peer = self.peer.as_mut().ok_or("no host")?;
//     for handle in peer.disposed.drain(..) {
//         peer.patterns.remove(&handle);
//         #[cfg(target_os = "linux")]
//         peer.files.remove(&handle);
//         #[cfg(target_os = "linux")]
//         peer.caller_userdata.remove(&handle);
//         peer.streams.remove(&handle);
//         send(Reply::Dispose, handle, &[])?;
//     }
//     Ok(())
// }
// END userdata_delivery

// BEGIN userdata_unlink
// static void dispose_object(lua_State *L, HostObject **slot) {
//     HostObject *obj=*slot;
//     detach_file(L,obj->id);
//     *slot=obj->next;
//     release_box(L,obj);
//     client_resize(L,obj,obj->bytes,0);
// }
//
// static void dispose_handle(lua_State *L, int64_t handle) {
//     if (handle < 0 && handle != INT64_MIN)
//         dispose_external(L, external_slot(L, -handle));
//     else
//         dispose_object(L,object_slot(L,handle));
// }
// END userdata_unlink

// BEGIN userdata_rejection
// if (!strcmp(op,"ud") || !strcmp(op,"tablecommit")) {
//     int64_t id;
//     if (len!=sizeof(id)) abort();
//     memcpy(&id,data,sizeof(id));
//     if (op[0]=='u') dispose_handle(L,id);
//     else release_identity(L,identity_slot(L,id));
// }
// END userdata_rejection

// BEGIN userdata_dispose_reply
// if (status == LX_DISPOSE && !n) {
//     dispose_handle(L,value);
//     continue;
// }
// END userdata_dispose_reply

// BEGIN worker_table
// "createtable" | "parseranchor" | "tablelayout" | "tablecommit" => {
//     let array = usize::try_from(a).map_err(|_| "negative array size")?;
//     let hash = usize::try_from(b).map_err(|_| "negative hash size")?;
//     let layout = super::storage::host_capacity(array, hash)?;
//     #[cfg(target_os = "linux")]
//     let bytes = usize::try_from(layout[0] + layout[1]).unwrap_or(usize::MAX);
//     if op == "tablecommit" {
//         let id = table_id(s.get(-1))?;
//         self.tables[id].reserve(array, hash)?;
//         #[cfg(target_os = "linux")]
//         if self.host_allocation_due(bytes) {
//             self.host_allocation_step(s)?;
//         }
//         return Ok((0, payload));
//     }
//     let id = self.guest_table()?;
//     if op == "tablelayout" {
//         for size in layout {
//             payload.extend_from_slice(&size.to_le_bytes());
//         }
//     } else {
//         self.tables[id].reserve(array, hash)?;
//     }
//     s.values.push(Table(id));
//     let peer = self.peer.as_mut().ok_or("no host")?;
//     n = peer.identity(super::gc::Object::Table(id))?;
//     #[cfg(target_os = "linux")]
//     if op == "createtable" && self.host_allocation_due(bytes) {
//         // The client still needs to allocate the C identity.
//         // Only then can an automatic step invoke finalizers.
//         n = -n;
//     }
// }
// #[cfg(target_os = "linux")]
// "allocationgc" => {
//     if self.host_allocation_due(0) {
//         self.host_allocation_step(s)?;
//     }
// }
// END worker_table

// BEGIN client_table
// void lua_createtable(lua_State *L,int narr,int nrec) {
//     if (narr<0) narr=0;
//     if (nrec<0) nrec=0;
//     if ((!narr && !nrec) || shared(L)->alloc==luaL_alloc) {
//         int64_t id=R("createtable",narr,nrec);
//         int64_t key=table_identity(id);
//         if (!key) abort();
//         identity(L,key,LUA_TTABLE);
//         if (id<0) R("allocationgc",0,0);
//         return;
//     }
//     /* Custom allocators may impose both per-request and live-byte
//      * quotas. Hold the two reservations until the table is swept. They
//      * are separate from Rust storage and never accessed by the worker. */
//     int64_t id=R("tablelayout",narr,nrec);
//     ObjectAddress *address=(ObjectAddress *)identity(L,id,LUA_TTABLE);
//     for (int i=0; i<2; ++i) {
//         uint64_t bytes=shared(L)->table_layout[i];
//         if (!bytes) continue;
//         void *part=bytes<=SIZE_MAX ? retry_resize(L,NULL,0,(size_t)bytes) : NULL;
//         if (!part) {
//             release_identity(L,identity_slot(L,id));
//             client_oom(L);
//         }
//         address->capacity[i]=(Capacity){part,(size_t)bytes};
//     }
//     request(L,"tablecommit",narr,nrec,(const char *)&id,sizeof(id));
// }
// END client_table

// BEGIN finalizer_reply
// static void reserve_finalizers(lua_State *L,size_t top,int c_collection) {
//     sweep_frames(L);
//     if (c_collection) (void)shrink_callback_stack(L,top);
//     size_t count;
//     int ok=reserve_frames(L,&count);
//     size_t capacity=stack_slots(L->stack.bytes);
//     size_t target=finalizer_slots(top,capacity);
//     if (!target) ok=0;
//     if (ok && target>capacity) {
//         size_t bytes=stack_bytes(target);
//         void *data=client_resize(L,L->stack.data,L->stack.bytes,bytes);
//         if (!data) ok=0;
//         else {
//             L->stack.data=data;
//             L->stack.bytes=(uint32_t)bytes;
//             L->callback_growth|=1;
//         }
//     }
//     if (c_collection) L->callback_growth|=2;
//     unsigned char reply[40]={0};
//     memcpy(reply,ok ? "reserved" : "deferred",8);
//     int64_t stack=L->stack.bytes, frames=count*sizeof(CallFrame);
//     memcpy(reply+16,&stack,8);
//     memcpy(reply+24,&frames,8);
//     if (!transfer(L->fd,reply,sizeof(reply),1)) abort();
// }
// END finalizer_reply

// BEGIN allocation_reservation_reply
// if (status == LX_RESERVE_FINALIZERS) {
//     /* A negative request comes from Lua collectgarbage, with
//      * no enclosing lua_gc to consume the sweep flag. */
//     int64_t levels;
//     if (n!=8 || !transfer(L->fd,&levels,8,0)) abort();
//     int32_t previous=L->levels;
//     L->levels=(int32_t)levels;
//     reserve_finalizers(L,(size_t)(value<0 ? -value : value),value>0);
//     L->levels=previous;
//     continue;
// }
// END allocation_reservation_reply

// BEGIN allocation_release_boundary
// if let Some(peer) = &mut self.peer
//     && std::mem::take(&mut peer.swept)
// {
// END allocation_release_boundary

// BEGIN table_identity_decode
// static inline int64_t table_identity(int64_t wire) {
//     if (wire==INT64_MIN) return 0;
//     return wire<0 ? -wire : wire;
// }
// END table_identity_decode

// BEGIN client_string_push
// static const char *push_string_copy(lua_State *L,const char *s,size_t n,int *step) {
//     if (!string_allocation(n)) {
//         lua_pushliteral(L,"memory allocation error: block too big");lua_error(L);
//     }
//     *step=request(L,"push",4,1,s,n)!=0;
//     return lua_tostring(L,-1);
// }
//
// const char *lua_pushlstring(lua_State *L,const char *s,size_t n) {
//     int step;
//     const char *text=push_string_copy(L,s,n,&step);
//     if (step) R("allocationgc",0,0);
//     return text;
// }
// static int64_t push_cstring(lua_State *L,const char *s,int check_gc) {
//     /* Lua uses the low unsigned-int bits modulo 53. Only the row
//      * number, never the address, goes to the VM. */
//     unsigned bucket=(unsigned)(uintptr_t)s % 53;
//     return request(L,"cstring",bucket,check_gc,s,strlen(s));
// }
//
// const char *lua_pushstring(lua_State *L,const char *s) {
//     if (!s) {
//         if (R("push",0,1)) R("allocationgc",0,0);
//         return NULL;
//     }
//     int64_t step=push_cstring(L,s,1);
//     const char *text=lua_tostring(L,-1);
//     if (step) R("allocationgc",0,0);
//     return text;
// }
//
// static void push_field_key(lua_State *L,const char *key) {
//     (void)push_cstring(L,key,0);
//     /* Enforce a custom allocator's quota for the lookup key. The
//      * default allocator needs no C-visible copy of temporary keys. */
//     if (shared(L)->alloc!=luaL_alloc) (void)lua_tostring(L,-1);
// }
// END client_string_push

// BEGIN client_string_export
// int ordinary = status == LX_DONE && string_id(value).kind==STRING_COPY &&
//     (!strcmp(op,"tostring") || !strcmp(op,"parsersource"));
// /* An empty payload either reuses the published ID or installs
//  * the first ordinary empty string, which has a real header. */
// if (ordinary && !n && *copy_slot(L,value)) {
//     return copy_result(L,*copy_slot(L,value),collect_conversion,a,value);
// }
// if (n || ordinary) {
//     size_t prefix = ordinary ? copy_prefix((size_t)n) : 0;
//     size_t size = ordinary ? string_allocation((size_t)n) : sizeof(Buffer)+(size_t)n+1;
//     if (!size) abort();
//     if (ordinary) reserve_copy(owner(L),(size_t)n);
//     /* The serialized chunk is transport storage. Lua streams it
//      * to the writer without a guest allocation. */
//     int private = status == LX_DONE && !strcmp(op,"dump");
//     Buffer *buf = private ? malloc(size)
//         : client_resize(L,NULL,ordinary ? LUA_TSTRING : 0,size);
//     if (!buf) {
//         drain_payload(L,(size_t)n,status==LX_OUTPUT ? stdout : NULL);
//         if (status == LX_OUTPUT) continue;
//         if (ordinary) {
//             /* Finish draining the failed export before collecting.
//              * The stack slot or load scope still owns the string. */
//             request(L,"forgetstring",value,0,NULL,0);
//             if (!retried) {
//                 retried=1;
//                 request(L,"emergency",0,0,NULL,0);
//                 goto retry_request;
//             }
//             if (conversion>=0)
//                 request(L,"restorenumber",a,conversion,
//                         (const char *)&prior_number,sizeof(prior_number));
//         }
//         client_oom(L);
//     }
//     if (!transfer(L->fd,buf->bytes+prefix,n,0)) abort();
//     buf->bytes[prefix+n] = 0;
//     if (status == LX_OUTPUT) {
//         fwrite(buf->bytes,1,n,stdout);
//         client_resize(L,buf,size,0);
//         continue;
//     }
//     if (private) {
//         buf->len = n;
//         shared(L)->dump = buf;
//         return value;
//     }
//     if (ordinary) {
//         publish_copy(owner(L),buf,value,(size_t)n);
//         return copy_result(L,buf,collect_conversion,a,value);
//     }
// END client_string_export

// BEGIN worker_string_push
// "cstring" => {
//     let peer = self.peer.as_mut().ok_or("no host")?;
//     let text = peer.copies.c_string(a, data)?;
//     self.observe_string_allocation(&text);
//     #[cfg(target_os = "linux")]
//     if b != 0 {
//         n = i64::from(self.host_string_allocation_due(&text));
//     }
//     s.values.push(Bytes(text));
// }
// "tostring" => {
//     #[cfg(target_os = "linux")]
//     let conversion = match x {
//         Int(bits) => Some((0, bits)),
//         Float(value) => Some((1, super::host_number::encode(value))),
//         _ => None,
//     };
//     let value = match x {
//         Bytes(value) => value,
//         Int(_) | Float(_) => {
//             let value = Rc::new(render(&x));
//             s.put(a, Bytes(value.clone()))?;
//             self.observe_string_allocation(&value);
//             value
//         }
//         _ => return Ok((0, vec![])),
//     };
//     #[cfg(target_os = "linux")]
//     if let Some((kind, bits)) = conversion
//         && CHANNEL.with(|channel| channel.get().is_some())
//     {
//         let step = i64::from(self.host_string_allocation_due(&value));
//         send(Reply::NumberString, kind | (step << 1), &bits.to_le_bytes())?;
//     }
//     let peer = self.peer.as_mut().ok_or("no host")?;
//     // Equal byte strings can have distinct external owners.
//     if let Some((handle, _, _)) = peer
//         .external
//         .iter()
//         .find(|(_, weak, _)| weak.as_ptr() == Rc::as_ptr(&value))
//     {
//         n = handle.wire(Kind::External);
//     } else {
//         return peer.copies.expose(&value);
//     }
// }
// "push" => s.values.push(match a {
//     0 => {
//         #[cfg(target_os = "linux")]
//         if b != 0 {
//             n = i64::from(self.host_allocation_due(0));
//         }
//         Nil
//     }
//     1 => Bool(b != 0),
//     2 => UpvalueId(b as u64),
//     3 => Int(b),
//     4 => {
//         let text = Rc::new(data);
//         self.observe_string_allocation(&text);
//         #[cfg(target_os = "linux")]
//         if b != 0 {
//             n = i64::from(self.host_string_allocation_due(&text));
//         }
//         Bytes(text)
//     }
//     5 => Float(super::host_number::decode(b)),
//     6 => Table(self.guest_table()?),
//     _ => return Err("bad tag".into()),
// }),
// END worker_string_push

// BEGIN published_string_identity
// pub(super) fn published(&self, bytes: &Rc<Vec<u8>>) -> Option<i64> {
//     let key = if shared_identity(bytes.len()) {
//         Identity::Short(bytes.as_ref().clone())
//     } else {
//         Identity::Long(Rc::as_ptr(bytes))
//     };
//     self.entries.get(&key).map(|copy| copy.id)
// }
// END published_string_identity

// BEGIN external_worker_checkpoint
// "external" => {
//     let handle = Handle::new(a).ok_or("invalid external handle")?;
//     self.collector.recent_slots.clear();
//     let value = Rc::new(data);
//     self.peer.as_mut().ok_or("no host")?.external.push((
//         handle,
//         Rc::downgrade(&value),
//         b != 0,
//     ));
//     s.values.push(Bytes(value));
//     #[cfg(target_os = "linux")]
//     if self.host_allocation_due(if b == 0 { 32 } else { 48 }) {
//         self.host_allocation_step(s)?;
//     }
// }
// END external_worker_checkpoint

// BEGIN external_client_publish
// const char *lua_pushexternalstring(lua_State *L, const char *s, size_t len,
//                                    lua_Alloc dispose, void *ud) {
//     if (!s || len == SIZE_MAX) abort();
//     size_t size = dispose ? sizeof(OwnedExternal) : sizeof(External);
//     External *e = len <= LUNOX_PAYLOAD_LIMIT && shared(L)->next_external < INT64_MAX
//         ? retry_resize(L, NULL, LUA_TSTRING, size) : NULL;
//     if (!e) {
//         if (dispose) dispose(ud, (void *)s, len+1, 0);
//         client_oom(L);
//     }
//     int64_t handle = ++shared(L)->next_external;
//     External **head = &shared(L)->external[handle % HOST_BUCKETS];
//     if (dispose) {
//         OwnedExternal *owned = (OwnedExternal *)e;
//         *owned = (OwnedExternal){{*head, -handle, s, len}, dispose, ud};
//     } else {
//         *e = (External){*head, handle, s, len};
//     }
//     *head = e;
//     request(L, "external", handle, dispose != NULL, s, len);
//     return s;
// }
// END external_client_publish

// BEGIN external_client_dispose
// static void dispose_external(lua_State *L, External **slot) {
//     External *e = *slot;
//     *slot = e->next;
//     if (e->handle < 0) {
//         OwnedExternal *owned = (OwnedExternal *)e;
//         owned->dispose(owned->ud, (void *)e->data, e->len+1, 0);
//         client_resize(L, owned, sizeof(*owned), 0);
//     } else {
//         client_resize(L, e, sizeof(*e), 0);
//     }
// }
// END external_client_dispose

// BEGIN numeric_conversion_state
// int retried=0, conversion=-1, collect_conversion=0;
// int64_t prior_number=0;
// END numeric_conversion_state

// BEGIN numeric_conversion_reply
// if (status == LX_NUMBER_STRING) {
//     if (conversion>=0 || strcmp(op,"tostring") ||
//             !transfer(L->fd,&prior_number,sizeof(prior_number),0)) abort();
//     conversion=(int)(value&1);
//     collect_conversion=(value&2)!=0;
//     continue;
// }
// END numeric_conversion_reply

// BEGIN numeric_conversion_result
// static int64_t copy_result(lua_State *L,Buffer *buf,int collect,int64_t index,int64_t id) {
//     if (collect) {
//         /* A finalizer can replace the converted slot, including a
//          * C closure upvalue. Reacquire its current string after GC. */
//         request(L,"allocationgc",0,0,NULL,0);
//         if (request(L,"type",index,0,NULL,0)==LUA_TSTRING)
//             return request(L,"tostring",index,0,NULL,0);
//         L->length=0;
//         L->data=NULL;
//         return 0;
//     }
//     L->length=buf->len;
//     L->data=buf->bytes+copy_prefix(buf->len);
//     return id;
// }
// END numeric_conversion_result

// BEGIN numeric_conversion_frame
// case LX_NUMBER_STRING: return value>=0 && value<=3 && n==8;
// END numeric_conversion_frame

// BEGIN collector_restart
// b"restart" => {
//     self.gc_paused = false;
//     #[cfg(feature = "c-host")]
//     if self.peer.is_some() {
//         self.collector.debt = self.collector.threshold();
//         if let Some(credit) = &mut self.collector.after_atomic {
//             *credit = 0;
//         }
//     }
// }
// END collector_restart

// BEGIN numeric_conversion_tag
// #[cfg(target_os = "linux")]
// NumberString = 231,
// END numeric_conversion_tag

// BEGIN restore_number
// "restorenumber" => {
//     let bits =
//         i64::from_le_bytes(data.try_into().map_err(|_| "invalid number payload")?);
//     let number = match b {
//         0 => Int(bits),
//         1 => Float(super::host_number::decode(bits)),
//         _ => return Err("invalid number kind".into()),
//     };
//     stack.put(a, number).map(|()| (0, vec![]))
// }
// END restore_number

// BEGIN emergency_checkpoint
// pub(super) fn emergency_collection(&mut self) {
//     #[cfg(feature = "c-host")]
//     let checkpoint_due = self.peer.is_some() && !self.gc_paused && self.collector.due();
//     debug_assert!(!self.finalizers.busy);
//     self.finalizers.busy = true;
//     self.collect_live();
//     self.finalizers.busy = false;
//     // An emergency retry cannot run callbacks. Keep an already due
//     // checkpoint due when the retry left finalizers to dispatch.
//     #[cfg(feature = "c-host")]
//     if checkpoint_due && !self.finalizers.deferred.is_empty() {
//         self.collector.debt = self.collector.threshold();
//     }
// }
// END emergency_checkpoint

// BEGIN numeric_conversion_client
// const char *lua_tolstring(lua_State *L,int i,size_t *len) {
//     StringId result=string_id(R("tostring",i,0));
//     if (result.kind==STRING_OOM) return memory_error_text(L,len);
//     if (result.kind==STRING_EXTERNAL) {
//         External *e=*external_slot(L,result.handle);
//         if (len) *len=e->len;
//         return e->data;
//     }
//     if (len) *len=L->length;
//     return result.kind==STRING_MISSING ? NULL : L->data;
// }
// END numeric_conversion_client

// BEGIN numeric_stack_address
// fn absolute(index: i64, top: i64) -> i64 {
//     if index < 0 && index > REGISTRY {
//         // Index zero denotes a missing slot. Avoid reinterpreting an invalid
//         // relative index as another relative slot during subsequent lookup.
//         (top + index + 1).max(0)
//     } else {
//         index
//     }
// }
//
// #[derive(Debug, PartialEq, Eq)]
// enum Address {
//     Registry,
//     Upvalue(usize),
//     Stack(usize),
// }
//
// fn address(index: i64, top: usize, upvalues: usize) -> Option<Address> {
//     if index == REGISTRY {
//         return Some(Address::Registry);
//     }
//     if index < REGISTRY {
//         let pos = usize::try_from(REGISTRY - 1 - index).ok()?;
//         return (pos < upvalues).then_some(Address::Upvalue(pos));
//     }
//     let pos = usize::try_from(index - 1).ok()?;
//     (pos < top).then_some(Address::Stack(pos))
// }
// END numeric_stack_address

// BEGIN numeric_stack_resolve
// fn resolve(&self, n: i64) -> Option<Address> {
//     address(
//         absolute(n, self.top()),
//         self.values.len(),
//         self.upvalues.len(),
//     )
// }
// END numeric_stack_resolve

// BEGIN numeric_stack_put
// pub(super) fn put(&mut self, n: i64, value: Value) -> Result<()> {
//     match self.resolve(n).ok_or("invalid stack index")? {
//         Address::Registry => self.registry = value,
//         Address::Upvalue(i) => *self.upvalues[i].borrow_mut() = value,
//         Address::Stack(i) => self.values[i] = value,
//     }
//     Ok(())
// }
// END numeric_stack_put

// BEGIN thread_preallocation
// "newthread" | "tothread" => {
//     let value = if op == "newthread" {
//         #[cfg(target_os = "linux")]
//         if self.host_allocation_due(0) {
//             self.host_allocation_step(s)?;
//         }
//         self.api_thread(s, "newthread")?;
//         self.collector.recent_slots.clear();
//         s.get(-1)
//     } else {
//         x
//     };
//     n = if let Thread(id) = value {
//         let peer = self.peer.as_mut().ok_or("no host")?;
//         peer.thread_handles.insert(id);
//         id as i64
//     } else {
//         -1
//     }
// }
// END thread_preallocation

// BEGIN load_preallocation
// "top" | "loadtop" => {
//     #[cfg(target_os = "linux")]
//     if op == "loadtop" && self.host_allocation_due(0) {
//         self.host_allocation_step(s)?;
//     }
//     if op == "loadtop" {
//         // lua_load catches every error up to "loadend".
//         self.debug_state.add_guards(1);
//         if let Some(peer) = &mut self.peer {
//             peer.loads.push(LoadScope {
//                 #[cfg(target_os = "linux")]
//                 contiguous_thread: (a != 0).then_some(self.threads.current),
//                 ..LoadScope::default()
//             });
//         }
//     }
//     n = s.top();
// }
// END load_preallocation

// BEGIN worker_thread_publish
// if command == "newthread" {
//     self.test_alloc(size_of::<State>())?;
//     self.threads.next = self.threads.next.checked_add(1).ok_or("too many threads")?;
//     let id = self.threads.next;
//     self.threads.states.insert(id, State::New(Value::Nil));
//     self.threads.inherit_hook(id, &self.debug_state);
//     self.roots.value(&Value::Thread(id));
//     s.values.push(Value::Thread(id));
//     return Ok(());
// }
// END worker_thread_publish

// BEGIN client_thread_allocate
// lua_State *lua_newthread(lua_State *L) {
//     /* The completed request has rooted the new child on L. Issue any
//      * emergency request through L before publishing its C wrapper. */
//     int64_t tid=R("newthread",0,0);
//     lua_State *t=acquire_thread(L,tid,1);
//     if (!t && tid>=0) client_oom(L);
//     return t;
// }
// END client_thread_allocate

// BEGIN client_thread_wrapper
// static lua_State *acquire_thread(lua_State *L, int64_t tid, int between_requests) {
//     lua_State *main = owner(L);
//     if (!tid) return main;
//     if (tid < 0) return NULL;
//     for (lua_State *t=main->next_thread; t; t=t->next_thread)
//         if (t->tid == tid) return t;
//     ThreadBox *box = between_requests
//         ? retry_resize(L,NULL,LUA_TTHREAD,sizeof(*box))
//         : client_resize(L,NULL,LUA_TTHREAD,sizeof(*box));
//     if (!box && !between_requests) box=client_resize(L,NULL,LUA_TTHREAD,sizeof(*box));
//     if (!box) return NULL;
//     memset(box,0,sizeof(*box));
//     memcpy(box->extra,lua_getextraspace(main),LUA_EXTRASPACE);
//     lua_State *t = &box->state;
//     init_hook_updates(t);
//     t->main = main;
//     if (!init_stack(t,between_requests ? L : NULL)) {
//         client_resize(L,box,sizeof(*box),0);
//         return NULL;
//     }
//     t->fd = main->fd;
//     t->tid = tid;
//     t->next_thread = main->next_thread;
//     main->next_thread = t;
//     return t;
// }
// END client_thread_wrapper

// BEGIN client_load_enter
// static int protected_load(lua_State *L,lua_Reader read_fn,void *ud,
//                           const char *input,size_t input_len,const char *name,const char *mode) {
//     /* The checkpoint precedes the protected parser and its first
//      * allocation. Re-read the caller top after any finalizer. */
//     int base=(int)R("loadtop",read_fn==NULL,0);
//     int reading=L->reading;
//     L->reading=1;
//     jmp_buf scope;
//     jmp_buf *previous=L->handler;
//     char *volatile bytes=NULL;
//     volatile Capacity lexer={0};
//     FixedInput *volatile parts=NULL;
//     FunctionAddress *volatile pending=NULL;
//     volatile size_t capacity=0;
//     int status;
//     L->handler=&scope;
//     switch (setjmp(scope)) {
//     case 4: status=LUA_ERRMEM; break;
//     default: status=LUA_ERRRUN; break;
//     case 0: {
//         size_t size=0;
//         size_t threshold=1;
//         int fixed=0, text=0;
//         /* Lua publishes a parser anchor before entering the first reader.
//          * Its table allocation can fail even for a contiguous input. */
//         ObjectAddress *anchor=(ObjectAddress *)identity(L,R("parseranchor",0,0),LUA_TTABLE);
// END client_load_enter

// BEGIN client_load_finish
// if (status==LUA_ERRRUN && R("isloadmem",-1,0)) status=LUA_ERRMEM;
// /* Keep only the new function or error above the caller's prefix. */
// if (R("loadend",0,0)>base+1) {
//     lua_replace(L,base+1);
//     lua_settop(L,base+1);
// }
// return status;
// END client_load_finish

// BEGIN worker_closure_checkpoint
// if b > 0 {
//     let peer = self.peer.as_mut().ok_or("no host")?;
//     n = peer.identity(super::gc::Object::Function(id))?;
//     self.collector.recent_slots.clear();
//     #[cfg(target_os = "linux")]
//     if self.host_allocation_due(32 + count(b)? * 16) {
//         n = -n;
//     }
// }
// END worker_closure_checkpoint

// BEGIN client_closure_checkpoint
// /* The client reservation is private until the worker publishes the
//  * closure. Release it if the worker fails before that publication. */
// static int64_t push_reserved_closure(lua_State *L,int64_t handle,int n,
//                                      FunctionAddress *closure,size_t bytes) {
//     jmp_buf scope;
//     jmp_buf *previous=L->handler;
//     L->handler=&scope;
//     int raised;
//     switch (setjmp(scope)) {
//     case 0: {
//         int64_t id=R("closure",handle,n);
//         L->handler=previous;
//         return id;
//     }
//     case 1: raised=1; break;
//     case 2: raised=2; break;
//     case 3: raised=3; break;
//     case 4: raised=4; break;
//     default: abort();
//     }
//     L->handler=previous;
//     client_resize(L,closure,bytes,0);
//     if (previous) longjmp(*previous,raised);
//     return lua_error(L);
// }
//
// void lua_pushcclosure(lua_State *L,lua_CFunction fn,int n) {
//     if (n<0 || n>255) client_oom(L);
//     if (!n) {
//         for (size_t j=0;j<sizeof(natives)/sizeof(*natives);++j) {
//             if (fn==natives[j]) { R("native",j,0); return; }
//         }
//     }
//     int64_t handle=try_callback_handle(L,fn);
//     if (!handle) client_oom(L);
//     if (!n) {
//         R("closure",handle,0);
//         return;
//     }
//     /* Upvalues must remain visible if the C allocation is refused. */
//     size_t bytes=closure_extent((size_t)n,1);
//     FunctionAddress *closure=retry_resize(L,NULL,LUA_TFUNCTION,bytes);
//     if (!closure) client_oom(L);
//     int64_t id=push_reserved_closure(L,handle,n,closure,bytes);
//     if (!id || id==INT64_MIN) abort();
//     closure->bytes=bytes;
//     closure->prototype=NULL;
//     publish_function(L,id<0 ? -id : id,closure);
//     if (id<0) R("allocationgc",0,0);
// }
// END client_closure_checkpoint

// BEGIN worker_concat_debit
// #[cfg(target_os = "linux")]
// fn host_concat_debt(&self, value: &Value) -> usize {
//     match (&self.peer, value) {
//         (Some(peer), Bytes(text)) if peer.api_concat_depth == Some(self.depth) => {
//             self.host_string_allocation_bytes(text)
//         }
//         _ => 0,
//     }
// }
//
// #[cfg(target_os = "linux")]
// pub(super) fn host_concat_operand(&mut self, text: &Value) -> Result<()> {
//     let bytes = self.host_concat_debt(text);
//     self.host_string_result(text)?;
//     if bytes != 0 {
//         self.host_allocation_due(bytes);
//     }
//     if self.peer.is_some()
//         && let Bytes(bytes) = text
//     {
//         self.collector.numeric_operand(bytes);
//     }
//     Ok(())
// }
//
// #[cfg(target_os = "linux")]
// pub(super) fn host_concat_result(&mut self, value: &Value) -> Result<()> {
//     let bytes = self.host_concat_debt(value);
//     let fresh = matches!(value, Bytes(text)
//         if !self.collector.recent_slots.is_empty()
//             && self.peer.as_ref().is_some_and(|p| p.copies.published(text).is_none()));
//     self.host_string_result(value)?;
//     if bytes != 0 {
//         self.host_allocation_due(bytes);
//     }
//     if fresh {
//         self.collector.recent_slots.clear();
//     }
//     Ok(())
// }
// END worker_concat_debit

// BEGIN worker_concat_checkpoint
// "concat" => {
//     let count = count(a)?;
//     #[cfg(target_os = "linux")]
//     let previous = self
//         .peer
//         .as_mut()
//         .unwrap()
//         .api_concat_depth
//         .replace(self.depth);
//     let result = self.host_concat(s, count);
//     #[cfg(target_os = "linux")]
//     {
//         self.peer.as_mut().unwrap().api_concat_depth = previous;
//     }
//     result?;
//     #[cfg(target_os = "linux")]
//     if count > 0 && self.host_allocation_due(0) {
//         self.host_allocation_step(s)?;
//     }
// }
// END worker_concat_checkpoint

// BEGIN client_format_checkpoint
// static const char *aux_protected_format(lua_State *L, FormatBuffer *buffer,
//                                         const char *fmt, va_list args) {
//     int top = lua_gettop(L);
//     jmp_buf scope;
//     jmp_buf *previous = L->handler;
//     L->handler = &scope;
//     if (setjmp(scope)) {
//         L->handler = previous;
//         format_release(buffer);
//         /* Lua 5.5.1 leaves the previous top intact on allocation failure. */
//         lua_settop(L, top);
//         return NULL;
//     }
//     const char *result = aux_format_into(L, buffer, fmt, args);
//     L->handler = previous;
//     format_release(buffer);
//     return result;
// }
//
// static const char *format_string(lua_State *L,const char *fmt,va_list args,int *step) {
//     /* Keep the modified buffer outside the function that calls setjmp. */
//     FormatBuffer buffer={.L=L};
//     buffer.data=buffer.local;
//     buffer.capacity=sizeof(buffer.local);
//     const char *text=aux_protected_format(L,&buffer,fmt,args);
//     *step=text ? buffer.step : !buffer.copy_started;
//     return text;
// }
//
// const char *lua_pushvfstring(lua_State *L,const char *fmt,va_list args) {
//     int step;
//     const char *text=format_string(L,fmt,args,&step);
//     if (step) R("allocationgc",0,0);
//     return text;
// }
//
// const char *lua_pushfstring(lua_State *L,const char *fmt,...) {
//     va_list args;
//     int step;
//     va_start(args,fmt);
//     const char *text=format_string(L,fmt,args,&step);
//     va_end(args);
//     if (!text) client_oom(L);
//     if (step) R("allocationgc",0,0);
//     return text;
// }
// END client_format_checkpoint

// BEGIN client_format_export
// buffer->copy_started=1;
// return push_string_copy(L,buffer->data,buffer->used,&buffer->step);
// END client_format_export
