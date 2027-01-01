//! Debugger view of ordinary xpcall frames, from capture through the
//! protection boundary. A frame projects the function, source position,
//! mutable binding identities and lexical name. None denotes a rendered
//! heap position without an inspectable activation.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/handler_frames.rs"]
mod kernels;
pub(crate) use kernels::*;

verus! {
    const NATIVE_LIMIT: usize = 200;

    type CallSite=(u64,u64); // position and lexical name
    type Frame=(u64,CallSite,u64);

    spec fn restorable(trace:Seq<Option<Frame>>, overflow:bool) -> bool {
        !overflow && forall |i:int| 0<=i<trace.len() ==> #[trigger] trace[i] != None
    }

    spec fn extension(before:Seq<Frame>,added:Seq<Option<Frame>>,after:Seq<Frame>) -> bool {
        &&& after.len()==before.len()+added.len()
        &&& forall |i:int| 0<=i<after.len() ==> {
            let row=#[trigger] after[i];
            if i<before.len() { row==before[i] }
            else { Some(row)==added[after.len()-1-i] }
        }
    }

    // Model the entire finalizer batch as arbitrary writes, including
    // any early exit. The caller retains ownership of all saved objects.
    fn isolate<T,E>(trace:&mut Option<T>, insertion:&mut Option<usize>,
                    overflow:&mut Option<E>, effects:(Option<T>,Option<usize>,Option<E>))
        ensures *final(trace)==*old(trace), *final(insertion)==*old(insertion),
                *final(overflow)==*old(overflow),
    {
        let failed=trace.take();
        let failed_at=insertion.take();
        let overflow_site=overflow.take();
        assert(*trace==None && *insertion==None && *overflow==None);
        *trace=effects.0;
        *insertion=effects.1;
        *overflow=effects.2;
        *trace=failed;
        *insertion=failed_at;
        *overflow=overflow_site;
    }

    // Dispatch depth and a Lua target are separate admission conditions.
    spec fn library_heap_admitted(library: usize, protected: usize, active: bool) -> bool {
        library == protected || !active
    }

    // Successful and failed executions both pass through the same
    // restoration. An active library runner closes the direct entry
    // exception, while a matching protected depth still admits nesting.
    fn nested_library_heap<T, E>(
        active: &mut bool, library: usize, protected: usize,
        nested_library: usize, nested_protected: usize,
        outcome: Result<T, E>, nested_outcome: Result<T, E>,
    ) -> (returned: Option<(Result<T, E>, Option<Result<T, E>>)>)
        ensures
            *final(active) == *old(active),
            returned == if library_heap_admitted(library, protected, *old(active)) {
                let inside = *old(active) || library != 0;
                let nested = if library_heap_admitted(nested_library, nested_protected, inside) {
                    Some(nested_outcome)
                } else {
                    None
                };
                Some((outcome, nested))
            } else {
                None
            },
    {
        let Some(outer) = enter_library_heap(active, library, protected) else {
            return None;
        };
        let inside = *active;
        let nested = match enter_library_heap(active, nested_library, nested_protected) {
            Some(saved) => Some(leave_library_heap(active, saved, nested_outcome)),
            None => None,
        };
        assert(*active == inside);
        Some((leave_library_heap(active, outer, outcome), nested))
    }

    fn expose(live:&mut Vec<Frame>,trace:&mut Vec<Option<Frame>>,overflow:bool)
        -> (ok:bool)
        requires old(live).len()+old(trace).len()<=usize::MAX,
        ensures
            ok==restorable(old(trace)@,overflow),
            ok ==> final(trace).len()==0 && extension(old(live)@,old(trace)@,final(live)@),
            !ok ==> final(trace)@==old(trace)@ && final(live)@==old(live)@,
    {
        if overflow {return false;}
        let mut i=0usize;
        while i<trace.len()
            invariant
                !overflow, i<=trace.len(), trace@==old(trace)@, live@==old(live)@,
                forall |j:int| 0<=j<i ==> #[trigger] trace@[j]!=None,
            decreases trace.len()-i,
        {
            if trace[i].is_none() {
                assert(!restorable(trace@,overflow));
                return false;
            }
            i+=1;
        }
        assert(restorable(old(trace)@,overflow));
        let base=live.len();
        let count=trace.len();
        while trace.len()>0
            invariant
                restorable(old(trace)@,overflow),
                base==old(live).len(), count==old(trace).len(),
                base+count<=usize::MAX,
                trace.len()<=count, live.len()+trace.len()==base+count,
                trace@==old(trace)@.take(trace.len() as int),
                forall |j:int| 0<=j<live.len() ==> {
                    let row=#[trigger] live@[j];
                    if j<base {row==old(live)@[j]}
                    else {Some(row)==old(trace)@[base+count-1-j]}
                },
            decreases trace.len(),
        {
            let ghost last=trace.len()-1;
            assert(trace@[last]==old(trace)@[last]);
            assert(trace@[last]!=None);
            let frame=trace.pop().unwrap().unwrap();
            assert(trace@ =~= old(trace)@.take(last));
            live.push(frame);
        }
        true
    }

    // The handler that threw remains below all of its children and
    // above all the original failed calls. This composition can be
    // repeated at any retry depth, including empty child traces.
    proof fn retry(before:Seq<Frame>,first:Seq<Option<Frame>>,active:Seq<Frame>,
                   handler:Frame,children:Seq<Option<Frame>>,after:Seq<Frame>)
        requires
            extension(before,first,active),
            extension(active.push(handler),children,after),
        ensures extension(before,children+seq![Some(handler)]+first,after),
    {
        let combined=children+seq![Some(handler)]+first;
        assert forall |i:int| 0<=i<after.len() implies {
            let row=#[trigger] after[i];
            if i<before.len() {row==before[i]}
            else {Some(row)==combined[after.len()-1-i]}
        } by {
            let j=after.len()-1-i;
            if i<active.len() {
                assert(after[i]==active.push(handler)[i]);
                assert(after[i]==active[i]);
                if i>=before.len() {
                    assert(Some(active[i])==first[active.len()-1-i]);
                    assert(combined[j]==first[active.len()-1-i]);
                }
            } else if i==active.len() {
                assert(after[i]==active.push(handler)[i]);
                assert(combined[j]==Some(handler));
            } else {
                assert(combined[j]==children[j]);
            }
        }
    }

    // An existing register carries its cell identity. Materialized
    // spill entries carry only their value, in newly created cells.
    type CallSlot = (Option<u64>, u64);

    spec fn expanded_call_slots(
        registers: Seq<CallSlot>, buffer: Seq<u64>, prefix: usize,
        holes: usize, extent: usize, nil: u64,
    ) -> Seq<CallSlot> {
        registers + Seq::new(extent as nat, |i:int| {
            let index = prefix + i - holes;
            (None, if i < holes || index >= buffer.len() { nil } else { buffer[index] })
        })
    }

    // The CALL operand includes the function, and fixed arity encodes
    // one extra value. Open CALL uses and clears the saved top instead.
    fn failed_call_end(top: &mut Option<usize>, callee: usize, arity: usize) -> (end: Option<usize>)
        requires callee < usize::MAX,
        ensures
            arity == 0 ==> end == *old(top) && final(top).is_none(),
            arity != 0 ==> *final(top) == *old(top)
                && end.is_some() == (callee + arity <= usize::MAX)
                && (end.is_some() ==> end.unwrap() == callee + arity),
    {
        let start = callee + 1;
        if arity == 0 {
            top.take()
        } else {
            start.checked_add(arity - 1)
        }
    }

    // Apply the failure branch's materialize_spill and truncate. The
    // prefix consists of the same fixed cells, not cloned values.
    fn capture_failed_arguments(
        registers: &mut Vec<CallSlot>, buffer: &[u64], prefix: usize,
        holes: usize, extent: usize, nil: u64,
        top: &mut Option<usize>, callee: usize, arity: usize,
    ) -> (end: Option<usize>)
        requires
            callee < old(registers)@.len(), prefix <= buffer@.len(),
            extent == 0 || holes + buffer@.len() - prefix <= extent,
            old(registers)@.len() + extent <= usize::MAX,
        ensures
            arity == 0 ==> end == *old(top) && final(top).is_none(),
            arity != 0 ==> *final(top) == *old(top)
                && end.is_some() == (callee + arity <= usize::MAX)
                && (end.is_some() ==> end.unwrap() == callee + arity),
            end.is_none() ==> final(registers)@ == old(registers)@,
            end.is_some() ==> ({
                let full = expanded_call_slots(old(registers)@, buffer@, prefix, holes, extent, nil);
                let bound = if end.unwrap() <= full.len() { end.unwrap() as int } else { full.len() as int };
                &&& final(registers)@ == full.take(bound)
                &&& end.unwrap() <= full.len() ==> final(registers)@.len() == end.unwrap()
                &&& forall |i:int| 0 <= i < final(registers)@.len() && i < old(registers)@.len()
                    ==> #[trigger] final(registers)@[i] == old(registers)@[i]
            }),
    {
        let Some(end) = failed_call_end(top, callee, arity) else {
            return None;
        };
        let ghost full = expanded_call_slots(registers@, buffer@, prefix, holes, extent, nil);
        let base = registers.len();
        let mut i = 0;
        while i < extent
            invariant
                i <= extent, base == old(registers)@.len(), base + extent <= usize::MAX,
                prefix <= buffer@.len(),
                full == expanded_call_slots(old(registers)@, buffer@, prefix, holes, extent, nil),
                registers@ == full.take(base + i),
            decreases extent - i,
        {
            let value = if i < holes {
                nil
            } else {
                let offset = i - holes;
                if offset < buffer.len() - prefix { buffer[prefix + offset] } else { nil }
            };
            let ghost prior = registers@;
            registers.push((None, value));
            assert(full[base + i] == (None, value));
            assert(registers@ == prior.push(full[base + i]));
            assert(registers@ =~= full.take(base + i + 1));
            i += 1;
        }
        assert(registers@ =~= full);
        registers.truncate(end);
        assert forall |i:int| 0 <= i < registers@.len() && i < old(registers)@.len()
            implies #[trigger] registers@[i] == old(registers)@[i] by {
            assert(registers@[i] == full[i]);
        }
        Some(end)
    }

    spec fn failure_values(slots: Seq<CallSlot>) -> Seq<u64> {
        Seq::new(slots.len(), |i:int| slots[i].1)
    }

    fn expose_implicit_row(
        registers: &[u64], caller: &mut Vec<u64>, label: Option<u64>,
    ) -> (row: Vec<u64>)
        requires
            registers@.len() + (if old(caller)@.len() == 0 { 0int }
                else if label.is_some() { 2int } else { 1int }) <= usize::MAX,
        ensures
            old(caller)@.len() == 0 ==> final(caller)@ == old(caller)@ && row@ == registers@,
            old(caller)@.len() > 0 ==> ({
                let prefix = if label.is_some() { registers@.push(label.unwrap()) } else { registers@ };
                &&& final(caller)@ == old(caller)@.drop_last()
                &&& row@ == prefix.push(old(caller)@.last())
                &&& label.is_some() ==> row@[registers@.len() as int] == label.unwrap()
                    && row@.len() == registers@.len() + 2
            }),
    {
        let error = caller.pop();
        let mut row = Vec::new();
        let mut i = 0;
        while i < registers.len()
            invariant i <= registers@.len(), row@ == registers@.take(i as int),
            decreases registers.len() - i,
        {
            row.push(registers[i]);
            assert(row@ =~= registers@.take(i as int + 1));
            i += 1;
        }
        assert(row@ =~= registers@);
        if let Some(diagnostic) = error {
            if let Some(label) = label {
                row.push(label);
            }
            row.push(diagnostic);
        }
        row
    }

    // operand_label uses the callee register for CALL and TAILCALL.
    // Its formatted token is eligible only for a byte diagnostic whose
    // message ends in that exact rendered label.
    fn callable_failure_row(
        slots: &[CallSlot], forwarded: &mut Vec<u64>, label: Option<u64>, matching_suffix: bool,
    ) -> (row: Vec<u64>)
        requires slots@.len() + 2 <= usize::MAX,
        ensures ({
            let values = failure_values(slots@);
            let show = matching_suffix && label.is_some() && old(forwarded)@.len() > 0;
            &&& old(forwarded)@.len() == 0 ==> row@ == values && final(forwarded)@ == old(forwarded)@
            &&& old(forwarded)@.len() > 0 ==> final(forwarded)@ == old(forwarded)@.drop_last()
                && row@ == (if show { values.push(label.unwrap()) } else { values })
                    .push(old(forwarded)@.last())
        }),
    {
        let mut values = Vec::new();
        let mut i = 0;
        while i < slots.len()
            invariant i <= slots@.len(), values@ == failure_values(slots@).take(i as int),
            decreases slots.len() - i,
        {
            values.push(slots[i].1);
            assert(values@ =~= failure_values(slots@).take(i as int + 1));
            i += 1;
        }
        assert(values@ =~= failure_values(slots@));
        expose_implicit_row(values.as_slice(), forwarded, if matching_suffix { label } else { None })
    }

    // Compose the argument-top failure branch with the visible row.
    // Valid frames guarantee an end inside the materialized extent.
    fn exposed_failed_call(
        registers: &mut Vec<CallSlot>, buffer: &[u64], prefix: usize, holes: usize,
        extent: usize, nil: u64, top: &mut Option<usize>, callee: usize, arity: usize,
        forwarded: &mut Vec<u64>, label: Option<u64>, matching_suffix: bool,
    ) -> (row: Vec<u64>)
        requires
            callee < old(registers)@.len(), prefix <= buffer@.len(),
            extent == 0 || holes + buffer@.len() - prefix <= extent,
            old(registers)@.len() + extent + 2 <= usize::MAX,
            arity == 0 ==> old(top).is_some() && callee < (*old(top)).unwrap()
                <= old(registers)@.len() + extent,
            arity != 0 ==> callee + arity <= old(registers)@.len() + extent,
        ensures ({
            let end = if arity == 0 { (*old(top)).unwrap() as int } else { callee + arity };
            let slots = expanded_call_slots(old(registers)@, buffer@, prefix, holes, extent, nil).take(end);
            let values = failure_values(slots);
            let show = matching_suffix && label.is_some() && old(forwarded)@.len() > 0;
            &&& final(registers)@ == slots
            &&& final(registers)@.len() == end
            &&& final(registers)@[callee as int] == old(registers)@[callee as int]
            &&& old(forwarded)@.len() == 0 ==> row@ == values
            &&& old(forwarded)@.len() > 0 ==> ({
                &&& row@ == (if show { values.push(label.unwrap()) } else { values })
                    .push(old(forwarded)@.last())
                &&& show ==> row@[end] == label.unwrap() && row@[end + 1] == old(forwarded)@.last()
                &&& !show ==> row@[end] == old(forwarded)@.last()
            })
        }),
    {
        capture_failed_arguments(registers, buffer, prefix, holes, extent, nil, top, callee, arity);
        callable_failure_row(registers.as_slice(), forwarded, label, matching_suffix)
    }

    // Once handler and any recursive attempts return, popping to the
    // original base cannot remove or reorder a protected caller.
    proof fn cleanup(before:Seq<Frame>,trace:Seq<Option<Frame>>,active:Seq<Frame>,
                     attempts:Seq<Frame>)
        requires extension(before,trace,active),
        ensures (active+attempts).take(before.len() as int)==before,
    {
        assert((active+attempts).take(before.len() as int) =~= before);
    }
}

// BEGIN restore_handler_frames
// pub(in crate::vm) fn restore_handler_frames(&mut self) {
//     let state = &mut self.debug_state;
//     let Some(trace) = &mut state.failed else {
//         return;
//     };
//     if state.failed_at.is_some() || trace.iter().any(|entry| entry.activation.is_none()) {
//         return;
//     }
//     // Failed frames arrive innermost first. Materialize shared slots
//     // before publishing the frame so a handler can edit a binding,
//     // collect, and inspect the new value again.
//     while let Some(entry) = trace.pop() {
//         let Some(mut frame) = entry.activation else {
//             break;
//         };
//         frame.locals.materialize();
//         frame.locals.root_for_hook(&mut self.roots);
//         self.roots.value(&frame.function);
//         state.stack.push(frame.function);
//         state.sites.push(frame.site);
//         state.locals.push(frame.locals);
//     }
// }
// END restore_handler_frames

// BEGIN operand_label
// fn operand_label(&self) -> Option<String> {
//     let pc = self.pc.checked_sub(1)?;
//     let proto = &self.function.proto;
//     let ins = Instruction(*proto.code.get(pc)?);
//     let op = ins.opcode().ok()?;
//     let reg = match op {
//         Opcode::Mmbin => {
//             if matches!(self.read(ins.a()).ok()?, Value::Int(_) | Value::Float(_)) {
//                 ins.b()
//             } else {
//                 ins.a()
//             }
//         }
//         Opcode::Mmbini
//         | Opcode::Mmbink
//         | Opcode::Settable
//         | Opcode::Seti
//         | Opcode::Setfield
//         | Opcode::Call
//         | Opcode::Tailcall => ins.a(),
//         Opcode::Gettable
//         | Opcode::Geti
//         | Opcode::Getfield
//         | Opcode::SelfOp
//         | Opcode::Unm
//         | Opcode::Bnot
//         | Opcode::Len => ins.b(),
//         Opcode::Concat if ins.b() == 2 => {
//             if matches!(
//                 self.read(ins.a()).ok()?,
//                 Value::Int(_) | Value::Float(_) | Value::Bytes(_)
//             ) {
//                 ins.a() + 1
//             } else {
//                 ins.a()
//             }
//         }
//         _ => return None,
//     };
//     let (key, kind) = super::symbols::register(proto, pc, reg)?;
//     Some(format!(" ({kind} '{}')", String::from_utf8_lossy(key)))
// }
// END operand_label

// BEGIN failed_callable_arguments
// let end = r.end(a + 1, b)?;
// let callee = r.read(a)?;
// let checked = if matches!(callee, Value::Native(_) | Value::Function(_)) {
//     Ok(())
// } else {
//     vm.check_callable(&callee)
// };
// if let Err(err) = checked {
//     return Err(vm.uncallable(r, a, end, err));
// }
// Ok((callee, end))
// END failed_callable_arguments

// BEGIN failed_call_uncallable
// pub(crate) fn uncallable(
//     &mut self,
//     r: &mut Frame,
//     a: usize,
//     _end: usize,
//     err: String,
// ) -> String {
//     #[cfg(feature = "c-host")]
//     if self.peer.is_some() && self.unrecoverable() {
//         r.materialize_spill();
//         Rc::make_mut(&mut r.regs).truncate(_end);
//     }
//     self.register_error(r, a, err)
// }
// END failed_call_uncallable

// BEGIN failed_call_end
// pub(crate) fn end(&mut self, start: usize, count: usize) -> Result<usize> {
//     result_end(&mut self.top, start, count).ok_or_else(|| "missing open result list".into())
// }
// END failed_call_end

// BEGIN failed_call_register_label
// pub(crate) fn register_error(&mut self, r: &Frame, reg: usize, err: String) -> String {
//     let prefix = self.instruction_prefix(r);
//     let label = super::symbols::register(&r.function.proto, r.pc - 1, reg);
//     self.operand_error(prefix, err, label)
// }
// END failed_call_register_label

// BEGIN failed_call_operand_error
// pub(super) fn operand_error(
//     &mut self,
//     prefix: Option<Vec<u8>>,
//     message: String,
//     label: Option<(&[u8], &'static str)>,
// ) -> String {
//     let mut raw = prefix.unwrap_or_default();
//     let original = self.debug_state.operand_bytes(&message);
//     let body = original.as_deref().unwrap_or(message.as_bytes());
//     let conversion = message == "number has no integer representation";
//     if let Some((name, kind)) = label
//         && (conversion || message.ends_with(" value"))
//     {
//         let (start, end) = if conversion {
//             body.split_at("number".len())
//         } else {
//             (body, &b""[..])
//         };
//         raw.extend_from_slice(start);
//         raw.extend_from_slice(b" (");
//         raw.extend_from_slice(kind.as_bytes());
//         raw.extend_from_slice(b" '");
//         raw.extend_from_slice(crate::stdlib::option_name(name));
//         raw.extend_from_slice(b"')");
//         raw.extend_from_slice(end);
//     } else if raw.is_empty() && original.is_none() {
//         return message;
//     } else {
//         raw.extend_from_slice(body);
//     }
//     self.diagnostic_bytes(raw)
// }
// END failed_call_operand_error

// BEGIN heap_boundary_fresh_stack
// let mut stack = self
//     .test_heap
//     .as_mut()
//     .map(|m| std::mem::take(&mut m.frames.spare))
//     .unwrap_or_default();
// let action = ByteExit::TailCall(target, args);
// let result = match self.run_protected_stack(&mut stack, action) {
// END heap_boundary_fresh_stack

// BEGIN heap_boundary_push_lua
// let mut frame = Frame::new(f, args)?;
// if let Value::Function(id) = target {
//     frame.owner = Some(id);
// }
// #[cfg(all(feature = "c-host", target_os = "linux"))]
// {
//     frame.inactive = self.enter_call_window(frame.owner);
// }
// stack.push(Activation::Lua(Box::new(frame)));
// END heap_boundary_push_lua

// BEGIN heap_boundary_step_lua
// let Some(Activation::Lua(frame)) = stack.last_mut() else {
//     return Err("missing coroutine frame".into());
// };
// let rows = self.debug_state.stack.len();
// let step = self.step_frame(frame);
// END heap_boundary_step_lua

// BEGIN heap_boundary_fresh_mark
// native_dispatch: false,
// concat: None,
// closers: CloseStack::default(),
// closing: None,
// mark: None,
// regs: Rc::new(regs),
// #[cfg(all(feature = "c-host", target_os = "linux"))]
// inactive: None,
// END heap_boundary_fresh_mark

// BEGIN heap_boundary_step_refresh
// fn step_frame_inner(&mut self, r: &mut Frame) -> Result<Step> {
//     r.refresh(self);
// END heap_boundary_step_refresh

// BEGIN heap_boundary_refresh_trace
// pub(super) fn activate(&mut self, vm: &mut Lua) {
//     self.mark = None;
//     self.refresh(vm);
// }
//
// // An owner traces the live closure and its current upvalues.
// // Tracing its original snapshot too would retain detached values
// // after upvaluejoin, including while the frame is suspended.
// fn direct_captures(&self) -> &[Slot] {
//     if self.owner.is_some() {
//         &[]
//     } else {
//         &self.function.upvalues
//     }
// }
//
// pub(crate) fn refresh(&mut self, vm: &mut Lua) {
//     self.mark = Some(
//         vm.roots
//             .frame(self.mark, &self.regs, self.direct_captures()),
//     );
//     if let Some(id) = self.owner {
//         vm.roots.value(&Value::Function(id));
//     }
//     if let Some(extra) = &self.varargs {
//         vm.roots.extra(extra);
//     }
//     for cell in &self.closers.values {
//         vm.roots.slot(cell);
//     }
// }
//
// pub(super) fn trace(&self, visit: &mut impl FnMut(&Value)) {
//     // A new field must be classified before this pattern compiles again.
//     let Self {
//         // Upvalues are read by direct_captures or by the owner's scan.
//         // Constants hold no arena object.
//         function: _,
//         owner: _,
//         #[cfg(feature = "c-host")]
//             exposed_error: _,
//         varargs: _,
//         // Register indices and pause points only.
//         suspension: _,
//         native_dispatch: _,
//         concat: _,
//         closers:
//             CloseStack {
//                 registers: _,
//                 values: _,
//             },
//         closing: _,
//         mark: _,
//         regs: _,
//         // Inactive slots are roots only after the failed frame exposes them.
//         #[cfg(all(feature = "c-host", target_os = "linux"))]
//             inactive: _,
//         pc: _,
//         top: _,
//         // Scalars only.
//         spill: _,
//         spill_extent: _,
//     } = self;
//     if let Some(id) = self.owner {
//         visit(&Value::Function(id));
//     }
//     for cell in self.regs.iter().chain(self.direct_captures()) {
//         visit(&cell.borrow());
//     }
//     if let Some(extra) = &self.varargs {
//         extra.borrow().iter().for_each(&mut *visit);
//     }
//     for cell in &self.closers.values {
//         visit(&cell.borrow());
//     }
// }
// END heap_boundary_refresh_trace

// BEGIN heap_boundary_close_restore
// pub(super) fn close<T>(self, vm: &mut Lua, outcome: Result<T>) -> Result<T> {
//     let result = vm.unwind(self.closers.values, outcome);
//     if let Some(mark) = self.mark {
//         vm.roots.restore(mark);
//     }
//     result
// }
// END heap_boundary_close_restore

// BEGIN heap_boundary_thread_seed
// let caller = self.threads.enter(id, call_depth, &mut self.debug_state);
// let mark = self.roots.mark();
// self.roots.value(&Value::Thread(id));
// self.activate_stack(&mut stack);
// let depth = exchange(&mut self.threads.yield_depth, Some(self.depth + 1));
// END heap_boundary_thread_seed

// BEGIN heap_boundary_active_queue
// Lane::Values => admit_cells(
//     &mut Items(lua.roots.objects.iter().copied().map(Some)),
//     queue,
// ),
// Lane::HostStacks =>
// {
//     #[cfg(feature = "c-host")]
//     for stack in &lua.roots.host_stacks {
//         admit_cells(&mut Items(stack.objects.iter().copied().map(Some)), queue);
//     }
// }
// Lane::Varargs => {
//     for extra in &lua.roots.extras {
//         let extra = extra.borrow();
//         admit_cells(&mut Items(extra.iter().map(Object::from_value)), queue);
//     }
// }
// Lane::Cells => admit_cells(&mut Items(lua.roots.slots.iter().map(held)), queue),
// END heap_boundary_active_queue

// BEGIN heap_boundary_parked_queue
// Object::Thread(id) => {
//     #[cfg(feature = "c-host")]
//     if !self.stop_before_atomic
//         && let Some(frame) = lua.threads.failed_lua(id)
//     {
//         frame.clear_error_tail();
//     }
//     lua.threads
//         .trace(id, |v| queue_object(Object::from_value(v), queue));
// }
// END heap_boundary_parked_queue

// BEGIN heap_boundary_failed_thread
// let stack = match threads.states.get(&id) {
//     Some(State::New(f)) => return visit(f),
//     Some(State::Failed(stack, e, _)) => {
//         visit(e);
//         stack
//     }
//     Some(State::Suspended(stack)) => stack,
//     _ => return,
// };
// for activation in stack {
//     activation.trace(visit);
// }
// END heap_boundary_failed_thread

// BEGIN resume_transfer_root
// pub(super) fn transfer_resume(&mut self, id: usize, caller: super::gc::Mark) {
//     let direct = match self.threads.states.get(&id) {
//         Some(State::New(Value::Function(f))) => self.byte_functions.contains_key(f),
//         Some(State::Suspended(stack)) => {
//             matches!(stack.last(), Some(Activation::Lua(frame)) if !frame.paused_hook())
//         }
//         _ => false,
//     };
//     if direct {
//         self.roots.restore(caller);
//         self.roots.value(&Value::Thread(id));
//     }
// }
// END resume_transfer_root

// BEGIN resume_state_publication
// exchange(&mut self.threads.yield_depth, depth);
// self.roots.restore(mark);
// self.threads.leave(caller, &mut self.debug_state);
// let outcome = match outcome {
//     Ok(Stop::Yield(values)) => {
//         // Ordinary coroutine yields need no continuation scan.
//         if self.test_heap.is_some() {
//             for activation in &mut stack {
//                 if let Activation::Api(frame) = activation {
//                     frame.suspended = true;
//                 }
//             }
//         }
//         Ok((values, true))
//     }
//     Ok(Stop::Return(values)) => Ok((values, false)),
//     // The run loop performs every resume before it returns.
//     Ok(Stop::Resume(_)) => Err((bytes("missing coroutine frame"), Failure::Runtime)),
//     Err(msg) => {
//         let memory_error = self.pending_error.is_none() && msg == "not enough memory";
//         let error = self.take_protected_error(&msg);
//         #[cfg(feature = "c-host")]
//         if closing_self && self.peer.is_some() {
//             // Reset leaves the close error at the base before
//             // lua_resume pushes its own error result.
//             self.threads.test_slots.insert(id, vec![error.clone()]);
//         }
//         #[cfg(feature = "c-host")]
//         let memory_error = memory_error || self.host_allocation_error(&error);
//         let kind = if memory_error {
//             Failure::Memory
//         } else {
//             Failure::Runtime
//         };
//         Err((error, kind))
//     }
// };
// let (state, result) = publish(stack, outcome);
// self.threads.states.insert(id, state);
// END resume_state_publication

// BEGIN thread_object_from_value
// fn from_value(value: &Value) -> Option<Self> {
//     match value {
//         Value::Table(id) | Value::Userdata(id) => Some(Self::Table(*id)),
//         Value::Function(id) => Some(Self::Function(*id)),
//         Value::Thread(id) => Some(Self::Thread(*id)),
//         _ => None,
//     }
// }
// END thread_object_from_value

// BEGIN thread_object_registrar
// pub(super) fn value(&mut self, value: &Value) {
//     if let Some(object) = Object::from_value(value) {
//         self.objects.push(object);
//     }
// }
// END thread_object_registrar

// BEGIN thread_wrapper_lookup
// pub(super) fn wrapper(&self, id: usize) -> Option<usize> {
//     self.wrappers.get(&id).copied()
// }
// END thread_wrapper_lookup

// BEGIN gc_exposed_failed_lua
// pub(super) fn failed_lua(&self, id: usize) -> Option<&Frame> {
//     let State::Failed(stack, ..) = self.states.get(&id)? else {
//         return None;
//     };
//     let Activation::Lua(frame) = stack.last()? else {
//         return None;
//     };
//     frame.exposed_error.is_some().then_some(frame.as_ref())
// }
// END gc_exposed_failed_lua

// BEGIN gc_exposed_slot_sync
// pub(super) fn sync_error_slots(&self, slots: &mut [Value], loaded: &[Value]) {
//     if let Some(top) = &self.exposed_error {
//         top.set(slots.len());
//     }
//     // A call or setupvalue on the failed thread itself can update
//     // an open cell while the API prefix still holds its old image.
//     // Import new or edited slots and leave untouched aliases live.
//     for (i, (cell, value)) in self.regs.iter().zip(slots).enumerate() {
//         let next = std::mem::replace(value, Value::Nil);
//         if loaded
//             .get(i)
//             .is_none_or(|old| !super::host_api::unchanged(old, &next))
//         {
//             cell.replace(next);
//         }
//     }
// }
// END gc_exposed_slot_sync

// BEGIN gc_exposed_tail_clear
// pub(super) fn clear_error_tail(&self) {
//     // lua_settop can leave open upvalues above top until the next
//     // atomic traversal. Clear the actual cells shared by closures.
//     if let Some(top) = &self.exposed_error {
//         for cell in self.regs.iter().skip(top.get()) {
//             cell.replace(Value::Nil);
//         }
//     }
// }
// END gc_exposed_tail_clear

// BEGIN gc_exposed_atomic_entry
// fn mark_live(&mut self, full: bool) {
//     debug_assert!(self.collector.work.is_empty());
//     self.trace_live(full, false)
// }
// END gc_exposed_atomic_entry

// BEGIN gc_exposed_atomic_probe
// "T.gcstate" if arg == super::bytes("enteratomic") => {
//     self.sweep(usize::MAX);
//     self.trace_live(true, true);
// }
// "T.gcstate" if arg == super::bytes("sweepallgc") => {
//     self.sweep(usize::MAX);
//     self.collector
//         .observations
//         .get_or_insert_with(Default::default)
//         .before_sweep();
//     self.mark_live(true);
// }
// END gc_exposed_atomic_probe

verus! {
    // A row is the identity of the corresponding function/site/locals
    // triple. Hook edits can change that row's contents, so they are
    // deliberately not part of its identity.
    type HookRow = u64;
    type HookSlot = (usize, HookRow);

    spec fn hook_slots(
        slots: Seq<HookSlot>, rows: Seq<HookRow>, caller: Seq<HookRow>,
    ) -> bool {
        &&& rows.len() == caller.len() + slots.len()
        &&& rows.take(caller.len() as int) == caller
        &&& forall |i:int| 0 <= i < slots.len() ==>
            #[trigger] slots[i].0 > 0 && rows[caller.len() + i] == slots[i].1
        &&& forall |i:int,j:int| 0 <= i < j < slots.len() ==>
            #[trigger] slots[i].0 < #[trigger] slots[j].0
    }

    spec fn hooks_fit_heap(slots: Seq<HookSlot>, heap_depth: int) -> bool {
        slots.len() == 0 || slots.last().0 < heap_depth
    }

    // The resumable path publishes its normal debugger row without a
    // synchronous ledger entry. An empty synchronous heap is already
    // represented by the enclosing dispatcher.
    fn trace_heap_slots(
        slots: &mut Vec<HookSlot>, rows: &mut Vec<HookRow>,
        depth: usize, resumable: bool, row: HookRow, Ghost(caller): Ghost<Seq<HookRow>>,
    ) -> (publish: bool)
        requires
            hook_slots(old(slots)@, old(rows)@, caller),
            !resumable && depth > 0 ==> ({
                &&& old(rows)@.len() < usize::MAX
                &&& hooks_fit_heap(old(slots)@, depth as int)
            }),
        ensures
            hook_slots(final(slots)@, final(rows)@, caller),
            publish == (resumable || depth > 0),
            ({
                let synchronous = !resumable && publish;
                &&& final(slots)@ == if synchronous { old(slots)@.push((depth, row)) } else { old(slots)@ }
                &&& final(rows)@ == if synchronous { old(rows)@.push(row) } else { old(rows)@ }
                &&& (synchronous ==> hooks_fit_heap(final(slots)@, depth + 1))
            }),
    {
        if resumable {
            return true;
        }
        if depth == 0 {
            return false;
        }
        let ghost before = slots@;
        slots.push((depth, row));
        rows.push(row);
        proof {
            assert(rows@.take(caller.len() as int) =~= caller);
            assert forall |i:int,j:int| 0 <= i < j < slots@.len() implies
                #[trigger] slots@[i].0 < #[trigger] slots@[j].0 by {
                if j == before.len() && i != j - 1 {
                    assert(before[i].0 < before[j - 1].0);
                }
            }
        }
        true
    }

    fn pop_heap_slot(
        slots: &mut Vec<HookSlot>, rows: &mut Vec<HookRow>, Ghost(caller): Ghost<Seq<HookRow>>,
    )
        requires hook_slots(old(slots)@, old(rows)@, caller), old(slots)@.len() > 0,
        ensures
            hook_slots(final(slots)@, final(rows)@, caller),
            final(slots)@ == old(slots)@.drop_last(),
            final(rows)@ == old(rows)@.drop_last(),
    {
        slots.pop();
        rows.pop();
        assert(rows@.take(caller.len() as int) =~= caller);
    }

    // A completed tracked return pops its ownership record even if
    // the hook disabled itself. A failing hook leaves the record for
    // the recovery loop or the wrapper cleanup. Returning a tail call
    // skips the return hook and supplies ok=true for the pop.
    fn traced_heap_return(
        slots: &mut Vec<HookSlot>, rows: &mut Vec<HookRow>, depth: usize, ok: bool,
        Ghost(caller): Ghost<Seq<HookRow>>,
    ) -> (matched: bool)
        requires
            hook_slots(old(slots)@, old(rows)@, caller),
            hooks_fit_heap(old(slots)@, depth + 1),
        ensures
            hook_slots(final(slots)@, final(rows)@, caller),
            matched == (old(slots)@.len() > 0 && old(slots)@.last().0 == depth),
            ok ==> hooks_fit_heap(final(slots)@, depth as int),
            if matched && ok {
                &&& final(slots)@ == old(slots)@.drop_last()
                &&& final(rows)@ == old(rows)@.drop_last()
            } else {
                &&& final(slots)@ == old(slots)@
                &&& final(rows)@ == old(rows)@
            },
    {
        let matched = match slots.last() {
            Some(slot) => slot.0 == depth,
            None => false,
        };
        if matched && ok {
            let ghost before = slots@;
            pop_heap_slot(slots, rows, Ghost(caller));
            proof {
                if slots@.len() > 0 {
                    assert(slots@.last() == before[before.len() - 2]);
                    assert(before[before.len() - 2].0 < before.last().0);
                }
            }
        }
        matched
    }

    // Recovery visits the failing debug slots only after the message
    // handler, then removes the suffix above the protected activation
    // before running closers. The protected row survives to its return.
    fn recover_heap_slots(
        slots: &mut Vec<HookSlot>, rows: &mut Vec<HookRow>, index: usize,
        Ghost(caller): Ghost<Seq<HookRow>>,
    )
        requires hook_slots(old(slots)@, old(rows)@, caller),
        ensures
            hook_slots(final(slots)@, final(rows)@, caller),
            hooks_fit_heap(final(slots)@, index + 1),
            final(slots)@ == old(slots)@.take(final(slots)@.len() as int),
            final(rows)@ == old(rows)@.take(final(rows)@.len() as int),
            forall |i:int| 0 <= i < old(slots)@.len() ==>
                (i < final(slots)@.len()) == (#[trigger] old(slots)@[i].0 <= index),
    {
        let ghost before = slots@;
        let ghost initial_rows = rows@;
        loop
            invariant
                hook_slots(slots@, rows@, caller),
                before == old(slots)@, initial_rows == old(rows)@,
                slots@.len() <= before.len(), rows@.len() <= initial_rows.len(),
                slots@ == before.take(slots@.len() as int),
                rows@ == initial_rows.take(rows@.len() as int),
                forall |i:int| slots@.len() <= i < before.len() ==>
                    #[trigger] before[i].0 > index,
            decreases slots@.len(),
        {
            match slots.last() {
                Some(slot) if slot.0 > index => {
                    let ghost depth = slot.0;
                    assert(before[slots@.len() - 1].0 == depth);
                    pop_heap_slot(slots, rows, Ghost(caller));
                    assert(slots@ =~= before.take(slots@.len() as int));
                    assert(rows@ =~= initial_rows.take(rows@.len() as int));
                },
                _ => {
                    proof {
                        assert forall |i:int| 0 <= i < slots@.len() implies #[trigger] before[i].0 <= index by {
                            if i < slots@.len() - 1 {
                                assert(slots@[i].0 < slots@.last().0);
                            }
                        }
                    }
                    assert(slots@ == old(slots)@.take(slots@.len() as int));
                    assert(rows@ == old(rows)@.take(rows@.len() as int));
                    assert forall |i:int| 0 <= i < old(slots)@.len() implies
                        (i < slots@.len()) == (#[trigger] old(slots)@[i].0 <= index) by {};
                    return;
                },
            }
        }
    }

    // A terminal return/error discards every synchronous debug record
    // still owned by this dispatch. A resumable dispatch starts with
    // an empty synchronous ledger and uses its separate restore path.
    fn finish_heap_slots(
        slots: &mut Vec<HookSlot>, rows: &mut Vec<HookRow>, Ghost(caller): Ghost<Seq<HookRow>>,
    )
        requires hook_slots(old(slots)@, old(rows)@, caller),
        ensures final(slots)@.len() == 0, final(rows)@ == caller,
    {
        while slots.len() > 0
            invariant hook_slots(slots@, rows@, caller),
            decreases slots@.len(),
        {
            pop_heap_slot(slots, rows, Ghost(caller));
        }
        assert(rows@.take(caller.len() as int) =~= rows@);
    }
}

// BEGIN heap_hook_entry_guard
// fn trace_heap_entry(&self, stack: &[Activation], traced: &mut Vec<usize>) -> bool {
//     if self.threads.yield_depth == Some(self.depth + 1) {
//         return true;
//     }
//     if stack.is_empty() {
//         return false;
//     }
//     traced.push(stack.len());
//     true
// }
// END heap_hook_entry_guard

// BEGIN heap_hook_dofile_entry
// ByteExit::TailCall(Value::Native("dofile"), mut args) => {
//     if self.trace_heap_entry(stack, traced) {
//         self.debug_state.push(Value::Native("dofile"));
//         self.transfer_hook("call", &mut args)?;
//     }
//     let target = self.dofile_chunk(args)?;
//     stack.push(Activation::Forward);
//     action = ByteExit::TailCall(target, vec![]);
//     continue;
// }
// END heap_hook_dofile_entry

// BEGIN heap_hook_pairs_entry
// ByteExit::TailCall(target @ Value::Native("pairs"), mut args)
//     if !args.is_empty() =>
// {
//     let visible = self.trace_heap_entry(stack, traced);
//     if visible {
//         self.debug_state.push(target.clone());
//         self.transfer_hook("call", &mut args)?;
//     }
//     if !tail
//         && redirects == 0
//         && let Some(Activation::Lua(caller)) = stack.last()
//     {
//         caller.release_arguments(self, &target, &args);
//     }
//     let value = args[0].clone();
//     let method = self.metamethod(&value, "__pairs");
//     let bindings = if visible {
//         self.debug_state.retain_native(args.into_iter());
//         self.debug_state.locals.last().unwrap().bindings.clone()
//     } else {
//         Rc::new(
//             args.into_iter()
//                 .map(|value| (Rc::from("(C temporary)"), Slot::new(value.into())))
//                 .collect(),
//         )
//     };
//     for (_, slot) in bindings.iter() {
//         self.roots.slot(slot);
//     }
//     let charged = method.is_some();
//     if charged
//         && let Some(error) =
//             super::native_call_full(self.native_depth, self.sync_dispatches)
//     {
//         return Err(error.into());
//     }
//     enter_pairs(
//         stack,
//         &mut self.native_depth,
//         PairsSlots(bindings, charged, None),
//     );
//     action = if let Some(method) = method {
//         ByteExit::TailCall(method, vec![value])
//     } else {
//         ByteExit::Return(vec![Value::Native("next"), value, Value::Nil, Value::Nil])
//     };
//     continue;
// }
// END heap_hook_pairs_entry

// BEGIN heap_hook_protected_entry
// if self.trace_heap_entry(stack, traced) {
//     self.debug_state.push(Value::Native(name));
//     self.transfer_hook("call", &mut args)?;
//     if name == "xpcall" {
//         self.debug_state.retain_native(args.iter().take(2).cloned());
//     }
// }
// END heap_hook_protected_entry

// BEGIN heap_hook_protected_immediate
// if stack.len() == limit {
//     let message = if recovering {
//         "error in error handling"
//     } else {
//         STACK_OVERFLOW
//     };
//     self.native_depth += 1;
//     self.debug_state.add_guards(1);
//     let error = match handler {
//         Some(handler) => self.with_overflow_stack(stack, |vm| {
//             vm.apply_handler(handler, message)
//         }),
//         None => bytes(message),
//     };
//     self.debug_state.drop_guard();
//     self.native_depth -= 1;
//     let mut values = vec![Value::Bool(false), error];
//     let traced_return = traced.last() == Some(&stack.len());
//     if self.threads.yield_depth == Some(self.depth + 1) || traced_return {
//         self.transfer_hook("return", &mut values)?;
//         self.debug_state.pop();
//         if traced_return {
//             traced.pop();
//         }
//     }
//     action = ByteExit::Return(values);
//     continue;
// }
// END heap_hook_protected_immediate

// BEGIN heap_hook_lua_entry
// if let Some(f) = f {
//     if self.trace_heap_entry(stack, traced) {
//         if let Err(error) = self.enter_function(target.clone()) {
//             if traced.last() == Some(&stack.len()) {
//                 traced.pop();
//             }
//             return Err(error);
//         }
//         self.debug_state.set_call_name(name.take());
//         if let Some(locals) = self.debug_state.locals.last_mut() {
//             locals.redirects = redirects;
//             locals.tail_call = tail;
//             #[cfg(all(feature = "c-host", target_os = "linux"))]
//             {
//                 locals.hook_caller_base = hook_caller_base.take();
//             }
//         }
//         self.transfer_hook(if tail { "tail call" } else { "call" }, &mut args)?;
//     } else if tail && let Some(row) = self.debug_state.stack.last_mut() {
//         // The first slot now belongs to the new callee.
//         *row = target.clone();
//         if let Some(locals) = self.debug_state.locals.last_mut() {
//             locals.redirects = redirects;
//             locals.tail_call = true;
//             #[cfg(all(feature = "c-host", target_os = "linux"))]
//             {
//                 locals.hook_caller_base = hook_caller_base.take();
//             }
//         }
//     }
// END heap_hook_lua_entry

// BEGIN heap_hook_native_return
// ReturnTo::Leave => {
//     let _pairs = match leave_frame(stack, &mut self.native_depth, native_floor)
//     {
//         Some(Activation::Pairs(row)) => {
//             if let Some(IteratorLookup { mark, prefix }) = row.2 {
//                 let index = row.0.last().unwrap().1.borrow().clone();
//                 let frame = self.debug_state.locals.last_mut().unwrap();
//                 Rc::make_mut(&mut frame.bindings).truncate(prefix);
//                 values = self.iterator_result(index, super::at(&values, 0));
//                 self.roots.restore(mark);
//             } else {
//                 values.resize(4, Value::Nil);
//             }
//             Some(row)
//         }
//         Some(Activation::Protected(_, base)) => {
//             self.debug_state.drop_guard();
//             values.insert(0, Value::Bool(true));
//             if base.is_some() {
//                 action = ByteExit::Return(values);
//                 continue;
//             }
//             None
//         }
//         _ => None,
//     };
//     let traced_return = traced.last() == Some(&stack.len());
//     if self.threads.yield_depth == Some(self.depth + 1) || traced_return {
//         self.transfer_hook("return", &mut values)?;
//         self.debug_state.pop();
//         if traced_return {
//             traced.pop();
//         }
//     }
//     action = ByteExit::Return(values);
//     continue;
// }
// END heap_hook_native_return

// BEGIN heap_hook_lua_return
// if traced.last() == Some(&stack.len()) {
//     if let ByteExit::Return(values) = &mut exit {
//         self.transfer_hook("return", values)?;
//     }
//     self.debug_state.pop();
//     traced.pop();
// }
// frame.close(self, Ok(exit))?
// END heap_hook_lua_return

// BEGIN heap_hook_protected_recovery
// let Some((index, base)) = catching_boundary(stack, closing) else {
//     #[cfg(all(feature = "c-host", target_os = "linux"))]
//     if self.unrecoverable() {
//         for entry in &mut *stack {
//             if let Activation::Lua(frame) = entry {
//                 frame.reveal_inactive();
//             }
//         }
//     }
//     return Err(message);
// };
// // xpcall inspects the failing frames before unwinding. A
// // successful __close resumes an already transformed error.
// #[cfg(feature = "c-host")]
// let resumed_error = resumed_error
//     || self
//         .pending_error
//         .as_ref()
//         .is_some_and(|e| self.host_allocation_error(e));
// if let Some(handler) = recovery_handler(&stack[index], resumed_error) {
//     // API protection has no Lua xpcall frame of its own.
//     let (handler, slot) = handler.resolve();
//     let slot = slot.or_else(|| {
//         if base.is_none()
//             && (synchronous_library || self.threads.yield_depth == Some(self.depth + 1))
//         {
//             self.debug_state.handler_slot()
//         } else {
//             None
//         }
//     });
//     let outer = self.native_depth;
//     if !coroutine_resume {
//         self.native_depth += normal_close_depth(stack);
//     }
//     self.pending_error = Some(if synchronous_library {
//         self.with_dispatch_depth(|vm| vm.retry_handler(handler, slot, &message))
//     } else {
//         self.retry_handler(handler, slot, &message)
//     });
//     self.native_depth = outer;
//     if self.threads.closing_self() {
//         return Err(message);
//     }
// }
// // lua_resume catches the throw outside the native calls. The
// // message handler saw the failing depth, while recovery runs
// // from the resumer's saved level, even without an earlier yield.
// if coroutine_resume {
//     rebase_pairs(stack, &mut self.native_depth, native_floor);
// } else {
//     repay_region(
//         stack,
//         index + 1,
//         &mut self.native_depth,
//         native_floor,
//         &mut self.sync_dispatches,
//     );
// }
// // Keep the register frames for pending closers, but remove
// // failed activations from the debugger before entering __close.
// while traced.last().is_some_and(|slot| *slot > index) {
//     traced.pop();
//     self.debug_state.pop();
// }
// if let Some(depth) = base {
//     while self.debug_state.stack.len() > depth {
//         self.debug_state.pop()
//     }
// } else if self.threads.yield_depth == Some(self.depth + 1) {
//     drop(self.debug_state.suspend_failed());
// }
// self.detach_failed_region(stack, index + 1);
// END heap_hook_protected_recovery

// BEGIN heap_hook_row_push
// pub(super) fn push(&mut self, f: Value) {
//     #[cfg(feature = "c-host")]
//     {
//         self.call_peak = self.call_peak.max(self.stack.len() + 1);
//     }
//     self.push_entered(f);
// }
//
// // The caller has already raised the recorded peak.
// fn push_entered(&mut self, f: Value) {
//     self.stack.push(f);
//     self.sites.push(CallSite::default());
//     let bindings = self.empty_bindings.get_or_insert_default().clone();
//     self.locals.push(super::locals::Locals::empty(bindings));
// }
// END heap_hook_row_push

// BEGIN heap_hook_row_pop
// pub(super) fn pop(&mut self) {
//     // A failed dispatch may have stopped before binding the table.
//     if self.hook_vararg.is_some() {
//         let _ = self.take_hook_vararg();
//     }
//     self.stack.pop();
//     self.sites.pop();
//     self.locals.pop();
// }
// END heap_hook_row_pop

// BEGIN heap_marker_fresh_spare
// debug_assert!(stack.is_empty());
// stack.clear();
// memory.frames.spare = stack;
// END heap_marker_fresh_spare

// BEGIN heap_marker_accept
// ReturnTo::Accept => {
//     let Some(Activation::Lua(frame)) = stack.last_mut() else {
//         return Err("missing coroutine frame".into());
//     };
//     repay_call(
//         &mut self.native_depth,
//         native_floor,
//         &mut frame.native_dispatch,
//     );
//     self.collector.charge_result(&values);
//     frame.accept(values)?;
// }
// END heap_marker_accept

// BEGIN heap_marker_named_step
// let Some(Activation::Lua(frame)) = stack.last_mut() else {
//     return Err("missing coroutine frame".into());
// };
// let rows = self.debug_state.stack.len();
// let step = self.step_frame(frame);
// if step.is_err() && self.unrecoverable() && self.debug_state.stack.len() == rows {
//     self.debug_state.publish_frame(rows - 1, frame);
// }
// action = match follow(
//     step,
//     &mut self.native_depth,
//     self.sync_dispatches,
//     &mut frame.native_dispatch,
// ) {
//     Follow::Park => return Ok(Stop::Yield(vec![])),
//     Follow::Raise(error) => return Err(error),
//     Follow::InvalidCharge => return Err("native charge already held".into()),
//     Follow::Overflow(error) => {
//         if error != "C stack overflow" {
//             return Err(error.into());
//         }
//         if let Some((f, pc)) = frame.last_instruction() {
//             self.debug_state.byte_line(f, pc);
//         }
//         let mut site = self.error_location(0);
//         if site.is_none()
//             && frame
//                 .last_instruction()
//                 .is_some_and(|(f, _)| f.proto.source.is_none())
//         {
//             site = Some(b"?:?: ".to_vec());
//         }
//         return Err(self.operand_error(site, error.into(), None));
//     }
//     Follow::Enter(target, args, call_name) => {
//         name = call_name;
//         ByteExit::TailCall(target, args)
//     }
//     Follow::Leave(mut exit) => {
//         let Some(Activation::Lua(frame)) = stack.pop() else {
//             return Err("missing coroutine frame".into());
//         };
// END heap_marker_named_step

// BEGIN heap_marker_repay_recovery
// if coroutine_resume {
//     rebase_pairs(stack, &mut self.native_depth, native_floor);
// } else {
//     repay_region(
//         stack,
//         index + 1,
//         &mut self.native_depth,
//         native_floor,
//         &mut self.sync_dispatches,
//     );
// }
// END heap_marker_repay_recovery

// BEGIN heap_marker_sync_floor
// fn run_protected_stack(&mut self, stack: &mut Stack, action: ByteExit) -> Result<Stop> {
//     // A fresh synchronous entry includes the host protection record.
//     // Only this native invocation pays for it.
//     let guards = self.debug_state.guards;
//     let outer = enter_run(&mut self.native_depth, charged_depth(stack));
//     self.debug_state.add_guards(protected_count(stack));
//     let mut traced = Vec::new();
//     let result = self.resume_traced(stack, action, outer, false, &mut traced, false);
//     self.debug_state.guards = guards;
//     self.native_depth = outer;
//     if result.is_ok() || !self.unrecoverable() {
//         for _ in traced {
//             self.debug_state.pop();
//         }
//     }
//     result
// }
// END heap_marker_sync_floor
