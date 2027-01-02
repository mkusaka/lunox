//! Kernels proved by verification/transitions.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::kernels::accounting::{charge_substitution, enter_run, repay_boundary};
#[cfg(not(verus_keep_ghost))]
use crate::kernels::handler_frames::native_call_full;
#[cfg(not(verus_keep_ghost))]
use crate::kernels::protected::{charged_depth, protected_boundary, repay_native, suspend_closer};
#[cfg(not(verus_keep_ghost))]
use crate::kernels::return_route::FrameKind;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Values;
#[cfg(not(verus_keep_ghost))]
use crate::vm::bytevm::ByteExit;

#[cfg(not(verus_keep_ghost))]
use crate::vm::bytevm::{live_result, take_close_target};
#[cfg(not(verus_keep_ghost))]
use crate::vm::coroutine::Activation;
#[cfg(not(verus_keep_ghost))]
use crate::vm::coroutine::PairsSlots;
#[cfg(not(verus_keep_ghost))]
use crate::vm::coroutine::Stack;
#[cfg(not(verus_keep_ghost))]
use crate::vm::coroutine::{ChildLoop, ProtectedHandler, RecoveryClosing, ResetClosing};
#[cfg(not(verus_keep_ghost))]
use crate::vm::{NATIVE_LIMIT, Value};
use std::collections::{HashMap, hash_map::Entry};
use std::hash::BuildHasher;

#[cfg(verus_keep_ghost)]
verus! { broadcast use {group_hash_axioms, vstd::laws_eq::group_laws_eq}; }

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == frame_kind(frame),
))]
pub(crate) fn kind(frame: Option<&Activation>) -> FrameKind {
    match frame {
        None => FrameKind::Empty,
        Some(Activation::Lua(_)) => FrameKind::Lua,
        Some(Activation::Substitution(_)) => FrameKind::Substitution,
        Some(Activation::Api(_)) => FrameKind::Api,
        #[cfg(any(verus_keep_ghost, feature = "c-host"))]
        Some(Activation::Call(_)) => FrameKind::Call,
        Some(Activation::Pairs(_)) => FrameKind::Pairs,
        Some(Activation::Protected(..)) => FrameKind::Protected,
        Some(Activation::Forward) => FrameKind::Forward,
        Some(Activation::Closing(..)) => FrameKind::Closing,
        Some(Activation::Closers(..)) => FrameKind::Closers,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Failure {
    Runtime,
    Memory,
    // After lua_resume the API stack owns the ordinary error object.
    // The host can pop it or supply a replacement before either close.
    #[cfg(any(verus_keep_ghost, feature = "c-host"))]
    Exposed,
}

#[path = "step_follow.rs"]
mod step_follow;
#[cfg(verus_keep_ghost)]
pub(crate) use step_follow::charge_call;
pub(crate) use step_follow::{Follow, follow, native_reply};

// An exposed argument window takes one native level only while its
// comparison is running. Refusal leaves both counters unchanged.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(error =>
    requires !*old(charged),
    ensures
        error == native_call_error_at(*old(depth) as int + sync as int + 1),
        error.is_some() ==> *final(depth) == *old(depth) && !*final(charged),
        error.is_none() ==> *final(depth) == *old(depth) + 1 && *final(charged),
))]
pub(crate) fn admit_library_callback(
    depth: &mut usize,
    sync: usize,
    charged: &mut bool,
) -> Option<&'static str> {
    if let Some(error) = native_call_full(*depth, sync) {
        return Some(error);
    }
    *depth += 1;
    *charged = true;
    None
}

// A synchronous gsub call holds its charge separately from native_depth.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(error =>
    ensures
        error == native_call_error_at(depth as int + *old(sync) as int + 1),
        error.is_some() ==> *final(sync) == *old(sync) && *final(charged) == *old(charged),
        error.is_none() ==> *final(sync) == *old(sync) + 1 && *final(charged),
))]
pub(crate) fn admit_substitution(
    depth: usize,
    sync: &mut usize,
    charged: &mut bool,
) -> Option<&'static str> {
    if let Some(error) = native_call_full(depth, *sync) {
        return Some(error);
    }
    charge_substitution(sync, charged);
    None
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum State {
    New(Value),
    Active,
    Suspended(Stack),
    Failed(Stack, Value, Failure),
    Dead,
}

// A remote main state uses the host's admission rule, not Lua's status
// string. An active thread cannot be a new child, even for the host.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(error =>
    ensures error == resume_error(id, current, remote, match state { Some(s) => Some(*s), None => None }, counted, native),
))]
pub(crate) fn resume_refusal(
    id: usize,
    current: usize,
    remote: bool,
    state: Option<&State>,
    counted: bool,
    native: usize,
) -> Option<&'static str> {
    if (id == 0 && !remote) || matches!(state, Some(State::Active)) {
        Some("cannot resume non-suspended coroutine")
    } else if !remote
        && (id == current || !matches!(state, Some(State::New(_) | State::Suspended(_))))
    {
        Some("cannot resume dead coroutine")
    } else if counted && native >= NATIVE_LIMIT {
        Some("C stack overflow")
    } else {
        None
    }
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires *old(native) < usize::MAX,
    ensures out == *old(native), *final(native) == out + 1,
))]
pub(crate) fn enter_resume_level(native: &mut usize) -> usize {
    let floor = *native + 1;
    exchange(native, floor)
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(error =>
    ensures error == if counted && new && floor >= 200 { Some("C stack overflow") } else { None },
))]
pub(crate) fn resume_body_error(counted: bool, new: bool, floor: usize) -> Option<&'static str> {
    if counted && new && floor >= NATIVE_LIMIT {
        Some("C stack overflow")
    } else {
        None
    }
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(children).len() < usize::MAX,
    ensures final(children)@ == old(children)@.push(child), out == start,
))]
pub(crate) fn park_child<T, A>(children: &mut Vec<T>, child: T, start: A) -> A {
    children.push(child);
    start
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures if old(children)@.len() == 0 {
        out.is_none() && final(children)@ == old(children)@
    } else {
        out == Some(old(children)@.last()) && final(children)@ == old(children)@.drop_last()
    },
))]
pub(crate) fn take_child<T>(children: &mut Vec<T>) -> Option<T> {
    children.pop()
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum ChildStep<R, S> {
    Resume(R),
    Stop(S),
}

// Drive nested resumes without recursing on the native stack.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(effects).ready(Seq::<C>::empty()), old(effects).action_ready(action),
    ensures final(effects).ready(Seq::<C>::empty()), final(effects).done(),
        final(effects).context() == old(effects).context(),
))]
#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
pub(crate) fn drive_children<C, A, R, S, E: ChildLoop<C, A, R, S>>(
    effects: &mut E,
    mut action: A,
) -> S {
    let mut children = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant effects.ready(children@), effects.action_ready(action),
            effects.context() == old(effects).context(),
    ))]
    loop {
        action = match effects.step(&mut children, action) {
            ChildStep::Resume(request) => effects.push_child(&mut children, request),
            ChildStep::Stop(stop) => {
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost parked = children@; }
                let Some(child) = take_child(&mut children) else {
                    #[cfg(verus_keep_ghost)]
                    proof! { assert(parked =~= Seq::<C>::empty()); }
                    return stop;
                };
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost remaining = children@; }
                #[cfg(verus_keep_ghost)]
                proof! { assert(remaining.push(child) =~= parked); }
                effects.resume_parent(
                    child,
                    stop,
                    #[cfg(verus_keep_ghost)]
                    verus_exec_expr!(Ghost(remaining)),
                )
            }
        };
    }
}

// Take the parked frames of a thread that can run. A refusal must leave
// the state alone, since a failed thread still owns its close list.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures match *old(state) {
        State::New(target) => *final(state) is Active && out.is_some()
            && out.unwrap().0@.len()==0 && out.unwrap().1==ByteExit::TailCall(target,args),
        State::Suspended(stack) => *final(state) is Active && out.is_some()
            && out.unwrap().0==stack && out.unwrap().1==ByteExit::Return(args),
        _ => out.is_none() && *final(state)==*old(state),
    },
))]
pub(crate) fn begin_resume(state: &mut State, args: Values) -> Option<(Stack, ByteExit)> {
    if !matches!(state, State::New(_) | State::Suspended(_)) {
        return None;
    }
    let mut parked = State::Active;
    std::mem::swap(state, &mut parked);
    match parked {
        State::New(target) => Some((Vec::new(), ByteExit::TailCall(target, args))),
        State::Suspended(stack) => Some((stack, ByteExit::Return(args))),
        _ => None,
    }
}

// Test admission and take the frames in the same state-slot operation.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures resume_outcome(id, current, remote, Some(*old(state)), counted, native, args, out),
        *final(state) == if out.is_ok() { State::Active } else { *old(state) },
))]
fn resume_state(
    state: &mut State,
    args: Values,
    id: usize,
    current: usize,
    remote: bool,
    counted: bool,
    native: usize,
) -> Result<(Stack, ByteExit), &'static str> {
    if let Some(error) = resume_refusal(id, current, remote, Some(state), counted, native) {
        return Err(error);
    }
    begin_resume(state, args).ok_or("cannot resume dead coroutine")
}

// Borrow the occupied entry once. Admission errors do not replace the
// slot, and a missing entry is never inserted by a resume.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires hash_map_inv(old(states)), builds_valid_hashers::<S>(),
    ensures hash_map_inv(final(states)),
        resume_outcome(id, current, remote, old(states)@.get(id), counted, native, args, out),
        final(states)@ == if out.is_ok() { old(states)@.insert(id, State::Active) } else { old(states)@ },
))]
pub(crate) fn resume_thread_state<S: BuildHasher>(
    states: &mut HashMap<usize, State, S>,
    args: Values,
    id: usize,
    current: usize,
    remote: bool,
    counted: bool,
    native: usize,
) -> Result<(Stack, ByteExit), &'static str> {
    match states.entry(id) {
        Entry::Occupied(slot) => {
            resume_state(slot.into_mut(), args, id, current, remote, counted, native)
        }
        Entry::Vacant(_) => Err(resume_refusal(id, current, remote, None, counted, native)
            .unwrap_or("cannot resume dead coroutine")),
    }
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires hash_map_inv(old(states)), builds_valid_hashers::<S>(),
    ensures hash_map_inv(final(states)), final(states)@ == old(states)@.insert(id, state),
))]
pub(crate) fn store_state<S: BuildHasher>(
    states: &mut HashMap<usize, State, S>,
    id: usize,
    state: State,
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost before = states@; }
    states.insert(id, state);
    #[cfg(verus_keep_ghost)]
    proof! { assert(states@ =~= before.insert(id, state)); }
}

// What a run leaves its thread as. A yield parks the frames as they are, so
// protected calls keep their handlers, and an error keeps them for the reset.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures match outcome {
        Ok((values, yielded)) => out.1 == Ok::<Values, Value>(values)
            && (yielded ==> out.0 == State::Suspended(stack))
            && (!yielded ==> out.0 is Dead),
        Err((error, kind)) => out.1 == Err::<Values, Value>(error)
            && out.0 == State::Failed(stack, error, kind),
    },
))]
#[inline]
pub(crate) fn publish(
    stack: Stack,
    outcome: std::result::Result<(Values, bool), (Value, Failure)>,
) -> (State, std::result::Result<Values, Value>) {
    match outcome {
        Ok((values, true)) => (State::Suspended(stack), Ok(values)),
        Ok((values, false)) => (State::Dead, Ok(values)),
        Err((error, kind)) => (State::Failed(stack, error.clone(), kind), Err(error)),
    }
}

// Take the frames of a thread to reset, with the error they failed with.
// lua_close starts with LUA_OK even for an errored main thread.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        *final(state) is Active,
        out.is_none()==(*old(state) is Active),
        match *old(state) {
            State::Suspended(stack) => out==Some((stack,None::<Value>)),
            State::Failed(stack,error,_) =>
                out==Some((stack,if shutdown {None} else {Some(error)})),
            State::Active => true,
            _ => out.unwrap().0@.len()==0 && out.unwrap().1.is_none(),
        },
))]
pub(crate) fn begin_close(state: &mut State, shutdown: bool) -> Option<(Stack, Option<Value>)> {
    if matches!(state, State::Active) {
        return None;
    }
    let mut parked = State::Active;
    std::mem::swap(state, &mut parked);
    Some(match parked {
        State::Suspended(stack) => (stack, None),
        State::Failed(stack, error, _) => (stack, if shutdown { None } else { Some(error) }),
        _ => (Vec::new(), None),
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires hash_map_inv(old(states)), builds_valid_hashers::<S>(),
    ensures hash_map_inv(final(states)), final(states)@ == old(states)@.insert(id, State::Active),
        match old(states)@.get(id) {
            Some(State::Suspended(stack)) => out == Some((stack, None::<Value>)),
            Some(State::Failed(stack, error, _)) => out == Some((stack, if shutdown { None } else { Some(error) })),
            Some(State::Active) => out.is_none(),
            _ => out.is_some() && out.unwrap().0@.len() == 0 && out.unwrap().1.is_none(),
        },
))]
pub(crate) fn begin_thread_close<S: BuildHasher>(
    states: &mut HashMap<usize, State, S>,
    id: usize,
    shutdown: bool,
) -> Option<(Stack, Option<Value>)> {
    begin_close(states.entry(id).or_insert(State::Dead), shutdown)
}

// The temporary host boundary belongs to the existing callback.
#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out@ == seq![if open { Activation::Call(base) }
        else { Activation::Protected(handler, Some(base)) }],
))]
pub(crate) fn host_entry(open: bool, handler: Option<ProtectedHandler>, base: usize) -> Stack {
    vec![if open {
        Activation::Call(base)
    } else {
        Activation::Protected(handler, Some(base))
    }]
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(stack)@ == old(stack)@.push(frame),
))]
pub(crate) fn push_frame(stack: &mut Stack, frame: Activation) {
    stack.push(frame);
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures if old(stack).len() == 0 {
        out.is_none() && final(stack)@ == old(stack)@
    } else {
        out == Some(old(stack)@.last()) && final(stack)@ == old(stack)@.drop_last()
    },
))]
pub(crate) fn pop_frame(stack: &mut Stack) -> Option<Activation> {
    stack.pop()
}

// The continuation stays below the frames of a callee that already ran.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures final(stack)@ == old(stack)@.push(continuation) + callee@,
        out == match target {
            Some(value) => Ok(ByteExit::TailCall(value, args)),
            None => Err(args),
        },
))]
#[inline]
pub(crate) fn park_activation(
    stack: &mut Stack,
    continuation: Activation,
    mut callee: Stack,
    target: Option<Value>,
    args: Values,
) -> Result<ByteExit, Values> {
    push_frame(stack, continuation);
    stack.append(&mut callee);
    match target {
        Some(value) => Ok(ByteExit::TailCall(value, args)),
        None => Err(args),
    }
}

// Frames that left the native stack are recorded innermost first.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(stack)@==old(stack)@+frames@.reverse(),
))]
pub(crate) fn rejoin_unwound(stack: &mut Stack, mut frames: Stack) {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost whole=stack@+frames@.reverse(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant stack@+frames@.reverse()=~=whole,
        ensures frames@.len()==0,
        decreases frames.len(),
    ))]
    while let Some(frame) = frames.pop() {
        stack.push(frame);
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(stack@=~=whole); }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Unwound {
    Closer(Value),
    Frame(Activation),
}

// Consume one close registration or one frame above the floor. A frame
// leaves only after its last registration.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.is_none()==(old(stack).len()<=floor),
        out.is_none() ==> final(stack)@==old(stack)@,
        out.is_some() ==> unwound(old(stack)@,final(stack)@,out.unwrap()),
))]
pub(crate) fn unwind_step(stack: &mut Stack, floor: usize) -> Option<Unwound> {
    if stack.len() <= floor {
        return None;
    }
    let closer = match stack.last_mut() {
        Some(Activation::Lua(frame)) => frame.next_closer(),
        Some(Activation::Closers(slots, detached)) => match slots.pop() {
            Some(slot) if *detached => Some(take_close_target(slot)),
            Some(slot) => Some(live_result(&slot)),
            None => None,
        },
        _ => None,
    };
    if let Some(value) = closer {
        #[cfg(verus_keep_ghost)]
        proof! { consumed(old(stack)@,stack@,value); }
        return Some(Unwound::Closer(value));
    }
    #[cfg(verus_keep_ghost)]
    proof! { kept(old(stack)@,stack@); }
    Some(Unwound::Frame(stack.pop()?))
}

// Leave frames above the catching call. A picked close method suspends
// this loop; an error while leaving a frame can abort it as well.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(effects).ready(old(stack)@, limit),
    ensures final(effects).context() == old(effects).context(),
        match out {
            Ok(_) => final(effects).ready(final(stack)@, limit) && final(stack)@.len() <= limit,
            Err(stop) => final(effects).stopped(final(stack)@, stop),
        },
))]
pub(crate) fn recover_frames<T, E: RecoveryClosing<T>>(
    stack: &mut Stack,
    effects: &mut E,
    limit: usize,
    mut message: String,
) -> Result<String, T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant effects.ready(stack@, limit), effects.context() == old(effects).context(),
        decreases stack.len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = stack@; }
        let Some(step) = unwind_step(stack, limit) else {
            return Ok(message);
        };
        message = effects.recovery_step(
            stack,
            step,
            message,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost((before, limit))),
        )?;
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum ResetStep {
    Continue(Result<(), String>),
    Restart(Stack),
}

// A callback can close its own thread, contributing newly unwound frames.
// This proves the exit condition, not that callbacks stop restarting.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(effects).ready(old(stack)@),
    ensures final(stack)@.len() == 0, final(effects).ready(final(stack)@),
        final(effects).context() == old(effects).context(),
        interrupted.is_some() ==> out.1 == (interrupted == Some(true)),
))]
#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
pub(crate) fn reset_frames<E: ResetClosing>(
    stack: &mut Stack,
    effects: &mut E,
    mut outcome: Result<(), String>,
    mut interrupted: Option<bool>,
) -> (Result<(), String>, bool) {
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost initial = interrupted; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant effects.ready(stack@), effects.context() == old(effects).context(),
            initial.is_some() ==> interrupted == initial,
        ensures effects.ready(stack@), stack.len() == 0,
            initial.is_some() ==> interrupted == initial,
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = stack@; }
        let Some(step) = unwind_step(stack, 0) else {
            break;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost after = stack@; }
        let failed = outcome.is_err();
        match effects.close_step(
            step,
            outcome,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(before)),
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(after)),
        ) {
            ResetStep::Continue(closed) => outcome = closed,
            ResetStep::Restart(frames) => {
                if interrupted.is_none() {
                    interrupted = Some(failed);
                }
                outcome = Ok(());
                rejoin_unwound(stack, frames);
            }
        }
    }
    (outcome, interrupted == Some(true))
}

// The enclosing close scope already owns the level of this call.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires level > 0,
    ensures out == native_call_error_at(level as int + pending as int),
))]
pub(crate) fn close_refusal(level: usize, pending: usize) -> Option<&'static str> {
    native_call_full(level - 1, pending)
}

// Coroutine recovery calls the closer from the saved resumer level.
// Even a refused call leaves a continuation for the new error to unwind.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(stack).len() < usize::MAX, coroutine ==> *old(depth) < usize::MAX,
    ensures final(stack)@ == old(stack)@.push(Activation::Closing(cause.0, cause.1)),
        out.0->TailCall_0 == target(method), out.0->TailCall_1@ == seq![value, cause.0],
        *final(depth) == *old(depth) + if coroutine { 1int } else { 0 },
        out.1 == if coroutine { native_call_error_at(*old(depth) as int + pending as int + 1) } else { None },
))]
pub(crate) fn recover_closer(
    stack: &mut Stack,
    depth: &mut usize,
    pending: usize,
    coroutine: bool,
    method: Option<Value>,
    value: Value,
    cause: (Value, String),
) -> (ByteExit, Option<&'static str>) {
    let refusal = if coroutine {
        *depth += 1;
        close_refusal(*depth, pending)
    } else {
        None
    };
    (
        suspend_closer(stack, method, value, cause.0, cause.1),
        refusal,
    )
}

// The caught error returns through pcall's own frame. A host boundary
// has no such frame.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires old(stack).len()>0,
    ensures final(stack)@==if base.is_some() {
        old(stack)@.drop_last()
    } else {
        old(stack)@.drop_last().push(Activation::Forward)
    },
))]
pub(crate) fn leave_boundary(stack: &mut Stack, base: Option<usize>) {
    stack.pop();
    if base.is_none() {
        stack.push(Activation::Forward);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==guards(acts(stack@)), out<=stack.len(),
))]
pub(crate) fn protected_count(stack: &[Activation]) -> usize {
    let mut i = 0;
    let mut count = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant count<=i<=stack.len(), count==guards(acts(stack@.take(i as int))),
        decreases stack.len()-i,
    ))]
    while i < stack.len() {
        #[cfg(verus_keep_ghost)]
        proof! { guards_step(stack@,i as int); }
        if matches!(stack[i], Activation::Protected(..)) {
            count += 1;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(stack@.take(i as int)=~=stack@); }
    count
}

// The diagnostic cache owns storage but must never retain live activations.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct SpareStack {
    frames: Stack,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_empty(),
))]
pub(crate) fn new_spare_stack(capacity: usize) -> SpareStack {
    SpareStack {
        frames: Stack::with_capacity(capacity),
    }
}

impl SpareStack {
    #[cfg(verus_keep_ghost)]
    verus! {
        #[verifier::type_invariant]
        spec fn empty(&self) -> bool {
            self.is_empty()
        }

        pub(crate) closed spec fn is_empty(&self) -> bool {
            self.frames@.len() == 0
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out@.len() == 0,
    ))]
    pub(crate) fn buffer(&self) -> &Stack {
        #[cfg(verus_keep_ghost)]
        proof! { use_type_invariant(self); }
        &self.frames
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out@.len() == 0,
    ))]
    pub(crate) fn take(&mut self) -> Stack {
        #[cfg(verus_keep_ghost)]
        proof! { use_type_invariant(&*self); }
        exchange(self, new_spare_stack(0)).frames
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).is_empty(),
    ))]
    pub(crate) fn store(&mut self, mut frames: Stack) {
        frames.clear();
        self.frames = frames;
    }
}

// A synchronous run inherits guard tracking. A parked host boundary
// still catches, but only a fresh boundary contributes to native depth.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct ProtectedRun {
    pub(crate) floor: usize,
    pub(crate) guards: Option<usize>,
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(saved =>
    requires
        *old(native) + charges(stack@, stack@.len()) <= usize::MAX,
        match *old(active) {
            Some(count) => count + guards(acts(stack@)) <= usize::MAX,
            None => true,
        },
    ensures
        saved.floor == *old(native), saved.guards == *old(active),
        *final(native) == saved.floor + charges(stack@, stack@.len()),
        *final(active) == match *old(active) {
            Some(count) => Some((count + guards(acts(stack@))) as usize),
            None => None,
        },
))]
pub(crate) fn enter_protected_run(
    native: &mut usize,
    active: &mut Option<usize>,
    stack: &[Activation],
) -> ProtectedRun {
    let guards = *active;
    let floor = enter_run(native, charged_depth(stack));
    let count = protected_count(stack);
    if let Some(active) = active {
        *active += count;
    }
    ProtectedRun { floor, guards }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures *final(native) == saved.floor, *final(active) == saved.guards,
))]
pub(crate) fn leave_protected_run(
    native: &mut usize,
    active: &mut Option<usize>,
    saved: ProtectedRun,
) {
    *active = saved.guards;
    *native = saved.floor;
}

// Resume starts a new guard scope, even if the caller tracks no guards.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == *old(active), *final(active) == Some(guards(acts(stack@)) as usize),
))]
pub(crate) fn enter_resume_guards(
    active: &mut Option<usize>,
    stack: &[Activation],
) -> Option<usize> {
    let outer = *active;
    *active = Some(protected_count(stack));
    outer
}

// A pairs call parks its operands. Only a __pairs method takes a native level.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires *old(depth) < usize::MAX,
    ensures final(stack)@ == old(stack)@.push(Activation::Pairs(row)),
        *final(depth) == *old(depth) + if row.1 { 1int } else { 0 },
))]
pub(crate) fn enter_pairs(stack: &mut Stack, depth: &mut usize, row: PairsSlots) {
    if row.1 {
        *depth += 1;
    }
    stack.push(Activation::Pairs(row));
}

// pcall and xpcall take a native level for as long as their frame stays.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires *old(depth) < usize::MAX,
    ensures final(stack)@ == old(stack)@.push(Activation::Protected(handler, None)),
        *final(depth) == *old(depth) + 1,
))]
pub(crate) fn enter_protected(
    stack: &mut Stack,
    depth: &mut usize,
    handler: Option<ProtectedHandler>,
) {
    *depth += 1;
    stack.push(Activation::Protected(handler, None));
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires old(values).len() < usize::MAX,
    ensures final(values)@ == seq![Value::Bool(true)] + old(values)@,
))]
pub(crate) fn return_success(values: &mut Values) {
    values.insert(0, Value::Bool(true));
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires result matches Ok(values) ==> values.len() < usize::MAX,
    ensures out@ == match result {
        Ok(values) => seq![Value::Bool(true)] + values@,
        Err(error) => seq![Value::Bool(false), error],
    },
))]
pub(crate) fn resume_reply(result: std::result::Result<Values, Value>) -> Values {
    match result {
        Ok(mut values) => {
            return_success(&mut values);
            values
        }
        Err(error) => vec![Value::Bool(false), error],
    }
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(values)@.len() == 4,
        forall|i: int| 0 <= i < 4 ==> #[trigger] final(values)@[i]
            == if i < old(values)@.len() { old(values)@[i] } else { Value::Nil },
))]
pub(crate) fn pairs_results(values: &mut Values) {
    values.truncate(4);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant values@.len() <= 4,
            values@.len() >= if old(values)@.len() < 4 { old(values)@.len() } else { 4nat },
            forall|i: int| 0 <= i < values@.len() ==> #[trigger] values@[i]
                == if i < old(values)@.len() { old(values)@[i] } else { Value::Nil },
        decreases 4 - values.len(),
    ))]
    while values.len() < 4 {
        values.push(Value::Nil);
    }
}

// Values returned to the frame on top, which has no code of its own left to
// run: it leaves and gives back what it held.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(stack)@.len() > 0,
    ensures out == Some(old(stack)@.last()), final(stack)@ == old(stack)@.drop_last(),
        *final(depth) == left_depth(old(stack)@, *old(depth) as int, floor as int),
))]
pub(crate) fn leave_frame(
    stack: &mut Stack,
    depth: &mut usize,
    floor: usize,
) -> Option<Activation> {
    let left = pop_frame(stack);
    match &left {
        Some(Activation::Pairs(row)) => repay_native(depth, floor, row.1),
        Some(Activation::Protected(_, base)) => repay_boundary(depth, floor, stack.len(), *base),
        _ => {}
    }
    left
}

// An error stops at the innermost protected call. Closing the running
// coroutine passes them all.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == if closing_self { None } else { boundary(stack@, stack@.len()) },
))]
pub(crate) fn catching_boundary(
    stack: &[Activation],
    closing_self: bool,
) -> Option<(usize, Option<usize>)> {
    if closing_self {
        return None;
    }
    protected_boundary(stack)
}

// A resume and a coroutine's catch leave no iterator charge that a later
// return could give back.
#[allow(clippy::ptr_arg)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(stack)@.len() == old(stack)@.len(),
        forall |i: int| 0 <= i < old(stack)@.len() ==> match old(stack)@[i] {
            Activation::Pairs(row) => #[trigger] final(stack)@[i] == Activation::Pairs(PairsSlots(row.0, false, row.2)),
            a => final(stack)@[i] == a,
        },
))]
pub(crate) fn forget_pairs(stack: &mut Stack) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= stack.len(), stack@.len() == old(stack)@.len(),
            forall |j: int| 0 <= j < i ==> match old(stack)@[j] {
                Activation::Pairs(row) => #[trigger] stack@[j] == Activation::Pairs(PairsSlots(row.0, false, row.2)),
                a => stack@[j] == a,
            },
            forall |j: int| i <= j < stack.len() ==> #[trigger] stack@[j] == old(stack)@[j],
        decreases stack.len() - i,
    ))]
    while i < stack.len() {
        if let Activation::Pairs(row) = &mut stack[i] {
            row.1 = false;
        }
        i += 1;
    }
}

// Parked iterator frames outlive their native charges. Restore the
// native floor and forget the charges together on resume exit or catch.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures *final(depth) == floor, final(stack)@.len() == old(stack)@.len(),
        forall |i: int| 0 <= i < old(stack)@.len() ==> match old(stack)@[i] {
            Activation::Pairs(row) => #[trigger] final(stack)@[i] == Activation::Pairs(PairsSlots(row.0, false, row.2)),
            a => final(stack)@[i] == a,
        },
))]
pub(crate) fn rebase_pairs(stack: &mut Stack, depth: &mut usize, floor: usize) {
    exchange(depth, floor);
    forget_pairs(stack);
}

// Install a synchronous message handler, or put the previous one back.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == *old(slot), *final(slot) == value,
))]
pub(crate) fn exchange<T>(slot: &mut T, value: T) -> T {
    let mut other = value;
    std::mem::swap(slot, &mut other);
    other
}
