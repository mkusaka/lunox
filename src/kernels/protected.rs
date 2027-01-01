//! Kernels proved by verification/fragments/protected.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::kernels::finalization::close_arguments;
#[cfg(not(verus_keep_ghost))]
use crate::vm::Value;
#[cfg(not(verus_keep_ghost))]
use crate::vm::bytevm::ByteExit;
#[cfg(not(verus_keep_ghost))]
use crate::vm::coroutine::{Activation, ProtectedHandler, Stack};

// A successful recovery close returns the same error, already transformed.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == if resumed { None } else { handler },
))]
pub(crate) fn pending_handler<T>(handler: Option<T>, resumed: bool) -> Option<T> {
    if resumed { None } else { handler }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures match *frame {
        Activation::Protected(Some(handler), _) if !resumed => out == Some(&handler),
        _ => out is None,
    },
))]
pub(crate) fn recovery_handler(frame: &Activation, resumed: bool) -> Option<&ProtectedHandler> {
    let handler = match frame {
        Activation::Protected(Some(handler), _) => Some(handler),
        _ => None,
    };
    pending_handler(handler, resumed)
}

// The failed guest call may be inside a normal CLOSE or RETURN.
// A protected unwind has already left that native invocation.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==depth(stack@,stack@.len()), out<=stack.len(),
))]
pub(crate) fn normal_close_depth(stack: &[Activation]) -> usize {
    let mut i = stack.len();
    let mut count = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            count+i<=stack.len(),
            count+depth(stack@,i as nat)==depth(stack@,stack@.len()),
        decreases i,
    ))]
    while i != 0 {
        i -= 1;
        match &stack[i] {
            Activation::Closing(..) | Activation::Protected(..) => return count,
            Activation::Lua(frame) if frame.normal_close() && !frame.native_dispatch => count += 1,
            _ => {}
        }
    }
    count
}

// A fresh host request starts at index zero. Once parked behind an
// API record it has left the native stack, even when it still catches.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==(index==0 || base.is_none()),
))]
pub(crate) fn charged_boundary(index: usize, base: Option<usize>) -> bool {
    index == 0 || base.is_none()
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == (full || (!handler && !yieldable)),
))]
pub(crate) fn forward_protected_overflow(full: bool, handler: bool, yieldable: bool) -> bool {
    full || (!handler && !yieldable)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==charges(stack@,stack@.len()), out<=stack.len(),
))]
pub(crate) fn charged_depth(stack: &[Activation]) -> usize {
    let mut i = stack.len();
    let mut count = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            count+i<=stack.len(),
            count+charges(stack@,i as nat)==charges(stack@,stack@.len()),
        decreases i,
    ))]
    while i != 0 {
        i -= 1;
        let Activation::Protected(_, base) = &stack[i] else {
            continue;
        };
        if charged_boundary(i, *base) {
            count += 1;
        }
    }
    count
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out==boundary(stack@,stack@.len()),
))]
pub(crate) fn protected_boundary(stack: &[Activation]) -> Option<(usize, Option<usize>)> {
    let mut i = stack.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i<=stack.len(),
            boundary(stack@,i as nat)==boundary(stack@,stack@.len()),
        decreases i,
    ))]
    while i != 0 {
        i -= 1;
        if let Activation::Protected(_, base) = &stack[i] {
            return Some((i, *base));
        }
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(stack).len()<usize::MAX,
    ensures
        final(stack)@==old(stack)@.push(Activation::Closing(error,message)),
        out->TailCall_0==target(method), out->TailCall_1@==seq![value,error],
))]
pub(crate) fn suspend_closer(
    stack: &mut Stack,
    method: Option<Value>,
    value: Value,
    error: Value,
    message: String,
) -> ByteExit {
    stack.push(Activation::Closing(error.clone(), message));
    ByteExit::TailCall(
        method.unwrap_or(Value::Nil),
        close_arguments(value, Some(error)),
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures ({
        let s=old(stack)@;
        if s.len()>0 && s.last() is Closing {
            &&& out==Some(s.last()->Closing_1)
            &&& final(stack)@==s.drop_last()
            &&& *final(pending)==Some(s.last()->Closing_0)
            &&& *final(resumed)
        } else {
            &&& out.is_none() && final(stack)@==s
            &&& *final(pending)==*old(pending) && *final(resumed)==*old(resumed)
        }
    }),
))]
pub(crate) fn resume_closer(
    stack: &mut Stack,
    pending: &mut Option<Value>,
    resumed: &mut bool,
) -> Option<String> {
    if !matches!(stack.last(), Some(Activation::Closing(..))) {
        return None;
    }
    let Activation::Closing(error, message) = stack.pop()? else {
        return None;
    };
    *resumed = true;
    *pending = Some(error);
    Some(message)
}

// A resumed frame can carry a charge from before its thread yielded.
// Only calls above the floor have a native level to give back.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures *final(depth)==if charged && *old(depth)>floor {*old(depth)-1} else {*old(depth) as int},
))]
pub(crate) fn repay_native(depth: &mut usize, floor: usize, charged: bool) {
    if charged && *depth > floor {
        *depth -= 1;
    }
}
