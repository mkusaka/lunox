//! Return routing shared by the heap loop and the transition/dispatch proofs.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum FrameKind {
    Empty,
    Lua,
    Substitution,
    Api,
    #[cfg(any(verus_keep_ghost, feature = "c-host"))]
    Call,
    Pairs,
    Protected,
    Forward,
    Closing,
    Closers,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum ReturnTo {
    Done,
    Accept,
    Substitute,
    Api,
    #[cfg(any(verus_keep_ghost, feature = "c-host"))]
    HostCall,
    Leave,
    RaiseClose,
    RaiseMissing,
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures if old(stack).len() == 0 {
        out.is_none() && final(stack)@ == old(stack)@
    } else {
        out == Some(old(stack)@.last()) && final(stack)@ == old(stack)@.drop_last()
    },
))]
pub(crate) fn pop_frame<T>(stack: &mut Vec<T>) -> Option<T> {
    stack.pop()
}

// Self-close bypasses every protected boundary, even the next activation.
#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == !closing_self))]
pub(crate) fn protected_recovery_enabled(closing_self: bool) -> bool {
    !closing_self
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        (out is Done) == (kind is Empty),
        (out is Accept) == (kind is Lua),
        (out is Substitute) == (kind is Substitution),
        (out is Api) == (kind is Api),
        (out is HostCall) == (kind is Call),
        (out is Leave) == (kind is Pairs || kind is Protected || kind is Forward),
        (out is RaiseClose) == (kind is Closing),
        (out is RaiseMissing) == (kind is Closers),
))]
pub(crate) fn return_to(kind: FrameKind) -> ReturnTo {
    match kind {
        FrameKind::Empty => ReturnTo::Done,
        FrameKind::Lua => ReturnTo::Accept,
        FrameKind::Substitution => ReturnTo::Substitute,
        FrameKind::Api => ReturnTo::Api,
        #[cfg(any(verus_keep_ghost, feature = "c-host"))]
        FrameKind::Call => ReturnTo::HostCall,
        FrameKind::Pairs | FrameKind::Protected | FrameKind::Forward => ReturnTo::Leave,
        FrameKind::Closing => ReturnTo::RaiseClose,
        FrameKind::Closers => ReturnTo::RaiseMissing,
    }
}
