//! Pure runtime kernels for the pairwise CONCAT continuation.
use vstd::prelude::*;

#[path = "../../src/kernels/metamethod_site.rs"]
mod kernels;
pub(crate) use kernels::*;

verus! {
}
