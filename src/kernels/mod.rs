//! Functions compiled by the runtime and verified in place by Verus.
//! See "Shared kernels" in verification/README.md.
pub(crate) mod constructor;
pub(crate) mod finalization;
pub(crate) mod host_budget;
pub(crate) mod identity;
pub(crate) mod lexer;
pub(crate) mod metamethod_site;
pub(crate) mod redirect;
pub(crate) mod selection;
pub(crate) mod table_move;
pub(crate) mod table_sort;
pub(crate) mod unpack;
pub(crate) mod varint;
pub(crate) mod writer;
