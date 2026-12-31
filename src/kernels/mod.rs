//! Functions compiled by the runtime and verified in place by Verus.
//! See "Shared kernels" in verification/README.md.
pub(crate) mod captures;
pub(crate) mod constructor;
pub(crate) mod copies;
pub(crate) mod finalization;
pub(crate) mod frame_lookup;
pub(crate) mod host_budget;
pub(crate) mod host_upvalues;
pub(crate) mod identity;
pub(crate) mod info_options;
pub(crate) mod lexer;
pub(crate) mod line_fields;
pub(crate) mod loaded_name;
pub(crate) mod metamethod_site;
pub(crate) mod migration;
pub(crate) mod pattern_capture;
pub(crate) mod redirect;
pub(crate) mod selection;
pub(crate) mod string_batch;
pub(crate) mod table_move;
pub(crate) mod table_sort;
pub(crate) mod unpack;
pub(crate) mod varint;
pub(crate) mod writer;
