//! The boundary between the collector and the marking kernels.
use crate::kernels::edges::Object;
use crate::kernels::reachability::Lane;
use std::collections::{BTreeMap, BTreeSet};

/// The heap as the collector reads it. verification/reachability.rs gives
/// each method a contract over one graph and assumes it of src/gc.rs.
pub(crate) trait Collectable {
    fn lane(&self, lane: Lane, queue: &mut Vec<Object>);
    fn scan(
        &mut self,
        object: Object,
        marked: &BTreeSet<Object>,
        queue: &mut Vec<Object>,
        pending: &mut BTreeMap<Object, Vec<Object>>,
    );
    fn separate(&mut self, marked: &BTreeSet<Object>) -> Vec<usize>;
    fn clear_values(&mut self, marked: &BTreeSet<Object>);
}
