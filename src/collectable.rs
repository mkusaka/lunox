//! The boundary between the collector and the marking kernels.
use crate::kernels::edges::Object;
use crate::kernels::reachability::{Lane, ThreadPart};
use std::collections::{BTreeMap, BTreeSet};

/// The stored entries of one table, as the objects they refer to.
pub(crate) trait Rows {
    fn next_row(&mut self) -> Option<(Option<Object>, Option<Object>)>;
}

/// The captured cells of one function, as the objects they hold.
pub(crate) trait Cells {
    fn next_cell(&mut self) -> Option<Option<Object>>;
}

/// One thread as the collector reads it, one source of values at a time.
pub(crate) trait ThreadParts {
    fn part(&mut self, part: ThreadPart);
}

/// The slots of one object kind, free or in use.
pub(crate) trait Arena {
    /// Appends an empty slot and returns its index.
    fn grow(&mut self) -> usize;
}

/// The sweep list and the free lists as one slice of the sweep uses them.
pub(crate) trait Sweeping {
    fn next_victim(&mut self) -> Option<Object>;
    /// Drops what one object owns and makes its slot reusable. Returns the
    /// number of fields it had.
    fn release(&mut self, object: Object) -> usize;
}

/// The marked objects, in whatever order the set yields them.
pub(crate) trait Marks {
    fn from_set(marked: BTreeSet<Object>) -> Self;
    fn next_mark(&mut self) -> Option<Object>;
}

/// The VM as one finalizer batch drives it.
pub(crate) trait Finalizing {
    /// Runs the `__gc` of one registration. True when an exit request ends
    /// the batch here.
    fn run_finalizer(&mut self, id: usize) -> bool;
    fn interrupted(&self) -> bool;
    fn defer_batch(&mut self, rest: &mut Vec<usize>);
    /// Records how many registrations of the batch have not started.
    fn publish(&mut self, left: usize);
}

/// The heap as the collector reads it. verification/reachability.rs gives
/// each method a contract over one graph and assumes it of src/gc.rs.
pub(crate) trait Collectable {
    /// Objects the last mark condemned that are still to be swept.
    fn sweep_left(&self) -> usize;
    /// Finalizers of a running batch that have not started.
    fn batch_left(&self) -> usize;
    fn lane(&self, lane: Lane, queue: &mut Vec<Object>);
    fn scan(
        &mut self,
        object: Object,
        marked: &BTreeSet<Object>,
        queue: &mut Vec<Object>,
        pending: &mut BTreeMap<Object, Vec<Object>>,
    );
    fn tenure(&mut self, marked: &BTreeSet<Object>);
    fn take_registrations(&mut self, marked: &BTreeSet<Object>) -> Option<Vec<usize>>;
    fn restore_registrations(&mut self, ids: Vec<usize>);
    fn weak_count(&self) -> usize;
    fn weak_table(&self, index: usize) -> (usize, bool);
    fn drop_dead_values(&mut self, table: usize, marked: &BTreeSet<Object>);
}

/// One change that an allocator can refuse, split where refusal ends.
/// verification/refusal.rs gives each step a contract.
pub(crate) trait Staged {
    type Error;
    fn approve(&mut self) -> Result<(), Self::Error>;
    fn reserve(&mut self) -> Result<(), Self::Error>;
    fn commit(&mut self);
}

/// The VM as it accepts or refuses a finalizer batch.
pub(crate) trait Reserving {
    fn running(&self) -> bool;
    /// Finalizers of a running batch that have not started.
    fn batch_left(&self) -> usize;
    fn publish(&mut self, left: usize);
    fn reserve_frames(&mut self) -> bool;
    fn reserve_host(&mut self) -> bool;
    fn defer(&mut self, pending: Vec<usize>);
}
