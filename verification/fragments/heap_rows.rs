//! The debugger row removed by the VM's `HeapRows` adapter.
use vstd::prelude::*;

verus! {
pub(crate) trait HeapRows: Sized {
    type Row;
    spec fn rows(&self) -> Seq<Self::Row>;
    fn pop_heap_row(&mut self)
        requires old(self).rows().len() > 0,
        ensures final(self).rows() == old(self).rows().drop_last();
}

pub(crate) trait FailedRows<T>: Sized {
    type Row;
    spec fn failed_row(entry: T) -> Option<Self::Row>;
    spec fn rows(&self) -> Seq<Self::Row>;
    fn inspectable(entry: &T) -> (yes: bool)
        ensures yes == Self::failed_row(*entry).is_some();
    fn publish_failed(&mut self, entry: T) -> (published: bool)
        ensures published == Self::failed_row(entry).is_some(),
            final(self).rows() == match Self::failed_row(entry) {
                Some(row) => old(self).rows().push(row),
                None => old(self).rows(),
            };
}
}
