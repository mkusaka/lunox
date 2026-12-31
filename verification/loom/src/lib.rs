#![forbid(unsafe_code)]

//! Schedule models of the C host. This file covers c-host/debug.inc and the
//! pending flag in alloc.inc. startup.rs covers the VM thread start.
//! The slot data intentionally uses non-atomic cells. Loom rejects a
//! conflicting read or write even when the final observed value agrees.
#[cfg(test)]
mod startup;
#[cfg(test)]
mod tests {
    use loom::cell::Cell;
    use loom::sync::Arc;
    use loom::sync::atomic::{AtomicUsize, Ordering::SeqCst};
    use loom::thread;

    const SLOTS: usize = 4;

    struct Slot {
        busy: AtomicUsize,
        token: Cell<usize>,
        count: Cell<usize>,
    }

    struct Updates {
        slots: [Slot; SLOTS],
        latest: AtomicUsize,
        pending: AtomicUsize,
    }

    impl Updates {
        fn new() -> Arc<Self> {
            Arc::new(Self {
                slots: std::array::from_fn(|_| Slot {
                    busy: AtomicUsize::new(0),
                    token: Cell::new(0),
                    count: Cell::new(0),
                }),
                latest: AtomicUsize::new(0),
                pending: AtomicUsize::new(0),
            })
        }

        fn publish(&self, hook: usize) {
            for (i, slot) in self.slots.iter().enumerate() {
                if slot.busy.compare_exchange(0, 1, SeqCst, SeqCst).is_err() {
                    continue;
                }
                slot.token.set(hook);
                slot.count.set(100 + hook);
                let previous = self.latest.swap(i + 1, SeqCst);
                if previous != 0 {
                    self.slots[previous - 1].busy.store(0, SeqCst);
                }
                self.pending.store(1, SeqCst);
                return;
            }
            panic!("hook update dropped");
        }

        fn poll(&self) -> Option<usize> {
            if self.pending.load(SeqCst) == 0 || self.pending.swap(0, SeqCst) == 0 {
                return None;
            }
            let index = self.latest.swap(0, SeqCst);
            if index == 0 {
                return None;
            }
            let slot = &self.slots[index - 1];
            let hook = slot.token.get();
            assert_eq!(slot.count.get(), 100 + hook);
            slot.busy.store(0, SeqCst);
            Some(hook)
        }

        fn drained(self) {
            assert_eq!(self.latest.into_inner(), 0);
            for slot in self.slots {
                assert_eq!(slot.busy.into_inner(), 0);
            }
        }
    }

    #[test]
    fn sequential_setters_and_delivery() {
        loom::model(|| {
            let state = Updates::new();
            let writer = state.clone();
            let producer = thread::spawn(move || {
                writer.publish(1);
                writer.publish(2);
            });
            let first = state.poll();
            producer.join().unwrap();
            let last = state.poll();
            assert_eq!(last.or(first), Some(2));
            assert_ne!((first, last), (Some(2), Some(2)));
            Arc::try_unwrap(state).ok().unwrap().drained();
        });
    }

    #[test]
    fn competing_setters_and_delivery() {
        let mut model = loom::model::Builder::new();
        model.preemption_bound = Some(2);
        model.check(|| {
            let state = Updates::new();
            state.publish(1);
            let writers = [2, 3].map(|token| {
                let state = state.clone();
                thread::spawn(move || state.publish(token))
            });
            let first = state.poll();
            for writer in writers {
                writer.join().unwrap();
            }
            let last = state.poll();
            assert!(matches!(last.or(first), Some(2 | 3)));
            if last.is_some() {
                assert_ne!(first, last);
            }
            Arc::try_unwrap(state).ok().unwrap().drained();
        });
    }
}
