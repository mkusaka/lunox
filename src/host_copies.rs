//! Lifetime of ordinary Lua strings exposed to a C client. The wire only
//! carries monotone integer IDs. Neither process addresses nor ownership
//! of Rust allocations cross the C boundary.
use std::collections::HashMap;
use std::rc::{Rc, Weak};

// Match the default Lua 5.5 short-string threshold. An allocation address
// stays unique while the corresponding Weak exists, even after the last
// strong owner drops. Never dereference it or transmit it to the client.
#[derive(Hash, PartialEq, Eq)]
enum Identity {
    Short(Vec<u8>),
    Long(*const Vec<u8>),
}

struct Export {
    id: i64,
    owners: HashMap<*const Vec<u8>, Weak<Vec<u8>>>,
}

#[derive(Default)]
pub(super) struct Copies {
    last: i64,
    entries: HashMap<Identity, Export>,
}

fn shared_identity(length: usize) -> bool {
    length <= 40
}

fn next_copy(last: i64) -> Option<i64> {
    last.max(1).checked_add(1)
}

fn owner_alive(strong: usize) -> bool {
    strong != 0
}

fn retain_copy(released: &mut Vec<i64>, id: i64, live: usize) -> bool {
    if live == 0 {
        released.push(id);
        false
    } else {
        true
    }
}

impl Copies {
    pub(super) fn expose(&mut self, bytes: &Rc<Vec<u8>>) -> super::Result<(i64, Vec<u8>)> {
        use std::collections::hash_map::Entry;
        if bytes.is_empty() {
            return Ok((1, vec![]));
        }
        // The C state reserves this string before any protected call.
        // No external handle can encode MIN, and external ownership is
        // resolved before this method. Never enqueue a release for it.
        if bytes.as_slice() == b"not enough memory" {
            return Ok((i64::MIN, vec![]));
        }
        let ptr = Rc::as_ptr(bytes);
        let key = if shared_identity(bytes.len()) {
            Identity::Short(bytes.as_ref().clone())
        } else {
            Identity::Long(ptr)
        };
        let (copy, payload) = match self.entries.entry(key) {
            Entry::Occupied(entry) => (entry.into_mut(), vec![]),
            Entry::Vacant(entry) => {
                let next = next_copy(self.last);
                self.last = next.ok_or("string id overflow")?;
                let copy = entry.insert(Export {
                    id: self.last,
                    owners: HashMap::new(),
                });
                (copy, bytes.as_ref().clone())
            }
        };
        copy.owners.insert(ptr, Rc::downgrade(bytes));
        Ok((copy.id, payload))
    }

    // The client drained the reply but could not allocate its copy.
    pub(super) fn forget(&mut self, id: i64) {
        self.entries.retain(|_, copy| copy.id != id);
    }

    pub(super) fn sweep(&mut self, released: &mut Vec<i64>) {
        self.entries.retain(|_, copy| {
            copy.owners
                .retain(|_, bytes| owner_alive(bytes.strong_count()));
            retain_copy(released, copy.id, copy.owners.len())
        });
    }
}

#[test]
fn copy_identity_tracks_every_owner_and_retries_failed_exports() -> super::Result<()> {
    for len in [1, 40, 41, 4096] {
        let mut copies = Copies::default();
        let a = Rc::new(vec![0; len]);
        let b = Rc::new(vec![0; len]);
        let (failed, _) = copies.expose(&a)?;
        copies.forget(failed);
        let (first, data) = copies.expose(&a)?;
        assert_ne!(first, failed);
        assert_eq!(data.len(), len);
        assert_eq!(copies.expose(&a)?, (first, vec![]));
        let (second, data) = copies.expose(&b)?;
        assert_eq!(first == second, len <= 40);
        assert_eq!(data.is_empty(), len <= 40);
        let mut released = vec![];
        drop(a);
        copies.sweep(&mut released);
        assert_eq!(released.len(), usize::from(len > 40));
        assert_eq!(copies.expose(&b)?, (second, vec![]));
        drop(b);
        copies.sweep(&mut released);
        copies.sweep(&mut released);
        assert_eq!(released.last(), Some(&second));
        assert_eq!(released.len(), 1 + usize::from(len > 40));
    }
    Ok(())
}

#[test]
fn memory_error_uses_no_copy_id_or_release() -> super::Result<()> {
    let mut copies = Copies::default();
    for _ in 0..2 {
        let text = Rc::new(b"not enough memory".to_vec());
        assert_eq!(copies.expose(&text)?, (i64::MIN, vec![]));
        drop(text);
        let mut released = vec![];
        copies.sweep(&mut released);
        assert!(released.is_empty());
    }
    assert_eq!(copies.last, 0);
    Ok(())
}
