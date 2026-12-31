//! Lifetime of ordinary Lua strings exposed to a C client. The wire only
//! carries monotone integer IDs. Neither process addresses nor ownership
//! of Rust allocations cross the C boundary.
use super::super::{ByteKey, Key, Lua, TableSlot, Value};
use std::collections::{HashMap, HashSet};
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
    length: usize,
    owners: HashMap<*const Vec<u8>, Weak<Vec<u8>>>,
}

// Each zero-terminated API string lives in one row until eviction or
// collection. A hit does not move the second entry to the front.
type CacheRow = [Option<Rc<Vec<u8>>>; 2];

#[derive(Default)]
pub(super) struct Copies {
    // Keeps the C bootstrap strings alive. Only the Linux adapter fills it.
    #[cfg_attr(not(target_os = "linux"), allow(dead_code))]
    fixed: Vec<Rc<Vec<u8>>>,
    cache: HashMap<u8, CacheRow>,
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

fn retain_copy(released: &mut Vec<i64>, id: i64, live: usize, alias: bool) -> bool {
    if live == 0 && !alias {
        released.push(id);
        false
    } else {
        true
    }
}

impl Copies {
    // IDs 0, 1 and MIN are missing, reserved and memory-error sentinels.
    // C has reserved the next 49 copies before starting this worker.
    pub(super) fn initial() -> super::Result<Self> {
        // The standalone protocol example has no C bootstrap allocations.
        #[cfg(target_os = "linux")]
        if super::CHANNEL.with(|ch| ch.get().is_some()) {
            return Self::with_fixed();
        }
        Ok(Self::default())
    }

    #[cfg(any(target_os = "linux", test))]
    fn with_fixed() -> super::Result<Self> {
        let mut copies = Self::default();
        for line in include_str!("../c-host/fixed.inc").lines() {
            let name = line
                .strip_prefix('"')
                .and_then(|s| s.strip_suffix("\","))
                .ok_or("invalid fixed string")?;
            let text = Rc::new(name.as_bytes().to_vec());
            let (id, payload) = copies.expose(&text)?;
            if id != copies.fixed.len() as i64 + 2 || payload.is_empty() {
                return Err("duplicate fixed string".into());
            }
            copies.fixed.push(text);
        }
        Ok(copies)
    }

    pub(super) fn c_string(&mut self, bucket: i64, data: Vec<u8>) -> super::Result<Rc<Vec<u8>>> {
        if !(0..53).contains(&bucket) {
            return Err("invalid C string bucket".into());
        }
        let row = self.cache.entry(bucket as u8).or_default();
        for hit in row.iter().flatten() {
            if hit.as_slice() == data.as_slice() {
                return Ok(hit.clone());
            }
        }
        let text = Rc::new(data);
        row.rotate_right(1);
        row[0] = Some(text.clone());
        Ok(text)
    }

    // Debug descriptors can borrow an already published source label.
    // A miss must not allocate a new guest string during inspection.
    pub(super) fn published(&self, bytes: &Rc<Vec<u8>>) -> Option<i64> {
        let key = if shared_identity(bytes.len()) {
            Identity::Short(bytes.as_ref().clone())
        } else {
            Identity::Long(Rc::as_ptr(bytes))
        };
        self.entries.get(&key).map(|copy| copy.id)
    }

    pub(super) fn expose(&mut self, bytes: &Rc<Vec<u8>>) -> super::Result<(i64, Vec<u8>)> {
        self.expose_bytes(bytes, Some(bytes))
            .map(|(wire, payload, _)| (wire, payload.to_vec()))
    }

    // Parsed identifiers and debug names can lack Rc storage. Their
    // interned copies are kept alive by the short-name scan at sweep.
    pub(super) fn expose_bytes<'a>(
        &mut self,
        bytes: &'a [u8],
        owner: Option<&Rc<Vec<u8>>>,
    ) -> super::Result<(i64, &'a [u8], bool)> {
        use std::collections::hash_map::Entry;
        // The C state reserves this string before any protected call.
        // No external handle can encode MIN, and external ownership is
        // resolved before this method. Never enqueue a release for it.
        if bytes == b"not enough memory" {
            return Ok((i64::MIN, &[], false));
        }
        let key = if shared_identity(bytes.len()) {
            Identity::Short(bytes.to_vec())
        } else {
            Identity::Long(Rc::as_ptr(owner.ok_or("missing long string owner")?))
        };
        let (copy, payload, fresh) = match self.entries.entry(key) {
            Entry::Occupied(entry) => (entry.into_mut(), &[][..], false),
            Entry::Vacant(entry) => {
                let next = next_copy(self.last);
                self.last = next.ok_or("string id overflow")?;
                let copy = entry.insert(Export {
                    id: self.last,
                    length: bytes.len(),
                    owners: HashMap::new(),
                });
                (copy, bytes, true)
            }
        };
        if let Some(owner) = owner {
            copy.owners.insert(Rc::as_ptr(owner), Rc::downgrade(owner));
        }
        Ok((copy.id, payload, fresh))
    }

    // Only the ID and length outlive a dead long string until sweep.
    // Its old data pointer can already have been reused by another Vec.
    pub(super) fn lengths(&self) -> impl Iterator<Item = (usize, Option<ByteKey>)> {
        self.entries.iter().map(|(identity, export)| {
            let key = match identity {
                Identity::Short(bytes) => Some(ByteKey::Shared(Rc::new(bytes.clone()))),
                Identity::Long(ptr) => export
                    .owners
                    .get(ptr)
                    .and_then(Weak::upgrade)
                    .map(ByteKey::Shared),
            };
            (export.length, key)
        })
    }

    // The client drained the reply but could not allocate its copy.
    pub(super) fn forget(&mut self, id: i64) {
        self.entries.retain(|_, copy| copy.id != id);
    }

    pub(super) fn sweep(
        &mut self,
        released: &mut Vec<i64>,
        vm: Option<&Lua>,
        stack: &[Value],
        external: impl Iterator<Item = *const Vec<u8>>,
    ) {
        // Each miss creates a fresh Rc, so no two cache slots own the
        // same bytes allocation. Drop cache-only roots before testing Weak.
        for entry in self.cache.values_mut().flatten() {
            drop(entry.take_if(|text| Rc::strong_count(text) == 1));
        }
        // The same interned Lua string can have distinct Rust allocations.
        // A C client can export a temporary while an equal, never-exported
        // string remains a table key or value. Preserve its ID across GC.
        let mut missing = HashMap::new();
        for (key, copy) in &mut self.entries {
            copy.owners
                .retain(|_, bytes| owner_alive(bytes.strong_count()));
            if copy.owners.is_empty()
                && let Identity::Short(text) = key
            {
                missing.insert(text.as_slice(), copy.id);
            }
        }
        let mut found = HashSet::new();
        if !missing.is_empty() {
            let external: HashSet<_> = external.collect();
            let mut visit = |text: &[u8], ptr: Option<*const Vec<u8>>| {
                if shared_identity(text.len())
                    && let Some(&id) = missing.get(text)
                    && ptr.is_none_or(|p| !external.contains(&p))
                {
                    found.insert(id);
                }
            };
            for value in stack {
                if let Value::Bytes(text) = value {
                    visit(text, Some(Rc::as_ptr(text)));
                }
            }
            if let Some(vm) = vm {
                super::host_strings::trace(vm, &mut visit);
                // Internal library templates are not guest roots. A name
                // such as "print" only belongs to the guest after opening
                // or copying it into a visible table.
                for (id, slot) in vm.tables.iter().enumerate() {
                    if let Some(peer) = &vm.peer
                        && peer.templates.get(id) == Some(&true)
                    {
                        continue;
                    }
                    let Some(table) = TableSlot::get(slot) else {
                        continue;
                    };
                    for (key, value) in table.stored_entries() {
                        match key {
                            Key::Bytes(ByteKey::Shared(text)) => {
                                visit(&text, Some(Rc::as_ptr(&text)))
                            }
                            Key::Bytes(ByteKey::Borrowed(text)) => visit(text, None),
                            _ => {}
                        }
                        if let Value::Bytes(text) = value {
                            visit(text, Some(Rc::as_ptr(text)));
                        }
                    }
                }
            }
        }
        self.entries.retain(|_, copy| {
            let alias = found.contains(&copy.id);
            retain_copy(released, copy.id, copy.owners.len(), alias)
        });
    }
}

#[test]
fn copy_identity_tracks_every_owner_and_retries_failed_exports() -> super::Result<()> {
    for len in [0, 1, 40, 41, 4096] {
        let mut copies = Copies::default();
        let a = Rc::new(vec![0; len]);
        let b = Rc::new(vec![0; len]);
        assert_eq!(copies.published(&a), None);
        let (failed, _) = copies.expose(&a)?;
        assert_eq!(copies.published(&a), Some(failed));
        assert_eq!(copies.published(&b), (len <= 40).then_some(failed));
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
        copies.sweep(&mut released, None, &[], std::iter::empty());
        assert_eq!(released.len(), usize::from(len > 40));
        assert_eq!(copies.expose(&b)?, (second, vec![]));
        drop(b);
        copies.sweep(&mut released, None, &[], std::iter::empty());
        copies.sweep(&mut released, None, &[], std::iter::empty());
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
        copies.sweep(&mut released, None, &[], std::iter::empty());
        assert!(released.is_empty());
    }
    assert_eq!(copies.last, 0);
    Ok(())
}

#[test]
fn c_string_cache_does_not_root_dead_exports() -> super::Result<()> {
    let mut copies = Copies::default();
    let first = copies.c_string(0, vec![42; 64])?;
    let (id, _) = copies.expose(&first)?;
    let other = copies.c_string(52, vec![42; 64])?;
    assert!(!Rc::ptr_eq(&first, &other));
    let mut released = vec![];
    copies.sweep(&mut released, None, &[], std::iter::empty());
    assert!(released.is_empty());
    assert!(Rc::ptr_eq(&first, &copies.c_string(0, vec![42; 64])?));
    drop(first);
    copies.sweep(&mut released, None, &[], std::iter::empty());
    assert_eq!(released, [id]);
    assert!(copies.c_string(-1, vec![]).is_err());
    assert!(copies.c_string(53, vec![]).is_err());
    Ok(())
}

#[test]
fn a_hidden_short_alias_survives_until_only_external_storage_remains() -> super::Result<()> {
    let mut copies = Copies::default();
    let mut released = vec![];
    let (id, _) = copies.expose(&Rc::new(vec![3; 40]))?;
    let other = Rc::new(vec![3; 40]);
    let stack = [Value::Bytes(other.clone())];
    copies.sweep(&mut released, None, &stack, std::iter::empty());
    assert!(released.is_empty());
    let opaque = std::iter::once(Rc::as_ptr(&other));
    copies.sweep(&mut released, None, &stack, opaque);
    assert_eq!(released, [id]);
    Ok(())
}

#[test]
fn fixed_names_keep_reserved_copy_ids() -> super::Result<()> {
    let mut copies = Copies::with_fixed()?;
    let mut released = vec![];
    copies.sweep(&mut released, None, &[], std::iter::empty());
    assert!(released.is_empty());
    assert_eq!(copies.fixed.len(), 49);
    for (i, text) in copies.fixed.clone().into_iter().enumerate() {
        let fresh = Rc::new(text.as_ref().clone());
        assert_eq!(copies.expose(&fresh)?, (i as i64 + 2, vec![]));
    }
    Ok(())
}
