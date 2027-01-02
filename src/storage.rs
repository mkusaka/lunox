//! Positive consecutive integers have direct slots. Other keys use a hash
//! index and an iteration vector. Deleted keys are retained until insertion,
//! so clearing the current field during next/pairs remains well-defined.
use super::{HashMap, Key, KeyRef, Result, Value};
use crate::collectable::Staged;
use crate::kernels::bitmap::guest_storage;
#[cfg(any(feature = "c-host", kani))]
use crate::kernels::bitmap::traversal_charge;
use crate::kernels::deferred::{
    argument_hint, array_resume, compact_sparse, fast_placement, field_candidate,
};
use crate::kernels::identity::dense_run;
use crate::kernels::migration::migration_slot;
use crate::kernels::refusal::staged;
use std::cell::{Cell, OnceCell};

#[path = "table_growth.rs"]
mod growth;

type Entry = (Key, Value);

pub(super) enum Growth<'a> {
    Insert(&'a Key),
    List(usize),
}

#[derive(Default)]
pub(crate) struct Table {
    // Positive integer keys are implicit in the slot index.
    array: Vec<Value>,
    sparse: Vec<Entry>,
    index: OnceCell<HashMap<Key, usize>>,
    // Only trusted bootstrap hints can be delayed. Guest reservations
    // remain fallible and are completed before any entry is moved.
    index_hint: u8,
    // Lua resets the array length hint on every successful resize,
    // including hash-only resizes. MAX_HINT fits in these four bytes.
    length_hint: Cell<u32>,
    holes: usize,
    live: usize,
    // The negative __newindex cache belongs to the metatable itself.
    // Fresh tables have no handlers. Unknown requires a slow lookup.
    pub(super) newindex_unknown: bool,
}

// The caller observed a value immediately beyond the last array
// slot. Bracket a hole with Lua's randomized doubling, then bisect.
// A u32 array size leaves room for both initial probes in an i64.
fn hash_border(size: u32, seed: u32, present: impl Fn(i64) -> bool) -> i64 {
    let mut lo = i64::from(size) + 1;
    let mask = u64::from(size).next_power_of_two() - 1;
    let mut random = u64::from(seed);
    let mut hi = lo + (random & mask) as i64 + 1;
    random >>= mask.count_ones();
    while present(hi) {
        lo = hi;
        if hi == i64::MAX {
            return hi;
        }
        hi = if hi < i64::MAX / 2 {
            hi * 2 + (random & 1) as i64
        } else {
            i64::MAX
        };
        random >>= 1;
    }
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if present(mid) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

#[cfg(kani)]
#[kani::proof]
fn dense_run_stops_at_capacity_or_count() {
    let index = kani::any::<i64>();
    let count = kani::any::<usize>();
    let len = kani::any::<usize>();
    let capacity = kani::any::<usize>();
    kani::assume(len <= capacity && capacity <= isize::MAX as usize / size_of::<Value>());
    let run = dense_run(index, count, len, capacity);
    let first = len as i128 + 1;
    assert_eq!(
        run.is_some(),
        i128::from(index) == first && count > 0 && len < capacity
    );
    if let Some((n, end)) = run {
        assert!(n > 0 && n <= count && len + n <= capacity);
        assert!(n == count || len + n == capacity);
        assert_eq!(i128::from(end), first + n as i128);
        let offset = kani::any::<usize>();
        if offset < n {
            let key = index + offset as i64;
            assert!(key < end);
            assert_eq!(growth::array_offset(key), Some(len + offset));
        }
    }
}

// A refusal happens before the list is extended, so the rows the collector
// traces are the ones it traced before.
#[cfg(kani)]
#[kani::proof]
#[kani::unwind(3)]
fn refused_list_growth_keeps_every_row() {
    let row: i64 = kani::any();
    let mut table = Table::new();
    table.array.reserve_exact(1);
    table.array.push(Value::Int(row));
    table.live = 1;
    let result = table.ensure_array_size(2, |_, _| Err("denied".into()));
    assert!(result.is_err());
    assert!(table.live == 1 && table.sparse.is_empty());
    assert!(matches!(table.array.as_slice(), [Value::Int(v)] if *v == row));
    std::mem::forget((table, result));
}

#[inline]
fn record_bucket(counts: &mut [usize], slot: usize) {
    let next = counts[slot] + 1;
    counts[slot] = next;
}

#[cfg(kani)]
#[kani::proof]
fn guest_storage_matches_split_array_and_hash_layout() {
    let n = kani::any::<usize>();
    let h = kani::any::<usize>();
    let bytes = guest_storage(n, h);
    let array = if n == 0 {
        0
    } else {
        4 + 8 * n as u128 + n as u128
    };
    let nodes = 24 * h as u128;
    assert_eq!(bytes, array + nodes + 8 * u128::from(h > 7));
    if n > 0 {
        assert_eq!(bytes - guest_storage(n - 1, h), if n == 1 { 13 } else { 9 });
    }
}

#[cfg(any(feature = "c-host", kani))]
pub(super) fn capacity_blocks(array: usize, slots: usize) -> [u64; 2] {
    [
        guest_storage(0, slots) as u64,
        guest_storage(array, 0) as u64,
    ]
}

#[cfg(kani)]
#[kani::proof]
fn capacity_blocks_fit_and_sum_to_guest_storage() {
    let array: usize = kani::any();
    let slots: usize = kani::any();
    kani::assume(array <= growth::MAX_HINT);
    kani::assume(slots <= growth::MAX_HINT - array);
    let [hash, values] = capacity_blocks(array, slots);
    assert!(hash <= u64::from(u32::MAX) && values <= u64::from(u32::MAX));
    assert_eq!(hash == 0, slots == 0);
    assert_eq!(values == 0, array == 0);
    assert_eq!(u128::from(hash + values), guest_storage(array, slots));
}

// A custom C allocator approves both Lua-layout requests before the
// Rust VM reserves backing capacity. Use the same slot rounding and
// accounting as normal table growth and collectgarbage("count").
#[cfg(feature = "c-host")]
pub(super) fn host_capacity(array: usize, hash: usize) -> Result<[u64; 2]> {
    let slots = growth::initial_hash(array, hash).ok_or("table overflow")?;
    Ok(capacity_blocks(array, slots))
}

// Only a dense prefix can safely share one approval. Other keys may
// change the layout on any insertion, including the very next one.
#[cfg(any(all(feature = "c-host", target_os = "linux"), kani))]
fn approved_batch(index: i64, left: usize, capacity: usize) -> usize {
    let room = growth::array_offset(index).map_or(0, |i| capacity.saturating_sub(i));
    left.min(room.max(1))
}

#[cfg(kani)]
#[kani::proof]
fn approved_batch_stops_before_unreserved_key() {
    let index = kani::any::<i64>();
    let left = kani::any::<usize>();
    let capacity = kani::any::<usize>();
    kani::assume(capacity <= isize::MAX as usize / size_of::<Value>());
    let n = approved_batch(index, left, capacity);
    assert_eq!(n == 0, left == 0);
    assert!(n <= left);
    if n > 1 {
        let offset = kani::any::<usize>();
        if offset < n {
            let key = index + offset as i64;
            assert!(key > 0 && key as usize <= capacity);
        }
        assert!(n == left || index + n as i64 == capacity as i64 + 1);
    }
}

// Fast integer loops have already excluded metatables and weak stores.
// A C peer still needs a chance to refuse growth before each migration.
impl super::Lua {
    #[inline]
    pub(super) fn loop_store(&mut self, id: usize, index: i64, value: i64) -> Result<()> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            self.host_prepare_growth(id, Growth::Insert(&Key::Int(index)))?;
        }
        self.tables[id].store_integer(index, value)
    }

    #[inline]
    pub(super) fn loop_store_run(&mut self, id: usize, index: i64, count: usize) -> Result<()> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            let mut next = index;
            let mut left = count;
            while left != 0 {
                self.host_prepare_growth(id, Growth::Insert(&Key::Int(next)))?;
                let batch = approved_batch(next, left, self.tables[id].array.capacity());
                self.tables[id].store_identity_run(next, batch)?;
                next = next.wrapping_add(batch as i64);
                left -= batch;
            }
            return Ok(());
        }
        self.tables[id].store_identity_run(index, count)
    }
}

// Speculative positions in the original global field list. Only the
// 128-byte directory is needed for materialized tables. Collisions, edits, other
// table layouts and a different library order all fall back to the scan.
const fn global_bucket(name: &[u8]) -> usize {
    // Distinguish prefixes such as rawget and rawset at byte four.
    let tail = if name.len() < 4 { name.len() - 1 } else { 3 };
    (16 * name[0] as usize + 2 * name.len() + name[tail] as usize) % 128
}

// One ordered list drives both direct reads and ordinary table creation.
// Embedded VMs omit the last two fields. Only a command that installs
// argv in the first free arena slot can publish it without a table write.
#[derive(Clone, Copy)]
enum GlobalField {
    Table(super::Builtin),
    Native,
    Version,
    Argument,
}

const GLOBAL_FIELDS: [(&str, GlobalField); 34] = [
    ("_G", GlobalField::Table(super::Builtin::Global)),
    ("_VERSION", GlobalField::Version),
    ("math", GlobalField::Table(super::Builtin::Math)),
    ("debug", GlobalField::Table(super::Builtin::Debug)),
    ("string", GlobalField::Table(super::Builtin::StringLib)),
    ("coroutine", GlobalField::Table(super::Builtin::Coroutine)),
    ("warn", GlobalField::Native),
    ("print", GlobalField::Native),
    ("tostring", GlobalField::Native),
    ("assert", GlobalField::Native),
    ("error", GlobalField::Native),
    ("pcall", GlobalField::Native),
    ("xpcall", GlobalField::Native),
    ("load", GlobalField::Native),
    ("collectgarbage", GlobalField::Native),
    ("select", GlobalField::Native),
    ("next", GlobalField::Native),
    ("pairs", GlobalField::Native),
    ("ipairs", GlobalField::Native),
    ("getmetatable", GlobalField::Native),
    ("setmetatable", GlobalField::Native),
    ("rawequal", GlobalField::Native),
    ("rawlen", GlobalField::Native),
    ("rawget", GlobalField::Native),
    ("rawset", GlobalField::Native),
    ("table", GlobalField::Table(super::Builtin::TableLib)),
    ("type", GlobalField::Native),
    ("tonumber", GlobalField::Native),
    ("utf8", GlobalField::Table(super::Builtin::Utf8)),
    ("io", GlobalField::Table(super::Builtin::Io)),
    ("package", GlobalField::Table(super::Builtin::Package)),
    ("require", GlobalField::Native),
    ("os", GlobalField::Table(super::Builtin::Os)),
    ("arg", GlobalField::Argument),
];

#[derive(Clone, Copy)]
pub(super) enum Globals {
    Embedded,
    Command,
    Arguments,
}

impl Globals {
    const ARGUMENT_ID: usize = super::Builtin::Os.id() + 1;

    fn fields(self) -> &'static [(&'static str, GlobalField)] {
        let omit = match self {
            Self::Embedded => 2,
            Self::Command => 1,
            Self::Arguments => 0,
        };
        &GLOBAL_FIELDS[..GLOBAL_FIELDS.len() - omit]
    }

    pub(super) fn can_add_arguments(self, id: usize) -> bool {
        matches!(self, Self::Command) && id == Self::ARGUMENT_ID
    }

    pub(super) fn slot(self) -> super::TableSlot {
        super::TableSlot::new(self.factory())
    }

    pub(super) const fn factory(self) -> fn() -> Table {
        match self {
            Self::Embedded => || Self::Embedded.materialize(),
            Self::Command => || Self::Command.materialize(),
            Self::Arguments => || Self::Arguments.materialize(),
        }
    }

    fn value(name: &'static str, field: GlobalField) -> Option<Value> {
        match field {
            GlobalField::Table(module) => Some(Value::Table(module.id())),
            GlobalField::Native => Some(Value::Native(name)),
            GlobalField::Argument => Some(Value::Table(Self::ARGUMENT_ID)),
            // Version reads need the same shared string as rawget.
            GlobalField::Version => None,
        }
    }

    pub(super) fn lookup(self, target: &[u8]) -> Option<Value> {
        if !(2..=14).contains(&target.len()) {
            return None;
        }
        let i = usize::from(GLOBAL_HINTS[global_bucket(target)]);
        let &(name, field) = self.fields().get(i)?;
        if name.as_bytes() == target {
            Self::value(name, field)
        } else {
            None
        }
    }

    fn materialize(self) -> Table {
        let mut table = Table::new();
        // The original hint of 40 rounds to 64 slots for both stores.
        table.reserve_fields(64);
        for &(name, field) in self.fields() {
            let value = Self::value(name, field).unwrap_or_else(|| super::bytes("Lua 5.5"));
            table.install_field(name.as_bytes(), value);
        }
        table
    }
}

static GLOBAL_HINTS: [u8; 128] = {
    let mut hints = [u8::MAX; 128];
    let mut i = 0;
    while i < GLOBAL_FIELDS.len() {
        let name = GLOBAL_FIELDS[i].0.as_bytes();
        assert!(name.len() >= 2 && name.len() <= 14);
        let bucket = global_bucket(name);
        assert!(hints[bucket] == u8::MAX);
        hints[bucket] = i as u8;
        i += 1;
    }
    hints
};

#[cfg(kani)]
#[kani::proof]
fn traversal_charge_fits_rust_capacities() {
    let array = kani::any::<usize>();
    let nodes = kani::any::<usize>();
    kani::assume(array <= isize::MAX as usize / size_of::<Value>());
    kani::assume(nodes <= isize::MAX as usize / size_of::<Entry>());
    assert!(array <= usize::MAX / 32);
    assert!(nodes <= usize::MAX / 64);
    let charge = traversal_charge(array, nodes);
    let hash = if nodes == 0 { 2 } else { 2 * nodes as u128 };
    assert_eq!(charge as u128, 1 + array as u128 + hash);
}

type Reserve = fn(&mut Table, usize, usize) -> Result<()>;

enum Plan {
    // Empty array slots of a range: swap in a new reservation.
    Range,
    Array,
    Index,
    Migrate(Reserve),
}

struct Change<'a, F> {
    table: &'a mut Table,
    // The capacities the change asks for.
    array: usize,
    sparse: usize,
    plan: Plan,
    approve: Option<F>,
    empty: Vec<Value>,
    fresh: Option<Table>,
}

impl<F: FnOnce(usize, usize) -> Result<()>> Staged for Change<'_, F> {
    type Error = String;

    #[inline]
    fn approve(&mut self) -> Result<()> {
        self.approve
            .take()
            .map_or(Ok(()), |f| f(self.array, self.sparse))
    }

    fn reserve(&mut self) -> Result<()> {
        let table = &mut *self.table;
        match self.plan {
            // The old allocation contains no initialized slots. A realloc
            // may still copy all its pages. Prefer an empty reservation and
            // fall back to in-place growth under address-space pressure.
            Plan::Range => {
                if self.empty.try_reserve_exact(self.array).is_err() {
                    table
                        .array
                        .try_reserve_exact(self.array)
                        .map_err(|_| "not enough memory")?;
                }
            }
            Plan::Array => table
                .array
                .try_reserve_exact(self.array - table.array.len())
                .map_err(|_| "not enough memory")?,
            Plan::Index => {
                let additional = self.sparse - table.sparse.len();
                table
                    .index_mut()
                    .try_reserve(additional)
                    .map_err(|_| "not enough memory")?;
                table
                    .sparse
                    .try_reserve_exact(additional)
                    .map_err(|_| "not enough memory")?;
            }
            // Complete every reservation before moving any live entry.
            Plan::Migrate(reserve) => {
                let mut fresh = Table::new();
                reserve(&mut fresh, self.array, self.sparse)?;
                self.fresh = Some(fresh);
            }
        }
        Ok(())
    }

    fn commit(&mut self) {
        match self.plan {
            Plan::Range => {
                if self.empty.capacity() != 0 {
                    self.table.array = std::mem::take(&mut self.empty);
                }
            }
            Plan::Array | Plan::Index => {}
            Plan::Migrate(_) => {
                if let Some(fresh) = self.fresh.take() {
                    self.table.adopt(fresh, self.array, self.sparse);
                }
                return;
            }
        }
        self.table.reset_length_hint();
    }
}

// List growth is its own change, so that it does not reach the hash code.
struct List<'a, F> {
    table: &'a mut Table,
    size: usize,
    sparse: usize,
    approve: Option<F>,
}

impl<F: FnOnce(usize, usize) -> Result<()>> Staged for List<'_, F> {
    type Error = String;

    #[inline]
    fn approve(&mut self) -> Result<()> {
        self.approve
            .take()
            .map_or(Ok(()), |f| f(self.size, self.sparse))
    }

    fn reserve(&mut self) -> Result<()> {
        Ok(self
            .table
            .array
            .try_reserve_exact(self.size - self.table.array.len())
            .map_err(|_| "not enough memory")?)
    }

    fn commit(&mut self) {
        self.table.pad_array(self.size);
        self.table.reset_length_hint();
    }
}

impl Table {
    // Keep allocation limits and the host memory API in real Rust bytes.
    #[cfg(feature = "c-host")]
    pub(super) fn traversal_work(&self) -> usize {
        traversal_charge(self.array.capacity(), self.sparse.capacity())
    }

    pub(super) fn guest_storage_bytes(&self) -> u128 {
        guest_storage(self.array.capacity(), self.sparse.capacity())
    }

    // An otherwise empty table with live entries represents the range
    // 1..=live mapped to itself. Reserve exactly the ordinary Vec capacity
    // at each growth boundary so expanding it never needs an allocation.
    #[inline]
    pub(super) fn is_range(&self) -> bool {
        self.live != 0 && self.array.is_empty() && self.sparse.is_empty()
    }

    fn array_len(&self) -> usize {
        if self.is_range() {
            self.live
        } else {
            self.array.len()
        }
    }

    #[inline]
    fn materialize(&mut self) {
        if self.is_range() {
            debug_assert!(self.live <= self.array.capacity());
            self.array.extend((1..=self.live as i64).map(Value::Int));
        }
    }

    pub(super) fn new() -> Self {
        Self::default()
    }

    // Only for static, unique field lists during bootstrap. The array and
    // deletion paths are impossible here. Keep ordinary table storage so
    // the very first hook or callback can iterate, replace and delete names.
    pub(super) fn install_natives(&mut self, prefix: usize, names: &[&'static str]) {
        self.newindex_unknown |= !names.is_empty();
        let start = self.sparse.len();
        self.sparse.extend(names.iter().map(|&name| {
            (
                Key::literal(&name.as_bytes()[prefix..]),
                Value::Native(name),
            )
        }));
        self.live += names.len();
        // The initial field list is short and immutable until a guest
        // writes into it. Retain the exact capacity but defer hashing.
        // Previously indexed tables keep their index.
        let Some(index) = self.index.get_mut().filter(|map| !map.is_empty()) else {
            return;
        };
        index.extend(
            self.sparse[start..]
                .iter()
                .enumerate()
                .map(|(i, (key, _))| (key.clone(), start + i)),
        );
        debug_assert_eq!(index.len(), self.sparse.len());
    }

    // During bootstrap or after checking for prior writes and guest
    // mutations. Static names remain unique across native and value
    // fields and follow the same insertion order as scalar writes.
    pub(super) fn install_field(&mut self, field: &'static [u8], value: Value) {
        self.newindex_unknown = true;
        let key = Key::literal(field);
        debug_assert!(self.unindexed() && self.array.is_empty());
        debug_assert!(self.sparse_slot(&key).is_none());
        debug_assert_ne!(value, Value::Nil);
        self.sparse.push((key, value));
        self.live += 1;
    }

    // Finish a new bootstrap table with a dense prefix. Its integer keys
    // cannot overlap any deferred byte fields. Keep ordinary Vec growth.
    pub(super) fn install_array<const N: usize>(&mut self, values: [Value; N]) {
        debug_assert!(self.array.is_empty() && self.unindexed() && !self.is_range());
        debug_assert!(self.sparse.iter().all(|(k, _)| matches!(k, Key::Bytes(_))));
        debug_assert!(!values.contains(&Value::Nil));
        self.array.extend(values);
        self.reset_length_hint();
        self.live += N;
    }

    // Fresh argv tables receive distinct consecutive integer keys. Keep
    // their first sparse allocation unindexed. The first key can be 1
    // for a wrapping host script index, in which case it belongs in the
    // array. Later keys stay sparse until the first vector fills up.
    pub(super) fn install_argument(&mut self, position: i64, value: Value) {
        let key = Key::Int(position);
        if self.array.capacity() == 0 && self.unindexed() {
            if self.sparse.is_empty() && position != 1 {
                self.sparse.reserve(1);
            }
            let n = self.sparse.len();
            let index = self.index.get().map(HashMap::capacity);
            if let Some(hint) = argument_hint(n, self.sparse.capacity(), index) {
                debug_assert!(self.sparse_slot(&key).is_none());
                self.index_hint = hint;
                self.newindex_unknown = true;
                self.sparse.push((key, value));
                self.live += 1;
                return;
            }
        }
        self.insert(key, value);
    }

    // Only bootstrap installers can create a nonempty sparse vector
    // without an index. The slots remain the ordinary iteration vector,
    // so next, weak references and deletion see the same positions.
    fn sparse_slot<'a>(&self, key: &KeyRef<'a>) -> Option<usize> {
        // A small sparse vector is cheaper to scan than hash. Deleted
        // entries still serve as iteration cursors.
        if self.sparse.len() <= 4 {
            return self.sparse.iter().position(|(stored, _)| {
                let stored: &KeyRef<'a> = stored;
                stored == key
            });
        }
        if let Some(map) = self.index.get().filter(|map| !map.is_empty()) {
            let index: &HashMap<KeyRef<'a>, usize> = map;
            return index.get(key).copied();
        }
        if let KeyRef::Int(i) = key {
            return self
                .sparse
                .iter()
                .position(|(k, _)| matches!(k, Key::Int(j) if i == j));
        }
        // Compare the length and first byte before reading either name.
        let KeyRef::Bytes(n) = key else { return None };
        let target = n.as_slice();
        if self.sparse.len() >= 32 && (2..=14).contains(&target.len()) {
            let i = usize::from(GLOBAL_HINTS[global_bucket(target)]);
            if let Some((Key::Bytes(field), _)) = self.sparse.get(i)
                && field.as_slice() == target
            {
                return Some(i);
            }
        }
        self.sparse.iter().position(|(k, _)| {
            let Key::Bytes(field) = k else { return false };
            let field = field.as_slice();
            field_candidate(field, target) && field == target
        })
    }

    #[inline]
    fn unindexed(&self) -> bool {
        self.index.get().is_none_or(HashMap::is_empty)
    }

    // Materialize a reservation only on mutation or when the exact
    // physical capacity is needed. Do not assume a hash load factor.
    fn index_capacity(&self) -> usize {
        if self.index_hint == 0 {
            return self.index.get().map_or(0, HashMap::capacity);
        }
        self.index
            .get_or_init(|| HashMap::with_capacity(usize::from(self.index_hint)))
            .capacity()
    }

    fn index_mut(&mut self) -> &mut HashMap<Key, usize> {
        self.index
            .get_or_init(|| HashMap::with_capacity(usize::from(self.index_hint)));
        self.index.get_mut().expect("initialized index")
    }

    #[inline]
    fn ensure_index(&mut self) {
        self.index_mut();
        let index = self.index.get_mut().expect("initialized index");
        if !self.sparse.is_empty() && index.is_empty() {
            index.extend(
                self.sparse
                    .iter()
                    .enumerate()
                    .map(|(i, (key, _))| (key.clone(), i)),
            );
            debug_assert_eq!(index.len(), self.sparse.len());
        }
    }

    // Match the capacities reached by repeated string insertion, without
    // reallocating the sparse vector and rehashing its first few entries.
    pub(super) fn reserve_fields(&mut self, count: usize) {
        debug_assert!(self.sparse.is_empty());
        self.sparse.reserve_exact(count.max(4).next_power_of_two());
        if let Ok(hint) = u8::try_from(count)
            && self.index.get().is_none()
        {
            self.index_hint = self.index_hint.max(hint);
        } else {
            self.index_mut().reserve(count);
        }
    }

    pub(super) fn reserve(&mut self, array: usize, hash: usize) -> Result<()> {
        let hash = growth::initial_hash(array, hash).ok_or("table overflow")?;
        self.array
            .try_reserve_exact(array)
            .map_err(|_| "table overflow")?;
        self.sparse
            .try_reserve_exact(hash)
            .map_err(|_| "table overflow")?;
        self.index_mut()
            .try_reserve(hash)
            .map_err(|_| "table overflow")?;
        self.reset_length_hint();
        Ok(())
    }

    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) fn parser_cache_blocks(&self) -> Result<[u64; 2]> {
        // The client stores the main closure's node, while the worker
        // owns the scanner entries and the newly anchored cache.
        let occupied = self.sparse.len() - self.holes;
        let slots = growth::round_slots(occupied + 2, false).ok_or("table overflow")?;
        Ok(capacity_blocks(
            self.array.capacity(),
            self.sparse.capacity().max(slots),
        ))
    }

    // Pointer-free equivalent of Lua's size histogram. Only recompute it
    // when both insertion areas are full. A long dense prefix can grow in
    // place; appends do not scan or rebuild the existing entries.
    #[inline]
    pub(super) fn prepare_insert(&mut self, key: &Key) -> Result<()> {
        self.prepare_with(Growth::Insert(key), |_, _| Ok(()))
    }

    // Approval must precede any migration. A rejected plan leaves the
    // existing storage intact and the caller can retry the same key.
    #[inline]
    pub(super) fn prepare_with(
        &mut self,
        change: Growth<'_>,
        approve: impl FnOnce(usize, usize) -> Result<()>,
    ) -> Result<()> {
        let key = match change {
            Growth::List(size) => return self.ensure_array_size(size, approve),
            Growth::Insert(key) => key,
        };
        let offset = Self::offset(key);
        if offset.is_some_and(|i| i < self.array.capacity())
            || self.sparse.len() < self.sparse.capacity()
            || self.sparse_slot(key).is_some()
        {
            return Ok(());
        }
        self.ensure_index();
        self.rebalance(key, offset, approve)
    }

    #[cold]
    fn rebalance(
        &mut self,
        key: &Key,
        offset: Option<usize>,
        approve: impl FnOnce(usize, usize) -> Result<()>,
    ) -> Result<()> {
        if self.is_range() && offset == Some(self.live) {
            let total = self.live.checked_add(1).ok_or("table overflow")?;
            let target = growth::round_slots(total, false).ok_or("table overflow")?;
            let sparse = self.sparse.capacity();
            return self.change(Plan::Range, target, sparse, approve);
        }
        self.materialize();
        let dense = offset == Some(self.array.len())
            && self.sparse.is_empty()
            && self.array.len() == self.live;
        let total = self.live.checked_add(1).ok_or("table overflow")?;
        if dense {
            let target = growth::round_slots(total, false).ok_or("table overflow")?;
            let sparse = self.sparse.capacity();
            return self.change(Plan::Array, target, sparse, approve);
        }
        let mut counts = [0usize; usize::BITS as usize];
        let mut record = |k: &Key| {
            if let Some(i) = Self::offset(k).filter(|&i| i < growth::MAX_HINT) {
                record_bucket(&mut counts, growth::bucket(i));
            }
        };
        record(key);
        for (k, v) in &self.sparse {
            if *v != Value::Nil {
                record(k);
            }
        }
        let mut capacity = self.array.capacity();
        let mut sparse = self.sparse.len() - self.holes + 1;
        if counts.iter().any(|&n| n != 0) {
            for (i, v) in self.array.iter().enumerate() {
                if *v != Value::Nil && i < growth::MAX_HINT {
                    record_bucket(&mut counts, growth::bucket(i));
                }
            }
            (capacity, sparse) = growth::select_prefix(&counts, total);
        }
        sparse = growth::round_slots(sparse, self.holes != 0).ok_or("table overflow")?;
        let plan = if capacity == self.array.capacity()
            && self.holes == 0
            && sparse >= self.sparse.len()
        {
            Plan::Index
        } else {
            Plan::Migrate(Self::reserve)
        };
        self.change(plan, capacity, sparse, approve)
    }

    // Every refusal of a growth goes through kernels/refusal.rs.
    fn change(
        &mut self,
        plan: Plan,
        array: usize,
        sparse: usize,
        approve: impl FnOnce(usize, usize) -> Result<()>,
    ) -> Result<()> {
        staged(&mut Change {
            table: self,
            array,
            sparse,
            plan,
            approve: Some(approve),
            empty: Vec::new(),
            fresh: None,
        })
    }

    #[cfg(test)]
    fn migrate(&mut self, capacity: usize, sparse: usize, reserve: Reserve) -> Result<()> {
        self.change(Plan::Migrate(reserve), capacity, sparse, |_, _| Ok(()))
    }

    // Moves every entry into storage that already has room for all of them.
    fn adopt(&mut self, mut fresh: Table, capacity: usize, sparse: usize) {
        fresh.newindex_unknown = self.newindex_unknown;
        let index = fresh.index.get_mut().expect("reserved index");
        debug_assert!(fresh.array.capacity() >= capacity);
        debug_assert!(fresh.sparse.capacity() >= sparse);
        debug_assert!(index.capacity() >= sparse);
        self.materialize();
        for (k, v) in self
            .array
            .drain(..)
            .enumerate()
            .map(|(i, v)| (Key::Int(growth::slot_key(i)), v))
            .chain(self.sparse.drain(..))
        {
            if v == Value::Nil {
                continue;
            }
            if let Some(i) = migration_slot(Self::offset(&k), capacity) {
                // All earlier entries routed to the hash are outside
                // this window, so padding cannot shadow a live hash key.
                if i >= fresh.array.len() {
                    fresh.array.resize(i + 1, Value::Nil);
                }
                fresh.array[i] = v;
            } else {
                debug_assert!(fresh.sparse.len() < sparse);
                debug_assert!(index.len() < index.capacity());
                index.insert(k.clone(), fresh.sparse.len());
                fresh.sparse.push((k, v));
            }
            fresh.live += 1;
        }
        debug_assert!(fresh.array.len() <= capacity);
        debug_assert!(fresh.sparse.len() <= sparse);
        debug_assert_eq!(fresh.sparse.len(), index.len());
        debug_assert!(
            fresh
                .sparse
                .iter()
                .enumerate()
                .all(|(i, (key, _))| index.get(key) == Some(&i))
        );
        debug_assert_eq!(fresh.live, self.live);
        *self = fresh;
    }

    fn pad_array(&mut self, size: usize) {
        while self.array.len() < size {
            let key = Key::Int(growth::slot_key(self.array.len()));
            let v = if let Some(slot) = self.sparse_slot(&key) {
                let v = std::mem::replace(&mut self.sparse[slot].1, Value::Nil);
                self.holes += usize::from(v != Value::Nil);
                v
            } else {
                Value::Nil
            };
            self.array.push(v);
        }
    }

    fn ensure_array_size(
        &mut self,
        size: usize,
        approve: impl FnOnce(usize, usize) -> Result<()>,
    ) -> Result<()> {
        self.materialize();
        if size > self.array.capacity() {
            if size > growth::MAX_HINT {
                return Err("table overflow".into());
            }
            let sparse = self.sparse.capacity();
            staged(&mut List {
                table: self,
                size,
                sparse,
                approve: Some(approve),
            })?;
        }
        Ok(())
    }

    // Report physical entry storage. HashMap's private bucket allocation
    // and probe paths are not exposed. The iteration vector is unchained.
    pub(super) fn query(&self, index: i64) -> Result<super::Values> {
        use Value::{Int, Nil};
        let array = self.array.capacity();
        if index == -1 {
            return Ok(vec![
                Int(array as i64),
                Int(self.sparse.capacity() as i64),
                Int(self.array_len() as i64),
            ]);
        }
        let i = usize::try_from(index).map_err(|_| "index out of range")?;
        if i < array {
            return Ok(vec![
                Int(index),
                if self.is_range() && i < self.live {
                    Int(growth::slot_key(i))
                } else {
                    self.array.get(i).cloned().unwrap_or(Nil)
                },
                Nil,
            ]);
        }
        let Some((k, v)) = self.sparse.get(i - array) else {
            return Ok(vec![Nil, Nil, Int(0)]);
        };
        let key = if *v == Nil && !matches!(k, Key::Int(_) | Key::Float(_)) {
            super::bytes("<undef>")
        } else {
            k.value()
        };
        Ok(vec![key, v.clone(), Int(0)])
    }

    pub(super) fn storage_bytes(&self) -> usize {
        self.array.capacity() * size_of::<Value>()
            + self.sparse.capacity() * size_of::<Entry>()
            + self.index_capacity() * size_of::<(Key, usize)>()
    }

    pub(super) fn clear(&mut self) {
        *self = Self::new();
    }
    pub(crate) fn len(&self) -> usize {
        self.live
    }

    fn reset_length_hint(&self) {
        self.length_hint.set((self.array.capacity() / 2) as u32);
    }

    pub(super) fn remember_length(&self, n: i64) {
        self.length_hint.set(n as u32);
    }

    // A hint affects which border we prefer when there are holes. It
    // never establishes membership. If the array ends in a populated
    // slot the caller must still check its successor in the hash part.
    pub(super) fn array_border(&self) -> i64 {
        let size = self.array.capacity() as i64;
        if size == 0 {
            return 0;
        }
        let present = |i| self.contains_key(&Key::Int(i));
        let mut limit = i64::from(self.length_hint.get()).clamp(1, size);
        let (mut lo, mut hi);
        if present(limit) {
            for _ in 0..4 {
                if limit == size {
                    return size;
                }
                limit += 1;
                if !present(limit) {
                    return limit - 1;
                }
            }
            if present(size) {
                return size;
            }
            (lo, hi) = (limit, size);
        } else {
            for _ in 0..4 {
                if limit == 1 {
                    return 0;
                }
                limit -= 1;
                if present(limit) {
                    return limit;
                }
            }
            (lo, hi) = (0, limit);
        }
        while hi - lo > 1 {
            let mid = lo + (hi - lo) / 2;
            if present(mid) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        lo
    }

    // Use the existing index's stable random state without advancing
    // the guest random stream or forcing a deferred bootstrap index.
    pub(super) fn extend_border(&self, n: i64) -> i64 {
        use std::hash::BuildHasher;
        if self.sparse.is_empty() || n != self.array.capacity() as i64 {
            return n;
        }
        let Some(index) = self.index.get() else {
            return n;
        };
        let present = |i| self.contains_key(&Key::Int(i));
        if !present(n + 1) {
            return n;
        }
        let seed = index.hasher().hash_one(b"length") as u32;
        hash_border(n as u32, seed, present)
    }

    // A complete array has a unique border if no positive integer can
    // be hidden among sparse entries. Only scan small deferred startup
    // lists (notably argv); indexed tables retain the binary search.
    pub(super) fn contiguous_len(&self) -> Option<i64> {
        if self.sparse.is_empty() {
            return (self.array.is_empty() || self.live == self.array.len())
                .then_some(self.live as i64);
        }
        if self.unindexed()
            && self.live == self.array.len() + (self.sparse.len() - self.holes)
            && !self
                .sparse
                .iter()
                .any(|(k, _)| matches!(k, Key::Int(i) if *i > 0))
        {
            return Some(self.array.len() as i64);
        }
        None
    }

    #[cfg(kani)]
    pub(super) fn key_proof_offset(key: &Key) -> Option<usize> {
        Self::offset(key)
    }

    fn offset(key: &Key) -> Option<usize> {
        let Key::Int(n) = key else { return None };
        growth::array_offset(*n)
    }

    pub(crate) fn contains_key(&self, key: &Key) -> bool {
        if self.live == 0 {
            return false;
        }
        if self.is_range() {
            return Self::offset(key).is_some_and(|i| i < self.live);
        }
        self.stored(key).is_some()
    }

    // Called only on a missing key after the final __newindex
    // redirect to a table without a new-index handler. Lua can set an array
    // cell or add a short string without entering another slow step.
    pub(super) fn fast_vacancy(&self, key: &Key, erase: bool) -> bool {
        let bytes = match key {
            Key::Bytes(s) => Some(s.as_slice().len()),
            _ => None,
        };
        fast_placement(
            Self::offset(key),
            bytes,
            erase,
            self.array.capacity(),
            (
                self.sparse.len(),
                self.sparse.capacity(),
                self.index_capacity(),
            ),
            !erase && bytes.is_some() && self.sparse_slot(key).is_none(),
        )
    }

    pub(super) fn get_name(&self, name: &[u8]) -> Option<Value> {
        let key = KeyRef::Bytes(super::byte_key::ByteKey::Borrowed(name));
        let value = &self.sparse[self.sparse_slot(&key)?].1;
        (*value != Value::Nil).then(|| value.clone())
    }

    #[inline]
    pub(super) fn get_array(&self, index: i64) -> Option<Value> {
        let value = self.array.get(growth::array_offset(index)?)?;
        (!matches!(value, Value::Nil)).then(|| value.clone())
    }

    #[inline]
    pub(super) fn live_overwrite_slot(&mut self, key: &Key) -> Option<&mut Value> {
        let slot = match key {
            Key::Int(i) => self.array.get_mut(growth::array_offset(*i)?)?,
            Key::Bytes(_) if !self.unindexed() => {
                let i = self.sparse_slot(key)?;
                &mut self.sparse[i].1
            }
            _ => return None,
        };
        (!matches!(slot, Value::Nil)).then_some(slot)
    }

    pub(super) fn get(&self, key: &Key) -> Option<Value> {
        if self.is_range() {
            return self.contains_key(key).then(|| key.value());
        }
        self.stored(key).cloned()
    }

    fn stored(&self, key: &Key) -> Option<&Value> {
        let entry = Self::offset(key)
            .and_then(|i| self.array.get(i))
            .or_else(|| self.sparse_slot(key).map(|i| &self.sparse[i].1))?;
        (*entry != Value::Nil).then_some(entry)
    }

    pub(super) fn growth_bytes(&self, key: &Key) -> usize {
        if let Some(i) = Self::offset(key) {
            if i < self.array.capacity() {
                return 0;
            }
            if i == self.array_len() && self.sparse.len() == self.sparse.capacity() {
                return self.array.capacity().max(1) * size_of::<Value>();
            }
        }
        if self.sparse_slot(key).is_some() {
            return 0;
        }
        let capacity = self.index_capacity();
        let index = if self.sparse.len() == capacity {
            capacity.max(3) * size_of::<(Key, usize)>()
        } else {
            0
        };
        let entries = if self.sparse.len() == self.sparse.capacity() {
            self.sparse.capacity().max(4) * size_of::<Entry>()
        } else {
            0
        };
        index + entries
    }

    // Counted loops have already excluded metatables, weak tables and
    // non-integer values. Keep scalar growth and failure boundaries.
    #[inline]
    pub(super) fn store_integer(&mut self, index: i64, value: i64) -> Result<()> {
        if self.is_range() {
            if index == value && growth::array_offset(index) == Some(self.live) {
                self.prepare_insert(&Key::Int(index))?;
                self.live += 1;
                return Ok(());
            }
            self.materialize();
        }
        if self.sparse.is_empty()
            && growth::array_offset(index) == Some(self.array.len())
            && self.array.len() < self.array.capacity()
        {
            self.array.push(Value::Int(value));
            self.live += 1;
        } else {
            let key = Key::Int(index);
            self.prepare_insert(&key)?;
            self.insert(key, Value::Int(value));
        }
        Ok(())
    }

    // For t[i] = i with unit stride, write directly into spare dense
    // slots. Use the ordinary insertion at every allocation boundary and
    // for replacements, sparse entries and nonpositive indices. This keeps
    // both the capacity seen by the guest and the partial writes on failure.
    pub(super) fn store_identity_run(&mut self, mut index: i64, mut count: usize) -> Result<()> {
        // Spare hash capacity can absorb even the first positive key.
        // Keep such tables on the ordinary insertion path.
        if self.sparse.capacity() == 0
            && self.array.is_empty()
            && growth::array_offset(index) == Some(self.live)
        {
            while count != 0 {
                self.prepare_insert(&Key::Int(index))?;
                let Some((n, end)) = dense_run(index, count, self.live, self.array.capacity())
                else {
                    return Err("invalid dense range".into());
                };
                self.live += n;
                count -= n;
                index = end;
            }
            return Ok(());
        }
        self.materialize();
        while count != 0 {
            if self.sparse.is_empty()
                && let Some((n, end)) =
                    dense_run(index, count, self.array.len(), self.array.capacity())
            {
                self.array.extend((index..end).map(Value::Int));
                self.live += n;
                index = end;
                count -= n;
            } else {
                self.store_integer(index, index)?;
                index = index.wrapping_add(1);
                count -= 1;
            }
        }
        Ok(())
    }

    pub(super) fn insert(&mut self, key: Key, value: Value) {
        if value == Value::Nil {
            self.remove(&key);
            return;
        }
        if self.is_range() {
            if let (Key::Int(k), Value::Int(v)) = (&key, &value)
                && k == v
                && growth::array_offset(*k) == Some(self.live)
                && self.live < self.array.capacity()
            {
                self.live += 1;
                return;
            }
            self.materialize();
        }
        if let Some(i) = Self::offset(&key) {
            if i > self.array.len() && i < self.array.capacity() {
                self.pad_array(i);
            }
            if let Some(slot) = self.array.get_mut(i) {
                self.live += usize::from(*slot == Value::Nil);
                *slot = value;
                return;
            }
            if i == self.array.len()
                && (i < self.array.capacity() || self.sparse.len() == self.sparse.capacity())
            {
                // An out-of-order index may have been stored in the sparse part.
                if !self.sparse.is_empty() {
                    self.remove(&key);
                }
                self.array.push(value);
                self.live += 1;
                return;
            }
        }
        self.ensure_index();
        let index = self.index.get_mut().expect("initialized index");
        // Compact only for a new key. Reviving a deleted slot must
        // preserve its old iteration position. Outside this cold path
        // a single probe both finds and inserts the index entry.
        if compact_sparse(self.holes, self.sparse.len()) && !index.contains_key(&key) {
            index.clear();
            self.sparse.retain(|(_, v)| *v != Value::Nil);
            index.extend(
                self.sparse
                    .iter()
                    .enumerate()
                    .map(|(i, (k, _))| (k.clone(), i)),
            );
            self.holes = 0;
        }
        let i = *index.entry(key.clone()).or_insert(self.sparse.len());
        if i == self.sparse.len() {
            self.newindex_unknown = true;
            self.sparse.push((key, value));
            self.live += 1;
        } else {
            if self.sparse[i].1 == Value::Nil {
                self.newindex_unknown = true;
                self.live += 1;
                self.holes -= 1;
            }
            self.sparse[i].1 = value;
        }
    }

    pub(super) fn remove(&mut self, key: &Key) {
        if self.is_range() && !self.contains_key(key) {
            return;
        }
        self.materialize();
        let slot = if let Some(slot) = Self::offset(key).and_then(|i| self.array.get_mut(i)) {
            slot
        } else if let Some(i) = self.sparse_slot(key) {
            let slot = &mut self.sparse[i].1;
            self.holes += usize::from(*slot != Value::Nil);
            slot
        } else {
            return;
        };
        self.live -= usize::from(*slot != Value::Nil);
        *slot = Value::Nil;
    }

    pub(super) fn retain(&mut self, mut keep: impl FnMut(&Key, &Value) -> bool) {
        self.materialize();
        for (i, value) in self.array.iter_mut().enumerate() {
            if *value != Value::Nil && !keep(&Key::Int(growth::slot_key(i)), value) {
                self.live -= 1;
                *value = Value::Nil;
            }
        }
        for (key, value) in &mut self.sparse {
            if *value != Value::Nil && !keep(key, value) {
                self.holes += 1;
                self.live -= 1;
                *value = Value::Nil;
            }
        }
    }

    fn entries_from(&self, array: usize, sparse: usize) -> impl Iterator<Item = (Key, &Value)> {
        self.array[array..]
            .iter()
            .enumerate()
            .filter(|(_, v)| **v != Value::Nil)
            .map(move |(i, v)| (Key::Int(growth::slot_key(array + i)), v))
            .chain(
                self.sparse[sparse..]
                    .iter()
                    .filter(|(_, v)| *v != Value::Nil)
                    .map(|(k, v)| (k.clone(), v)),
            )
    }

    // Tracebacks search string fields in next order. Integer prefixes
    // (including implicit ranges) never participate in this search.
    pub(super) fn named_entries(&self) -> impl Iterator<Item = (&[u8], &Value)> {
        self.sparse.iter().filter_map(|(key, value)| match key {
            Key::Bytes(name) if *value != Value::Nil => Some((name.as_slice(), value)),
            _ => None,
        })
    }

    // Implicit integers cannot contain collectible references or strings.
    pub(super) fn stored_entries(&self) -> impl Iterator<Item = (Key, &Value)> {
        self.entries_from(0, 0)
    }

    // Dense integer keys cannot be object edges. Sparse keys are borrowed
    // and deleted slots are excluded, just as in the iteration view.
    pub(super) fn trace_rows(&self) -> impl Iterator<Item = (Option<&Key>, &Value)> {
        self.array
            .iter()
            .map(|value| (None, value))
            .chain(self.sparse.iter().filter_map(|(key, value)| {
                (!matches!(value, Value::Nil)).then_some((Some(key), value))
            }))
    }

    pub(super) fn integer_range(&self, start: i64, end: i64) -> impl Iterator<Item = (Key, Value)> {
        let len = if self.is_range() { self.live as i64 } else { 0 };
        (start.max(1)..=end.min(len))
            .map(|i| (Key::Int(i), Value::Int(i)))
            .chain(
                self.stored_entries()
                    .filter(move |(k, _)| matches!(k, Key::Int(i) if start <= *i && *i <= end))
                    .map(|(k, v)| (k, v.clone())),
            )
    }

    pub(super) fn next(&self, key: Option<Key>) -> Result<Option<(Key, Value)>> {
        if self.is_range() {
            let i = match key {
                None => 0,
                Some(key) => array_resume(Self::offset(&key), self.array.capacity(), self.live)
                    .ok_or("invalid key to 'next'")?,
            };
            return Ok((i < self.live).then(|| {
                let k = growth::slot_key(i);
                (Key::Int(k), Value::Int(k))
            }));
        }
        let (array, sparse) = match key {
            None => (0, 0),
            Some(k) => {
                let offset = Self::offset(&k);
                let prefix = self.array.len();
                if let Some(i) = offset.filter(|&i| i < prefix) {
                    (i + 1, 0)
                } else if let Some(i) = self.sparse_slot(&k) {
                    // A direct append can grow the array allocation over
                    // a still-sparse integer. Resume after its actual slot,
                    // including when the current entry has been deleted.
                    (prefix, i + 1)
                } else {
                    let start = array_resume(offset, self.array.capacity(), prefix)
                        .ok_or("invalid key to 'next'")?;
                    (start, 0)
                }
            }
        };
        Ok(self
            .entries_from(array, sparse)
            .next()
            .map(|(k, v)| (k, v.clone())))
    }
}

impl Extend<Entry> for Table {
    fn extend<I: IntoIterator<Item = Entry>>(&mut self, it: I) {
        for (k, v) in it {
            self.insert(k, v);
        }
    }
}

impl super::Lua {
    // Public installers can also run after guest code. Preserve deleted
    // slots, observable updates and the usual insertion order.
    pub(super) fn publish_field(&mut self, id: usize, name: &'static [u8], value: Value) {
        let key = Key::literal(name);
        let table = &self.tables[id];
        if table.unindexed()
            && table.array.is_empty()
            && table.holes == 0
            && table.sparse.len() < table.sparse.capacity()
            && table.sparse_slot(&key).is_none()
        {
            self.collector.store(id, &key, &value);
            self.tables[id].install_field(name, value);
        } else {
            self.set(id, key, value);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    #[test]
    fn direct_global_reads_match_the_materialized_table() {
        for mode in [Globals::Embedded, Globals::Command, Globals::Arguments] {
            let table = mode.materialize();
            for &(name, _) in &GLOBAL_FIELDS {
                let expected = table.get_name(name.as_bytes());
                if name == "_VERSION" {
                    assert_eq!(expected, Some(super::super::bytes("Lua 5.5")));
                    assert_eq!(mode.lookup(name.as_bytes()), None);
                } else {
                    assert_eq!(mode.lookup(name.as_bytes()), expected, "{name}");
                }
            }
            for miss in [
                b"".as_slice(),
                b"p",
                b"prinx",
                b"os\0",
                b"arg\0",
                &[255; 40],
            ] {
                assert_eq!(mode.lookup(miss), None);
            }
        }
    }

    #[test]
    fn first_mutation_and_collection_publish_the_original_globals() -> Result<()> {
        use super::super::{Lua, TableSlot};
        let mut vm = Lua::new_command();
        vm.set_args(&[b"main".to_vec(), b"unchanged".to_vec()], 0);
        assert_eq!(
            vm.lookup_field(0, b"arg"),
            Some(Value::Table(Globals::ARGUMENT_ID))
        );
        assert_eq!(vm.lookup_field(0, b"print"), Some(Value::Native("print")));
        assert!(TableSlot::get(&vm.tables[0]).is_none());
        vm.run(b"collectgarbage()")?;
        assert!(TableSlot::get(&vm.tables[0]).is_some());
        vm.run(
            br#"
          assert(arg[1] == "unchanged" and _G == _ENV)
          assert(os == package.loaded.os and math == package.loaded.math)
          print = false
          assert(print == false)
          rawset(_G, "print", nil)
          assert(print == nil)
        "#,
        )?;
        let mut vm = Lua::new_command();
        vm.set_args(&[b"old".to_vec()], 0);
        vm.set_args(&[b"new".to_vec()], 0);
        vm.run(br#"assert(arg[0] == "new")"#)?;
        let mut vm = Lua::new_command();
        let other = vm.alloc();
        vm.set_args(&[b"late".to_vec()], 0);
        assert_ne!(vm.lookup_field(0, b"arg"), Some(Value::Table(other)));
        vm.run(br#"assert(arg[0] == "late")"#)?;
        Ok(())
    }

    #[test]
    fn a_single_sparse_entry_keeps_its_cursor_after_deletion() -> Result<()> {
        for key in [
            Key::Bool(false),
            Key::Int(-5),
            Key::Float(1.5f64.to_bits()),
            Key::literal(b"__newindex"),
            Key::bytes(b"a\0b".to_vec()),
            Key::Table(7),
            Key::Function(8),
        ] {
            let mut t = Table::new();
            assert_eq!(t.sparse_slot(&key), None);
            t.insert(key.clone(), Value::Int(7));
            assert_eq!(t.sparse_slot(&key), Some(0));
            assert_eq!(t.sparse_slot(&Key::Bool(true)), None);
            assert!(t.contains_key(&key));
            if let Key::Bytes(name) = &key {
                let borrowed = name.as_slice().to_vec();
                assert_eq!(t.get_name(&borrowed), Some(Value::Int(7)));
                assert_eq!(t.get_name(b"__index"), None);
            }
            t.remove(&key);
            assert!(!t.contains_key(&key));
            assert_eq!(t.sparse_slot(&key), Some(0));
            assert!(t.next(Some(key.clone()))?.is_none());
            t.insert(key.clone(), Value::Int(9));
            assert_eq!(t.get(&key), Some(Value::Int(9)));
        }
        Ok(())
    }

    #[test]
    fn bootstrap_registry_keeps_dense_roots_and_mutable_aliases() -> Result<()> {
        let mut vm = super::super::Lua::new();
        assert!(vm.tables[vm.registry].unindexed());
        assert_eq!(vm.tables[vm.registry].array.len(), 3);
        vm.run(
            br#"
            local r = debug.getregistry()
            assert(r[1] == false and r[2] == _G and r[3] == coroutine.running())
            assert(r._LOADED == package.loaded and r._PRELOAD == package.preload)
            assert(r._IO_output == io.stdout)
            local search = package.searchers[1]
            assert(type(search) == "function")
            package.searchers[1] = nil
            next(package.searchers, 1)
            package.searchers[1] = search
            r._PRELOAD = nil
            next(r, "_PRELOAD")
            r._PRELOAD = package.preload
            collectgarbage()
            package.preload.test = function() return r[2] end
            assert(require("test") == _G and r._LOADED.test == _G)
        "#,
        )?;
        assert!(!vm.tables[vm.registry].unindexed());
        Ok(())
    }

    #[test]
    fn global_hints_require_an_exact_key_and_survive_deletion() -> Result<()> {
        let mut vm = super::super::Lua::new_command();
        vm.set_arg_bytes([b"lua".as_slice()].into_iter(), 0);
        let globals: &mut Table = &mut vm.tables[0];
        assert!(globals.unindexed());
        assert_eq!(globals.sparse.len(), 34);
        for (i, (key, value)) in globals.sparse.iter().enumerate() {
            let Key::Bytes(name) = key else {
                panic!("non-string global")
            };
            let name = name.as_slice();
            assert_eq!(usize::from(GLOBAL_HINTS[global_bucket(name)]), i);
            assert_eq!(globals.get_name(name).as_ref(), Some(value));
        }
        assert_eq!(global_bucket(b"print"), global_bucket(b"prinx"));
        assert_eq!(globals.get_name(b"prinx"), None);
        let print = Key::literal(b"print");
        let cursor = globals.sparse_slot(&print);
        globals.remove(&print);
        assert_eq!(globals.sparse_slot(&print), cursor);
        assert_eq!(globals.get_name(b"print"), None);
        assert!(globals.next(Some(print.clone()))?.is_some());
        globals.insert(print, Value::Int(7));
        assert_eq!(globals.get_name(b"print"), Some(Value::Int(7)));

        // Fresh non-global tables can have a different insertion order.
        let mut reversed = Table::new();
        reversed.reserve_fields(64);
        for (key, value) in globals.sparse.iter().rev() {
            reversed.sparse.push((key.clone(), value.clone()));
            reversed.live += 1;
        }
        for (key, value) in globals.stored_entries() {
            assert_eq!(reversed.get(&key).as_ref(), Some(value));
        }
        Ok(())
    }

    #[test]
    fn argv_reservation_waits_for_mutation_or_accounting() -> Result<()> {
        for script in [0, 1, 2, 7, usize::MAX, usize::MAX - 1] {
            for count in 1..=12i64 {
                let mut lazy = Table::new();
                let mut scalar = Table::new();
                for i in 0..count {
                    let position = i.wrapping_sub(script as i64);
                    lazy.install_argument(position, Value::Int(i));
                    scalar.insert(Key::Int(position), Value::Int(i));
                }
                for (key, value) in scalar.stored_entries() {
                    assert_eq!(lazy.get(&key).as_ref(), Some(value));
                }
                if script == 1 && count <= 3 {
                    assert!(lazy.index.get().is_none());
                }
                assert_eq!(lazy.storage_bytes(), scalar.storage_bytes());
                assert_eq!(lazy.guest_storage_bytes(), scalar.guest_storage_bytes());
                assert!(lazy.stored_entries().eq(scalar.stored_entries()));
                let first = Key::Int(0i64.wrapping_sub(script as i64));
                lazy.remove(&first);
                scalar.remove(&first);
                let next = lazy.next(Some(first.clone()))?;
                let other = scalar.next(Some(first.clone()))?;
                assert_eq!(next.map(|(_, v)| v), other.map(|(_, v)| v));
                lazy.insert(first.clone(), Value::Bool(false));
                scalar.insert(first, Value::Bool(false));
                assert!(lazy.stored_entries().eq(scalar.stored_entries()));
            }
        }
        Ok(())
    }

    #[test]
    fn deferred_arguments_match_scalar_layout_and_mutation() -> Result<()> {
        for script in [0, 1, 2, 7, usize::MAX, usize::MAX - 1] {
            let mut args = Table::new();
            let mut scalar = Table::new();
            for i in 0..12i64 {
                let position = i.wrapping_sub(script as i64);
                args.install_argument(position, Value::Int(i));
                scalar.insert(Key::Int(position), Value::Int(i));
                assert_eq!(args.storage_bytes(), scalar.storage_bytes());
                assert_eq!(args.guest_storage_bytes(), scalar.guest_storage_bytes());
                assert!(args.stored_entries().eq(scalar.stored_entries()));
                for (key, value) in scalar.stored_entries() {
                    assert_eq!(args.get(&key).as_ref(), Some(value));
                }
            }
        }
        let mut vm = super::super::Lua::new();
        vm.set_arg_bytes([b"lua".as_slice(), b"-", b"hi"].into_iter(), 1);
        let Value::Table(id) = vm.get_literal(0, b"arg") else {
            panic!("missing arguments");
        };
        assert!(vm.tables[id].unindexed());
        vm.run(
            br#"
            assert(arg[-1.0] == "lua" and arg[-0.0] == "-" and arg[1.0] == "hi")
            arg[0] = nil
            next(arg, 0)
            collectgarbage()
            arg[0] = "script"
            arg.extra = 4
            assert(arg[-1] == "lua" and arg[0] == "script" and arg[1] == "hi")
            assert(arg.extra == 4 and #arg == 1)
            "#,
        )?;
        assert!(!vm.tables[id].unindexed());
        Ok(())
    }

    #[test]
    fn bootstrap_reservations_materialize_only_when_observed() -> Result<()> {
        let mut vm = super::super::Lua::new();
        vm.enable_os();
        vm.set_arg_bytes([b"lua".as_slice()].into_iter(), 0);
        let [package, _, loaded] = vm.modules;
        for id in [0, package, loaded, vm.registry] {
            let table = &vm.tables[id];
            assert!(table.index.get().is_none());
            let _ = table.get_name(b"missing");
            assert!(table.index.get().is_none());
            let reserved = HashMap::<Key, usize>::with_capacity(usize::from(table.index_hint));
            assert_eq!(table.index_capacity(), reserved.capacity());
            assert!(table.index.get().unwrap().is_empty());
        }
        vm.run(b"package.loaded.x = 5; x = 9; assert(x + package.loaded.x == 14)")?;
        assert!(!vm.tables[0].unindexed());
        assert!(!vm.tables[loaded].unindexed());
        Ok(())
    }

    #[test]
    fn startup_globals_defer_hashing_until_a_write() -> Result<()> {
        let mut vm = super::super::Lua::new();
        vm.enable_os();
        vm.set_arg_bytes([b"lua".as_slice(), b"-", b"first"].into_iter(), 1);
        assert!(vm.tables[0].unindexed());
        assert!(vm.tables[vm.modules[2]].unindexed());
        vm.run(
            br#"
            assert(_G._G == _G and type(print) == "function")
            assert(arg[-1] == 'lua' and arg[1] == 'first')
            assert(os == package.loaded.os)
            local seen = {}
            for k in pairs(_G) do assert(not seen[k]); seen[k] = true end
            assert(seen.require and seen.arg and seen.string and seen.os)
            arg = nil
            os = false
            collectgarbage()
            "#,
        )?;
        vm.enable_os();
        vm.set_arg_bytes([b"again".as_slice()].into_iter(), 0);
        vm.run(b"assert(arg[0]=='again' and os==package.loaded.os and os.date)")?;
        assert!(!vm.tables[0].unindexed());
        Ok(())
    }

    #[test]
    fn denied_list_growth_preserves_capacity_and_sparse_keys() -> Result<()> {
        let mut table = Table::new();
        table.reserve(1, 2)?;
        table.insert(Key::Int(1), Value::Int(71));
        table.insert(Key::Int(3), Value::Int(73));
        let before = table.guest_storage_bytes();
        let denied = table.prepare_with(Growth::List(3), |size, slots| {
            assert_eq!((size, slots), (3, 2));
            Err("denied".into())
        });
        assert_eq!(denied, Err("denied".into()));
        assert_eq!(table.guest_storage_bytes(), before);
        assert_eq!(table.get(&Key::Int(1)), Some(Value::Int(71)));
        assert_eq!(table.get(&Key::Int(3)), Some(Value::Int(73)));
        table.prepare_with(Growth::List(3), |_, _| Ok(()))?;
        table.prepare_with(Growth::List(3), |_, _| panic!("already reserved"))?;
        assert_eq!(table.get(&Key::Int(3)), Some(Value::Int(73)));
        assert_eq!(table.len(), 2);
        Ok(())
    }

    #[test]
    fn retain_preserves_borrowed_cursors_across_multiple_deletions() -> Result<()> {
        let names: [&[u8]; 6] = [b"", b"a", b"a\0", b"a\xff", b"a\x01", b"\xff"];
        for indexed in [false, true] {
            for mask in 0u16..256 {
                let mut t = Table::new();
                t.reserve_fields(names.len());
                for (i, name) in names.iter().enumerate() {
                    t.install_field(name, Value::Int(i as i64 + 2));
                }
                t.prepare_with(Growth::List(2), |_, _| Ok(()))?;
                t.insert(Key::Int(1), Value::Int(0));
                t.insert(Key::Int(2), Value::Int(1));
                if indexed {
                    t.ensure_index();
                }
                t.remove(&Key::literal(names[2]));
                let keep = |i: usize| i != 4 && mask & (1 << i) != 0;
                for pass in 0..2 {
                    let mut visited = 0;
                    t.retain(|_, value| {
                        let Value::Int(i) = *value else {
                            panic!("unexpected value")
                        };
                        visited += 1;
                        keep(i as usize)
                    });
                    let live = (0..8).filter(|&i| keep(i)).count();
                    assert_eq!(visited, if pass == 0 { 7 } else { live });
                    assert_eq!(t.len(), live);
                    assert_eq!(t.holes, (2..8).filter(|&i| !keep(i)).count());
                    assert_eq!(t.unindexed(), !indexed);
                    for i in 0..2 {
                        assert_eq!(
                            t.get(&Key::Int(i as i64 + 1)),
                            keep(i).then_some(Value::Int(i as i64))
                        );
                    }
                    for (i, name) in names.iter().enumerate() {
                        let dynamic = name.to_vec();
                        assert_eq!(
                            t.get_name(&dynamic),
                            keep(i + 2).then_some(Value::Int(i as i64 + 2))
                        );
                        let next = t.next(Some(Key::bytes(dynamic)))?.map(|(_, v)| v);
                        assert_eq!(
                            next,
                            (i + 3..8).find(|&j| keep(j)).map(|j| Value::Int(j as i64))
                        );
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn mixed_keys_survive_padding_and_migration() -> Result<()> {
        let mut table = Table::new();
        table.reserve_fields(16);
        table.install_field(b"3", Value::Int(100));
        let keys = [
            Value::Float(3.0),
            Value::Float(-0.0),
            Value::Float(f64::INFINITY),
            Value::Float(f64::NEG_INFINITY),
            Value::Float(3.5),
            Value::Bool(true),
            Value::Table(3),
            Value::Userdata(3),
            Value::Function(3),
            Value::Thread(3),
            Value::UpvalueId(3),
            Value::Native("print"),
        ]
        .map(|v| Key::new(v).unwrap());
        for (i, key) in keys.iter().enumerate() {
            assert!(table.get(key).is_none());
            table.insert(key.clone(), Value::Int(i as i64));
        }
        assert!(table.array.is_empty());
        table.prepare_with(Growth::List(8), |_, _| Ok(()))?;
        table.insert(Key::Int(5), Value::Int(55));
        assert_eq!(table.array[2], Value::Int(0));
        assert_eq!(table.holes, 1);
        for capacity in [2, 12, 0, 3] {
            table.migrate(capacity, 32, Table::reserve)?;
            assert_eq!(table.holes, 0);
            assert_eq!(table.len(), keys.len() + 2);
            assert_eq!(table.get(&Key::literal(b"3")), Some(Value::Int(100)));
            assert_eq!(table.get(&Key::Int(5)), Some(Value::Int(55)));
            assert_eq!(table.get(&Key::Int(0)), Some(Value::Int(1)));
            for (i, key) in keys.iter().enumerate() {
                assert_eq!(table.get(key), Some(Value::Int(i as i64)));
            }
            for _ in 0..2 {
                table.remove(&Key::Int(3));
                assert!(table.get(&keys[0]).is_none());
                assert_eq!(table.holes, usize::from(capacity < 3));
                assert_eq!(table.len(), keys.len() + 1);
            }
            table.insert(keys[0].clone(), Value::Int(0));
            assert_eq!(table.holes, 0);
            assert_eq!(table.len(), keys.len() + 2);
        }
        Ok(())
    }

    #[test]
    fn denied_deferred_rehash_keeps_deleted_cursor_until_retry() -> Result<()> {
        let mut table = Table::new();
        let names = ["a", "b", "c", "d", "e", "f", "g", "h"];
        table.reserve_fields(names.len());
        for (i, name) in names.iter().enumerate() {
            table.install_field(name.as_bytes(), Value::Int(i as i64));
        }
        let cursor = Key::bytes(b"b".to_vec());
        let new = Key::bytes(b"fresh".to_vec());
        table.remove(&cursor);
        assert!(table.unindexed());
        let storage = (table.guest_storage_bytes(), table.storage_bytes());
        let next = table.next(Some(cursor.clone()))?.unwrap();
        let denied = table.prepare_with(Growth::Insert(&new), |array, hash| {
            assert_eq!(array, 0);
            assert!(hash >= names.len());
            Err("denied".into())
        });
        assert_eq!(denied, Err("denied".into()));
        assert_eq!(
            storage,
            (table.guest_storage_bytes(), table.storage_bytes())
        );
        assert_eq!(table.index.get().unwrap().len(), names.len());
        assert_eq!(table.len(), names.len() - 1);
        assert!(table.next(Some(cursor.clone()))?.unwrap() == next);
        assert_eq!(next.1, Value::Int(2));
        assert!(table.get(&new).is_none());
        table.prepare_insert(&new)?;
        table.insert(new.clone(), Value::Int(90));
        assert_eq!(table.len(), names.len());
        assert_eq!(table.get(&new), Some(Value::Int(90)));
        assert!(!table.index.get().unwrap().contains_key(&cursor));
        assert_eq!(table.holes, 0);
        Ok(())
    }

    #[test]
    fn deferred_sparse_index_compacts_only_for_fresh_keys() -> Result<()> {
        let fields = [
            "a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o", "p", "q",
            "r", "s", "t", "u", "v", "w", "x", "y", "z", "aa", "ab", "ac", "ad", "ae", "af", "ag",
            "ah", "ai", "aj",
        ];
        let mut table = Table::new();
        table.reserve_fields(fields.len());
        for (i, field) in fields.iter().enumerate() {
            table.install_field(field.as_bytes(), Value::Int(i as i64));
        }
        for field in &fields[..20] {
            table.remove(&Key::bytes(field.as_bytes().to_vec()));
        }
        assert!(table.unindexed());
        let first = Key::literal(b"a");
        assert_eq!(table.next(Some(first.clone()))?.unwrap().1, Value::Int(20));
        table.insert(first.clone(), Value::Int(100));
        assert!(table.next(None)?.unwrap().0 == first);
        assert_eq!(table.holes, 19);
        assert_eq!(table.index.get().unwrap().len(), fields.len());
        table.insert(Key::literal(b"new"), Value::Int(200));
        assert_eq!(table.holes, 0);
        assert_eq!(table.index.get().unwrap().len(), 18);
        assert!(table.next(Some(Key::literal(b"b"))).is_err());
        let expected = std::iter::once(100)
            .chain(20..36)
            .chain([200])
            .map(Value::Int);
        assert!(table.stored_entries().map(|(_, v)| v.clone()).eq(expected));
        for (key, value) in table.stored_entries() {
            assert_eq!(table.get(&key).as_ref(), Some(value));
        }
        Ok(())
    }

    #[test]
    fn deferred_native_index_preserves_deletions_revival_and_growth() -> Result<()> {
        let fields = ["m.a", "m.b", "m.c", "m.d"];
        let mut lazy = Table::new();
        let mut normal = Table::new();
        for table in [&mut lazy, &mut normal] {
            table.reserve_fields(fields.len());
        }
        lazy.install_natives(2, &fields);
        for field in fields {
            normal.insert(Key::literal(&field.as_bytes()[2..]), Value::Native(field));
        }
        let key = Key::bytes(b"b".to_vec());
        assert!(lazy.unindexed());
        assert_eq!(lazy.get(&key), normal.get(&key));
        for absent in [b"".as_slice(), b"ba", b"b\0", b"\xff"] {
            assert!(lazy.get(&Key::bytes(absent.to_vec())).is_none());
        }
        for table in [&mut lazy, &mut normal] {
            table.prepare_with(Growth::List(8), |_, _| Ok(()))?;
            table.insert(Key::Int(7), Value::Int(42));
        }
        assert!(lazy.unindexed());
        assert_eq!(lazy.get(&Key::Int(7)), Some(Value::Int(42)));
        for table in [&mut lazy, &mut normal] {
            table.remove(&key);
            table.retain(|k, _| *k != Key::literal(b"c"));
        }
        assert!(lazy.get(&key).is_none());
        let next = lazy.next(Some(key.clone()))?;
        assert_eq!(next.unwrap().1, Value::Native("m.d"));
        for k in [key, Key::Int(1), Key::literal(b"new"), Key::literal(b"c")] {
            assert_eq!(lazy.growth_bytes(&k), normal.growth_bytes(&k));
            for table in [&mut lazy, &mut normal] {
                table.prepare_insert(&k)?;
                table.insert(k.clone(), Value::Int(9));
            }
            assert!(lazy.stored_entries().eq(normal.stored_entries()));
            assert_eq!(lazy.storage_bytes(), normal.storage_bytes());
            assert_eq!(lazy.guest_storage_bytes(), normal.guest_storage_bytes());
        }
        Ok(())
    }

    #[test]
    fn sparse_cursor_precedes_spare_array_capacity() -> Result<()> {
        let mut table = Table::new();
        table.reserve(0, 4)?;
        for i in [2, 7, 8, 9, 1] {
            table.insert(Key::Int(i), Value::Int(i));
        }
        assert_eq!(table.array.len(), 1);
        assert!(table.array.capacity() > 1);
        assert_eq!(table.next(Some(Key::Int(1)))?.unwrap().1, Value::Int(2));
        assert_eq!(table.next(Some(Key::Int(2)))?.unwrap().1, Value::Int(7));
        table.remove(&Key::Int(2));
        assert_eq!(table.next(Some(Key::Int(2)))?.unwrap().1, Value::Int(7));
        assert_eq!(table.next(Some(Key::Int(3)))?.unwrap().1, Value::Int(7));
        Ok(())
    }

    #[test]
    fn dense_keys_are_implicit_across_holes_and_rehashes() -> Result<()> {
        let mut t = Table::new();
        t.reserve(1024, 0)?;
        for i in 1..=1024 {
            t.store_integer(i, i)?;
        }
        assert_eq!(t.storage_bytes(), t.array.capacity() * size_of::<Value>());
        assert_eq!(t.growth_bytes(&Key::Int(1025)), t.storage_bytes());
        t.retain(|key, _| matches!(key,Key::Int(i) if i%2==0));
        for i in [1027, 1025, 1026, 0, -1, i64::MAX] {
            let key = Key::Int(i);
            t.prepare_insert(&key)?;
            t.insert(key, Value::Int(i));
        }
        assert_eq!(t.len(), 518);
        for (key, value) in t.stored_entries() {
            assert_eq!(key.value(), *value);
            assert_eq!(t.get(&key).as_ref(), Some(value));
        }
        assert_eq!(t.next(Some(Key::Int(2)))?.unwrap().0.value(), Value::Int(4));
        Ok(())
    }

    #[test]
    fn identity_runs_match_scalar_growth_and_iteration() -> Result<()> {
        let mut scalar = Table::new();
        let mut batched = Table::new();
        for (start, count) in [
            (1_i64, 1024),
            (1025, 5),
            (1035, 1),
            (1028, 2050),
            (-3, 12),
            (i64::MAX - 1, 4),
        ] {
            for offset in 0..count {
                let key = start.wrapping_add(offset as i64);
                scalar.store_integer(key, key)?;
            }
            batched.store_identity_run(start, count)?;
            assert_eq!(scalar.len(), batched.len());
            assert_eq!(scalar.storage_bytes(), batched.storage_bytes());
            assert!(
                scalar
                    .integer_range(i64::MIN, i64::MAX)
                    .eq(batched.integer_range(i64::MIN, i64::MAX))
            );
        }
        Ok(())
    }

    #[test]
    fn ranges_respect_hash_reservations_and_survive_expansion() -> Result<()> {
        for (array, hash) in [(0, 4), (1, 4), (9, 32), (0, 0), (8, 0)] {
            let mut scalar = Table::new();
            let mut compact = Table::new();
            for table in [&mut scalar, &mut compact] {
                table.reserve(array, hash)?;
            }
            for key in 1..=129 {
                scalar.store_integer(key, key)?;
            }
            compact.store_identity_run(1, 128)?;
            compact.store_integer(129, 129)?;
            assert_eq!(compact.is_range(), hash == 0);
            assert_eq!(compact.storage_bytes(), scalar.storage_bytes());
            for i in -1..=130 {
                assert_eq!(compact.query(i), scalar.query(i));
                assert_eq!(compact.get(&Key::Int(i)), scalar.get(&Key::Int(i)));
                let before = (i != 0).then_some(Key::Int(i));
                assert!(compact.next(before.clone()) == scalar.next(before));
            }
            for table in [&mut scalar, &mut compact] {
                table.remove(&Key::Int(23));
                table.insert(Key::Int(29), Value::Bool(false));
                table.insert(Key::Int(-3), Value::Int(32));
            }
            assert!(scalar.stored_entries().eq(compact.stored_entries()));
        }
        Ok(())
    }

    // Exhaust all four-operation histories over three integer positions
    // and a binary string key. Start from the compact representation and
    // compare every prefix, including after a failed reservation.
    // The collector traces what stored_entries yields: every entry once,
    // except the integers a range holds implicitly.
    fn stored_entries_yield_each_once(table: &Table, model: &BTreeMap<Key, Value>) {
        let implicit = if table.is_range() { table.live } else { 0 };
        let mut expected = model.clone();
        expected.retain(|k, _| !matches!(k, Key::Int(i) if (1..=implicit as i64).contains(i)));
        let mut yielded = BTreeMap::new();
        for (key, value) in table.stored_entries() {
            assert!(yielded.insert(key, value.clone()).is_none());
        }
        assert!(yielded == expected);
    }

    #[test]
    fn bounded_table_migrations_preserve_each_prefix() -> Result<()> {
        let keys = [
            Key::Int(1),
            Key::Int(3),
            Key::Int(9),
            Key::bytes(vec![0, 255]),
        ];
        for mut trace in 0..8usize.pow(4) {
            let mut table = Table::new();
            table.store_identity_run(1, 2)?;
            let mut model =
                BTreeMap::from([(Key::Int(1), Value::Int(1)), (Key::Int(2), Value::Int(2))]);
            for step in 0..4 {
                let key = keys[trace % 4].clone();
                if trace & 4 == 0 {
                    table.remove(&key);
                    model.remove(&key);
                } else {
                    let value = Value::Int(30 + step);
                    table.prepare_insert(&key)?;
                    let reserved = table.storage_bytes();
                    table.insert(key.clone(), value.clone());
                    assert_eq!(table.storage_bytes(), reserved);
                    model.insert(key, value);
                }
                trace /= 8;
                stored_entries_yield_each_once(&table, &model);
                let storage = table.storage_bytes();
                let before = table
                    .stored_entries()
                    .map(|(k, v)| (k, v.clone()))
                    .collect::<Vec<_>>();
                let result = table.migrate(4, 8, |target, slots, _| {
                    // Fail after reserving the new array, before the hash.
                    target.reserve(slots, 0)?;
                    Err("injected reservation failure".into())
                });
                assert_eq!(result.unwrap_err(), "injected reservation failure");
                assert_eq!(table.storage_bytes(), storage);
                assert!(
                    table
                        .stored_entries()
                        .eq(before.iter().map(|(k, v)| (k.clone(), v)))
                );
                table.migrate(4, 8, Table::reserve)?;
                stored_entries_yield_each_once(&table, &model);
                assert_eq!(table.len(), model.len());
                for key in &keys {
                    assert_eq!(table.get(key).as_ref(), model.get(key));
                }
                let mut remaining = model.clone();
                let mut after = None;
                while let Some((key, value)) = table.next(after)? {
                    assert_eq!(remaining.remove(&key), Some(value));
                    after = Some(key);
                }
                assert!(remaining.is_empty());
            }
        }
        Ok(())
    }

    #[test]
    fn mixed_updates_match_ordered_model() -> Result<()> {
        let mut table = Table::new();
        let mut model = BTreeMap::new();
        let mut state = 0x5a17u32;
        for i in 0..10_000 {
            state = state.wrapping_mul(1664525).wrapping_add(1013904223);
            let k = Key::Int(i64::from(state >> 24) - 64);
            if state & 4 == 0 {
                table.remove(&k);
                model.remove(&k);
            } else {
                table.insert(k.clone(), Value::Int(i));
                model.insert(k.clone(), Value::Int(i));
            }
            assert_eq!(table.len(), model.len());
            assert_eq!(table.get(&k).as_ref(), model.get(&k));
        }
        let mut previous = None;
        while let Some((key, value)) = table.next(previous)? {
            assert_eq!(model.remove(&key), Some(value));
            table.remove(&key);
            previous = Some(key);
        }
        assert!(model.is_empty());
        assert_eq!(table.len(), 0);
        Ok(())
    }

    #[test]
    fn contiguous_length_requires_a_full_prefix_and_no_positive_sparse_keys() -> Result<()> {
        let mut table = Table::new();
        assert_eq!(table.contiguous_len(), Some(0));
        table.reserve(8, 0)?;
        table.store_identity_run(1, 8)?;
        assert_eq!(table.contiguous_len(), Some(8));
        table.remove(&Key::Int(3));
        assert_eq!(table.contiguous_len(), None);
        table.insert(Key::Int(3), Value::Bool(false));
        assert_eq!(table.contiguous_len(), Some(8));
        table.insert(Key::Int(20), Value::Int(99));
        assert_eq!(table.contiguous_len(), None);

        let mut args = Table::new();
        args.install_argument(-1, Value::Int(1));
        args.install_argument(0, Value::Int(2));
        assert_eq!(args.contiguous_len(), Some(0));
        args.install_argument(1, Value::Int(3));
        assert_eq!(args.contiguous_len(), None);
        let mut module = Table::new();
        module.reserve_fields(3);
        module.install_natives(0, &["a", "b", "c"]);
        module.install_array([Value::Int(5), Value::Int(6)]);
        module.remove(&Key::literal(b"b"));
        assert_eq!(module.contiguous_len(), Some(2));
        module.remove(&Key::Int(1));
        assert_eq!(module.contiguous_len(), None);
        Ok(())
    }

    #[test]
    fn hash_border_stays_above_the_array_and_ends_at_a_hole() {
        for size in [0, 1, 2, 3, 8, 31, 32, u32::MAX] {
            let start = i64::from(size) + 1;
            for seed in [0, 1, 2, 7, 42, 0x5555_5555, u32::MAX] {
                for bits in (1..4096u32).step_by(2) {
                    let present = |i: i64| i - start < 12 && bits & (1 << (i - start)) != 0;
                    let n = hash_border(size, seed, present);
                    assert!(n >= start && present(n) && !present(n + 1));
                }
                assert_eq!(hash_border(size, seed, |_| true), i64::MAX);
                assert_eq!(hash_border(size, seed, |i| i != i64::MAX), i64::MAX - 1);
            }
        }
    }

    #[test]
    fn every_sparse_border_ends_at_a_hole() -> Result<()> {
        super::super::Lua::new().run(
            br#"
            for bits=0,255 do
                local t=table.create(8,2)
                for i=1,8 do if bits & (1 << (i-1)) ~= 0 then t[i]=true end end
                assert((#t==0 or t[#t]) and not t[#t+1])
            end
            assert(not pcall(next, {10,20},3))
        "#,
        )?;
        Ok(())
    }
    #[test]
    fn physical_capacity_and_slot_access_match_actual_storage() -> Result<()> {
        let mut vm = super::super::Lua::new();
        vm.enable_test_api()?;
        let source = br#"
            local t={10,20,30,x=40,y=50,z=60}
            local n,h=T.querytab(t)
            assert(n==3 and h==4)
            local k,v,link=T.querytab(t,2)
            assert(k==2 and v==30 and link==nil)
            local slots={}
            for i=n,n+h-1 do
                k,v,link=T.querytab(t,i)
                assert(link==0)
                if k~=nil then slots[k]=v end
            end
            assert(slots.x==40 and slots.y==50 and slots.z==60)
            local reverse={}
            for i=1024,1,-1 do reverse[i]=i end
            local a,b=T.querytab(reverse)
            assert(a==1024 and b==0)
            for i=3,1024 do reverse[i]=nil end
            reverse[1025]=12
            a,b=T.querytab(reverse)
            assert(a==2 and b==1)
            assert(reverse[1]==1 and reverse[2]==2 and reverse[1025]==12)
            local function fill(...) return {1,2,...} end
            assert(T.querytab(fill(3,4,5))==5)
        "#;
        vm.run(source)?;
        let p = crate::codegen::compile_chunk(source, b"=querytab")?;
        vm.run_bytecode(&crate::chunk::dump(&p, false)?)?;
        Ok(())
    }

    #[test]
    fn rehash_keeps_values_and_next_consistent() -> Result<()> {
        let mut t = Table::new();
        let mut model = BTreeMap::new();
        let mut x = 813u32;
        for n in 1..=6000 {
            x = x.wrapping_mul(1664525).wrapping_add(1013904223);
            let key = if n % 25 == 0 {
                Key::Int(i64::MAX)
            } else {
                Key::Int(i64::from(x >> 22) - 128)
            };
            if x & 128 != 0 {
                t.remove(&key);
                model.remove(&key);
            } else {
                t.prepare_insert(&key)?;
                t.insert(key.clone(), Value::Int(n));
                model.insert(key, Value::Int(n));
            }
            assert_eq!(t.len(), model.len());
            if n % 101 == 0 {
                let mut visited = BTreeMap::new();
                let mut key = None;
                while let Some((k, v)) = t.next(key)? {
                    assert_eq!(t.get(&k).as_ref(), Some(&v));
                    assert!(visited.insert(k.clone(), v).is_none());
                    key = Some(k);
                }
                assert!(visited == model);
            }
        }
        Ok(())
    }
}
