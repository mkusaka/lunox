//! Positive consecutive integers have direct slots. Other keys use a hash
//! index and an iteration vector. Deleted keys are retained until insertion,
//! so clearing the current field during next/pairs remains well-defined.
use super::{HashMap, Key, Result, Value};

type Entry = (Key, Value);

#[derive(Default)]
pub(super) struct Table {
    array: Vec<Entry>,
    sparse: Vec<Entry>,
    index: HashMap<Key, usize>,
    holes: usize,
    live: usize,
}

impl Table {
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn reserve(&mut self, array: usize, hash: usize) -> Result<()> {
        if array.saturating_add(hash) > 1 << 24 {
            return Err("table overflow".into());
        }
        self.array
            .try_reserve_exact(array)
            .map_err(|_| "table overflow")?;
        self.sparse
            .try_reserve_exact(hash)
            .map_err(|_| "table overflow")?;
        self.index.try_reserve(hash).map_err(|_| "table overflow")?;
        Ok(())
    }

    pub(super) fn storage_bytes(&self) -> usize {
        (self.array.capacity() + self.sparse.capacity()) * size_of::<Entry>()
            + self.index.capacity() * size_of::<(Key, usize)>()
    }

    pub(super) fn clear(&mut self) {
        *self = Self::new();
    }
    pub(super) fn len(&self) -> usize {
        self.live
    }

    fn offset(key: &Key) -> Option<usize> {
        let Key::Int(n) = key else { return None };
        usize::try_from(*n).ok()?.checked_sub(1)
    }

    pub(super) fn contains_key(&self, key: &Key) -> bool {
        self.get(key).is_some()
    }

    pub(super) fn get(&self, key: &Key) -> Option<&Value> {
        let entry = Self::offset(key)
            .and_then(|i| self.array.get(i))
            .or_else(|| self.index.get(key).map(|&i| &self.sparse[i]))?;
        (entry.1 != Value::Nil).then_some(&entry.1)
    }

    pub(super) fn growth_bytes(&self, key: &Key) -> usize {
        if let Some(i) = Self::offset(key)
            && i <= self.array.len()
        {
            if i < self.array.capacity() {
                return 0;
            }
            return self.array.capacity().max(4) * size_of::<Entry>();
        }
        if self.index.contains_key(key) {
            return 0;
        }
        let index = if self.index.len() == self.index.capacity() {
            self.index.capacity().max(3) * size_of::<(Key, usize)>()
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

    pub(super) fn insert(&mut self, key: Key, value: Value) {
        if value == Value::Nil {
            self.remove(&key);
            return;
        }
        if let Some(i) = Self::offset(&key) {
            if let Some((_, slot)) = self.array.get_mut(i) {
                self.live += usize::from(*slot == Value::Nil);
                *slot = value;
                return;
            }
            if i == self.array.len() {
                // An out-of-order index may have been stored in the sparse part.
                self.remove(&key);
                self.array.push((key, value));
                self.live += 1;
                return;
            }
        }
        if let Some(&i) = self.index.get(&key) {
            if self.sparse[i].1 == Value::Nil {
                self.live += 1;
                self.holes -= 1;
            }
            self.sparse[i].1 = value;
            return;
        }
        if self.holes > 16 && self.holes >= self.sparse.len() / 2 {
            self.index.clear();
            self.sparse.retain(|(_, v)| *v != Value::Nil);
            self.index.extend(
                self.sparse
                    .iter()
                    .enumerate()
                    .map(|(i, (k, _))| (k.clone(), i)),
            );
            self.holes = 0;
        }
        self.index.insert(key.clone(), self.sparse.len());
        self.sparse.push((key, value));
        self.live += 1;
    }

    pub(super) fn remove(&mut self, key: &Key) {
        let slot = if let Some((_, slot)) = Self::offset(key).and_then(|i| self.array.get_mut(i)) {
            slot
        } else if let Some(&i) = self.index.get(key) {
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
        let array_len = self.array.len();
        for (i, (key, value)) in self.array.iter_mut().chain(&mut self.sparse).enumerate() {
            if *value != Value::Nil && !keep(key, value) {
                self.holes += usize::from(i >= array_len);
                self.live -= 1;
                *value = Value::Nil;
            }
        }
    }

    pub(super) fn entries(&self) -> impl Iterator<Item = (&Key, &Value)> {
        self.array
            .iter()
            .chain(&self.sparse)
            .filter(|(_, v)| *v != Value::Nil)
            .map(|(k, v)| (k, v))
    }

    pub(super) fn range(
        &self,
        range: std::ops::RangeInclusive<Key>,
    ) -> impl Iterator<Item = (&Key, &Value)> {
        self.entries().filter(move |(k, _)| range.contains(k))
    }

    pub(super) fn next(&self, key: Option<Key>) -> Result<Option<&Entry>> {
        let (array, sparse) = match key {
            None => (0, 0),
            Some(k) => {
                if let Some(i) = Self::offset(&k).filter(|&i| i < self.array.len()) {
                    (i + 1, 0)
                } else {
                    (
                        self.array.len(),
                        self.index.get(&k).ok_or("invalid key to next")? + 1,
                    )
                }
            }
        };
        Ok(self.array[array..]
            .iter()
            .chain(&self.sparse[sparse..])
            .find(|(_, v)| *v != Value::Nil))
    }
}

impl Extend<Entry> for Table {
    fn extend<I: IntoIterator<Item = Entry>>(&mut self, it: I) {
        for (k, v) in it {
            self.insert(k, v);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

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
            assert_eq!(table.get(&k), model.get(&k));
        }
        let mut previous = None;
        while let Some((key, value)) = table.next(previous)? {
            let key = key.clone();
            assert_eq!(model.remove(&key).as_ref(), Some(value));
            table.remove(&key);
            previous = Some(key);
        }
        assert!(model.is_empty());
        assert_eq!(table.len(), 0);
        Ok(())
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
}
