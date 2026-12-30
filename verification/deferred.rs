//! Bootstrap sparse keys before and after building the hash index.
//! A deleted value retains its literal key until the next insertion.
use vstd::prelude::*;

verus! {
    spec fn candidate(field: Seq<u8>, target: Seq<u8>) -> bool {
        field.len() == target.len() && (field.len() == 0 || field[0] == target[0])
    }

    fn field_candidate(field: &[u8], target: &[u8]) -> (possible: bool)
        ensures
            possible == candidate(field@, target@),
            field@ == target@ ==> possible,
    {
        // START RUST
        field.len() == target.len() && field.first() == target.first()
        // END RUST
    }

    type Fields = Seq<Seq<u8>>;
    type Index = Map<Seq<u8>, int>;

    spec fn unique(fields: Fields) -> bool {
        forall|i: int, j: int| 0 <= i < j < fields.len() ==>
            #[trigger] fields[i] != #[trigger] fields[j]
    }

    // Iterator::position keeps the earliest match, whereas inserting
    // enumerated keys into a map would retain the last duplicate.
    spec fn scan(fields: Fields, name: Seq<u8>) -> Option<int>
        decreases fields.len(),
    {
        if fields.len() == 0 {
            None
        } else {
            let earlier = scan(fields.drop_last(), name);
            if earlier.is_none() && candidate(fields.last(), name) && fields.last() == name {
                Some(fields.len() - 1)
            } else {
                earlier
            }
        }
    }

    spec fn build(fields: Fields) -> Index
        decreases fields.len(),
    {
        if fields.len() == 0 {
            Map::empty()
        } else {
            build(fields.drop_last()).insert(fields.last(), fields.len() - 1)
        }
    }

    spec fn find(index: Index, name: Seq<u8>) -> Option<int> {
        if index.contains_key(name) { Some(index[name]) } else { None }
    }

    proof fn index_refines_scan(fields: Fields, name: Seq<u8>)
        requires unique(fields),
        ensures
            find(build(fields), name) == scan(fields, name),
            match scan(fields, name) {
                Some(i) => 0 <= i < fields.len() && fields[i] == name,
                None => forall|j: int| 0 <= j < fields.len() ==> fields[j] != name,
            },
        decreases fields.len(),
    {
        if fields.len() > 0 {
            let prev = fields.drop_last();
            assert forall|i: int, j: int| 0 <= i < j < prev.len() implies
                #[trigger] prev[i] != #[trigger] prev[j] by {
                assert(fields[i] != fields[j]);
            }
            index_refines_scan(prev, name);
            if let Some(i) = scan(prev, name) {
                assert(fields[i] == name);
                assert(fields[i] != fields[fields.len()-1]);
            } else if fields.last() == name {
                assert(candidate(fields.last(), name));
            } else {
                assert forall|j: int| 0 <= j < fields.len() implies fields[j] != name by {
                    if j < prev.len() { assert(prev[j] != name); }
                }
            }
        }
    }

    // One static installation step extends both views with exactly the
    // same slot. No duplicate field may be passed to a bulk installer.
    proof fn install(fields: Fields, key: Seq<u8>, query: Seq<u8>)
        requires
            unique(fields),
            !build(fields).contains_key(key),
        ensures
            unique(fields.push(key)),
            scan(fields.push(key), query) ==
                (if query == key { Some(fields.len() as int) } else { scan(fields, query) }),
    {
        let added = fields.push(key);
        assert(added.drop_last() =~= fields);
        index_refines_scan(fields, key);
        assert forall|i:int, j:int| 0 <= i < j < added.len() implies
            #[trigger] added[i] != #[trigger] added[j] by {
            if j < fields.len() {
                assert(fields[i] != fields[j]);
            } else {
                assert(fields[i] != key);
            }
        }
        index_refines_scan(fields, query);
        index_refines_scan(added, query);
    }

    // A tombstone is a valid cursor even though get returns no value.
    // Values are opaque identities, with None denoting a removed value.
    spec fn read(values: Seq<Option<int>>, slot: Option<int>) -> Option<int> {
        match slot {
            None => None,
            Some(i) => values[i],
        }
    }

    proof fn remove_and_resume(fields: Fields, values: Seq<Option<int>>, key: Seq<u8>, query: Seq<u8>)
        requires
            unique(fields),
            values.len() == fields.len(),
            build(fields).contains_key(key),
        ensures
            scan(fields, key) == Some(build(fields)[key]),
            0 <= build(fields)[key] < values.len(),
            read(values.update(build(fields)[key], None), scan(fields, query)) ==
                (if query == key { None } else { read(values, find(build(fields), query)) }),
    {
        index_refines_scan(fields, key);
        index_refines_scan(fields, query);
        if let Some(i) = scan(fields, query) {
            if i == build(fields)[key] {
                assert(fields[i] == query);
                assert(fields[build(fields)[key]] == key);
            }
        }
    }

    // Rebuild a sparse byte-key index after retain removes tombstones.
    // No byte key is routed to the integer array during migration.
    type Values = Seq<Option<int>>;

    spec fn compact(keys: Fields, values: Values) -> (Fields, Values)
        decreases keys.len(),
    {
        if keys.len() == 0 {
            (Seq::empty(),Seq::empty())
        } else {
            let old = compact(keys.drop_last(), values.drop_last());
            if values.last().is_none() { old }
            else { (old.0.push(keys.last()), old.1.push(values.last())) }
        }
    }

    spec fn value(keys: Fields, values: Values, key: Seq<u8>) -> Option<int> {
        read(values, find(build(keys), key))
    }

    proof fn prefix(keys: Fields)
        requires unique(keys), keys.len()>0,
        ensures
            unique(keys.drop_last()),
            !build(keys.drop_last()).contains_key(keys.last()),
    {
        let old = keys.drop_last();
        assert forall|i:int, j:int| 0 <= i < j < old.len() implies
            #[trigger] old[i] != #[trigger] old[j] by {
            assert(keys[i] != keys[j]);
        }
        index_refines_scan(old, keys.last());
        if let Some(i) = scan(old, keys.last()) {
            assert(keys[i] == keys.last());
            assert(keys[i] != keys[keys.len()-1]);
        }
    }

    proof fn appended_value(keys: Fields, values: Values, key: Seq<u8>, item:Option<int>, query:Seq<u8>)
        requires
            keys.len()==values.len(), unique(keys),
            !build(keys).contains_key(key),
        ensures
            value(keys.push(key),values.push(item),query) ==
                (if query==key { item } else { value(keys,values,query) }),
    {
        install(keys,key,query);
        index_refines_scan(keys,query);
        index_refines_scan(keys.push(key),query);
    }

    proof fn rehash(keys: Fields, values: Values, query: Seq<u8>)
        requires
            keys.len()==values.len(), unique(keys),
        ensures
            unique(compact(keys,values).0),
            compact(keys,values).0.len()==compact(keys,values).1.len(),
            compact(keys,values).0.len()<=keys.len(),
            value(compact(keys,values).0,compact(keys,values).1,query)==value(keys,values,query),
            build(compact(keys,values).0).contains_key(query) == value(keys,values,query).is_some(),
        decreases keys.len(),
    {
        if keys.len()>0 {
            let k = keys.last();
            let v = values.last();
            let names = keys.drop_last();
            let slots = values.drop_last();
            assert(names.push(k) =~= keys);
            assert(slots.push(v) =~= values);
            prefix(keys);
            rehash(names,slots,query);
            rehash(names,slots,k);
            let prev = compact(names,slots);
            appended_value(names,slots,k,v,query);
            if v.is_some() {
                install(prev.0,k,query);
                appended_value(prev.0,prev.1,k,v,query);
                assert(prev.0.push(k).drop_last() =~= prev.0);
            }
        }
    }

    spec fn needs_compaction(holes:nat, len:nat) -> bool {
        holes > 16 && holes >= len / 2
    }

    fn compact_sparse(holes: usize, len: usize) -> (yes: bool)
        ensures yes == needs_compaction(holes as nat, len as nat),
    {
        // START RUST
        holes > 16 && holes >= len / 2
        // END RUST
    }

    spec fn put(keys:Fields, values:Values, holes:nat, key:Seq<u8>, v:int) -> (Fields, Values) {
        if build(keys).contains_key(key) {
            (keys, values.update(build(keys)[key], Some(v)))
        } else {
            let old = if needs_compaction(holes,keys.len()) {
                compact(keys,values)
            } else { (keys,values) };
            (old.0.push(key),old.1.push(Some(v)))
        }
    }

    // The source checker compares this transition against Table::insert
    // in addition to checking the executable threshold function above.
    // BEGIN SPARSE INSERT
    // self.ensure_index();
    // // Compact only for a new key. Reviving a deleted slot must
    // // preserve its old iteration position. Outside this cold path
    // // a single probe both finds and inserts the index entry.
    // if compact_sparse(self.holes, self.sparse.len()) && !self.index.contains_key(&key) {
    //     self.index.clear();
    //     self.sparse.retain(|(_, v)| *v != Value::Nil);
    //     self.index.extend(
    //         self.sparse
    //             .iter()
    //             .enumerate()
    //             .map(|(i, (k, _))| (k.clone(), i)),
    //     );
    //     self.holes = 0;
    // }
    // let i = *self.index.entry(key.clone()).or_insert(self.sparse.len());
    // if i == self.sparse.len() {
    //     self.sparse.push((key, value));
    //     self.live += 1;
    // } else {
    //     if self.sparse[i].1 == Value::Nil {
    //         self.live += 1;
    //         self.holes -= 1;
    //     }
    //     self.sparse[i].1 = value;
    // }
    // END SPARSE INSERT

    // Table::insert may compact only for a previously absent key.
    // The hole hint need not be exact for these semantic properties.
    proof fn insertion(keys:Fields, values:Values, holes:nat, key:Seq<u8>, v:int, query:Seq<u8>)
        requires
            unique(keys), keys.len()==values.len(),
        ensures
            unique(put(keys,values,holes,key,v).0),
            put(keys,values,holes,key,v).0.len()==put(keys,values,holes,key,v).1.len(),
            value(put(keys,values,holes,key,v).0,put(keys,values,holes,key,v).1,query)
                == if query==key { Some(v) } else { value(keys,values,query) },
            build(keys).contains_key(key) ==> put(keys,values,holes,key,v).0 == keys,
            !build(keys).contains_key(key) ==> put(keys,values,holes,key,v).0.last()==key,
    {
        index_refines_scan(keys,key);
        index_refines_scan(keys,query);
        if build(keys).contains_key(key) {
            if let Some(i) = scan(keys,query) {
                if i == build(keys)[key] {
                    assert(keys[i] == query);
                    assert(keys[build(keys)[key]] == key);
                }
            }
        } else {
            if needs_compaction(holes,keys.len()) {
                rehash(keys,values,query);
                rehash(keys,values,key);
                let prev = compact(keys,values);
                install(prev.0,key,query);
                appended_value(prev.0,prev.1,key,Some(v),query);
            } else {
                install(keys,key,query);
                appended_value(keys,values,key,Some(v),query);
            }
        }
    }

    // Rebuilding is a separate transition: on a full table it may occur
    // before insertion even when the density threshold would not fire.
    enum Change {
        Denied,
        Remove(Seq<u8>),
        Store(Seq<u8>,int,nat),
        Rebuild,
    }
    struct State { keys: Fields, values: Values, indexed: bool }

    spec fn valid(s:State) -> bool {
        unique(s.keys) && s.keys.len() == s.values.len()
    }

    spec fn observe(s:State, query:Seq<u8>) -> Option<int> {
        if s.indexed { value(s.keys,s.values,query) }
        else { read(s.values,scan(s.keys,query)) }
    }

    spec fn step(s:State,c:Change) -> State {
        match c {
            Change::Denied => State { indexed:true, ..s },
            Change::Remove(k) => {
                if build(s.keys).contains_key(k) {
                    State { values:s.values.update(build(s.keys)[k],None), ..s }
                } else { s }
            },
            Change::Store(k,v,h) => {
                let out = put(s.keys,s.values,h,k,v);
                State { keys:out.0, values:out.1, indexed:true }
            },
            Change::Rebuild => {
                let out = compact(s.keys,s.values);
                State { keys:out.0, values:out.1, indexed:true }
            },
        }
    }

    spec fn reference(old:Option<int>,c:Change,q:Seq<u8>) -> Option<int> {
        match c {
            Change::Remove(k) => if k==q { None } else { old },
            Change::Store(k,v,_) => if k==q { Some(v) } else { old },
            _ => old,
        }
    }

    proof fn preserves(s:State,c:Change,q:Seq<u8>)
        requires valid(s),
        ensures
            valid(step(s,c)),
            observe(step(s,c),q)==reference(observe(s,q),c,q),
            c is Denied ==> step(s,c).keys == s.keys && step(s,c).values == s.values,
    {
        index_refines_scan(s.keys,q);
        match c {
            Change::Denied => {},
            Change::Remove(k) => {
                if build(s.keys).contains_key(k) {
                    remove_and_resume(s.keys,s.values,k,q);
                }
            },
            Change::Store(k,v,h) => { insertion(s.keys,s.values,h,k,v,q); },
            Change::Rebuild => { rehash(s.keys,s.values,q); },
        }
    }

    spec fn run(s:State, changes:Seq<Change>) -> State
        decreases changes.len(),
    {
        if changes.len()==0 { s }
        else { step(run(s,changes.drop_last()),changes.last()) }
    }

    spec fn expected(old:Option<int>,changes:Seq<Change>,q:Seq<u8>) -> Option<int>
        decreases changes.len(),
    {
        if changes.len()==0 { old }
        else { reference(expected(old,changes.drop_last(),q),changes.last(),q) }
    }

    proof fn trace(s:State,changes:Seq<Change>,q:Seq<u8>)
        requires valid(s),
        ensures
            valid(run(s,changes)),
            observe(run(s,changes),q)==expected(observe(s,q),changes,q),
        decreases changes.len(),
    {
        if changes.len()>0 {
            trace(s,changes.drop_last(),q);
            preserves(run(s,changes.drop_last()),changes.last(),q);
        }
    }
}
