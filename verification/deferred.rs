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
}
