//! Normalized sparse keys before and after building the hash index.
//! A deleted value retains its original key until the next insertion.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/deferred.rs"]
mod kernels;
pub(crate) use kernels::*;

verus! {
    spec fn candidate(field: Seq<u8>, target: Seq<u8>) -> bool {
        field.len() == target.len() && (field.len() == 0 || field[0] == target[0])
    }

    // Key::new canonicalizes a numeric input before table selection.
    // Float is the residual bit-pattern domain. Integer aliases use Int.
    enum Key {
        Bool(bool),
        Int(i64),
        Float(u64),
        Bytes(Seq<u8>),
        Table(usize),
        Userdata(usize),
        Function(usize),
        Thread(usize),
        Native(Seq<u8>),
        UpvalueId(u64),
    }

    // Deferred fields are byte strings or integer argument positions.
    // Other key classes participate in the reference scan after insertion.
    spec fn could_match(k: Key, q: Key) -> bool {
        match (k,q) {
            (Key::Bytes(a),Key::Bytes(b)) => candidate(a,b),
            _ => true,
        }
    }

    type Fields = Seq<Key>;
    type Index = Map<Key, int>;

    spec fn unique(fields: Fields) -> bool {
        forall|i: int, j: int| 0 <= i < j < fields.len() ==>
            #[trigger] fields[i] != #[trigger] fields[j]
    }

    // Iterator::position keeps the earliest match, whereas inserting
    // enumerated keys into a map would retain the last duplicate.
    spec fn scan(fields: Fields, name: Key) -> Option<int>
        decreases fields.len(),
    {
        if fields.len() == 0 {
            None
        } else {
            let earlier = scan(fields.drop_last(), name);
            if earlier.is_none() && could_match(fields.last(), name) && fields.last() == name {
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

    spec fn find(index: Index, name: Key) -> Option<int> {
        if index.contains_key(name) { Some(index[name]) } else { None }
    }

    proof fn index_refines_scan(fields: Fields, name: Key)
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
                assert(could_match(fields.last(), name));
            } else {
                assert forall|j: int| 0 <= j < fields.len() implies fields[j] != name by {
                    if j < prev.len() { assert(prev[j] != name); }
                }
            }
        }
    }

    // An arbitrary hint (even one for the wrong table) is authoritative
    // only on exact key equality. Deleted entries retain the same slot.
    proof fn hinted_probe(fields: Fields, name: Key, hint: int)
        requires unique(fields),
        ensures ({
            let result = if 0 <= hint < fields.len() && fields[hint] == name {
                Some(hint)
            } else {
                scan(fields, name)
            };
            result == scan(fields, name) && result == find(build(fields), name)
        }),
    {
        index_refines_scan(fields, name);
        if 0 <= hint < fields.len() && fields[hint] == name {
            if let Some(i) = scan(fields, name) {
                if i < hint { assert(fields[i] != fields[hint]); }
                if hint < i { assert(fields[hint] != fields[i]); }
            } else {
                assert(fields[hint] != name);
            }
        }
    }

    // One static installation step extends both views with exactly the
    // same slot. No duplicate field may be passed to a bulk installer.
    proof fn install(fields: Fields, key: Key, query: Key)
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

    // Each native spelling projects to a unique installed byte key.
    // Materialization can append constants but cannot change that entry.
    proof fn native_field(fields: Fields, name: Key, i: int, values: Seq<int>, native: int)
        requires unique(fields), fields.len()==values.len(), 0<=i<fields.len(),
                 fields[i]==name, values[i]==native,
        ensures scan(fields,name)==Some(i), find(build(fields),name)==Some(i),
                values[scan(fields,name).unwrap()]==native,
    {
        index_refines_scan(fields,name);
        hinted_probe(fields,name,i);
    }

    // The installation-time collision checks guarantee a candidate for
    // each installed name. A rejected candidate then proves absence, even
    // for a shorter prefix of the global catalog (embedded or no argv).
    proof fn directory_miss(fields: Fields, name: Key, slot: int)
        requires unique(fields),
                 forall|i:int| 0 <= i < fields.len() && #[trigger] fields[i] == name ==> i == slot,
                 !(0 <= slot < fields.len() && fields[slot] == name),
        ensures scan(fields,name).is_none(), find(build(fields),name).is_none(),
    {
        index_refines_scan(fields,name);
        if let Some(i) = scan(fields,name) {
            assert(fields[i] == name);
            assert(i == slot);
            assert(false);
        }
    }

    // A tombstone is a valid cursor even though get returns no value.
    // Values are opaque identities, with None denoting a removed value.
    spec fn read(values: Seq<Option<int>>, slot: Option<int>) -> Option<int> {
        match slot {
            None => None,
            Some(i) => values[i],
        }
    }

    // The physical slot and the live value are separate. Deleting the
    // sole value preserves index zero for next while reads see None.
    proof fn small_sparse_probe(fields: Fields, values: Seq<Option<int>>, name: Key)
        requires fields.len()<=1, values.len()==fields.len(),
        ensures ({
            let direct=if fields.len()==1 && fields[0]==name { Some(0int) } else { None };
            &&& direct==scan(fields,name)
            &&& direct==find(build(fields),name)
            &&& read(values,direct)==read(values,find(build(fields),name))
            &&& fields.len()==1 && fields[0]==name && values[0].is_none() ==>
                direct==Some(0int) && read(values,direct).is_none()
        }),
    {
        assert(unique(fields));
        index_refines_scan(fields,name);
        if fields.len()==1 && fields[0]==name {
            if scan(fields,name).is_none() { assert(fields[0]!=name); }
        }
    }

    proof fn remove_and_resume(fields: Fields, values: Seq<Option<int>>, key: Key, query: Key)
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

    // Rebuild a sparse index after retain removes tombstones. For
    // migration, apply this to entries routed to the sparse region.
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

    spec fn value(keys: Fields, values: Values, key: Key) -> Option<int> {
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

    proof fn appended_value(keys: Fields, values: Values, key: Key, item:Option<int>, query:Key)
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

    proof fn rehash(keys: Fields, values: Values, query: Key)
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

    spec fn put(keys:Fields, values:Values, holes:nat, key:Key, v:int) -> (Fields, Values) {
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
    // let index = self.index.get_mut().expect("initialized index");
    // // Compact only for a new key. Reviving a deleted slot must
    // // preserve its old iteration position. Outside this cold path
    // // a single probe both finds and inserts the index entry.
    // if compact_sparse(self.holes, self.sparse.len()) && !index.contains_key(&key) {
    //     index.clear();
    //     self.sparse.retain(|(_, v)| *v != Value::Nil);
    //     index.extend(
    //         self.sparse
    //             .iter()
    //             .enumerate()
    //             .map(|(i, (k, _))| (k.clone(), i)),
    //     );
    //     self.holes = 0;
    // }
    // let i = *index.entry(key.clone()).or_insert(self.sparse.len());
    // if i == self.sparse.len() {
    //     self.newindex_unknown = true;
    //     self.sparse.push((key, value));
    //     self.live += 1;
    // } else {
    //     if self.sparse[i].1 == Value::Nil {
    //         self.newindex_unknown = true;
    //         self.live += 1;
    //         self.holes -= 1;
    //     }
    //     self.sparse[i].1 = value;
    // }
    // END SPARSE INSERT

    // Table::insert may compact only for a previously absent key.
    // The hole hint need not be exact for these semantic properties.
    proof fn insertion(keys:Fields, values:Values, holes:nat, key:Key, v:int, query:Key)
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
        Remove(Key),
        Store(Key,int,nat),
        Rebuild,
    }
    struct State { keys: Fields, values: Values, indexed: bool }

    spec fn deferred_key(k:Key) -> bool {
        (k is Bytes) || (k is Int)
    }

    spec fn valid(s:State) -> bool {
        unique(s.keys) && s.keys.len() == s.values.len()
            && (s.indexed || forall|i:int| 0 <= i < s.keys.len() ==> #[trigger] deferred_key(s.keys[i]))
    }

    spec fn observe(s:State, query:Key) -> Option<int> {
        if s.indexed { value(s.keys,s.values,query) }
        else if deferred_key(query) { read(s.values,scan(s.keys,query)) }
        else { None }
    }

    proof fn deferred_read(s:State, q:Key)
        requires valid(s),
        ensures observe(s,q) == value(s.keys,s.values,q),
    {
        index_refines_scan(s.keys,q);
        if !s.indexed && !deferred_key(q) {
            if let Some(i) = scan(s.keys,q) {
                assert(deferred_key(s.keys[i]));
                assert(s.keys[i] == q);
            }
        }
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

    spec fn reference(old:Option<int>,c:Change,q:Key) -> Option<int> {
        match c {
            Change::Remove(k) => if k==q { None } else { old },
            Change::Store(k,v,_) => if k==q { Some(v) } else { old },
            _ => old,
        }
    }

    proof fn preserves(s:State,c:Change,q:Key)
        requires valid(s),
        ensures
            valid(step(s,c)),
            observe(step(s,c),q)==reference(observe(s,q),c,q),
            c is Denied ==> step(s,c).keys == s.keys && step(s,c).values == s.values,
    {
        deferred_read(s,q);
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
        assert(valid(step(s,c)));
        deferred_read(step(s,c),q);
    }

    spec fn run(s:State, changes:Seq<Change>) -> State
        decreases changes.len(),
    {
        if changes.len()==0 { s }
        else { step(run(s,changes.drop_last()),changes.last()) }
    }

    spec fn expected(old:Option<int>,changes:Seq<Change>,q:Key) -> Option<int>
        decreases changes.len(),
    {
        if changes.len()==0 { old }
        else { reference(expected(old,changes.drop_last(),q),changes.last(),q) }
    }

    proof fn trace(s:State,changes:Seq<Change>,q:Key)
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

    // Materialized tables use a dense prefix, followed by sparse storage.
    // A moved key may retain a tombstone but must have no live duplicate.
    struct Mixed { array: Values, sparse: State }

    spec fn offset(k:Key) -> int {
        match k { Key::Int(i) => i as int - 1, _ => -1 }
    }

    spec fn dense(t:Mixed,k:Key) -> bool {
        0 <= offset(k) < t.array.len()
    }

    spec fn coherent(t:Mixed) -> bool {
        valid(t.sparse) && forall |k:Key| #[trigger] dense(t,k) ==> observe(t.sparse,k).is_none()
    }

    spec fn get(t:Mixed,k:Key) -> Option<int> {
        if dense(t,k) { t.array[offset(k)] } else { observe(t.sparse,k) }
    }

    spec fn modify(t:Mixed,k:Key,v:Option<int>,h:nat) -> Mixed {
        if dense(t,k) {
            Mixed { array:t.array.update(offset(k),v), ..t }
        } else {
            let op = match v { Some(x) => Change::Store(k,x,h), None => Change::Remove(k) };
            Mixed { sparse:step(t.sparse,op), ..t }
        }
    }

    proof fn mixed_write(t:Mixed,k:Key,v:Option<int>,h:nat,q:Key)
        requires coherent(t),
        ensures
            coherent(modify(t,k,v,h)),
            get(modify(t,k,v,h),q)==if q==k { v } else { get(t,q) },
    {
        let next = modify(t,k,v,h);
        if dense(t,k) {
            if offset(k)==offset(q) {
                assert(k is Int && q is Int);
                assert(k==q);
            }
            assert forall|j:Key| #[trigger] dense(next,j) implies observe(next.sparse,j).is_none() by {
                assert(dense(t,j));
            }
        } else {
            let op = match v { Some(x) => Change::Store(k,x,h), None => Change::Remove(k) };
            preserves(t.sparse,op,q);
            assert forall|j:Key| #[trigger] dense(next,j) implies observe(next.sparse,j).is_none() by {
                preserves(t.sparse,op,j);
                assert(dense(t,j));
                assert(j!=k);
            }
        }
    }

    spec fn pad(t:Mixed) -> Mixed {
        let k = Key::Int((t.array.len()+1) as i64);
        Mixed {
            array:t.array.push(observe(t.sparse,k)),
            sparse:step(t.sparse,Change::Remove(k)),
        }
    }

    proof fn move_to_dense(t:Mixed,q:Key)
        requires coherent(t), t.array.len()<i64::MAX,
        ensures coherent(pad(t)), get(pad(t),q)==get(t,q),
    {
        let k = Key::Int((t.array.len()+1) as i64);
        assert(offset(k)==t.array.len());
        preserves(t.sparse,Change::Remove(k),q);
        assert forall|j:Key| #[trigger] dense(pad(t),j) implies observe(pad(t).sparse,j).is_none() by {
            preserves(t.sparse,Change::Remove(k),j);
            if offset(j)==offset(k) { assert(j is Int); assert(j==k); }
            else { assert(dense(t,j)); }
        }
        if offset(q)==offset(k) { assert(q is Int); assert(q==k); }
    }

    // BEGIN ARRAY PADDING
    // fn pad_array(&mut self, size: usize) {
    //     while self.array.len() < size {
    //         let key = Key::Int(growth::slot_key(self.array.len()));
    //         let v = if let Some(slot) = self.sparse_slot(&key) {
    //             let v = std::mem::replace(&mut self.sparse[slot].1, Value::Nil);
    //             self.holes += usize::from(v != Value::Nil);
    //             v
    //         } else {
    //             Value::Nil
    //         };
    //         self.array.push(v);
    //     }
    // }
    // END ARRAY PADDING

    spec fn grow(t:Mixed, count:nat) -> Mixed
        decreases count,
    {
        if count==0 { t } else { pad(grow(t,(count-1) as nat)) }
    }

    proof fn pad_prefix(t:Mixed,count:nat,q:Key)
        requires coherent(t), t.array.len()+count<=i64::MAX,
        ensures
            coherent(grow(t,count)),
            grow(t,count).array.len()==t.array.len()+count,
            get(grow(t,count),q)==get(t,q),
        decreases count,
    {
        if count>0 {
            pad_prefix(t,(count-1) as nat,q);
            move_to_dense(grow(t,(count-1) as nat),q);
        }
    }

    // Copy one live entry to a freshly allocated table. A dense write
    // extends the prefix through that offset. No earlier sparse entry
    // can be in that prefix, so padding inserts nil at every gap.
    spec fn routed(t:Mixed,cap:nat) -> bool {
        coherent(t) && t.array.len()<=cap && cap<=i64::MAX &&
            forall|j:Key| 0<=offset(j)<cap ==> #[trigger] observe(t.sparse,j).is_none()
    }

    spec fn blank() -> Mixed {
        Mixed { array:Seq::empty(), sparse:State {
            keys:Seq::empty(), values:Seq::empty(), indexed:true,
        }}
    }

    proof fn fresh(cap:nat,q:Key)
        requires cap<=i64::MAX,
        ensures routed(blank(),cap),get(blank(),q).is_none(),
    {
        assert forall|j:Key| #[trigger] observe(blank().sparse,j).is_none() by {
            index_refines_scan(blank().sparse.keys,j);
        }
    }

    spec fn copy_slot(t:Mixed,cap:nat,k:Key,v:Option<int>) -> Mixed {
        if v.is_none() { t } else {
            let next = if t.array.len()<=offset(k)<cap {
                grow(t,(offset(k)+1-t.array.len()) as nat)
            } else { t };
            modify(next,k,v,0)
        }
    }

    proof fn grow_routed(t:Mixed,cap:nat,n:nat,q:Key)
        requires routed(t,cap),t.array.len()+n<=cap,
        ensures
            routed(grow(t,n),cap),grow(t,n).array.len()==t.array.len()+n,
            get(grow(t,n),q)==get(t,q),
        decreases n,
    {
        pad_prefix(t,n,q);
        if n>0 {
            grow_routed(t,cap,(n-1) as nat,q);
            let prev = grow(t,(n-1) as nat);
            let k = Key::Int((prev.array.len()+1) as i64);
            assert forall|j:Key| 0<=offset(j)<cap implies
                #[trigger] observe(pad(prev).sparse,j).is_none() by {
                preserves(prev.sparse,Change::Remove(k),j);
            }
        }
    }

    proof fn transfer(t:Mixed,cap:nat,k:Key,v:Option<int>,q:Key)
        requires routed(t,cap),
        ensures
            routed(copy_slot(t,cap,k,v),cap),
            get(copy_slot(t,cap,k,v),q)==if q==k && v.is_some() { v } else { get(t,q) },
    {
        if let Some(x) = v {
            let next = if t.array.len()<=offset(k)<cap {
                grow_routed(t,cap,(offset(k)+1-t.array.len()) as nat,q);
                grow(t,(offset(k)+1-t.array.len()) as nat)
            } else { t };
            mixed_write(next,k,v,0,q);
            assert forall|j:Key| 0<=offset(j)<cap implies
                #[trigger] observe(modify(next,k,v,0).sparse,j).is_none() by {
                if !dense(next,k) {
                    assert(j!=k);
                    preserves(next.sparse,Change::Store(k,x,0),j);
                }
            }
        }
    }

    spec fn drain_array(a:Values,cap:nat) -> Mixed
        decreases a.len(),
    {
        if a.len()==0 { blank() } else {
            copy_slot(drain_array(a.drop_last(),cap),cap,Key::Int(a.len() as i64),a.last())
        }
    }

    spec fn at_slot(a:Values,q:Key) -> Option<int> {
        if 0<=offset(q)<a.len() { a[offset(q)] } else { None }
    }

    proof fn array_transfer(a:Values,cap:nat,q:Key)
        requires cap<=i64::MAX,a.len()<=i64::MAX,
        ensures
            routed(drain_array(a,cap),cap),
            get(drain_array(a,cap),q)==at_slot(a,q),
        decreases a.len(),
    {
        if a.len()==0 { fresh(cap,q); }
        else {
            let prev = a.drop_last();
            let k = Key::Int(a.len() as i64);
            array_transfer(prev,cap,q);
            transfer(drain_array(prev,cap),cap,k,a.last(),q);
            assert(offset(k)==a.len()-1);
            if offset(q)==offset(k) {
                assert(q is Int);
                assert(q==k);
            } else if 0<=offset(q)<a.len() {
                assert(prev[offset(q)]==a[offset(q)]);
            }
        }
    }

    spec fn drain_sparse(t:Mixed,cap:nat,keys:Fields,vs:Values) -> Mixed
        recommends keys.len()==vs.len()
        decreases keys.len(),
    {
        if keys.len()==0 { t } else {
            copy_slot(drain_sparse(t,cap,keys.drop_last(),vs.drop_last()),cap,keys.last(),vs.last())
        }
    }

    proof fn sparse_transfer(t:Mixed,cap:nat,keys:Fields,vs:Values,q:Key)
        requires routed(t,cap),unique(keys),keys.len()==vs.len(),
        ensures
            routed(drain_sparse(t,cap,keys,vs),cap),
            get(drain_sparse(t,cap,keys,vs),q)==if value(keys,vs,q).is_some() {
                value(keys,vs,q)
            } else { get(t,q) },
        decreases keys.len(),
    {
        if keys.len()>0 {
            prefix(keys);
            let prev = keys.drop_last();
            let prior = vs.drop_last();
            sparse_transfer(t,cap,prev,prior,q);
            transfer(drain_sparse(t,cap,prev,prior),cap,keys.last(),vs.last(),q);
            index_refines_scan(prev,q);
            if q==keys.last() {
                if let Some(i) = scan(prev,q) {
                    assert(keys[i]==q);
                    assert(keys[i]!=keys[keys.len()-1]);
                }
                assert(value(prev,prior,q).is_none());
                assert(value(keys,vs,q)==vs.last());
            } else {
                if let Some(i) = scan(prev,q) { assert(prior[i]==vs[i]); }
                assert(value(keys,vs,q)==value(prev,prior,q));
            }
        }
    }

    // Table::migrate drains the array before the sparse storage. A nil
    // sparse tombstone can share a key with a live dense value. It must
    // not erase an entry that the first drain has already installed.
    spec fn resize_table(t:Mixed,cap:nat) -> Mixed {
        drain_sparse(drain_array(t.array,cap),cap,t.sparse.keys,t.sparse.values)
    }

    proof fn migrated(t:Mixed,cap:nat,q:Key)
        requires coherent(t),cap<=i64::MAX,t.array.len()<=i64::MAX,
        ensures
            routed(resize_table(t,cap),cap),
            get(resize_table(t,cap),q)==get(t,q),
    {
        array_transfer(t.array,cap,q);
        sparse_transfer(drain_array(t.array,cap),cap,t.sparse.keys,t.sparse.values,q);
        deferred_read(t.sparse,q);
        if dense(t,q) { assert(observe(t.sparse,q).is_none()); }
    }

    // BEGIN DENSE INSERT
    // pub(super) fn insert(&mut self, key: Key, value: Value) {
    //     if value == Value::Nil {
    //         self.remove(&key);
    //         return;
    //     }
    //     if self.is_range() {
    //         if let (Key::Int(k), Value::Int(v)) = (&key, &value)
    //             && k == v
    //             && growth::array_offset(*k) == Some(self.live)
    //             && self.live < self.array.capacity()
    //         {
    //             self.live += 1;
    //             return;
    //         }
    //         self.materialize();
    //     }
    //     if let Some(i) = Self::offset(&key) {
    //         if i > self.array.len() && i < self.array.capacity() {
    //             self.pad_array(i);
    //         }
    //         if let Some(slot) = self.array.get_mut(i) {
    //             self.live += usize::from(*slot == Value::Nil);
    //             *slot = value;
    //             return;
    //         }
    //         if i == self.array.len()
    //             && (i < self.array.capacity() || self.sparse.len() == self.sparse.capacity())
    //         {
    //             // An out-of-order index may have been stored in the sparse part.
    //             if !self.sparse.is_empty() {
    //                 self.remove(&key);
    //             }
    //             self.array.push(value);
    //             self.live += 1;
    //             return;
    //         }
    //     }
    // END DENSE INSERT
    // BEGIN REMOVE
    // pub(super) fn remove(&mut self, key: &Key) {
    //     if self.is_range() && !self.contains_key(key) {
    //         return;
    //     }
    //     self.materialize();
    //     let slot = if let Some(slot) = Self::offset(key).and_then(|i| self.array.get_mut(i)) {
    //         slot
    //     } else if let Some(i) = self.sparse_slot(key) {
    //         let slot = &mut self.sparse[i].1;
    //         self.holes += usize::from(*slot != Value::Nil);
    //         slot
    //     } else {
    //         return;
    //     };
    //     self.live -= usize::from(*slot != Value::Nil);
    //     *slot = Value::Nil;
    // }
    // END REMOVE

    // Arbitrary physical capacities account for vector rounding. The
    // sparse vector may be full even if it contains tombstones.
    spec fn prepare_write(t:Mixed,k:Key,v:Option<int>,capacity:nat,full:bool) -> Mixed {
        if v.is_some() && t.array.len()<=offset(k) &&
           (offset(k)<capacity || (offset(k)==t.array.len() && full)) {
            grow(t,(offset(k)+1-t.array.len()) as nat)
        } else { t }
    }

    // At the append boundary, moving any old sparse value first and
    // immediately overwriting it equals removing it and pushing directly.
    proof fn append_refines(t:Mixed,k:Key,x:int,h:nat)
        requires coherent(t),offset(k)==t.array.len(),
        ensures
            modify(pad(t),k,Some(x),h)==(Mixed {
                array:t.array.push(Some(x)), sparse:step(t.sparse,Change::Remove(k)),
            }),
    {
        assert(k is Int);
        assert(k==Key::Int((t.array.len()+1) as i64));
        assert(dense(pad(t),k));
        assert(pad(t).array.update(offset(k),Some(x)) =~= t.array.push(Some(x)));
    }

    proof fn prepared(t:Mixed,k:Key,v:Option<int>,capacity:nat,full:bool,q:Key)
        requires coherent(t),
        ensures
            coherent(prepare_write(t,k,v,capacity,full)),
            get(prepare_write(t,k,v,capacity,full),q)==get(t,q),
    {
        if v.is_some() && t.array.len()<=offset(k) &&
           (offset(k)<capacity || (offset(k)==t.array.len() && full)) {
            assert(k is Int);
            pad_prefix(t,(offset(k)+1-t.array.len()) as nat,q);
        }
    }

    // Count sparse tombstones separately from empty dense positions.
    spec fn present(v:Option<int>) -> int { if v.is_some() { 1 } else { 0 } }

    spec fn occupied(vs:Values) -> int
        decreases vs.len(),
    {
        if vs.len()==0 { 0 } else { occupied(vs.drop_last())+present(vs.last()) }
    }

    spec fn live(t:Mixed) -> int { occupied(t.array)+occupied(t.sparse.values) }
    spec fn holes(s:State) -> int { s.values.len()-occupied(s.values) }

    proof fn count_bounds(vs:Values)
        ensures 0<=occupied(vs)<=vs.len(),
        decreases vs.len(),
    {
        if vs.len()>0 { count_bounds(vs.drop_last()); }
    }

    proof fn count_push(vs:Values,v:Option<int>)
        ensures occupied(vs.push(v))==occupied(vs)+present(v),
    {
        assert(vs.push(v).drop_last() =~= vs);
    }

    proof fn count_set(vs:Values,i:int,v:Option<int>)
        requires 0<=i<vs.len(),
        ensures occupied(vs.update(i,v))==occupied(vs)-present(vs[i])+present(v),
        decreases vs.len(),
    {
        if i==vs.len()-1 {
            assert(vs.update(i,v).drop_last() =~= vs.drop_last());
        } else {
            assert(vs.update(i,v).drop_last() =~= vs.drop_last().update(i,v));
            count_set(vs.drop_last(),i,v);
        }
    }

    proof fn count_compact(keys:Fields,vs:Values)
        requires keys.len()==vs.len(),
        ensures
            occupied(compact(keys,vs).1)==occupied(vs),
            compact(keys,vs).1.len()==occupied(vs),
        decreases keys.len(),
    {
        if keys.len()>0 {
            count_compact(keys.drop_last(),vs.drop_last());
            if vs.last().is_some() {
                count_push(compact(keys.drop_last(),vs.drop_last()).1,vs.last());
            }
        }
    }

    proof fn count_remove(s:State,k:Key)
        requires valid(s),
        ensures
            occupied(step(s,Change::Remove(k)).values)==occupied(s.values)-present(observe(s,k)),
            holes(step(s,Change::Remove(k)))==holes(s)+present(observe(s,k)),
            present(observe(s,k))<=occupied(s.values),
    {
        deferred_read(s,k);
        index_refines_scan(s.keys,k);
        if build(s.keys).contains_key(k) {
            count_set(s.values,build(s.keys)[k],None);
        }
        count_bounds(step(s,Change::Remove(k)).values);
    }

    proof fn count_store(s:State,k:Key,v:int,h:nat)
        requires valid(s),
        ensures
            occupied(step(s,Change::Store(k,v,h)).values)==occupied(s.values)+1-present(observe(s,k)),
            holes(step(s,Change::Store(k,v,h)))==if build(s.keys).contains_key(k) {
                holes(s)-1+present(observe(s,k))
            } else if needs_compaction(h,s.keys.len()) { 0 } else { holes(s) },
            build(s.keys).contains_key(k) && observe(s,k).is_none() ==> holes(s)>0,
    {
        deferred_read(s,k);
        index_refines_scan(s.keys,k);
        if build(s.keys).contains_key(k) {
            count_set(s.values,build(s.keys)[k],Some(v));
        } else if needs_compaction(h,s.keys.len()) {
            count_compact(s.keys,s.values);
            count_push(compact(s.keys,s.values).1,Some(v));
        } else { count_push(s.values,Some(v)); }
        count_bounds(step(s,Change::Store(k,v,h)).values);
    }

    proof fn count_modify(t:Mixed,k:Key,v:Option<int>,h:nat)
        requires coherent(t),
        ensures live(modify(t,k,v,h))==live(t)-present(get(t,k))+present(v),
    {
        if dense(t,k) {
            count_set(t.array,offset(k),v);
        } else if let Some(x)=v {
            count_store(t.sparse,k,x,h);
        } else { count_remove(t.sparse,k); }
    }

    proof fn count_growth(t:Mixed,n:nat)
        requires coherent(t),t.array.len()+n<=i64::MAX,
        ensures live(grow(t,n))==live(t),
        decreases n,
    {
        if n>0 {
            count_growth(t,(n-1) as nat);
            let prev = grow(t,(n-1) as nat);
            let k = Key::Int((prev.array.len()+1) as i64);
            pad_prefix(t,(n-1) as nat,k);
            count_remove(prev.sparse,k);
            count_push(prev.array,observe(prev.sparse,k));
        }
    }

    proof fn clean_growth(t:Mixed,cap:nat,n:nat)
        requires routed(t,cap),t.array.len()+n<=cap,holes(t.sparse)==0,
        ensures holes(grow(t,n).sparse)==0,
        decreases n,
    {
        if n>0 {
            clean_growth(t,cap,(n-1) as nat);
            let prev = grow(t,(n-1) as nat);
            let k = Key::Int((prev.array.len()+1) as i64);
            grow_routed(t,cap,(n-1) as nat,k);
            assert(offset(k)==prev.array.len());
            assert(observe(prev.sparse,k).is_none());
            count_remove(prev.sparse,k);
        }
    }

    proof fn count_transfer(t:Mixed,cap:nat,k:Key,v:Option<int>)
        requires routed(t,cap),holes(t.sparse)==0,v.is_some() ==> get(t,k).is_none(),
        ensures
            live(copy_slot(t,cap,k,v))==live(t)+present(v),
            holes(copy_slot(t,cap,k,v).sparse)==0,
    {
        if let Some(x)=v {
            let next = if t.array.len()<=offset(k)<cap {
                let n = (offset(k)+1-t.array.len()) as nat;
                grow_routed(t,cap,n,k);
                count_growth(t,n);
                clean_growth(t,cap,n);
                grow(t,n)
            } else { t };
            count_modify(next,k,v,0);
            if !dense(next,k) { count_store(next.sparse,k,x,0); }
        }
    }

    proof fn count_array(a:Values,cap:nat)
        requires cap<=i64::MAX,a.len()<=i64::MAX,
        ensures
            live(drain_array(a,cap))==occupied(a),
            holes(drain_array(a,cap).sparse)==0,
        decreases a.len(),
    {
        if a.len()>0 {
            let k=Key::Int(a.len() as i64);
            let prev=a.drop_last();
            count_array(prev,cap);
            array_transfer(prev,cap,k);
            count_transfer(drain_array(prev,cap),cap,k,a.last());
        }
    }

    spec fn disjoint(t:Mixed,keys:Fields,vs:Values) -> bool {
        forall|q:Key| #[trigger] value(keys,vs,q).is_some() ==> get(t,q).is_none()
    }

    proof fn count_sparse(t:Mixed,cap:nat,keys:Fields,vs:Values)
        requires
            routed(t,cap),holes(t.sparse)==0,unique(keys),keys.len()==vs.len(),
            disjoint(t,keys,vs),
        ensures
            live(drain_sparse(t,cap,keys,vs))==live(t)+occupied(vs),
            holes(drain_sparse(t,cap,keys,vs).sparse)==0,
        decreases keys.len(),
    {
        if keys.len()>0 {
            prefix(keys);
            let prev=keys.drop_last();
            let prior=vs.drop_last();
            let k=keys.last();
            let out=drain_sparse(t,cap,prev,prior);
            assert forall|q:Key| #[trigger] value(prev,prior,q).is_some() implies
                get(t,q).is_none() by {
                assert(q!=k);
                index_refines_scan(prev,q);
                if let Some(i)=scan(prev,q) { assert(vs[i]==prior[i]); }
                assert(value(keys,vs,q)==value(prev,prior,q));
            }
            count_sparse(t,cap,prev,prior);
            sparse_transfer(t,cap,prev,prior,k);
            assert(value(prev,prior,k).is_none());
            assert(value(keys,vs,k)==vs.last());
            count_transfer(out,cap,k,vs.last());
        }
    }

    proof fn count_resize(t:Mixed,cap:nat)
        requires coherent(t),cap<=i64::MAX,t.array.len()<=i64::MAX,
        ensures live(resize_table(t,cap))==live(t),holes(resize_table(t,cap).sparse)==0,
    {
        let a=drain_array(t.array,cap);
        let s=t.sparse;
        count_array(t.array,cap);
        array_transfer(t.array,cap,Key::Bool(false));
        assert forall|q:Key| #[trigger] value(s.keys,s.values,q).is_some() implies
            get(a,q).is_none() by {
            deferred_read(s,q);
            if dense(t,q) { assert(observe(s,q).is_none()); }
            array_transfer(t.array,cap,q);
        }
        count_sparse(a,cap,s.keys,s.values);
    }

    // Interleave arbitrary writes, deletions, prefix growth and rehash.
    // A growth request is represented by its absolute prefix length.
    enum Update { Write(Key,Option<int>,nat,nat,bool), Grow(u64), Resize(u64), Refused }

    spec fn advance(t:Mixed,op:Update) -> Mixed {
        match op {
            Update::Write(k,v,h,cap,full) => modify(prepare_write(t,k,v,cap,full),k,v,h),
            Update::Refused => Mixed { sparse:step(t.sparse,Change::Denied), ..t },
            Update::Resize(cap) => if cap<=i64::MAX && t.array.len()<=i64::MAX {
                resize_table(t,cap as nat)
            } else { t },
            Update::Grow(n) => if t.array.len() < n <= i64::MAX {
                grow(t,(n-t.array.len()) as nat)
            } else { t },
        }
    }

    spec fn replay(t:Mixed,ops:Seq<Update>) -> Mixed
        decreases ops.len(),
    {
        if ops.len()==0 { t } else { advance(replay(t,ops.drop_last()),ops.last()) }
    }

    spec fn last_write(old:Option<int>,ops:Seq<Update>,q:Key) -> Option<int>
        decreases ops.len(),
    {
        if ops.len()==0 { old } else {
            match ops.last() {
                Update::Write(k,v,_,_,_) if k==q => v,
                _ => last_write(old,ops.drop_last(),q),
            }
        }
    }

    proof fn mixed_trace(t:Mixed,ops:Seq<Update>,q:Key)
        requires coherent(t),
        ensures
            coherent(replay(t,ops)),
            get(replay(t,ops),q)==last_write(get(t,q),ops,q),
        decreases ops.len(),
    {
        if ops.len()>0 {
            mixed_trace(t,ops.drop_last(),q);
            let prev = replay(t,ops.drop_last());
            match ops.last() {
                Update::Write(k,v,h,cap,full) => {
                    prepared(prev,k,v,cap,full,q);
                    mixed_write(prepare_write(prev,k,v,cap,full),k,v,h,q);
                }
                Update::Refused => {
                    let next = step(prev.sparse,Change::Denied);
                    preserves(prev.sparse,Change::Denied,q);
                    assert forall|k:Key| #[trigger] dense(advance(prev,ops.last()),k) implies
                        observe(next,k).is_none() by {
                        assert(dense(prev,k));
                        preserves(prev.sparse,Change::Denied,k);
                    }
                }
                Update::Resize(cap) => {
                    if cap<=i64::MAX && prev.array.len()<=i64::MAX {
                        migrated(prev,cap as nat,q);
                    }
                }
                Update::Grow(n) => {
                    if prev.array.len() < n <= i64::MAX {
                        pad_prefix(prev,(n-prev.array.len()) as nat,q);
                    }
                }
            }
        }
    }

    // Compare the physical count after a trace against an independent
    // counter driven by the original table and each key's last write.
    spec fn tally(t:Mixed,ops:Seq<Update>) -> int
        decreases ops.len(),
    {
        if ops.len()==0 { live(t) } else {
            let prev=ops.drop_last();
            let count=tally(t,prev);
            match ops.last() {
                Update::Write(k,v,_,_,_) =>
                    count-present(last_write(get(t,k),prev,k))+present(v),
                _ => count,
            }
        }
    }

    proof fn count_trace(t:Mixed,ops:Seq<Update>)
        requires coherent(t),
        ensures live(replay(t,ops))==tally(t,ops),
        decreases ops.len(),
    {
        if ops.len()>0 {
            let prefix=ops.drop_last();
            let prev=replay(t,prefix);
            count_trace(t,prefix);
            mixed_trace(t,prefix,Key::Bool(false));
            match ops.last() {
                Update::Write(k,v,h,cap,full) => {
                    mixed_trace(t,prefix,k);
                    prepared(prev,k,v,cap,full,k);
                    if v.is_some() && prev.array.len()<=offset(k) &&
                       (offset(k)<cap || (offset(k)==prev.array.len() && full)) {
                        assert(k is Int);
                        count_growth(prev,(offset(k)+1-prev.array.len()) as nat);
                    }
                    count_modify(prepare_write(prev,k,v,cap,full),k,v,h);
                }
                Update::Refused => {},
                Update::Resize(cap) => {
                    if cap<=i64::MAX && prev.array.len()<=i64::MAX {
                        count_resize(prev,cap as nat);
                    }
                }
                Update::Grow(n) => {
                    if prev.array.len() < n <= i64::MAX {
                        count_growth(prev,(n-prev.array.len()) as nat);
                    }
                }
            }
        }
    }
    // BEGIN SPARSE SLOT
    // fn sparse_slot<'a>(&self, key: &KeyRef<'a>) -> Option<usize> {
    //     // A small sparse vector is cheaper to scan than hash. Deleted
    //     // entries still serve as iteration cursors.
    //     if self.sparse.len() <= 4 {
    //         return self.sparse.iter().position(|(stored, _)| {
    //             let stored: &KeyRef<'a> = stored;
    //             stored == key
    //         });
    //     }
    //     if let Some(map) = self.index.get().filter(|map| !map.is_empty()) {
    //         let index: &HashMap<KeyRef<'a>, usize> = map;
    //         return index.get(key).copied();
    //     }
    //     if let KeyRef::Int(i) = key {
    //         return self
    //             .sparse
    //             .iter()
    //             .position(|(k, _)| matches!(k, Key::Int(j) if i == j));
    //     }
    //     // Compare the length and first byte before reading either name.
    //     let KeyRef::Bytes(n) = key else { return None };
    //     let target = n.as_slice();
    //     if self.sparse.len() >= 32 && (2..=14).contains(&target.len()) {
    //         let i = usize::from(GLOBAL_HINTS[global_bucket(target)]);
    //         if let Some((Key::Bytes(field), _)) = self.sparse.get(i)
    //             && field.as_slice() == target
    //         {
    //             return Some(i);
    //         }
    //     }
    //     self.sparse.iter().position(|(k, _)| {
    //         let Key::Bytes(field) = k else { return false };
    //         let field = field.as_slice();
    //         field_candidate(field, target) && field == target
    //     })
    // }
    // END SPARSE SLOT

    // BEGIN CONTIGUOUS
    // pub(super) fn contiguous_len(&self) -> Option<i64> {
    //     if self.sparse.is_empty() {
    //         return (self.array.is_empty() || self.live == self.array.len())
    //             .then_some(self.live as i64);
    //     }
    //     if self.unindexed()
    //         && self.live == self.array.len() + (self.sparse.len() - self.holes)
    //         && !self
    //             .sparse
    //             .iter()
    //             .any(|(k, _)| matches!(k, Key::Int(i) if *i > 0))
    //     {
    //         return Some(self.array.len() as i64);
    //     }
    //     None
    // }
    // END CONTIGUOUS

    // BEGIN BORDER
    // fn len(&self, id: usize) -> i64 {
    //     let table: &Table = &self.tables[id];
    //     if let Some(n) = table.contiguous_len() {
    //         table.remember_length(n);
    //         return n;
    //     }
    //     let n = table.array_border();
    //     table.remember_length(n);
    //     let n = table.extend_border(n);
    //     if n >= 0
    //         && (n == 0 || table.contains_key(&Key::Int(n)))
    //         && (n == i64::MAX || !table.contains_key(&Key::Int(n + 1)))
    //     {
    //         return n;
    //     }
    //     sparse_border(table)
    // }
    // END BORDER

    // BEGIN BORROWED QUERY
    // pub(super) fn get_name(&self, name: &[u8]) -> Option<Value> {
    //     let key = KeyRef::Bytes(super::byte_key::ByteKey::Borrowed(name));
    //     let value = &self.sparse[self.sparse_slot(&key)?].1;
    //     (*value != Value::Nil).then(|| value.clone())
    // }
    // END BORROWED QUERY

    // Probe only positive indices. The live count bounds any initial
    // run of consecutive integer keys even in a mixed sparse table.
    spec fn stored(t:Mixed,i:int) -> bool {
        get(t,Key::Int(i as i64)).is_some()
    }

    spec fn prefix_occupied(keys: Seq<bool>, end: int) -> nat
        decreases end,
    {
        if end <= 0 { 0 } else {
            prefix_occupied(keys, end - 1) + if keys[end] { 1nat } else { 0nat }
        }
    }

    // Each present integer key contributes exactly once. Removing it
    // leaves every earlier observation unchanged, including tombstones.
    proof fn prefix_bound(t:Mixed,keys:Seq<bool>,n:int)
        requires
            coherent(t),0<=n<=i64::MAX,n<keys.len(),
            forall|i:int| 1<=i<=n ==> #[trigger] keys[i]==stored(t,i),
        ensures prefix_occupied(keys,n)<=live(t),
        decreases n,
    {
        if n==0 {
            count_bounds(t.array);
            count_bounds(t.sparse.values);
        } else {
            let k=Key::Int(n as i64);
            let prev=modify(t,k,None,0);
            mixed_write(t,k,None,0,k);
            assert forall|i:int| 1<=i<n implies #[trigger] keys[i]==stored(prev,i) by {
                assert(keys[i]==stored(t,i));
                assert(Key::Int(i as i64)!=k);
                mixed_write(t,k,None,0,Key::Int(i as i64));
            }
            prefix_bound(prev,keys,n-1);
            count_modify(t,k,None,0);
            assert(keys[n]==stored(t,n));
            assert(prefix_occupied(keys,n)==prefix_occupied(keys,n-1)
                + if keys[n] { 1nat } else { 0nat });
        }
    }

    proof fn trace_prefix_bound(t:Mixed,ops:Seq<Update>,keys:Seq<bool>)
        requires
            coherent(t),tally(t,ops)<i64::MAX,tally(t,ops)+1<keys.len(),
            forall|i:int| 1<=i<=tally(t,ops)+1 ==>
                #[trigger] keys[i]==stored(replay(t,ops),i),
        ensures prefix_occupied(keys,tally(t,ops)+1)<=tally(t,ops),
    {
        let out=replay(t,ops);
        mixed_trace(t,ops,Key::Bool(false));
        count_trace(t,ops);
        count_bounds(out.array);
        count_bounds(out.sparse.values);
        prefix_bound(out,keys,tally(t,ops)+1);
    }

    proof fn run_bound(t:Mixed,n:int)
        requires
            coherent(t),0<=n<=i64::MAX,
            forall|i:int| 1<=i<=n ==> #[trigger] stored(t,i),
        ensures live(t)>=n,
        decreases n,
    {
        if n==0 {
            count_bounds(t.array);
            count_bounds(t.sparse.values);
        } else {
            let k=Key::Int(n as i64);
            let prev=modify(t,k,None,0);
            mixed_write(t,k,None,0,k);
            assert forall|i:int| 1<=i<n implies #[trigger] stored(prev,i) by {
                assert(stored(t,i));
                assert(Key::Int(i as i64)!=k);
                mixed_write(t,k,None,0,Key::Int(i as i64));
            }
            run_bound(prev,n-1);
            assert(stored(t,n));
            count_modify(t,k,None,0);
        }
    }

    spec fn gap(t:Mixed,hi:int) -> int
        decreases hi,
    {
        if hi<=1 || !stored(t,hi) { hi } else { gap(t,hi-1) }
    }

    proof fn gap_exists(t:Mixed,hi:int)
        requires
            coherent(t),1<=hi<=live(t)+1<=i64::MAX,
            forall|i:int| hi<i<=live(t)+1 ==> #[trigger] stored(t,i),
        ensures 1<=gap(t,hi)<=hi,!stored(t,gap(t,hi)),
        decreases hi,
    {
        if stored(t,hi) {
            assert forall|i:int| hi<=i<=live(t)+1 implies #[trigger] stored(t,i) by {}
            if hi==1 {
                run_bound(t,live(t)+1);
                assert(false);
            }
            gap_exists(t,hi-1);
        }
    }

    // Binary search needs a present left boundary and an absent right
    // boundary, not monotonicity of the contents between them.
    spec fn border(t:Mixed,lo:int,hi:int) -> int
        decreases hi-lo,
    {
        if hi-lo<=1 { lo }
        else {
            let mid=lo+(hi-lo)/2;
            if stored(t,mid) { border(t,mid,hi) } else { border(t,lo,mid) }
        }
    }

    proof fn binary_border(t:Mixed,lo:int,hi:int)
        requires 0<=lo<hi<=i64::MAX,lo==0 || stored(t,lo),!stored(t,hi),
        ensures
            lo<=border(t,lo,hi)<hi,
            border(t,lo,hi)==0 || stored(t,border(t,lo,hi)),
            !stored(t,border(t,lo,hi)+1),
        decreases hi-lo,
    {
        if hi-lo>1 {
            let mid=lo+(hi-lo)/2;
            assert(0<hi-lo<=i64::MAX);
            assert(lo<mid<hi);
            if stored(t,mid) { binary_border(t,mid,hi); }
            else { binary_border(t,lo,mid); }
        }
    }

    spec fn raw_len(t:Mixed) -> int {
        border(t,0,gap(t,live(t)+1))
    }

    spec fn positive_integer(k:Key) -> bool {
        match k { Key::Int(i) => i>0, _ => false }
    }

    // Accounting subtracts sparse tombstones, so equality with the
    // prefix length excludes missing values even after a weak sweep.
    proof fn contiguous_border(t:Mixed)
        requires
            coherent(t),live(t)<i64::MAX,
            live(t)==t.array.len()+(t.sparse.keys.len()-holes(t.sparse)),
            forall|i:int| 0<=i<t.sparse.keys.len() ==>
                !positive_integer(#[trigger] t.sparse.keys[i]),
        ensures raw_len(t)==t.array.len(),
    {
        count_bounds(t.array);
        count_bounds(t.sparse.values);
        assert(occupied(t.array)==t.array.len());
        gap_exists(t,live(t)+1);
        binary_border(t,0,gap(t,live(t)+1));
        let n=raw_len(t);
        assert(0<=n<=live(t));
        if n<t.array.len() {
            let key=Key::Int((n+1) as i64);
            assert(dense(t,key));
            assert(!stored(t,n+1));
            assert(t.array[n].is_none());
            count_set(t.array,n,Some(0));
            count_bounds(t.array.update(n,Some(0)));
            assert(false);
        } else if n>t.array.len() {
            let key=Key::Int(n as i64);
            assert(stored(t,n));
            assert(!dense(t,key));
            deferred_read(t.sparse,key);
            index_refines_scan(t.sparse.keys,key);
            assert(value(t.sparse.keys,t.sparse.values,key).is_some());
            if let Some(i)=scan(t.sparse.keys,key) {
                assert(0<=i<t.sparse.keys.len());
                assert(t.sparse.keys[i]==key);
                assert(!positive_integer(t.sparse.keys[i]));
                assert(n<=0);
            } else { assert(false); }
        }
    }

    spec fn probe_gap(keys:Seq<bool>,hi:int) -> int
        decreases hi,
    {
        if hi<=1 || !keys[hi] { hi } else { probe_gap(keys,hi-1) }
    }

    spec fn probe_border(keys:Seq<bool>,lo:int,hi:int) -> int
        decreases hi-lo,
    {
        if hi-lo<=1 { lo } else {
            let mid=lo+(hi-lo)/2;
            if keys[mid] { probe_border(keys,mid,hi) }
            else { probe_border(keys,lo,mid) }
        }
    }

    proof fn probe_gap_matches(t:Mixed,keys:Seq<bool>,hi:int)
        requires 1<=hi<=i64::MAX,hi<keys.len(),
            forall|i:int| 1<=i<=hi ==> #[trigger] keys[i]==stored(t,i),
        ensures probe_gap(keys,hi)==gap(t,hi),
        decreases hi,
    {
        assert(keys[hi]==stored(t,hi));
        if hi>1 && keys[hi] { probe_gap_matches(t,keys,hi-1); }
    }

    proof fn probe_border_matches(t:Mixed,keys:Seq<bool>,lo:int,hi:int)
        requires 0<=lo<hi<=i64::MAX,hi<keys.len(),
            forall|i:int| 1<=i<=hi ==> #[trigger] keys[i]==stored(t,i),
        ensures probe_border(keys,lo,hi)==border(t,lo,hi),
        decreases hi-lo,
    {
        if hi-lo>1 {
            let mid=lo+(hi-lo)/2;
            assert(lo<mid<hi);
            assert(keys[mid]==stored(t,mid));
            if keys[mid] { probe_border_matches(t,keys,mid,hi); }
            else { probe_border_matches(t,keys,lo,mid); }
        }
    }

    proof fn trace_sparse_result(t:Mixed,ops:Seq<Update>,keys:Seq<bool>)
        requires
            coherent(t),tally(t,ops)<i64::MAX,tally(t,ops)+1<keys.len(),
            forall|i:int| 1<=i<=tally(t,ops)+1 ==>
                #[trigger] keys[i]==stored(replay(t,ops),i),
        ensures
            prefix_occupied(keys,tally(t,ops)+1)<=tally(t,ops),
            probe_border(keys,0,probe_gap(keys,tally(t,ops)+1))==raw_len(replay(t,ops)),
    {
        let out=replay(t,ops);
        mixed_trace(t,ops,Key::Bool(false));
        count_trace(t,ops);
        count_bounds(out.array);
        count_bounds(out.sparse.values);
        trace_prefix_bound(t,ops,keys);
        let upper=live(out)+1;
        gap_exists(out,upper);
        probe_gap_matches(out,keys,upper);
        probe_border_matches(out,keys,0,gap(out,upper));
    }

    proof fn trace_border(t:Mixed,ops:Seq<Update>)
        requires coherent(t),tally(t,ops)<i64::MAX,
        ensures ({
            let out=replay(t,ops);
            let n=raw_len(out);
            0<=n<=tally(t,ops) && (n==0 || stored(out,n)) && !stored(out,n+1)
        }),
    {
        let out=replay(t,ops);
        mixed_trace(t,ops,Key::Bool(false));
        count_trace(t,ops);
        count_bounds(out.array);
        count_bounds(out.sparse.values);
        gap_exists(out,live(out)+1);
        binary_border(out,0,gap(out,live(out)+1));
    }

    // A holey array can have a border above the live count. The
    // guarded preference is sound even for an arbitrary proposed hint.
    spec fn hinted_length(t:Mixed,n:int) -> int {
        if 0<=n<=i64::MAX && (n==0 || stored(t,n)) && (n==i64::MAX || !stored(t,n+1)) { n }
        else { raw_len(t) }
    }

    proof fn trace_hinted_border(t:Mixed,ops:Seq<Update>,candidate:int)
        requires coherent(t),tally(t,ops)<i64::MAX,
        ensures ({
            let out=replay(t,ops);
            let n=hinted_length(out,candidate);
            0<=n<=i64::MAX && (n==0 || stored(out,n)) && (n==i64::MAX || !stored(out,n+1))
        }),
    {
        trace_border(t,ops);
    }

    // A borrowed key probes only the sparse side, before or after
    // indexing. No dense slot can shadow a byte string.
    spec fn name_slot(t:Mixed,name:Seq<u8>) -> Option<int> {
        let keys=t.sparse.keys;
        let k=Key::Bytes(name);
        if t.sparse.indexed { find(build(keys),k) } else { scan(keys,k) }
    }

    proof fn borrowed_read(t:Mixed,name:Seq<u8>)
        requires coherent(t),
        ensures
            read(t.sparse.values,name_slot(t,name))==get(t,Key::Bytes(name)),
            match name_slot(t,name) {
                None => true,
                Some(i) => 0<=i<t.sparse.values.len() && t.sparse.keys[i]==Key::Bytes(name),
            },
    {
        index_refines_scan(t.sparse.keys,Key::Bytes(name));
        deferred_read(t.sparse,Key::Bytes(name));
    }
    // BEGIN LOOKUP
    // pub(crate) fn lookup_op(&self, base: Value, key: Value) -> Result<Operation> {
    //     if let (Value::Table(id), Value::Int(i)) = (&base, &key)
    //         && let Some(table) = super::TableSlot::get(&self.tables[*id])
    //         && let Some(value) = table.get_array(*i)
    //     {
    //         return Ok(Operation::Ready(value));
    //     }
    //     if let Value::Bytes(text) = &key {
    //         return self.lookup_text(base, text);
    //     }
    //     // Normalize once for all raw probes. The handler still receives
    //     // the original value, including nil, NaN and negative zero.
    //     let slot = Key::new(key.clone());
    //     self.lookup_chain(
    //         base,
    //         |id| slot.as_ref().and_then(|k| self.tables[id].get(k)),
    //         || key,
    //     )
    // }
    // END LOOKUP

    // BEGIN LOOKUP TEXT
    // pub(super) fn lookup_text(&self, base: Value, text: &super::Rc<Vec<u8>>) -> Result<Operation> {
    //     self.lookup_chain(
    //         base,
    //         |id| self.lookup_field(id, text),
    //         || Value::Bytes(text.clone()),
    //     )
    // }
    // END LOOKUP TEXT

    // BEGIN FIELD CONSTANT
    // pub(crate) fn lookup_constant(&self, r: &Frame, base: Value, n: usize) -> Result<Operation> {
    //     match r.function.proto.constants.get(n) {
    //         Some(Constant::Bytes(key)) => self.lookup_text(base, key),
    //         _ => Err("expected short string field name".into()),
    //     }
    // }
    // END FIELD CONSTANT
    // BEGIN REGISTER FIELD
    // fn read_index(vm: &mut Lua, r: &mut Frame, name: Opcode, ins: Instruction) -> Result<Option<Step>> {
    //     let (a, b, c) = (ins.a(), ins.b(), ins.c());
    //     let base = if name == Opcode::Gettabup {
    //         vm.upvalue(r, b)?
    //     } else {
    //         r.read(b)?
    //     };
    //     #[cfg(verus_keep_ghost)]
    //     proof_decl! { let ghost receiver = base; }
    //     let found = match name {
    //         Opcode::Gettable => vm.lookup_op(base, r.read(c)?),
    //         Opcode::Geti => vm.lookup_op(base, Value::Int(c as i64)),
    //         _ => {
    //             if name == Opcode::SelfOp {
    //                 r.write(a + 1, base.clone())?;
    //             }
    //             vm.lookup_constant(r, base, c)
    //         }
    //     };
    //     #[cfg(verus_keep_ghost)]
    //     proof_decl! { let ghost mid = *r; }
    //     let out = match found {
    //         Ok(operation) => finish(vm, r, operation, Destination::Register(a), None),
    //         Err(err) => Err(if name == Opcode::Gettabup {
    //             vm.upvalue_error(r, b, err)
    //         } else {
    //             vm.register_error(r, b, err)
    //         }),
    //     };
    //     #[cfg(verus_keep_ghost)]
    //     proof! {
    //         let reads_upvalue = name == Opcode::Gettabup;
    //         let log = if reads_upvalue { old(vm).log@.push(Ev::ReadUp(b)) } else { old(vm).log@ };
    //         let blame = if reads_upvalue { Blame::Upvalue(b) } else { Blame::Register(b) };
    //         let event = index_key(mid, name, ins, receiver)->0;
    //         let replies = index_answers(*old(vm));
    //         assert(index_request(replies, mid, event, found));
    //         assert(lookup_selected(replies, *vm, mid, *r, log, event, Destination::Register(a), blame, out)) by {
    //             assert(selected(log.push(event), found, *vm, mid, *r, Destination::Register(a), None, Some(blame), out));
    //         }
    //         if name == Opcode::SelfOp {
    //             assert(witness(mid));
    //             assert(self_call(*old(vm), *vm, *old(r), mid, *r, ins,
    //                 got(old(r).regs@, b as int)->Ok_0, out));
    //         }
    //     }
    //     out
    // }
    // END REGISTER FIELD

    // BEGIN LOOKUP CHAIN
    // pub(super) fn lookup_chain(
    //     &self,
    //     base: Value,
    //     probe: impl Fn(usize) -> Option<Value>,
    //     key: impl FnOnce() -> Value,
    // ) -> Result<Operation> {
    //     lookup_chain(self, base, probe, key)
    // }
    // END LOOKUP CHAIN

    // BEGIN LOOKUP ERRORS
    // pub(crate) fn index_error(&self, base: &Value) -> String {
    //     index_error(base)
    // }
    //
    // pub(crate) fn index_chain_error(&self) -> String {
    //     "'__index' chain too long; possible loop".into()
    // }
    // END LOOKUP ERRORS

    // BEGIN LOOKUP WALK
    // pub(crate) fn lookup_chain(
    //     vm: &Lua,
    //     root: Value,
    //     probe: impl Fn(usize) -> Option<Value>,
    //     key: impl FnOnce() -> Value,
    //     #[cfg(verus_keep_ghost)] key_view: Ghost<Value>,
    // ) -> Result<Operation> {
    //     let mut base = root;
    //     let mut hop = 0;
    //     macro_rules! found {
    //         ($reply:expr) => {{
    //             let out = $reply;
    //             #[cfg(verus_keep_ghost)]
    //             proof! { lookup_exit(index_answers(*vm), root, base, key_view@, hop as nat, out); }
    //             return out;
    //         }};
    //     }
    //     #[cfg_attr(verus_keep_ghost, verus_spec(
    //         invariant 0 <= hop <= 2000,
    //             forall |id: usize| probe.requires((id,)),
    //             forall |id: usize, v: Option<Value>| #[trigger] probe.ensures((id,), v) ==> v == index_raw(index_answers(*vm), id, key_view@),
    //             key.requires(()), forall |k: Value| #[trigger] key.ensures((), k) ==> k == key_view@,
    //             index_reached(index_answers(*vm), root, key_view@, hop as nat) == Some(base),
    //         decreases 2000 - hop,
    //     ))]
    //     while hop < 2000 {
    //         let raw = match base {
    //             Value::Table(id) => probe(id),
    //             _ => None,
    //         };
    //         if let Some(raw) = raw {
    //             found!(Ok(Operation::Ready(raw)));
    //         }
    //         match vm.metamethod(&base, "__index") {
    //             None if matches!(base, Value::Table(_)) => found!(Ok(Operation::Ready(Value::Nil))),
    //             None => found!(Err(vm.index_error(&base))),
    //             Some(f @ (Value::Function(_) | Value::Native(_))) => {
    //                 found!(Ok(Operation::Call(f, vec![base, key()], "index")));
    //             }
    //             Some(other) => base = other,
    //         }
    //         hop += 1;
    //     }
    //     // Each redirect ends with a raw lookup. The final one can
    //     // still hit, but cannot start another metamethod dispatch.
    //     let raw = match base {
    //         Value::Table(id) => probe(id),
    //         _ => None,
    //     };
    //     if let Some(raw) = raw {
    //         found!(Ok(Operation::Ready(raw)));
    //     }
    //     found!(Err(vm.index_chain_error()));
    // }
    // END LOOKUP WALK

    // BEGIN ASSIGN
    // pub(crate) fn assign_op(&mut self, base: Value, key: Value, value: Value) -> Result<Operation> {
    //     let (slot, number) = assignment_key(key);
    //     self.assign_slot(base, slot, number, value)
    // }
    // END ASSIGN

    // BEGIN RAW SET
    // pub(super) fn raw_set(
    //     &mut self,
    //     id: usize,
    //     key: Key,
    //     value: Value,
    //     integer_api: bool,
    // ) -> Result<()> {
    //     let old = self.tables[id].newindex_unknown;
    //     self.checked_set(id, key, value)?;
    //     self.tables[id].newindex_unknown = !integer_api || old;
    //     Ok(())
    // }
    // END RAW SET

    // BEGIN ASSIGN SLOT
    // fn assign_slot(
    //     &mut self,
    //     base: Value,
    //     slot: Slot,
    //     number: Option<f64>,
    //     value: Value,
    // ) -> Result<Operation> {
    //     assign_chain(self, base, (slot, number), value)
    // }
    //
    // #[inline]
    // pub(crate) fn assignment_replace_live(
    //     &mut self,
    //     id: usize,
    //     key: &AssignmentKey,
    //     value: &mut Value,
    // ) -> bool {
    //     #[cfg(feature = "c-host")]
    //     if self.peer.is_some() {
    //         return false;
    //     }
    //     let Ok(key) = &key.0 else { return false };
    //     if matches!(value, Value::Nil) {
    //         return false;
    //     }
    //     let Some(table) = super::TableSlot::get_mut(&mut self.tables[id]) else {
    //         return false;
    //     };
    //     let Some(slot) = table.live_overwrite_slot(key) else {
    //         return false;
    //     };
    //     self.collector.store(id, key, value);
    //     *slot = std::mem::replace(value, Value::Nil);
    //     true
    // }
    //
    // pub(crate) fn assignment_existing(&self, id: usize, key: &AssignmentKey) -> bool {
    //     key.0
    //         .as_ref()
    //         .is_ok_and(|key| self.tables[id].contains_key(key))
    // }
    //
    // pub(crate) fn assignment_method(&self, base: &Value) -> (Option<usize>, Option<Value>) {
    //     // Keep the same raw metatable for the negative-cache update.
    //     let metatable = self.raw_metatable(base);
    //     let handler = metatable.and_then(|mt| {
    //         let table = &self.tables[mt];
    //         if table.newindex_unknown {
    //             table.get_name(b"__newindex")
    //         } else {
    //             None
    //         }
    //     });
    //     (metatable, handler)
    // }
    //
    // pub(crate) fn assignment_overwrite(
    //     &mut self,
    //     id: usize,
    //     key: AssignmentKey,
    //     value: Value,
    // ) -> Result<()> {
    //     self.set(id, key.0?, value);
    //     Ok(())
    // }
    //
    // pub(crate) fn assignment_missing(
    //     &mut self,
    //     id: usize,
    //     meta: Option<usize>,
    //     key: AssignmentKey,
    //     value: Value,
    // ) -> Result<()> {
    //     let mut cached = true;
    //     if let Some(mt) = meta {
    //         cached = !self.tables[mt].newindex_unknown;
    //         self.tables[mt].newindex_unknown = false;
    //     }
    //     let key = key.0?;
    //     // Slow assignment invalidates the target cache; insert also
    //     // invalidates when it adds sparse fields.
    //     let invalidate = !cached
    //         || (matches!(key, Key::Bytes(_)) && value != Value::Nil)
    //         || !self.tables[id].fast_vacancy(&key, value == Value::Nil);
    //     self.checked_set(id, key, value)?;
    //     self.tables[id].newindex_unknown |= invalidate;
    //     Ok(())
    // }
    //
    // pub(crate) fn assignment_vacancy(&self, id: usize, key: &AssignmentKey, value: &Value) -> bool {
    //     key.0.as_ref().is_ok_and(|key| {
    //         self.metatables
    //             .get(&id)
    //             .is_none_or(|&mt| !self.tables[mt].newindex_unknown)
    //             && self.tables[id].fast_vacancy(key, *value == Value::Nil)
    //     })
    // }
    //
    // pub(crate) fn assignment_fast_insert(
    //     &mut self,
    //     id: usize,
    //     key: AssignmentKey,
    //     value: Value,
    // ) -> Result<()> {
    //     self.checked_set(id, key.0?, value)
    // }
    //
    // pub(crate) fn assignment_callback_key(&self, key: &AssignmentKey) -> Value {
    //     callback_key(&key.0, key.1)
    // }
    //
    // pub(crate) fn assignment_chain_error(&self) -> String {
    //     "'__newindex' chain too long; possible loop".into()
    // }
    // END ASSIGN SLOT

    // BEGIN GLOBAL READ
    // pub(super) fn lookup(self, target: &[u8]) -> Option<Value> {
    //     if !(2..=14).contains(&target.len()) {
    //         return None;
    //     }
    //     let i = usize::from(GLOBAL_HINTS[global_bucket(target)]);
    //     let &(name, field) = self.fields().get(i)?;
    //     if name.as_bytes() == target {
    //         Self::value(name, field)
    //     } else {
    //         None
    //     }
    // }
    // END GLOBAL READ
    // BEGIN GLOBAL VALUE
    // fn value(name: &'static str, field: GlobalField) -> Option<Value> {
    //     match field {
    //         GlobalField::Table(module) => Some(Value::Table(module.id())),
    //         GlobalField::Native => Some(Value::Native(name)),
    //         GlobalField::Argument => Some(Value::Table(Self::ARGUMENT_ID)),
    //         // Version reads need the same shared string as rawget.
    //         GlobalField::Version => None,
    //     }
    // }
    // END GLOBAL VALUE
    // BEGIN GLOBAL ARGS
    // pub fn set_arg_strings(
    //     &mut self,
    //     args: impl Iterator<Item = Rc<Vec<u8>>>,
    //     script_index: usize,
    // ) {
    //     let id = self.alloc();
    //     for (index, arg) in args.enumerate() {
    //         let position = (index as i64).wrapping_sub(script_index as i64);
    //         let value = Value::Bytes(arg);
    //         self.collector.store(id, &Key::Int(position), &value);
    //         self.tables[id].install_argument(position, value);
    //     }
    //     if self.initial_globals.can_add_arguments(id) && TableSlot::get(&self.tables[0]).is_none() {
    //         self.collector
    //             .store(0, &Key::literal(b"arg"), &Value::Table(id));
    //         self.initial_globals = storage::Globals::Arguments;
    //         self.tables[0] = self.initial_globals.slot();
    //     } else {
    //         self.publish_field(0, b"arg", Value::Table(id));
    //     }
    // }
    // END GLOBAL ARGS
    // BEGIN NATIVE CANDIDATE
    // fn lookup(&self, key: &[u8]) -> Option<&'static str> {
    //     if key.is_empty() || key.len() > 12 {
    //         return None;
    //     }
    //     let i = usize::from(self.directory[native_bucket(key, 0)]);
    //     let &field = self.fields.get(i)?;
    //     (field.as_bytes().get(self.name.len() + 1..) == Some(key)).then_some(field)
    // }
    // END NATIVE CANDIDATE
    // BEGIN NATIVE BUCKET
    // const fn native_bucket(bytes: &[u8], start: usize) -> usize {
    //     let n = bytes.len() - start;
    //     (8 * n + 5 * bytes[start] as usize + bytes[start + n / 2] as usize) % 128
    // }
    // END NATIVE BUCKET
    // BEGIN NATIVE INDEX
    // const fn native_directory(fields: &[&str], start: usize) -> [u8; 128] {
    //     let mut slots = [u8::MAX; 128];
    //     let mut i = 0;
    //     while i < fields.len() {
    //         let name = fields[i].as_bytes();
    //         assert!(name.len() > start && name.len() <= start + 12);
    //         let slot = native_bucket(name, start);
    //         assert!(slots[slot] == u8::MAX);
    //         slots[slot] = i as u8;
    //         i += 1;
    //     }
    //     slots
    // }
    // END NATIVE INDEX
    // BEGIN GLOBAL DIRECTORY
    // static GLOBAL_HINTS: [u8; 128] = {
    //     let mut hints = [u8::MAX; 128];
    //     let mut i = 0;
    //     while i < GLOBAL_FIELDS.len() {
    //         let name = GLOBAL_FIELDS[i].0.as_bytes();
    //         assert!(name.len() >= 2 && name.len() <= 14);
    //         let bucket = global_bucket(name);
    //         assert!(hints[bucket] == u8::MAX);
    //         hints[bucket] = i as u8;
    //         i += 1;
    //     }
    //     hints
    // };
    // END GLOBAL DIRECTORY
    // BEGIN MATH CONSTANTS
    // fn math_fields() -> [(&'static [u8], Value); 4] {
    //     [
    //         (b"pi", Value::Float(std::f64::consts::PI)),
    //         (b"huge", Value::Float(f64::INFINITY)),
    //         (b"maxinteger", Value::Int(i64::MAX)),
    //         (b"mininteger", Value::Int(i64::MIN)),
    //     ]
    // }
    // END MATH CONSTANTS
    // BEGIN MATH INSTALL
    // fn math_constants(table: &mut Table) {
    //     for (field, value) in math_fields() {
    //         table.insert(Key::literal(field), value);
    //     }
    // }
    // END MATH INSTALL
    // BEGIN NATIVE READ
    // fn lookup_field(&self, id: usize, key: &[u8]) -> Option<Value> {
    //     let slot = &self.tables[id];
    //     if let Some(table) = TableSlot::get(slot) {
    //         return table.get_name(key);
    //     }
    //     if id == 0 {
    //         let value = self.initial_globals.lookup(key);
    //         if value.is_some() || key != b"_VERSION" {
    //             return value;
    //         }
    //     }
    //     // Embedded states do not reserve the command's OS slot: the
    //     // first guest allocation can have exactly that ID.
    //     if self.original_libraries
    //         && (id != Builtin::Os.id()
    //             || !matches!(self.initial_globals, storage::Globals::Embedded))
    //         && let Some(module) = library(id)
    //     {
    //         if let Some(field) = module.lookup(key) {
    //             return Some(Value::Native(field));
    //         }
    //         if id == Builtin::Math.id() {
    //             return math_fields()
    //                 .into_iter()
    //                 .find_map(|(name, value)| (name == key).then_some(value));
    //         }
    //         if id == Builtin::Io.id() {
    //             return match key {
    //                 b"stderr" => Some(Value::Userdata(Builtin::Stderr.id())),
    //                 b"stdout" => Some(Value::Userdata(Builtin::Stdout.id())),
    //                 _ => None,
    //             };
    //         }
    //         if id != Builtin::Utf8.id() || key != b"charpattern" {
    //             return None;
    //         }
    //     }
    //     slot.get_name(key)
    // }
    // END NATIVE READ
    // BEGIN RAW READ
    // fn get(&self, id: usize, key: Value) -> Value {
    //     // Raw reads share the same deferred fields as a first __index
    //     // probe. Never follow a metatable after a miss.
    //     if let Value::Bytes(text) = &key {
    //         return self.lookup_field(id, text).unwrap_or(Value::Nil);
    //     }
    //     Key::new(key)
    //         .and_then(|k| self.tables[id].get(&k))
    //         .unwrap_or(Value::Nil)
    // }
    // END RAW READ

    // BEGIN RECYCLE
    // fn alloc(&mut self) -> usize {
    //     let (id, reused) = allocate_slot(&mut self.free_tables, &mut self.tables);
    //     if reused && id <= Builtin::Os.id() {
    //         self.original_libraries = false;
    //     }
    //     id
    // }
    // END RECYCLE

    // BEGIN IDENTIFIER
    // fn lookup_identifier(&self, base: Value, name: &str) -> Result<meta::Operation> {
    //     // Redirects can keep borrowing the name. Only a guest callback
    //     // can retain its key or suspend with it on the stack.
    //     self.lookup_chain(
    //         base,
    //         |id| self.lookup_field(id, name.as_bytes()),
    //         || bytes(name),
    //     )
    // }
    // END IDENTIFIER

    // BEGIN FAST VACANCY
    // pub(super) fn fast_vacancy(&self, key: &Key, erase: bool) -> bool {
    //     let bytes = match key {
    //         Key::Bytes(s) => Some(s.as_slice().len()),
    //         _ => None,
    //     };
    //     fast_placement(
    //         Self::offset(key),
    //         bytes,
    //         erase,
    //         self.array.capacity(),
    //         (
    //             self.sparse.len(),
    //             self.sparse.capacity(),
    //             self.index_capacity(),
    //         ),
    //         !erase && bytes.is_some() && self.sparse_slot(key).is_none(),
    //     )
    // }
    // END FAST VACANCY

    mod chunk {
        pub(crate) const MAX_SHORT_STRING: usize = 40;
    }

    struct Capacity { array:nat, entries:nat, index:nat }

    spec fn fits(t:Mixed,k:Key,v:Option<int>,c:Capacity) -> bool {
        match k {
            Key::Int(i) => 1<=i<=c.array,
            Key::Bytes(bytes) => bytes.len()<=40 && (v.is_none() || (
                t.sparse.keys.len()<c.entries && t.sparse.keys.len()<c.index &&
                !build(t.sparse.keys).contains_key(k)
            )),
            _ => false,
        }
    }

    // A fast write cannot require enlarging the array, entry vector or
    // index. A tombstone may still be indexed, so count keys, not lives.
    proof fn fits_without_growth(t:Mixed,k:Key,v:Option<int>,c:Capacity)
        requires
            coherent(t),t.array.len()<=c.array,c.array<=i64::MAX,
            t.sparse.keys.len()<=c.entries,t.sparse.keys.len()<=c.index,
            fits(t,k,v,c),
        ensures ({
            let after=advance(t,Update::Write(k,v,0,c.array,t.sparse.keys.len()==c.entries));
            after.array.len()<=c.array && after.sparse.keys.len()<=c.entries &&
                after.sparse.keys.len()<=c.index
        }),
    {
        let full=t.sparse.keys.len()==c.entries;
        let ready=prepare_write(t,k,v,c.array,full);
        let after=modify(ready,k,v,0);
        if v.is_none() {
            assert(ready==t);
            assert(after.sparse.keys==t.sparse.keys);
        } else if k is Bytes {
            assert(ready==t);
            assert(!build(t.sparse.keys).contains_key(k));
            assert(after.sparse.keys.len()==t.sparse.keys.len()+1);
        } else {
            assert(k is Int);
            if offset(k)>=t.array.len() {
                let n=(offset(k)+1-t.array.len()) as nat;
                pad_prefix(t,n,k);
                grow_keys(t,n);
            }
            assert(dense(ready,k));
        }
    }

    proof fn grow_keys(t:Mixed,n:nat)
        ensures grow(t,n).sparse.keys==t.sparse.keys,
        decreases n,
    {
        if n>0 { grow_keys(t,(n-1) as nat); }
    }

    // The arguments passed by Table::fast_vacancy are projections of
    // the actual key, the optional tombstone index and the reservations.
    proof fn placement_refines(t:Mixed,k:Key,v:Option<int>,c:Capacity,
                               i:Option<usize>,bytes:Option<usize>,vacant:bool)
        requires
            valid(t.sparse),
            i==if 0<=offset(k)<=usize::MAX { Some(offset(k) as usize) } else { None },
            bytes==match k {
                Key::Bytes(s) => Some(s.len() as usize),
                _ => None,
            },
            match k { Key::Bytes(s) => s.len()<=usize::MAX, _ => true },
            c.array<=usize::MAX,
            vacant==(!v.is_none() && bytes.is_some() && !build(t.sparse.keys).contains_key(k)),
        ensures fits(t,k,v,c)==match i {
            Some(n) => n<c.array,
            None => match bytes {
                Some(n) => n<=40 && (v.is_none() || (
                    t.sparse.keys.len()<c.entries && t.sparse.keys.len()<c.index && vacant
                )),
                None => false,
            },
        },
    {
        match k { Key::Int(_)=>{},Key::Bytes(_)=>{},_=>{} }
    }

    // Track a metatable through the same updates used above. The named
    // handler is an arbitrary byte sequence, so no numeric key aliases it.
    // Every newly added or revived sparse field invalidates the negative
    // cache. The extra flag permits additional invalidations (rawset).
    struct Cached { table:Mixed, unknown:bool }
    enum CacheOp { Probe, Mutate(Update,bool) }

    spec fn changed(c:Cached,name:Seq<u8>,op:CacheOp) -> Cached {
        match op {
            CacheOp::Probe => Cached {
                unknown:get(c.table,Key::Bytes(name)).is_some(), ..c
            },
            CacheOp::Mutate(update,extra) => {
                let added=match update {
                    Update::Write(k,Some(_),_,_,_) => k is Bytes && get(c.table,k).is_none(),
                    _ => false,
                };
                Cached { table:advance(c.table,update), unknown:c.unknown || added || extra }
            },
        }
    }

    spec fn tracked(t:Cached,name:Seq<u8>,ops:Seq<CacheOp>) -> Cached
        decreases ops.len(),
    {
        if ops.len()==0 { t } else {
            changed(tracked(t,name,ops.drop_last()),name,ops.last())
        }
    }

    spec fn safe_cache(t:Cached,name:Seq<u8>) -> bool {
        coherent(t.table) && (t.unknown || get(t.table,Key::Bytes(name)).is_none())
    }

    proof fn cache_sound(t:Cached,name:Seq<u8>,ops:Seq<CacheOp>)
        requires safe_cache(t,name),
        ensures safe_cache(tracked(t,name,ops),name),
        decreases ops.len(),
    {
        if ops.len()>0 {
            cache_sound(t,name,ops.drop_last());
            let prev=tracked(t,name,ops.drop_last());
            let key=Key::Bytes(name);
            if let CacheOp::Mutate(update,extra)=ops.last() {
                reveal_with_fuel(replay,2);
                reveal_with_fuel(last_write,2);
                let once=seq![update];
                assert(once.len()==1 && once.last()==update);
                assert(once.drop_last() =~= Seq::<Update>::empty());
                mixed_trace(prev.table,once,key);
                assert(replay(prev.table,once)==advance(prev.table,update));
                let out=changed(prev,name,ops.last());
                assert(coherent(out.table));
                if !out.unknown {
                    assert(!prev.unknown);
                    assert(get(prev.table,key).is_none());
                    if let Update::Write(k,v,_,_,_)=update {
                        if k==key { assert(k is Bytes); assert(v.is_none()); }
                    }
                    assert(last_write(get(prev.table,key),once,key).is_none());
                }
            }
        }
    }

    proof fn initial_cache(name:Seq<u8>,ops:Seq<CacheOp>)
        ensures ({
            let after=tracked(Cached {table:blank(),unknown:false},name,ops);
            !after.unknown ==> get(after.table,Key::Bytes(name)).is_none()
        }),
    {
        fresh(0,Key::Bytes(name));
        cache_sound(Cached {table:blank(),unknown:false},name,ops);
    }

    // A negative hit skips the raw table read. Otherwise the borrowed
    // name probe above must return the current handler after any updates.
    spec fn cached_read(t:Cached,name:Seq<u8>) -> Option<int> {
        if t.unknown { read(t.table.sparse.values,name_slot(t.table,name)) }
        else { None }
    }

    proof fn cached_dispatch(t:Cached,name:Seq<u8>,ops:Seq<CacheOp>)
        requires safe_cache(t,name),
        ensures ({
            let after=tracked(t,name,ops);
            cached_read(after,name)==get(after.table,Key::Bytes(name))
        }),
    {
        cache_sound(t,name,ops);
        let after=tracked(t,name,ops);
        borrowed_read(after.table,name);
    }

    // A target is a table or another value with its two raw handlers.
    // Method selection does not execute guest code. The original key
    // identity is separate from its optional normalized storage slot.
    enum Handler { Missing, Callable(int), Forward(int) }
    struct Target {
        table:Option<Mixed>,
        index:Handler,
        newindex:Handler,
        capacity:Capacity,
        cached_absent:bool,
    }
    type Targets = spec_fn(int) -> Target;
    enum Access { Read, Write(Option<int>) }
    struct Query { original:int, slot:Option<Key>, access:Access }
    enum Reply {
        Read(Option<int>),
        Commit(int,Key,Option<int>),
        Invoke(int,int,int,Access),
        InvalidKey,
        NotIndexable,
        Limit,
    }

    spec fn handler(t:Target,q:Query) -> Handler {
        if q.access is Read { t.index } else { t.newindex }
    }

    spec fn raw(t:Target,q:Query) -> Option<int> {
        match (t.table,q.slot) {
            (Some(table),Some(k)) => get(table,k),
            _ => None,
        }
    }

    spec fn redirect(t:Target,q:Query) -> bool {
        raw(t,q).is_none() && handler(t,q) is Forward
    }

    spec fn next_target(t:Target,q:Query) -> int {
        match handler(t,q) { Handler::Forward(id) => id, _ => 0 }
    }

    // One raw hit or a missing handler ends the lookup. In particular,
    // a missing handler checks the receiver before rejecting a bad key.
    spec fn direct(t:Target,id:int,q:Query) -> Reply {
        if t.table.is_none() { Reply::NotIndexable }
        else {
            match q.access {
                Access::Read => Reply::Read(raw(t,q)),
                Access::Write(v) => match q.slot {
                    Some(k) => Reply::Commit(id,k,v),
                    None => Reply::InvalidKey,
                },
            }
        }
    }

    spec fn terminal(t:Target,id:int,q:Query) -> Reply {
        if raw(t,q).is_some() { direct(t,id,q) }
        else {
            match handler(t,q) {
                Handler::Callable(f) => Reply::Invoke(f,id,q.original,q.access),
                _ => direct(t,id,q),
            }
        }
    }

    // A redirect ends in a raw probe, even when no more handlers
    // may be inspected. An absent key requires both a known missing
    // handler and an available fast placement in the current storage.
    spec fn final_probe(t:Target,id:int,q:Query) -> Reply {
        if raw(t,q).is_some() { direct(t,id,q) }
        else {
            match (t.table,t.newindex,q.slot,q.access) {
                (Some(table),Handler::Missing,Some(k),Access::Write(v))
                    if t.cached_absent && fits(table,k,v,t.capacity) => Reply::Commit(id,k,v),
                _ => Reply::Limit,
            }
        }
    }

    spec fn resolve(heap:Targets,id:int,q:Query,fuel:nat) -> Reply
        decreases fuel,
    {
        let t=heap(id);
        if fuel==0 { final_probe(t,id,q) }
        else if raw(t,q).is_some() { direct(t,id,q) }
        else {
            match handler(t,q) {
                Handler::Missing => direct(t,id,q),
                Handler::Callable(f) => Reply::Invoke(f,id,q.original,q.access),
                Handler::Forward(other) => resolve(heap,other,q,(fuel-1) as nat),
            }
        }
    }

    // An independent forward walk describes the receiver at probe n.
    spec fn receiver(heap:Targets,id:int,q:Query,n:nat) -> int
        decreases n,
    {
        if n==0 { id }
        else { receiver(heap,next_target(heap(id),q),q,(n-1) as nat) }
    }

    spec fn forwarded(heap:Targets,id:int,q:Query,n:nat) -> bool {
        forall|i:nat| i<n ==> redirect(heap(#[trigger] receiver(heap,id,q,i)),q)
    }

    proof fn tail_forwarded(heap:Targets,id:int,q:Query,n:nat)
        requires n>0,forwarded(heap,id,q,n),
        ensures
            redirect(heap(id),q),
            forwarded(heap,next_target(heap(id),q),q,(n-1) as nat),
    {
        assert(receiver(heap,id,q,0)==id);
        let other=next_target(heap(id),q);
        assert forall|i:nat| i<n-1 implies redirect(heap(#[trigger] receiver(heap,other,q,i)),q) by {
            assert(receiver(heap,other,q,i)==receiver(heap,id,q,i+1));
            assert(redirect(heap(receiver(heap,id,q,i+1)),q));
        }
    }

    proof fn first_terminal(heap:Targets,id:int,q:Query,n:nat,fuel:nat)
        requires
            n<fuel,forwarded(heap,id,q,n),
            !redirect(heap(receiver(heap,id,q,n)),q),
        ensures ({
            let final_id=receiver(heap,id,q,n);
            resolve(heap,id,q,fuel)==terminal(heap(final_id),final_id,q)
        }),
        decreases n,
    {
        if n>0 {
            tail_forwarded(heap,id,q,n);
            first_terminal(heap,next_target(heap(id),q),q,(n-1) as nat,(fuel-1) as nat);
        }
    }

    proof fn chain_limit(heap:Targets,id:int,q:Query,fuel:nat)
        requires forwarded(heap,id,q,fuel),
        ensures ({
            let last=receiver(heap,id,q,fuel);
            resolve(heap,id,q,fuel)==final_probe(heap(last),last,q)
        }),
        decreases fuel,
    {
        if fuel>0 {
            tail_forwarded(heap,id,q,fuel);
            chain_limit(heap,next_target(heap(id),q),q,(fuel-1) as nat);
        }
    }

    proof fn last_read(heap:Targets,id:int,q:Query)
        requires forwarded(heap,id,q,2000),q.access is Read,
        ensures ({
            let value=raw(heap(receiver(heap,id,q,2000)),q);
            resolve(heap,id,q,2000)==if value.is_some() { Reply::Read(value) } else { Reply::Limit }
        }),
    {
        chain_limit(heap,id,q,2000);
    }

    proof fn callback_before_error(heap:Targets,id:int,q:Query,n:nat,f:int)
        requires
            q.slot.is_none(),n<2000,forwarded(heap,id,q,n),
            handler(heap(receiver(heap,id,q,n)),q)==Handler::Callable(f),
        ensures resolve(heap,id,q,2000)==Reply::Invoke(f,receiver(heap,id,q,n),q.original,q.access),
    {
        first_terminal(heap,id,q,n,2000);
    }

    proof fn write_target(heap:Targets,id:int,q:Query,fuel:nat,target:int,k:Key,v:Option<int>)
        requires resolve(heap,id,q,fuel)==Reply::Commit(target,k,v),
        ensures
            heap(target).table.is_some(),q.slot==Some(k),q.access==Access::Write(v),
            raw(heap(target),q).is_some() || heap(target).newindex==Handler::Missing,
        decreases fuel,
    {
        if fuel>0 && redirect(heap(id),q) {
            write_target(heap,next_target(heap(id),q),q,(fuel-1) as nat,target,k,v);
        }
    }

    proof fn committed_read(heap:Targets,id:int,q:Query,target:int,t:Mixed,k:Key,v:Option<int>,
                             cap:nat,full:bool,h:nat,query:Key)
        requires
            resolve(heap,id,q,2000)==Reply::Commit(target,k,v),
            heap(target).table==Some(t),coherent(t),
        ensures
            q.slot==Some(k),q.access==Access::Write(v),
            get(advance(t,Update::Write(k,v,h,cap,full)),query)==
                if query==k { v } else { get(t,query) },
    {
        write_target(heap,id,q,2000,target,k,v);
        prepared(t,k,v,cap,full,query);
        mixed_write(prepare_write(t,k,v,cap,full),k,v,h,query);
    }

    proof fn fast_identifier(heap:Targets,id:int,t:Mixed,name:Seq<u8>,original:int)
        requires
            heap(id).table==Some(t),coherent(t),
            read(t.sparse.values,name_slot(t,name)).is_some() || heap(id).index==Handler::Missing,
        ensures
            resolve(heap,id,Query { original,slot:Some(Key::Bytes(name)),access:Access::Read },2000)
                ==Reply::Read(read(t.sparse.values,name_slot(t,name))),
    {
        borrowed_read(t,name);
    }

    // An identifier can stay borrowed across all redirects, including
    // the last permitted raw probe. Only an actual call receives a key.
    proof fn forwarded_identifier(heap:Targets,id:int,q:Query,n:nat,t:Mixed,name:Seq<u8>)
        requires
            q.access is Read,q.slot==Some(Key::Bytes(name)),
            n<=2000,forwarded(heap,id,q,n),
            heap(receiver(heap,id,q,n)).table==Some(t),coherent(t),
            read(t.sparse.values,name_slot(t,name)).is_some(),
        ensures
            resolve(heap,id,q,2000)==Reply::Read(read(t.sparse.values,name_slot(t,name))),
    {
        borrowed_read(t,name);
        assert(raw(heap(receiver(heap,id,q,n)),q).is_some());
        if n==2000 { last_read(heap,id,q); }
        else { first_terminal(heap,id,q,n,2000); }
    }

    proof fn forwarded_callback(heap:Targets,id:int,q:Query,n:nat,f:int)
        requires
            q.access is Read,n<2000,forwarded(heap,id,q,n),
            raw(heap(receiver(heap,id,q,n)),q).is_none(),
            heap(receiver(heap,id,q,n)).index==Handler::Callable(f),
        ensures
            resolve(heap,id,q,2000)==Reply::Invoke(f,receiver(heap,id,q,n),q.original,q.access),
    {
        first_terminal(heap,id,q,n,2000);
    }

    // BEGIN BYTE VIEW
    // pub(super) fn as_slice(&self) -> &[u8] {
    //     match self {
    //         Self::Borrowed(s) => s,
    //         Self::Shared(s) => s.as_slice(),
    //     }
    // }
    // END BYTE VIEW

    // BEGIN BYTE EQUALITY
    // fn eq(&self, other: &Self) -> bool {
    //     self.as_slice() == other.as_slice()
    // }
    // END BYTE EQUALITY

    // BEGIN BYTE HASH
    // fn hash<H: Hasher>(&self, state: &mut H) {
    //     self.as_slice().hash(state);
    // }
    // END BYTE HASH

    // BEGIN RETAIN
    // pub(super) fn retain(&mut self, mut keep: impl FnMut(&Key, &Value) -> bool) {
    //     self.materialize();
    //     for (i, value) in self.array.iter_mut().enumerate() {
    //         if *value != Value::Nil && !keep(&Key::Int(growth::slot_key(i)), value) {
    //             self.live -= 1;
    //             *value = Value::Nil;
    //         }
    //     }
    //     for (key, value) in &mut self.sparse {
    //         if *value != Value::Nil && !keep(key, value) {
    //             self.holes += 1;
    //             self.live -= 1;
    //             *value = Value::Nil;
    //         }
    //     }
    // }
    // END RETAIN

    // Any fixed hash projection on normalized keys is permitted. The
    // bucket probe still compares complete keys and must ignore unrelated
    // entries in the same bucket. No distinct-hash premise is needed.
    type Projection = spec_fn(Key) -> int;

    spec fn probe(keys:Fields,q:Key,h:Projection) -> Option<int>
        decreases keys.len(),
    {
        if keys.len()==0 { None }
        else if h(keys.last())==h(q) && keys.last()==q { Some(keys.len()-1) }
        else { probe(keys.drop_last(),q,h) }
    }

    proof fn probe_refines(keys:Fields,q:Key,h:Projection)
        ensures probe(keys,q,h)==find(build(keys),q),
        decreases keys.len(),
    {
        if keys.len()>0 { probe_refines(keys.drop_last(),q,h); }
    }

    // Record the decisions of retain's stateful predicate by physical
    // position. Bits at pre-existing holes do not affect the result.
    type Decisions = Seq<bool>;
    spec fn mask(vs:Values,keep:Decisions) -> Values
        recommends vs.len()==keep.len(),
    {
        Seq::new(vs.len(),|i:int| if keep[i] { vs[i] } else { None })
    }

    spec fn removed(vs:Values,keep:Decisions) -> int
        recommends vs.len()==keep.len()
        decreases vs.len(),
    {
        if vs.len()==0 { 0 } else {
            removed(vs.drop_last(),keep.drop_last()) +
                if keep.last() { 0 } else { present(vs.last()) }
        }
    }

    proof fn count_mask(vs:Values,keep:Decisions)
        requires vs.len()==keep.len(),
        ensures
            0<=removed(vs,keep)<=occupied(vs),
            occupied(mask(vs,keep))+removed(vs,keep)==occupied(vs),
        decreases vs.len(),
    {
        if vs.len()>0 {
            count_mask(vs.drop_last(),keep.drop_last());
            assert(mask(vs,keep).drop_last() =~= mask(vs.drop_last(),keep.drop_last()));
            assert(mask(vs,keep).last()==if keep.last() { vs.last() } else { None });
        }
    }

    spec fn retain_sparse(s:State,keep:Decisions) -> State {
        State {values:mask(s.values,keep),..s}
    }

    spec fn kept(s:State,keep:Decisions,q:Key) -> bool {
        match find(build(s.keys),q) {
            None => false,
            Some(i) => keep[i],
        }
    }

    proof fn sparse_filter(s:State,keep:Decisions,q:Key)
        requires valid(s),keep.len()==s.values.len(),
        ensures
            valid(retain_sparse(s,keep)),
            observe(retain_sparse(s,keep),q)==if kept(s,keep,q) { observe(s,q) } else { None },
    {
        let next=retain_sparse(s,keep);
        index_refines_scan(s.keys,q);
        deferred_read(s,q);
        deferred_read(next,q);
        if let Some(i)=scan(s.keys,q) {
            assert(next.values[i]==if keep[i] { s.values[i] } else { None });
        }
    }

    spec fn retain(t:Mixed,d:Decisions,s:Decisions) -> Mixed {
        Mixed {array:mask(t.array,d),sparse:retain_sparse(t.sparse,s)}
    }

    spec fn selected(t:Mixed,d:Decisions,s:Decisions,q:Key) -> bool {
        if dense(t,q) { d[offset(q)] } else { kept(t.sparse,s,q) }
    }

    proof fn retain_refines(t:Mixed,d:Decisions,s:Decisions,q:Key)
        requires coherent(t),d.len()==t.array.len(),s.len()==t.sparse.values.len(),
        ensures ({
            let next=retain(t,d,s);
            coherent(next) &&
            get(next,q)==(if selected(t,d,s,q) { get(t,q) } else { None }) &&
            live(next)+removed(t.array,d)+removed(t.sparse.values,s)==live(t) &&
            holes(next.sparse)==holes(t.sparse)+removed(t.sparse.values,s) &&
            next.sparse.keys==t.sparse.keys && next.sparse.indexed==t.sparse.indexed
        }),
    {
        let next=retain(t,d,s);
        sparse_filter(t.sparse,s,q);
        count_mask(t.array,d);
        count_mask(t.sparse.values,s);
        assert forall|k:Key| #[trigger] dense(next,k) implies observe(next.sparse,k).is_none() by {
            assert(dense(t,k));
            sparse_filter(t.sparse,s,k);
        }
    }

    proof fn borrowed_after_filter(t:Cached,d:Decisions,s:Decisions,name:Seq<u8>,h:Projection)
        requires safe_cache(t,name),d.len()==t.table.array.len(),s.len()==t.table.sparse.values.len(),
        ensures ({
            let next=retain(t.table,d,s);
            let q=Key::Bytes(name);
            let slot=probe(next.sparse.keys,q,h);
            slot==name_slot(t.table,name) && slot==name_slot(next,name) &&
            read(next.sparse.values,slot)==(if selected(t.table,d,s,q) {
                get(t.table,q)
            } else { None }) &&
            safe_cache(Cached { table:next,..t },name)
        }),
    {
        let q=Key::Bytes(name);
        let next=retain(t.table,d,s);
        retain_refines(t.table,d,s,q);
        probe_refines(next.sparse.keys,q,h);
        index_refines_scan(next.sparse.keys,q);
        borrowed_read(next,name);
    }

    // BEGIN ITERATE
    // pub(super) fn next(&self, key: Option<Key>) -> Result<Option<(Key, Value)>> {
    //     if self.is_range() {
    //         let i = match key {
    //             None => 0,
    //             Some(key) => array_resume(Self::offset(&key), self.array.capacity(), self.live)
    //                 .ok_or("invalid key to 'next'")?,
    //         };
    //         return Ok((i < self.live).then(|| {
    //             let k = growth::slot_key(i);
    //             (Key::Int(k), Value::Int(k))
    //         }));
    //     }
    //     let (array, sparse) = match key {
    //         None => (0, 0),
    //         Some(k) => {
    //             let offset = Self::offset(&k);
    //             let prefix = self.array.len();
    //             if let Some(i) = offset.filter(|&i| i < prefix) {
    //                 (i + 1, 0)
    //             } else if let Some(i) = self.sparse_slot(&k) {
    //                 // A direct append can grow the array allocation over
    //                 // a still-sparse integer. Resume after its actual slot,
    //                 // including when the current entry has been deleted.
    //                 (prefix, i + 1)
    //             } else {
    //                 let start = array_resume(offset, self.array.capacity(), prefix)
    //                     .ok_or("invalid key to 'next'")?;
    //                 (start, 0)
    //             }
    //         }
    //     };
    //     Ok(self
    //         .entries_from(array, sparse)
    //         .next()
    //         .map(|(k, v)| (k, v.clone())))
    // }
    // END ITERATE

    // BEGIN SUFFIX
    // fn entries_from(&self, array: usize, sparse: usize) -> impl Iterator<Item = (Key, &Value)> {
    //     self.array[array..]
    //         .iter()
    //         .enumerate()
    //         .filter(|(_, v)| **v != Value::Nil)
    //         .map(move |(i, v)| (Key::Int(growth::slot_key(array + i)), v))
    //         .chain(
    //             self.sparse[sparse..]
    //                 .iter()
    //                 .filter(|(_, v)| *v != Value::Nil)
    //                 .map(|(k, v)| (k.clone(), v)),
    //         )
    // }
    // END SUFFIX

    // BEGIN RAW NEXT
    // fn raw_next(&self, id: usize, key: Value) -> Result<Option<(Key, Value)>> {
    //     let cursor = if key == Value::Nil {
    //         None
    //     } else {
    //         Some(Key::cursor(key).ok_or("invalid key to 'next'")?)
    //     };
    //     self.tables[id].next(cursor)
    // }
    // END RAW NEXT

    // BEGIN LUA NEXT
    // "next" => {
    //     let Value::Table(id) = first else {
    //         return self.base_argument(name, args, 1, Some("table"));
    //     };
    //     args.truncate(2);
    //     let pair = match self.raw_next(id, at(&args, 1)) {
    //         Ok(pair) => pair,
    //         Err(message) => return self.primitive_failure(args, message),
    //     };
    //     if let Some((k, v)) = pair {
    //         return Ok(vec![k.value(), v]);
    //     }
    //     Value::Nil
    // }
    // END LUA NEXT

    // BEGIN LUA RAWSET
    // "rawset" => {
    //     let Value::Table(id) = first else {
    //         return self.base_argument(name, args, 1, Some("table"));
    //     };
    //     // Validate both arguments before normalizing the key or
    //     // mutating the table. An omitted value is not deletion.
    //     if args.len() < 3 {
    //         let index = args.len() + 1;
    //         return self.base_argument(name, args, index, None);
    //     }
    //     args.truncate(3);
    //     let key = match Key::writable(at(&args, 1)) {
    //         Ok(key) => key,
    //         Err(message) => return self.primitive_failure(args, message.into()),
    //     };
    //     if let Err(message) = self.raw_set(id, key, at(&args, 2), false) {
    //         return self.primitive_failure(args, message);
    //     }
    //     Value::Table(id)
    // }
    // END LUA RAWSET

    // BEGIN LUA IPAIRSAUX
    // fn native_ipairs_next(&mut self, mut args: Values, caller: Option<gc::Mark>) -> Result<Values> {
    //     const NAME: &str = "ipairsaux";
    //     let index = match crate::stdlib::integer(&at(&args, 1)) {
    //         Ok(number) => Value::Int(number.wrapping_add(1)),
    //         Err(reason) => return self.base_integer_error(NAME, args, 2, &reason),
    //     };
    //     let (index, value) = match self.lookup_op(at(&args, 0), index.clone()) {
    //         Ok(meta::Operation::Ready(value)) => (index, value),
    //         Ok(meta::Operation::Call(method, arguments, event)) => {
    //             args.push(index);
    //             let mut slots = meta::NativeCallbackSlots::new(caller);
    //             let results = if self.standalone_library_callbacks()
    //                 && native_call_full(self.native_depth, self.sync_dispatches).is_none()
    //             {
    //                 slots.expose(self, &args);
    //                 let result = self.run_unnamed_library_callback(method, arguments);
    //                 slots.read(&mut args);
    //                 result
    //             } else {
    //                 self.library_dispatches += 1;
    //                 let result = slots.call(
    //                     self,
    //                     method,
    //                     arguments,
    //                     Some((event, "metamethod")),
    //                     &mut args,
    //                 );
    //                 self.library_dispatches -= 1;
    //                 result
    //             };
    //             let prefix = iterator_prefix(
    //                 args.len(),
    //                 results.is_ok() && self.debug_state.return_slots(),
    //             );
    //             slots.finish_with_prefix(self, prefix);
    //             (args.pop().unwrap(), at(&results?, 0))
    //         }
    //         Err(message) => {
    //             args.push(index);
    //             return self.primitive_failure(args, message);
    //         }
    //     };
    //     Ok(self.iterator_result(index, value))
    // }
    //
    // fn iterator_result(&mut self, index: Value, value: Value) -> Values {
    //     let (results, temporary) = iterator_results(index, value, self.debug_state.return_slots());
    //     if let Some(index) = temporary {
    //         self.debug_state.retain_native(std::iter::once(index));
    //     }
    //     results
    // }
    // END LUA IPAIRSAUX

    // BEGIN PRIMITIVE FAILURE
    // fn primitive_failure(&mut self, _slots: Values, message: String) -> Result<Values> {
    //     #[cfg(all(feature = "c-host", target_os = "linux"))]
    //     if self.peer.is_some() {
    //         if self.pending_error.is_some() {
    //             self.host_error_frame(|| _slots)?;
    //             return Err(message);
    //         }
    //         let error = bytes(&message);
    //         self.host_error_part(&error, || _slots.clone())?;
    //         self.host_error_frame(|| {
    //             let mut slots = _slots;
    //             slots.push(error.clone());
    //             slots
    //         })?;
    //         return self.raise(error);
    //     }
    //     Err(message)
    // }
    // END PRIMITIVE FAILURE

    // BEGIN C NEXT
    // "next" => {
    //     let Table(id) = x else {
    //         return Err("table expected".into());
    //     };
    //     let pair = self.raw_next(id, s.get(-1))?;
    //     s.pop()?;
    //     if let Some((key, value)) = pair {
    //         n = 1;
    //         s.values.extend([key.value(), value]);
    //     }
    // }
    // END C NEXT

    // An absent cursor starts at both zero offsets. A positive integer
    // inside the allocation is accepted even in the uninitialized tail.
    // A sparse tombstone keeps its slot until compaction or rehash.
    type Start = (int,int);
    spec fn resume(t:Mixed,cap:nat,cursor:Option<Key>) -> Option<Start> {
        match cursor {
            None => Some((0,0)),
            Some(k) => if dense(t,k) {
                Some((offset(k)+1,0))
            } else {
                match find(build(t.sparse.keys),k) {
                    Some(i)=>Some((t.array.len() as int,i+1)),
                    None if 0<=offset(k)<cap=>Some((t.array.len() as int,0)),
                    None=>None,
                }
            },
        }
    }

    proof fn valid_resume(t:Mixed,cap:nat,k:Key)
        requires coherent(t),t.array.len()<=cap,
        ensures
            get(t,k).is_some() ==> resume(t,cap,Some(k)).is_some(),
            match resume(t,cap,Some(k)) {
                None=>true,
                Some((a,s))=>0<=a<=t.array.len() && 0<=s<=t.sparse.values.len(),
            },
    {
        deferred_read(t.sparse,k);
        index_refines_scan(t.sparse.keys,k);
    }

    // A failed diagnostic allocation keeps only the operands. Otherwise
    // the primitive leaves its error above the same operand prefix.
    spec fn primitive_frame(args:Values,error:Option<int>) -> Values {
        if error.is_some() {args.push(error)} else {args}
    }

    proof fn primitive_operands(args:Values,error:Option<int>)
        ensures
            primitive_frame(args,error).len()==args.len()+if error.is_some() {1int} else {0int},
            primitive_frame(args,error).take(args.len() as int)==args,
            error.is_some() ==> primitive_frame(args,error).last()==error,
    {
        assert(primitive_frame(args,error).take(args.len() as int) =~= args);
    }

    proof fn rejected_cursor(t:Mixed,cap:nat,k:Key,args:Values,error:Option<int>)
        requires coherent(t),t.array.len()<=cap,resume(t,cap,Some(k)).is_none(),
            args.len()>=2,
        ensures
            get(t,k).is_none(),offset(k)<0 || offset(k)>=cap,
            ({
                let frame=primitive_frame(args.take(2),error);
                &&& frame.len()==if error.is_some() {3int} else {2int}
                &&& frame[0]==args[0] && frame[1]==args[1]
                &&& error.is_some() ==> frame[2]==error
            }),
    {
        valid_resume(t,cap,k);
        primitive_operands(args.take(2),error);
    }

    // Seek over each suffix in iteration order, skipping nil values.
    spec fn seek(vs:Values,i:int) -> Option<int>
        decreases vs.len()-i,
    {
        if i<0 || i>=vs.len() { None }
        else if vs[i].is_some() { Some(i) } else { seek(vs,i+1) }
    }

    proof fn first_live(vs:Values,i:int)
        requires 0<=i<=vs.len(),
        ensures match seek(vs,i) {
            None => forall|j:int| i<=j<vs.len() ==> vs[j].is_none(),
            Some(n) => i<=n<vs.len() && vs[n].is_some() &&
                forall|j:int| i<=j<n ==> vs[j].is_none(),
        },
        decreases vs.len()-i,
    {
        if i<vs.len() && vs[i].is_none() { first_live(vs,i+1); }
    }

    spec fn successor(t:Mixed,start:Start) -> Option<(Key,int)> {
        match seek(t.array,start.0) {
            Some(i)=>Some((Key::Int((i+1) as i64),t.array[i].unwrap())),
            None=>match seek(t.sparse.values,start.1) {
                Some(i)=>Some((t.sparse.keys[i],t.sparse.values[i].unwrap())),
                None=>None,
            },
        }
    }

    // A raw C call returns an error before popping its cursor. An
    // exhausted cursor still pops, with no replacement pair.
    spec fn raw_next_stack(stack:Values,start:Option<Start>,pair:Option<(int,int)>) -> Values {
        if start.is_none() {stack} else {
            let prefix=stack.drop_last();
            match pair {
                None=>prefix,
                Some((key,value))=>prefix.push(Some(key)).push(Some(value)),
            }
        }
    }

    proof fn c_next_effect(t:Mixed,cap:nat,k:Key,stack:Values,pair:Option<(int,int)>)
        requires coherent(t),t.array.len()<=cap,stack.len()>0,
        ensures ({
            let start=resume(t,cap,Some(k));
            let after=raw_next_stack(stack,start,pair);
            &&& (start.is_none() ==> after==stack && get(t,k).is_none())
            &&& (start.is_some() && pair.is_none() ==> after==stack.drop_last())
            &&& (start.is_some() && pair.is_some() ==> after.len()==stack.len()+1
                && after.drop_last().drop_last()==stack.drop_last()
                && after.drop_last().last()==Some(pair.unwrap().0)
                && after.last()==Some(pair.unwrap().1))
        }),
    {
        valid_resume(t,cap,k);
        if let Some((key,value))=pair {
            let prefix=stack.drop_last();
            let first=prefix.push(Some(key));
            assert(first.drop_last() =~= prefix);
            assert(first.push(Some(value)).drop_last() =~= first);
        }
    }

    proof fn seek_after_update(vs:Values,i:int,j:int)
        requires 0<=j<i<=vs.len(),
        ensures seek(vs.update(j,None),i)==seek(vs,i),
        decreases vs.len()-i,
    {
        if i<vs.len() && vs[i].is_none() { seek_after_update(vs,i+1,j); }
    }

    // Deleting the current key changes only an already traversed slot.
    // A sparse cursor may fall in spare array capacity after growth.
    proof fn delete_cursor(t:Mixed,cap:nat,k:Key,start:Start)
        requires coherent(t),t.array.len()<=cap,resume(t,cap,Some(k))==Some(start),
        ensures ({
            let next=modify(t,k,None,0);
            resume(next,cap,Some(k))==Some(start) && successor(next,start)==successor(t,start)
        }),
    {
        let next=modify(t,k,None,0);
        let s=t.sparse;
        valid_resume(t,cap,k);
        first_live(t.array,start.0);
        first_live(s.values,start.1);
        if dense(t,k) {
            seek_after_update(t.array,start.0,offset(k));
            if let Some(i)=seek(t.array,start.0) { assert(t.array[i]==next.array[i]); }
        } else {
            index_refines_scan(s.keys,k);
            if build(s.keys).contains_key(k) {
                let j=build(s.keys)[k];
                seek_after_update(s.values,start.1,j);
                if let Some(i)=seek(s.values,start.1) { assert(s.values[i]==next.sparse.values[i]); }
            }
        }
    }

    // Weak sweeping can remove many entries in one pass. The same
    // cursor still identifies the same suffix. Its next pair is now
    // the first surviving dense or sparse entry.
    proof fn retained_cursor(t:Mixed,cap:nat,d:Decisions,s:Decisions,k:Key)
        requires coherent(t),d.len()==t.array.len(),s.len()==t.sparse.values.len(),
        ensures resume(retain(t,d,s),cap,Some(k))==resume(t,cap,Some(k)),
    {}

    proof fn resumed_after_resize(t:Mixed,cap:nat,k:Key)
        requires coherent(t),t.array.len()<=i64::MAX,cap<=i64::MAX,get(t,k).is_some(),
        ensures resume(resize_table(t,cap),cap,Some(k)).is_some(),
    {
        migrated(t,cap,k);
        valid_resume(resize_table(t,cap),cap,k);
    }

    proof fn locate_slot(s:State,i:int)
        requires valid(s),0<=i<s.keys.len(),
        ensures
            find(build(s.keys),s.keys[i])==Some(i),
            observe(s,s.keys[i])==s.values[i],
    {
        let k=s.keys[i];
        index_refines_scan(s.keys,k);
        deferred_read(s,k);
        match scan(s.keys,k) {
            Some(j)=>{ if j!=i { assert(s.keys[i]!=s.keys[j]); } },
            None=>{ assert(s.keys[i]!=k); },
        }
    }

    // The rank is the number of physical slots already visited. Each
    // next call that returns a pair strictly increases it, so an iteration
    // without new insertions cannot loop or yield the same key twice.
    proof fn progress(t:Mixed,cap:nat,start:Start,k:Key,v:int)
        requires
            coherent(t),t.array.len()<=cap,cap<=i64::MAX,
            0<=start.0<=t.array.len(),0<=start.1<=t.sparse.values.len(),
            start.1==0 || start.0==t.array.len(),
            successor(t,start)==Some((k,v)),
        ensures
            get(t,k)==Some(v),
            match resume(t,cap,Some(k)) {
                None=>false,
                Some((a,s))=>0<=a<=t.array.len() && 0<=s<=t.sparse.values.len() &&
                    (s==0 || a==t.array.len()) &&
                    start.0+start.1<a+s<=t.array.len()+t.sparse.values.len(),
            },
    {
        first_live(t.array,start.0);
        first_live(t.sparse.values,start.1);
        match seek(t.array,start.0) {
            Some(i)=>{
                assert(start.1==0);
                assert(offset(k)==i);
            },
            None=>{
                if let Some(j)=seek(t.sparse.values,start.1) {
                    locate_slot(t.sparse,j);
                    assert(observe(t.sparse,k).is_some());
                    assert(!dense(t,k));
                }
            },
        }
    }

    // Every surviving sparse key is outside the allocated array. A
    // current-key deletion (or any weak sweep) preserves this property.
    proof fn routing_after_sweep(t:Mixed,cap:nat,d:Decisions,s:Decisions)
        requires routed(t,cap),d.len()==t.array.len(),s.len()==t.sparse.values.len(),
        ensures routed(retain(t,d,s),cap),
    {
        let next=retain(t,d,s);
        retain_refines(t,d,s,Key::Bool(false));
        assert forall|k:Key| 0<=offset(k)<cap implies
            #[trigger] observe(next.sparse,k).is_none() by {
            sparse_filter(t.sparse,s,k);
            assert(observe(t.sparse,k).is_none());
        }
    }

    proof fn routing_after_write(t:Mixed,cap:nat,k:Key,v:Option<int>,h:nat,full:bool)
        requires
            routed(t,cap),
            advance(t,Update::Write(k,v,h,cap,full)).array.len()<=cap,
        ensures routed(advance(t,Update::Write(k,v,h,cap,full)),cap),
    {
        let ready=prepare_write(t,k,v,cap,full);
        let next=modify(ready,k,v,h);
        prepared(t,k,v,cap,full,k);
        mixed_write(ready,k,v,h,k);
        if v.is_some() && t.array.len()<=offset(k)
            && (offset(k)<cap || (offset(k)==t.array.len() && full)) {
            let n=(offset(k)+1-t.array.len()) as nat;
            assert(k is Int);
            pad_prefix(t,n,k);
            assert(ready.array.len()==offset(k)+1);
            grow_routed(t,cap,n,k);
        }
        assert forall|j:Key| 0<=offset(j)<cap implies
            #[trigger] observe(next.sparse,j).is_none() by {
            assert(observe(ready.sparse,j).is_none());
            if !dense(ready,k) {
                if let Some(x)=v {
                    assert(k!=j);
                    preserves(ready.sparse,Change::Store(k,x,h),j);
                } else { preserves(ready.sparse,Change::Remove(k),j); }
            }
        }
    }

    // BEGIN STORED
    // pub(super) fn stored_entries(&self) -> impl Iterator<Item = (Key, &Value)> {
    //     self.entries_from(0, 0)
    // }
    // END STORED

    // BEGIN RANGE
    // pub(super) fn integer_range(&self, start: i64, end: i64) -> impl Iterator<Item = (Key, Value)> {
    //     let len = if self.is_range() { self.live as i64 } else { 0 };
    //     (start.max(1)..=end.min(len))
    //         .map(|i| (Key::Int(i), Value::Int(i)))
    //         .chain(
    //             self.stored_entries()
    //                 .filter(move |(k, _)| matches!(k, Key::Int(i) if start <= *i && *i <= end))
    //                 .map(|(k, v)| (k, v.clone())),
    //         )
    // }
    // END RANGE

    // BEGIN RANGE STEPS
    // let mut steps = Vec::new();
    // for (id, lo, hi) in [(a, first, last), (b, target, end)] {
    //     for (key, _) in self.tables[id].integer_range(lo, hi) {
    //         if let Key::Int(i) = key {
    //             let offset = i - lo;
    //             steps.push(if reverse { span - offset } else { offset });
    //         }
    //     }
    // }
    // steps.sort_unstable();
    // steps.dedup();
    // let mut start = 0;
    // for step in steps.into_iter().chain([count]) {
    //     // A missing-key store can update __newindex caches.
    //     // A gap has fixed capacity, so checking both ends
    //     // covers every excursion outside the array part.
    //     for edge in gap_edges(start, step).into_iter().flatten() {
    //         copy(self, edge)?;
    //     }
    //     if step < count {
    //         copy(self, step)?;
    //         start = step + 1;
    //     }
    // }
    // END RANGE STEPS

    // In range mode the implicit prefix is the complete live table.
    // Otherwise the initialized array and sparse sequence are disjoint
    // after filtering tombstones. No hash bucket order is assumed.
    struct RangeTable { table:Mixed, run:nat }

    spec fn range_ready(t:RangeTable) -> bool {
        coherent(t.table) && t.table.array.len()<=i64::MAX && t.run<=i64::MAX &&
        (t.run==0 || (t.table.array.len()==0 && t.table.sparse.keys.len()==0))
    }

    spec fn range_get(t:RangeTable,k:int) -> Option<int> {
        if t.run>0 {
            if 1<=k<=t.run { Some(k) } else { None }
        } else { get(t.table,Key::Int(k as i64)) }
    }

    // With no physical slots, a nonzero live count represents 1..=run.
    proof fn implicit_border(t:RangeTable)
        requires range_ready(t),0<t.run<i64::MAX,
        ensures range_get(t,t.run as int).is_some(),range_get(t,t.run as int+1).is_none(),
    {}

    spec fn range_emits(t:RangeTable,lo:int,hi:int,k:int,v:int) -> bool {
        let a=t.table.array;
        let s=t.table.sparse;
        lo<=k<=hi && (
            (1<=k<=t.run && v==k) ||
            (exists|i:int| 0<=i<a.len() && i+1==k && a[i]==Some(v)) ||
            (exists|i:int| 0<=i<s.keys.len() && s.keys[i]==Key::Int(k as i64) && s.values[i]==Some(v))
        )
    }

    proof fn range_check_member(t:RangeTable,lo:int,hi:int,k:int,v:int)
        requires range_ready(t),i64::MIN<=k<=i64::MAX,
        ensures range_emits(t,lo,hi,k,v)==(lo<=k<=hi && range_get(t,k)==Some(v)),
    {
        let a=t.table.array;
        let s=t.table.sparse;
        let q=Key::Int(k as i64);
        if t.run==0 && lo<=k<=hi {
            if exists|i:int| 0<=i<s.keys.len() && s.keys[i]==q && s.values[i]==Some(v) {
                let i=choose|i:int| 0<=i<s.keys.len() && s.keys[i]==q && s.values[i]==Some(v);
                locate_slot(s,i);
                assert(observe(s,q)==Some(v));
                assert(!dense(t.table,q));
            }
            if dense(t.table,q) {
                if a[k-1]==Some(v) {
                    assert(exists|i:int| 0<=i<a.len() && i+1==k && a[i]==Some(v));
                }
            } else {
                index_refines_scan(s.keys,q);
                deferred_read(s,q);
                if observe(s,q)==Some(v) {
                    let i=scan(s.keys,q).unwrap();
                    assert(s.keys[i]==q && s.values[i]==Some(v));
                    assert(exists|j:int| 0<=j<s.keys.len() && s.keys[j]==q && s.values[j]==Some(v));
                }
            }
        }
    }

    spec fn range_step(t:RangeTable,base:int,n:int,i:int) -> bool {
        exists|v:int| #[trigger] range_emits(t,base,base+n-1,base+i,v)
    }

    proof fn range_check_hit(t:RangeTable,base:int,n:int,i:int)
        requires
            range_ready(t),0<=i<n<=i64::MAX,
            i64::MIN<=base,base+n-1<=i64::MAX,
        ensures range_step(t,base,n,i)==range_get(t,base+i).is_some(),
    {
        let k=base+i;
        let hi=base+n-1;
        if range_step(t,base,n,i) {
            let v=choose|v:int| #[trigger] range_emits(t,base,hi,k,v);
            range_check_member(t,base,hi,k,v);
        }
        if let Some(v)=range_get(t,k) {
            range_check_member(t,base,hi,k,v);
            assert(exists|x:int| #[trigger] range_emits(t,base,hi,k,x));
        }
    }

    // The union of both integer scans must schedule every source hit
    // and every deletion. Sorting and deduplication preserve membership.
    proof fn range_check_steps(a:RangeTable,b:RangeTable,f:int,t:int,n:int,step:int,reverse:bool)
        requires
            range_ready(a), range_ready(b),
            0<=step<n<=i64::MAX,
            i64::MIN<=f,f+n-1<=i64::MAX,
            i64::MIN<=t,t+n-1<=i64::MAX,
        ensures ({
            let i=if reverse { n-1-step } else { step };
            0<=i<n &&
            (range_step(a,f,n,i) || range_step(b,t,n,i))==
                (range_get(a,f+i).is_some() || range_get(b,t+i).is_some())
        }),
    {
        let i=if reverse { n-1-step } else { step };
        range_check_hit(a,f,n,i);
        range_check_hit(b,t,n,i);
    }
}
