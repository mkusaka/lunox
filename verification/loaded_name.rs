//! Lua 5.5 luaL_traceback and luaL_argerror search _LOADED at depth two.
//! Each row is projected in sparse iteration order. Its two predicates
//! record a live byte key and raw identity with the requested function.
//! Modules project only their immediate entries, empty for a non-table.
//! No assumption about unique aliases, child ordering or acyclic tables.
use vstd::prelude::*;

verus! {
    struct Entry {
        named: bool,
        target: bool,
    }

    struct Module {
        entry: Entry,
        fields: Vec<Entry>,
    }

    spec fn hit(e:Entry) -> bool {
        e.named && e.target
    }

    spec fn eligible(m:Module) -> bool {
        m.entry.named && (m.entry.target ||
            exists |i:int| 0<=i<m.fields.len() && hit(#[trigger] m.fields@[i]))
    }

    fn first_field(fields:&Vec<Entry>) -> (out:Option<usize>)
        ensures match out {
            Some(i) => i<fields.len() && hit(fields@[i as int])
                && forall |j:int| 0<=j<i ==> !hit(#[trigger] fields@[j]),
            None => forall |j:int| 0<=j<fields.len() ==> !hit(#[trigger] fields@[j]),
        },
    {
        let mut i=0;
        while i<fields.len()
            invariant
                i<=fields.len(),
                forall |j:int| 0<=j<i ==> !hit(#[trigger] fields@[j]),
            decreases fields.len()-i,
        {
            if fields[i].named && fields[i].target {
                return Some(i);
            }
            i+=1;
        }
        None
    }

    spec fn selected(modules:Seq<Module>,i:int,j:Option<usize>) -> bool {
        &&& 0<=i<modules.len()
        &&& forall |k:int| 0<=k<i ==> !eligible(#[trigger] modules[k])
        &&& modules[i].entry.named
        &&& match j {
            None => modules[i].entry.target,
            Some(field) => {
                let fields=modules[i].fields@;
                &&& !modules[i].entry.target
                &&& field<fields.len()
                &&& hit(fields[field as int])
                &&& forall |k:int| 0<=k<field ==> !hit(#[trigger] fields[k])
            }
        }
    }

    fn search(modules:&Vec<Module>) -> (out:Option<(usize,Option<usize>)>)
        ensures match out {
            Some((i,j)) => selected(modules@,i as int,j),
            None => forall |k:int| 0<=k<modules.len() ==> !eligible(#[trigger] modules@[k]),
        },
    {
        let mut i=0;
        while i<modules.len()
            invariant
                i<=modules.len(),
                forall |k:int| 0<=k<i ==> !eligible(#[trigger] modules@[k]),
            decreases modules.len()-i,
        {
            let m=&modules[i];
            if m.entry.named {
                if m.entry.target {
                    return Some((i,None));
                }
                if let Some(field)=first_field(&m.fields) {
                    return Some((i,Some(field)));
                }
            }
            assert(!eligible(*m));
            i+=1;
        }
        None
    }

    // Earlier outer entries outrank all later ones, even when the
    // earlier alias is nested and a later one names the target directly.
    proof fn selected_unique(modules:Seq<Module>,i:int,j:Option<usize>,k:int,l:Option<usize>)
        requires selected(modules,i,j),selected(modules,k,l),
        ensures i==k,j==l,
    {
        if let Some(a)=j { assert(hit(modules[i].fields@[a as int])); }
        if let Some(b)=l { assert(hit(modules[k].fields@[b as int])); }
        assert(eligible(modules[i]));
        assert(eligible(modules[k]));
        assert(i==k);
        if let (Some(a),Some(b))=(j,l) {
            assert(hit(modules[i].fields@[a as int]));
            assert(hit(modules[i].fields@[b as int]));
        }
    }
}

verus! {
    pub(crate) open spec fn c_length(bytes:Seq<u8>,n:int) -> bool {
        &&& 0<=n<=bytes.len()
        &&& n<bytes.len() ==> bytes[n]==0
        &&& forall |i:int| 0<=i<n ==> #[trigger] bytes[i]!=0
    }

    fn option_length(bytes: &[u8]) -> (out: usize)
        ensures c_length(bytes@,out as int),
    {
        // START RUST
        let mut n = 0;
        while n < bytes.len() && bytes[n] != 0
            invariant
                n<=bytes.len(),
                forall |i:int| 0<=i<n ==> #[trigger] bytes@[i]!=0,
            decreases bytes.len()-n,
        {
            n += 1;
        }
        n
        // END RUST
    }

    pub(crate) fn visible_len(bytes:&[u8]) -> (n:usize)
        ensures c_length(bytes@,n as int),
    {
        option_length(bytes)
    }

    proof fn same_label(left:Seq<u8>,right:Seq<u8>,n:int,m:int)
        requires c_length(left,n), c_length(right,m),
        ensures (left.take(n)==right.take(m)) == (n==m &&
            forall |i:int| 0<=i<n ==> #[trigger] left[i]==#[trigger] right[i]),
    {
        if left.take(n)==right.take(m) {
            assert(n==m);
            assert forall |i:int| 0<=i<n implies #[trigger] left[i]==#[trigger] right[i] by {
                assert(left.take(n)[i]==left[i]);
                assert(right.take(m)[i]==right[i]);
            }
        } else if n==m && forall |i:int| 0<=i<n ==> #[trigger] left[i]==#[trigger] right[i] {
            assert(left.take(n)=~=right.take(m));
        }
    }

    spec fn global_prefix(bytes:Seq<u8>) -> bool {
        bytes.len()>=3 && bytes[0]==95 && bytes[1]==71 && bytes[2]==46
    }

    // Removing "_G." before the C string limit is equivalent to
    // finding the first NUL first and then omitting that prefix.
    proof fn trim_global(bytes:Seq<u8>,n:int)
        requires c_length(bytes,n),
        ensures ({
            let start=if global_prefix(bytes) {3int} else {0int};
            &&& global_prefix(bytes)==global_prefix(bytes.take(n))
            &&& start<=n
            &&& c_length(bytes.skip(start),n-start)
            &&& bytes.skip(start).take(n-start)==bytes.take(n).skip(start)
        }),
    {
        let start=if global_prefix(bytes) {3int} else {0int};
        if global_prefix(bytes) && n<3 {
            assert(bytes[n]==0);
            assert(n==0 || n==1 || n==2);
            assert(false);
        }
        assert(start<=n);
        if n>=3 {
            assert(bytes.take(n)[0]==bytes[0]);
            assert(bytes.take(n)[1]==bytes[1]);
            assert(bytes.take(n)[2]==bytes[2]);
        }
        let rest=bytes.skip(start);
        if n<bytes.len() {
            assert(rest[n-start]==bytes[n]);
        }
        assert forall |i:int| 0<=i<n-start implies #[trigger] rest[i]!=0 by {
            assert(rest[i]==bytes[i+start]);
        }
        assert(rest.take(n-start) =~= bytes.take(n).skip(start));
    }
}

// BEGIN named_entries
// pub(super) fn named_entries(&self) -> impl Iterator<Item = (&[u8], &Value)> {
//     self.sparse.iter().filter_map(|(key, value)| match key {
//         Key::Bytes(name) if *value != Value::Nil => Some((name.as_slice(), value)),
//         _ => None,
//     })
// }
// END named_entries

// BEGIN loaded_name
// fn loaded_name(&self, target: &Value) -> Option<Vec<u8>> {
//     let Value::Table(loaded) = self.tables.get(self.registry)?.get_name(b"_LOADED")? else {
//         return None;
//     };
//     for (module, value) in self.tables.get(loaded)?.named_entries() {
//         if value == target {
//             return Some(module.to_vec());
//         }
//         if let Value::Table(id) = value
//             && let Some((key, _)) = self
//                 .tables
//                 .get(*id)?
//                 .named_entries()
//                 .find(|(_, v)| *v == target)
//         {
//             return Some([module, b".", key].concat());
//         }
//     }
//     None
// }
// END loaded_name

// BEGIN display_name
// pub(in crate::vm) fn display_name<'a>(
//     &self,
//     debug: &'a DebugState,
//     index: usize,
//     main: bool,
// ) -> Option<(super::Cow<'a, [u8]>, &'static str)> {
//     if let Some((label, kind)) = self.inspected_name(debug, index) {
//         return Some((super::Cow::Borrowed(label), kind));
//     }
//     let caller = debug.stack.get(index)?;
//     if main || !matches!(caller, Value::Native(_) | Value::Function(_)) {
//         return None;
//     }
//     let mut label = self.loaded_name(caller)?;
//     if label.starts_with(b"_G.") {
//         label.drain(..3);
//     }
//     label.truncate(crate::stdlib::option_name(&label).len());
//     Some((super::Cow::Owned(label), "function"))
// }
// END display_name

// BEGIN option_name
// pub(crate) fn option_name(bytes: &[u8]) -> &[u8] {
//     &bytes[..option_length(bytes)]
// }
// END option_name
