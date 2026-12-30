//! Lazy bootstrap tables and the collector's strong-edge graph.
//! Pending edges are those still hidden after any earlier field reads,
//! writes and weak-mode filtering. The slot-to-object encoding is an input.
use super::gc_graph::{Heap,reachable};
use vstd::prelude::*;

verus! {
    #[derive(Clone,Copy,PartialEq,Eq,Structural)]
    enum Builtin {
        Global, Math, Debug, StringLib, Coroutine, TableLib, Utf8, StringMeta, Io,
        Stdout, Stderr, FileMeta, FileMethods, Package, Preload, Loaded,
        Searchers, Registry, Os,
    }

    enum Endpoint { Global, Argument, MainThread, Arena(Builtin) }

    spec fn initial(owner:Builtin,target:Endpoint,command:bool) -> bool {
        match owner {
            Builtin::StringMeta => target==Endpoint::Arena(Builtin::StringLib),
            Builtin::Io => target==Endpoint::Arena(Builtin::Stderr)
                || target==Endpoint::Arena(Builtin::Stdout),
            Builtin::FileMeta => target==Endpoint::Arena(Builtin::FileMethods),
            Builtin::Package => target==Endpoint::Arena(Builtin::Preload)
                || target==Endpoint::Arena(Builtin::Loaded)
                || target==Endpoint::Arena(Builtin::Searchers),
            Builtin::Global | Builtin::Loaded => target==Endpoint::Global
                || target==Endpoint::Arena(Builtin::Io)
                || target==Endpoint::Arena(Builtin::Debug)
                || target==Endpoint::Arena(Builtin::Coroutine)
                || target==Endpoint::Arena(Builtin::Package)
                || target==Endpoint::Arena(Builtin::Math)
                || target==Endpoint::Arena(Builtin::TableLib)
                || target==Endpoint::Arena(Builtin::StringLib)
                || target==Endpoint::Arena(Builtin::Utf8)
                || (command && target==Endpoint::Arena(Builtin::Os))
                || (command && owner==Builtin::Global && target==Endpoint::Argument),
            Builtin::Registry => target==Endpoint::Global || target==Endpoint::MainThread
                || target==Endpoint::Arena(Builtin::Preload)
                || target==Endpoint::Arena(Builtin::Loaded)
                || target==Endpoint::Arena(Builtin::Stdout),
            _ => false,
        }
    }

    spec fn exposed(slots:[Builtin;7],owner:Builtin) -> bool {
        owner==slots[0] || owner==slots[1] || owner==slots[2] || owner==slots[3] || owner==slots[4] || owner==slots[5] || owner==slots[6]
    }

    spec fn covers(slots:[Builtin;7]) -> bool {
        forall |o:Builtin,t:Endpoint,command:bool| #[trigger] initial(o,t,command)
            ==> exposed(slots,o)
    }

    fn linked_bootstrap() -> (slots: [Builtin; 7])
        ensures covers(slots),
    {
        // START RUST
        [
            Builtin::Global,
            Builtin::StringMeta,
            Builtin::Io,
            Builtin::FileMeta,
            Builtin::Package,
            Builtin::Loaded,
            Builtin::Registry,
        ]
        // END RUST
    }

    // Before the first mutation, direct stream reads agree with the
    // two-entry map materialized on demand. Object IDs are distinct.
    spec fn streams(pair:[(usize,usize);2]) -> Map<usize,usize> {
        Map::empty().insert(pair[0].0,pair[0].1).insert(pair[1].0,pair[1].1)
    }

    spec fn lookup(m:Map<usize,usize>,id:usize) -> Option<usize> {
        if m.dom().contains(id) { Some(m[id]) } else { None }
    }

    fn stream_binding(id: usize, pair: [(usize, usize); 2]) -> (out: Option<usize>)
        requires pair[0].0 != pair[1].0,
        ensures out == lookup(streams(pair),id),
    {
        // START RUST
        if id == pair[0].0 {
            Some(pair[0].1)
        } else if id == pair[1].0 {
            Some(pair[1].1)
        } else {
            None
        }
        // END RUST
    }

    proof fn redundant_binding(m:Map<usize,usize>,id:usize,mt:usize)
        requires lookup(m,id)==Some(mt),
        ensures m.insert(id,mt)==m,
    {
        assert(m.insert(id,mt) =~= m);
    }

    // Event keys are interned identities. The materialized table first
    // installs __index, then the disjoint native arithmetic entries.
    proof fn unopened_event(index:int, tostring:int, library:int, arithmetic:Map<int,int>, key:int)
        requires index != tostring,
                 !arithmetic.dom().contains(index), !arithmetic.dom().contains(tostring),
        ensures ({
            let fields = arithmetic.insert(index,library);
            let direct = if key == index { Some(library) }
                         else if key == tostring { None }
                         else if arithmetic.dom().contains(key) { Some(arithmetic[key]) }
                         else { None };
            direct == if fields.dom().contains(key) { Some(fields[key]) } else { None }
        }),
    {}

    type Edge = (int,int);
    type Owner = spec_fn(Edge)->Builtin;
    type Target = spec_fn(Edge)->Endpoint;

    // LazyCell::force retains the original table on a repeated force.
    // Revealing slots can restore edges, but never adds a root.
    spec fn scanned(h:Heap,pending:ISet<Edge>,owner:Owner,slots:[Builtin;7]) -> Heap {
        Heap {
            edges:ISet::new(|e:Edge| h.edges.contains(e)
                && (!pending.contains(e) || exposed(slots,owner(e)))),
            ..h
        }
    }

    proof fn before_scan(h:Heap,pending:ISet<Edge>,owner:Owner,target:Target,
                         command:bool,slots:[Builtin;7])
        requires
            covers(slots),
            forall |e:Edge| #[trigger] pending.contains(e) ==> initial(owner(e),target(e),command),
        ensures
            scanned(h,pending,owner,slots)==h,
            reachable(scanned(h,pending,owner,slots))==reachable(h),
    {
        let after=scanned(h,pending,owner,slots);
        assert forall |e:Edge| #[trigger] after.edges.contains(e)==h.edges.contains(e) by {
            if pending.contains(e) {
                assert(initial(owner(e),target(e),command));
                assert(exposed(slots,owner(e)));
            }
        }
        assert(after.edges =~= h.edges);
    }
}

// BEGIN init_string_metatable
// let mt = Builtin::StringMeta.id();
// self.tables[mt] = super::TableSlot::new(|| {
// table.install_field(b"__index", Value::Table(Builtin::StringLib.id()));
// table.install_field(event.as_bytes(), Value::Native(event));
// END init_string_metatable

// BEGIN open_io
// let module = Builtin::Io.id();
// let stdout = Builtin::Stdout.id();
// let stderr = Builtin::Stderr.id();
// self.tables[module] = super::TableSlot::new(|| {
// table.install_field(b"stderr", Value::Userdata(Builtin::Stderr.id()));
// table.install_field(b"stdout", Value::Userdata(Builtin::Stdout.id()));
// END open_io

// BEGIN open_package
// cache.install_field(b"_G", Value::Table(0));
// ("io", Builtin::Io),
// ("debug", Builtin::Debug),
// ("coroutine", Builtin::Coroutine),
// ("package", Builtin::Package),
// ("math", Builtin::Math),
// ("table", Builtin::TableLib),
// ("string", Builtin::StringLib),
// ("utf8", Builtin::Utf8),
// cache.install_field(name.as_bytes(), Value::Table(slot.id()));
// cache.install_field(b"os", Value::Table(Builtin::Os.id()));
// self.tables[Builtin::Searchers.id()] = TableSlot::new(|| {
// table.install_array([Value::Native("package.preloader")]);
// self.tables[Builtin::Package.id()] = TableSlot::new(|| {
// ("preload", Builtin::Preload),
// ("loaded", Builtin::Loaded),
// ("searchers", Builtin::Searchers),
// table.install_field(name.as_bytes(), Value::Table(slot.id()));
// table.install_field(b"loadlib", Value::Native("package.loadlib"));
// table.install_field(b"config", Value::bytes(config.into_bytes()));
// self.tables[Builtin::Loaded.id()] = if command {
// TableSlot::new(|| loaded(true))
// TableSlot::new(|| loaded(false))
// Builtin::Package.id(),
// Builtin::Preload.id(),
// Builtin::Loaded.id(),
// END open_package

// BEGIN open_registry
// self.registry = Builtin::Registry.id();
// self.tables[self.registry] = super::TableSlot::new(|| {
// ("_PRELOAD", Value::Table(Builtin::Preload.id())),
// ("_LOADED", Value::Table(Builtin::Loaded.id())),
// ("_IO_output", Value::Userdata(Builtin::Stdout.id())),
// table.install_array([Value::Bool(false), Value::Table(0), Value::Thread(0)]);
// END open_registry

// BEGIN create_file_metatable
// let mt = super::Builtin::FileMeta.id();
// let methods = super::Builtin::FileMethods.id();
// self.tables[methods] = super::TableSlot::new(|| {
// self.tables[mt] = super::TableSlot::new(|| {
// table.install_field(b"__index", Value::Table(super::Builtin::FileMethods.id()));
// table.install_field(b"__close", Value::Native("reader.finish"));
// table.install_field(b"__tostring", Value::Native("reader.describe"));
// table.install_field(b"__gc", Value::Native("reader.finish"));
// END create_file_metatable

// BEGIN set_raw_metatable
// pub(super) fn set_raw_metatable(&mut self, v: &Value, mt: Option<usize>) {
// match v {
// Value::Table(id) | Value::Userdata(id) => match mt {
// Some(mt) => self.install_metatable(*id, mt),
// None => {
// self.metatables.remove(id);
// }
// },
// _ => {
// // A collected bootstrap slot may have been reused for an
// // unrelated lazy table. Make any explicit reattachment to
// // this slot distinguishable from the initial binding.
// if matches!(v, Value::Bytes(_)) && mt == Some(super::Builtin::StringMeta.id()) {
// super::TableSlot::force(&self.tables[super::Builtin::StringMeta.id()]);
// }
// self.primitive_metatables[primitive(v)] = mt;
// }
// }
// }
// END set_raw_metatable

// BEGIN metamethod
// pub(super) fn metamethod(&self, v: &Value, field: &'static str) -> Option<Value> {
// let mt = self.raw_metatable(v)?;
// // Printing plain strings and looking up methods need not build
// // the entire default metatable. Any field edit forces the slot.
// if mt == super::Builtin::StringMeta.id()
// && matches!(v, Value::Bytes(_))
// && super::TableSlot::get(&self.tables[mt]).is_none()
// {
// return match field {
// "__index" => Some(Value::Table(super::Builtin::StringLib.id())),
// "__tostring" => None,
// _ => STRING_ARITHMETIC
// .iter()
// .find(|(name, _)| *name == field)
// .map(|&(name, _)| Value::Native(name)),
// };
// }
// self.tables[mt].get_name(field.as_bytes())
// }
// END metamethod

// BEGIN GLOBAL FIELDS
// const GLOBAL_FIELDS: [(&str, GlobalField); 34] = [
//     ("_G", GlobalField::Table(super::Builtin::Global)),
//     ("_VERSION", GlobalField::Version),
//     ("math", GlobalField::Table(super::Builtin::Math)),
//     ("debug", GlobalField::Table(super::Builtin::Debug)),
//     ("string", GlobalField::Table(super::Builtin::StringLib)),
//     ("coroutine", GlobalField::Table(super::Builtin::Coroutine)),
//     ("warn", GlobalField::Native),
//     ("print", GlobalField::Native),
//     ("tostring", GlobalField::Native),
//     ("assert", GlobalField::Native),
//     ("error", GlobalField::Native),
//     ("pcall", GlobalField::Native),
//     ("xpcall", GlobalField::Native),
//     ("load", GlobalField::Native),
//     ("collectgarbage", GlobalField::Native),
//     ("select", GlobalField::Native),
//     ("next", GlobalField::Native),
//     ("pairs", GlobalField::Native),
//     ("ipairs", GlobalField::Native),
//     ("getmetatable", GlobalField::Native),
//     ("setmetatable", GlobalField::Native),
//     ("rawequal", GlobalField::Native),
//     ("rawlen", GlobalField::Native),
//     ("rawget", GlobalField::Native),
//     ("rawset", GlobalField::Native),
//     ("table", GlobalField::Table(super::Builtin::TableLib)),
//     ("type", GlobalField::Native),
//     ("tonumber", GlobalField::Native),
//     ("utf8", GlobalField::Table(super::Builtin::Utf8)),
//     ("io", GlobalField::Table(super::Builtin::Io)),
//     ("package", GlobalField::Table(super::Builtin::Package)),
//     ("require", GlobalField::Native),
//     ("os", GlobalField::Table(super::Builtin::Os)),
//     ("arg", GlobalField::Argument),
// ];
// END GLOBAL FIELDS
