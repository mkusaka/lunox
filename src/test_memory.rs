//! Optional fault injection at guest allocation boundaries. Rust allocator
//! metadata and temporary compiler/host allocations are outside this model.
//! State handles share the caller's fault budget, never its object IDs.
use super::storage::Growth;
use super::{HashMap, Key, Lua, Rc, RefCell, Result, TableSlot, Value, Values, at, bytes};

use crate::collectable::Staged;
use crate::kernels::refusal::staged;
use crate::stdlib::integer;
pub(super) const LIBRARIES: &[&[u8]] = &[
    b"_G",
    b"package",
    b"coroutine",
    b"debug",
    b"io",
    b"math",
    b"os",
    b"string",
    b"table",
    b"utf8",
];
const OOM: &str = "not enough memory";
const HUGE: &str = "block too big";
// Charge sizeof(Table) on LP64. gc.lua leaves room for a few of those,
// not for a few Rust slots.
pub(super) const TABLE_BYTES: usize = 56;
pub(super) const FUNCTION_BYTES: usize = 184;
const MAX_TEST_BLOCK: usize = 64 * 1024 * 1024;

#[derive(Default)]
struct Limits {
    count: Option<usize>,
    bytes: Option<usize>,
    fail_next: bool,
    peak: usize,
}

#[derive(Default)]
pub(super) struct TestMemory {
    pub(super) frames: super::coroutine::TestFrames,
    pub(super) strings: std::collections::HashSet<Rc<Vec<u8>>>,
    pub(super) fixed_strings: Vec<std::rc::Weak<Vec<u8>>>,
    limits: Rc<RefCell<Limits>>,
    libraries: Option<usize>,
    userdata: HashMap<usize, (Vec<u8>, usize)>,
    states: HashMap<usize, Box<Lua>>,
    trick: Option<Value>,
    // None until an error handler returns (false) or exhausts retries (true).
    pub(super) handler_outcome: Option<bool>,
    panic_status: Option<&'static str>,
}

impl TestMemory {
    pub(super) fn forget(&mut self, id: usize) {
        self.userdata.remove(&id);
        if let Some(state) = self.states.remove(&id) {
            state.close();
        }
        if matches!(self.trick,Some(Value::Table(t)|Value::Userdata(t)) if t==id) {
            self.trick = None;
        }
    }
}

// A raw store: the limit may refuse it, then the storage growth.
struct Store<'a> {
    lua: &'a mut Lua,
    id: usize,
    key: Option<Key>,
    value: Value,
}

impl Staged for Store<'_> {
    type Error = String;

    #[inline]
    fn approve(&mut self) -> Result<()> {
        let (lua, id) = (&mut *self.lua, self.id);
        if lua.test_heap.is_some()
            && self.value != Value::Nil
            && let Some(key) = &self.key
        {
            let growth = lua.tables[id].growth_bytes(key);
            if growth != 0 {
                let mark = lua.roots.mark();
                lua.roots.value(&Value::Table(id));
                lua.roots.value(&key.value());
                lua.roots.value(&self.value);
                let result = lua.test_table_alloc(growth);
                lua.roots.restore(mark);
                result?;
            }
        }
        Ok(())
    }

    #[inline]
    fn reserve(&mut self) -> Result<()> {
        if self.value != Value::Nil
            && let Some(key) = &self.key
        {
            self.lua.prepare_growth(self.id, Growth::Insert(key))?;
        }
        Ok(())
    }

    #[inline]
    fn commit(&mut self) {
        if let Some(key) = self.key.take() {
            let value = std::mem::replace(&mut self.value, Value::Nil);
            self.lua.set(self.id, key, value);
        }
    }
}

impl Lua {
    pub(super) fn checked_set(&mut self, id: usize, key: Key, value: Value) -> Result<()> {
        staged(&mut Store {
            lua: self,
            id,
            key: Some(key),
            value,
        })
    }

    // A final call or vararg can extend the constructor beyond its
    // static array hint. SETLIST reserves the exact final size once.
    pub(crate) fn reserve_list(&mut self, id: usize, size: usize) -> Result<()> {
        self.prepare_growth(id, Growth::List(size))
    }

    #[inline]
    fn prepare_growth(&mut self, id: usize, change: Growth<'_>) -> Result<()> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            return self.host_prepare_growth(id, change);
        }
        self.tables[id].prepare_with(change, |_, _| Ok(()))
    }

    // Call only at points with complete roots. An allocation count is a
    // hard limit. A byte limit can recover space by sweeping dead objects.
    #[inline]
    pub(super) fn test_table_alloc(&mut self, size: usize) -> Result<()> {
        if self.test_heap.is_none() || self.test_alloc(size).is_ok() {
            return Ok(());
        }
        if self.finalizing() || self.test_heap_mut().limits.borrow().count == Some(0) {
            return Err(OOM.into());
        }
        let before = self.test_usage().0;
        self.emergency_collection();
        let reclaimed = before.saturating_sub(self.test_usage().0);
        if let Some(bytes) = &mut self.test_heap_mut().limits.borrow_mut().bytes {
            *bytes = bytes.saturating_add(reclaimed);
        }
        self.test_alloc(size)
    }

    // Reserve a slot in both of the vectors used by debug_call before a GC
    // handler becomes irrevocably dequeued. A failure leaves the handler live.
    pub(super) fn reserve_finalizer(&mut self) -> Result<()> {
        let reserve = |n: usize, cap: usize, unit: usize| {
            if n == cap { cap.max(4) * unit } else { 0 }
        };
        let stack = &self.debug_state.stack;
        let locals = &self.debug_state.locals;
        self.test_alloc(reserve(stack.len(), stack.capacity(), size_of::<Value>()))?;
        self.test_alloc(reserve(
            locals.len(),
            locals.capacity(),
            size_of::<super::locals::Locals>(),
        ))?;
        self.debug_state.stack.try_reserve(1).map_err(|_| OOM)?;
        self.debug_state.locals.try_reserve(1).map_err(|_| OOM)?;
        Ok(())
    }

    pub(super) fn test_thread_status(&self) -> &'static str {
        self.test_heap
            .as_ref()
            .and_then(|mem| mem.panic_status)
            .unwrap_or("OK")
    }

    pub(super) fn test_heap_mut(&mut self) -> &mut TestMemory {
        if self.test_heap.is_none() {
            // Reserve space for native entries up to the transition to
            // heap-backed Lua calls. Keep the ordinary budget after errors.
            self.debug_state.stack.reserve(20);
        }
        self.test_heap.get_or_insert_with(Box::default)
    }

    #[inline]
    pub(super) fn test_alloc(&self, size: usize) -> Result<()> {
        if let Some(memory) = &self.test_heap
            && size != 0
        {
            let mut limits = memory.limits.borrow_mut();
            if std::mem::take(&mut limits.fail_next) {
                return Err(OOM.into());
            }
            if limits.count == Some(0) || limits.bytes.is_some_and(|left| left < size) {
                return Err(OOM.into());
            }
            if let Some(left) = &mut limits.count {
                *left -= 1;
            }
            if let Some(left) = &mut limits.bytes {
                *left -= size;
            }
        }
        Ok(())
    }

    pub(super) fn test_limits_active(&self) -> bool {
        self.test_heap.as_ref().is_some_and(|memory| {
            let limits = memory.limits.borrow();
            limits.bytes.is_some() || limits.count.is_some() || limits.fail_next
        })
    }

    pub(super) fn test_userdata_len(&self, id: usize) -> Option<usize> {
        #[cfg(feature = "c-host")]
        if let Some(obj) = self.peer.as_ref().and_then(|p| p.objects.get(&id)) {
            return Some(obj.1);
        }
        Some(self.test_heap.as_ref()?.userdata.get(&id)?.0.len())
    }

    pub(super) fn test_user_slots(&self, id: usize) -> Option<usize> {
        #[cfg(feature = "c-host")]
        if let Some(obj) = self.peer.as_ref().and_then(|p| p.objects.get(&id)) {
            return Some(obj.2);
        }
        Some(self.test_heap.as_ref()?.userdata.get(&id)?.1)
    }

    pub(super) fn test_userdata(&mut self, size: usize, nuv: usize) -> Result<Value> {
        if nuv > u16::MAX as usize
            || size > isize::MAX as usize - TABLE_BYTES - nuv * size_of::<Value>()
        {
            return Err(HUGE.into());
        }
        if size > MAX_TEST_BLOCK {
            return Err(OOM.into());
        }
        let total = size + TABLE_BYTES + nuv * size_of::<Value>();
        self.test_alloc(total)?;
        let mut data = Vec::new();
        data.try_reserve_exact(size).map_err(|_| OOM)?;
        data.resize(size, 0);
        let id = self.allocate_guest_slot()?;
        self.tables[id].reserve(nuv, 0)?;
        self.test_heap_mut().userdata.insert(id, (data, nuv));
        self.collector.charge(total.saturating_sub(64));
        Ok(Value::Userdata(id))
    }

    pub(super) fn take_test_state(&mut self, id: usize) -> Result<Box<Lua>> {
        self.test_heap_mut()
            .states
            .remove(&id)
            .ok_or_else(|| "state expected".into())
    }

    pub(super) fn put_test_state(&mut self, id: usize, state: Box<Lua>) {
        self.test_heap_mut().states.insert(id, state);
    }

    fn fresh_test_state(&mut self) -> Result<Box<Lua>> {
        self.test_alloc(size_of::<Lua>())?;
        let mut state = Box::new(Lua::new());
        // Independent states can preload T.openlib before publishing T.
        state.test_dispatch = self.test_dispatch;
        state.test_heap_mut().limits = self.test_heap_mut().limits.clone();
        state.isolate_libraries();
        Ok(state)
    }

    // The direct global probe recognizes the bootstrap initializer only
    // while slot zero is unforced. Publish the empty replacement as a real
    // table and expose the old links before moving them outside slot zero.
    pub(super) fn isolate_globals(&mut self, catalog: usize) {
        TableSlot::force(&self.tables[0]);
        TableSlot::force(&self.tables[catalog]);
        self.tables.swap(0, catalog);
    }

    // A new state starts with an empty environment. Keep the standard
    // library tables private until the corresponding library is opened.
    fn isolate_libraries(&mut self) {
        self.enable_os();
        self.enable_temp_files();
        let catalog = self.alloc();
        self.isolate_globals(catalog);
        self.exported.insert(super::gc::Object::Table(catalog));
        self.test_heap_mut().libraries = Some(catalog);
        self.tables[self.modules[2]] = TableSlot::default();
    }

    fn open_library(&mut self, name: &[u8]) -> Result<Value> {
        let catalog = self
            .test_heap_mut()
            .libraries
            .ok_or("expected independent test state")?;
        self.open_from_catalog(catalog, name)
    }

    pub(super) fn open_from_catalog(&mut self, catalog: usize, name: &[u8]) -> Result<Value> {
        if !LIBRARIES.contains(&name) {
            return Err("unknown library".into());
        }
        if name == b"_G" {
            let base: Vec<_> = self.tables[catalog]
                .stored_entries()
                .filter_map(|(key, value)| {
                    let Key::Bytes(k) = &key else { return None };
                    if k.as_slice() == b"require"
                        || (k.as_slice() != b"_G" && LIBRARIES.contains(&k.as_slice()))
                    {
                        return None;
                    }
                    Some((key, value.clone()))
                })
                .collect();
            for (key, value) in base {
                self.set(0, key, value);
            }
        } else if name == b"package" {
            self.set(0, Key::bytes(b"require".to_vec()), Value::Native("require"));
        }
        Ok(self.get(catalog, Value::bytes(name.to_vec())))
    }

    fn select_libraries(&mut self, load: i64, preload: i64) -> Result<Values> {
        let [_, pre, loaded] = self.modules;
        for (index, &name) in LIBRARIES.iter().enumerate() {
            let mask = 1 << index;
            let key = Key::bytes(name.to_vec());
            if load & mask != 0 {
                let mut value = self.get(loaded, Value::bytes(name.to_vec()));
                if value == Value::Nil {
                    value = self.open_library(name)?;
                    self.set(loaded, key.clone(), value.clone());
                }
                self.set(0, key, value);
            } else if preload & mask != 0 {
                self.set(pre, key, Value::Native("T.openlib"));
            }
        }
        if self.get(loaded, bytes("T")) == Value::Nil {
            self.enable_test_api()?;
            self.set(loaded, Key::bytes(b"T".to_vec()), self.get(0, bytes("T")));
        }
        self.set(0, Key::bytes(b"T".to_vec()), self.get(loaded, bytes("T")));
        Ok(vec![])
    }

    fn run_remote(&mut self, source: &[u8]) -> Values {
        let result = self
            .test_alloc(source.len())
            .and_then(|()| self.run_script_named(source, &[], source));
        // No remote object identities can escape through this interface.
        let catalog = self.test_heap_mut().libraries;
        self.exported
            .retain(|obj| matches!(obj,super::gc::Object::Table(t) if Some(*t)==catalog));
        let transfer = |v: Value| match v {
            Value::Bytes(_) => v,
            Value::Float(_) | Value::Int(_) => Value::bytes(super::render(&v)),
            _ => Value::Nil,
        };
        match result {
            Ok(values) => values.into_iter().map(transfer).collect(),
            Err(msg) => {
                let status = if msg == OOM {
                    4
                } else if crate::compiler::parse_named(source, None, true).is_err() {
                    3
                } else {
                    2
                };
                vec![
                    Value::Nil,
                    transfer(self.take_protected_error(&msg)),
                    Value::Int(status),
                ]
            }
        }
    }

    fn test_usage(&self) -> (usize, usize, usize) {
        let ntables = self.tables.len() - self.free_tables.len();
        let nfunc = self.functions - self.free_functions.len();
        let mut total = ntables * TABLE_BYTES + nfunc * FUNCTION_BYTES;
        let mut objects = ntables + nfunc;
        let mut strings = std::collections::HashSet::new();
        for table in &self.tables {
            total += table.storage_bytes();
            for (k, v) in table.stored_entries() {
                let mut charge = |s: &Rc<Vec<u8>>| {
                    if strings.insert(Rc::as_ptr(s)) {
                        total += size_of::<Vec<u8>>() + s.capacity();
                    }
                };
                if let Key::Bytes(super::ByteKey::Shared(s)) = &k {
                    charge(s);
                }
                if let Value::Bytes(s) = v {
                    charge(s);
                }
            }
        }
        if let Some(memory) = &self.test_heap {
            for (data, _) in memory.userdata.values() {
                total += data.capacity();
            }
            for child in memory.states.values() {
                total += size_of::<Lua>() + child.test_usage().0;
            }
        }
        objects += strings.len();
        (total, objects, strings.len())
    }

    fn memory_limit(&mut self, args: &[Value]) -> Result<Values> {
        let (current, blocks, strings) = self.test_usage();
        let memory = self.test_heap.as_ref().ok_or("memory tests unavailable")?;
        let mut limits = memory.limits.borrow_mut();
        limits.peak = limits.peak.max(current);
        match args.first() {
            None => Ok(vec![
                Value::Int(current as i64),
                Value::Int(blocks as i64),
                Value::Int(limits.peak as i64),
            ]),
            Some(Value::Bytes(name)) => {
                let n = match name.as_slice() {
                    b"table" => {
                        self.tables.len()
                            - self.free_tables.len()
                            - memory.userdata.len()
                            - memory.states.len()
                    }
                    b"userdata" => memory.userdata.len(),
                    b"function" => self.functions - self.free_functions.len(),
                    b"thread" => self.threads.test_count(),
                    b"string" => strings,
                    _ => return Err("unknown type".into()),
                };
                Ok(vec![Value::Int(n as i64)])
            }
            Some(v) => {
                let limit = integer(v)? as usize;
                limits.bytes = (limit != 0).then_some(limit.saturating_sub(current));
                Ok(vec![])
            }
        }
    }

    fn test_panic(&mut self, args: &[Value]) -> Result<Values> {
        let Some(Value::Bytes(program)) = args.first() else {
            return Err("program expected".into());
        };
        let Ok(mut other) = self.fresh_test_state() else {
            return Ok(vec![bytes(OOM)]);
        };
        let result = other.run_api(program, vec![], vec![]);
        let message = match result {
            Ok(_) => bytes("no errors"),
            Err(msg) => {
                let error = other.take_protected_error(&msg);
                if let Some(Value::Bytes(handler)) = args.get(1) {
                    let mut steps = handler.as_ref().clone();
                    steps.extend_from_slice(b"\nreturn 1");
                    other.test_heap_mut().panic_status =
                        Some(if msg == OOM { OOM } else { "ERRRUN" });
                    match other.run_api(&steps, vec![error.clone()], vec![]) {
                        Ok(values) => values.last().cloned().unwrap_or(error),
                        Err(message) => other.take_protected_error(&message),
                    }
                } else {
                    error
                }
            }
        };
        let text = super::render(&message);
        other.close();
        Ok(vec![Value::bytes(text)])
    }

    fn do_on_thread(&mut self, source: Value) -> Result<i64> {
        let code = self.load_value(&[source])?;
        let f = at(&code, 0);
        if f == Value::Nil {
            return Ok(3);
        }
        let created = self.coroutine("coroutine.create", vec![f])?;
        let values = self.coroutine("coroutine.resume", created)?;
        Ok(match values.first() {
            Some(Value::Bool(true)) => 0,
            _ if at(&values, 1) == bytes(OOM) => 4,
            _ => 2,
        })
    }

    pub(super) fn test_memory(&mut self, name: &str, args: Values) -> Result<Values> {
        self.test_heap_mut();
        let first = at(&args, 0);
        let result = match name.strip_prefix("T.").unwrap_or(name) {
            "querytab" => {
                let id = super::table_id(first)?;
                let index = match args.get(1) {
                    None | Some(Value::Nil) => -1,
                    Some(v) => integer(v)?,
                };
                return self.tables[id].query(index);
            }
            "totalmem" => return self.memory_limit(&args),
            "alloccount" => {
                let count = args
                    .first()
                    .map(integer)
                    .transpose()?
                    .filter(|&n| n >= 0)
                    .map(|n| n as usize);
                self.test_heap_mut().limits.borrow_mut().count = count;
                return Ok(vec![]);
            }
            "allocfailnext" => {
                self.test_heap_mut().limits.borrow_mut().fail_next = true;
                return Ok(vec![]);
            }
            "newuserdata" => {
                let size = args.first().map(integer).transpose()?.unwrap_or(0) as usize;
                let nuv = args.get(1).map(integer).transpose()?.unwrap_or(0) as usize;
                self.test_userdata(size, nuv)?
            }
            "udataval" => Value::Int(match first {
                Value::Userdata(id) => id as i64,
                Value::UpvalueId(id) => id as i64,
                _ => 0,
            }),
            "newstate" => match self.fresh_test_state() {
                Ok(child) => {
                    let id = self.allocate_guest_slot()?;
                    self.put_test_state(id, child);
                    Value::Userdata(id)
                }
                Err(_) => Value::Nil,
            },
            "openlib" => {
                let Value::Bytes(name) = first else {
                    return Err("library name expected".into());
                };
                self.open_library(&name)?
            }
            "doremote" | "loadlib" => {
                let Value::Userdata(id) = first else {
                    return Err("state expected".into());
                };
                let mut other = self.take_test_state(id)?;
                let result = (|| {
                    if name.ends_with("loadlib") {
                        other.select_libraries(integer(&at(&args, 1))?, integer(&at(&args, 2))?)
                    } else {
                        let Value::Bytes(code) = at(&args, 1) else {
                            return Err("string expected".into());
                        };
                        Ok(other.run_remote(&code))
                    }
                })();
                self.put_test_state(id, other);
                return result;
            }
            "closestate" => {
                let Value::Userdata(id) = first else {
                    return Err("state expected".into());
                };
                self.take_test_state(id)?.close();
                return Ok(vec![]);
            }
            "checkpanic" => return self.test_panic(&args),
            "doonnewstack" => Value::Int(self.do_on_thread(first)?),
            "externstr" | "externKstr" => {
                let Value::Bytes(text) = first else {
                    return Err("string expected".into());
                };
                if name.ends_with("externKstr") {
                    Value::Bytes(text)
                } else {
                    self.test_alloc(text.len() + 1)?;
                    let mut external = Vec::new();
                    external
                        .try_reserve_exact(text.len() + 1)
                        .map_err(|_| OOM)?;
                    external.extend_from_slice(&text);
                    self.test_alloc(size_of::<Vec<u8>>())?;
                    Value::bytes(external)
                }
            }
            "resetCI" => {
                self.debug_state.locals.shrink_to_fit();
                return Ok(vec![]);
            }
            "reallocstack" => {
                let n = usize::try_from(integer(&first)?).map_err(|_| HUGE)?;
                if n > 1_000_000 {
                    return Err(HUGE.into());
                }
                self.test_alloc((n + self.debug_state.stack.len()) * size_of::<Value>())?;
                let mut stack = Vec::new();
                stack
                    .try_reserve_exact(self.debug_state.stack.len() + n)
                    .map_err(|_| OOM)?;
                stack.append(&mut self.debug_state.stack);
                self.debug_state.stack = stack;
                return Ok(vec![]);
            }
            "trick" => {
                self.test_heap_mut().trick = (first != Value::Nil).then_some(first);
                return Ok(vec![]);
            }
            _ => return Err("unsupported test memory function".into()),
        };
        Ok(vec![result])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn isolated_globals_hide_every_unopened_library_on_first_lookup() -> Result<()> {
        let mut vm = Lua::new();
        vm.isolate_libraries();
        for &name in LIBRARIES
            .iter()
            .chain([b"print".as_slice(), b"require", b"_VERSION"].iter())
        {
            assert_eq!(vm.lookup_field(0, name), None, "{name:?}");
        }
        assert_eq!(vm.run(b"return math, print, _G")?, vec![Value::Nil; 3]);
        vm.open_library(b"_G")?;
        assert_eq!(vm.lookup_field(0, b"print"), Some(Value::Native("print")));
        assert_eq!(vm.lookup_field(0, b"math"), None);
        let math = vm.open_library(b"math")?;
        assert!(matches!(math, Value::Table(_)));
        vm.set(0, Key::literal(b"math"), math.clone());
        assert_eq!(vm.lookup_field(0, b"math"), Some(math));
        Ok(())
    }

    #[test]
    fn allocation_retries_sweep_dead_tables_and_defer_finalizers() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(b"assert(T==nil)")?;
        vm.enable_test_api()?;
        vm.run(
            br#"
            local function new() return {} end
            local ok = pcall(new)
            assert(ok)
            T.alloccount(0)
            local ok, msg = pcall(new)
            T.alloccount()
            assert(not ok and msg == 'not enough memory')
            collectgarbage()
            T.totalmem(T.totalmem()+200)
            for i=1,100 do local transient={} end
            T.totalmem(0)
            -- A register keeps the previous table until the next write.
            load(string.dump(load[[
                T.totalmem(T.totalmem()+200)
                for i=1,100 do local transient={} end
                T.totalmem(0)
            ]]))()
            local parent={}
            T.allocfailnext()
            parent[1]=42
            assert(parent[1]==42)
            local done=false
            local obj=setmetatable({},{__gc=function() done=true end})
            T.resetCI()
            T.alloccount(0)
            obj=nil
            collectgarbage()
            T.alloccount()
            assert(not done)
            collectgarbage()
            assert(done)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn child_states_have_distinct_environments_and_selected_libraries() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local a,b=T.newstate(),T.newstate()
            assert(T.doremote(a,"k=23; return k")=="23")
            assert(T.doremote(b,"return k")==nil and k==nil)
            local _,_,code = T.doremote(b,"return missing()")
            assert(code==2)
            _,_,code = T.doremote(a,"return 1+")
            assert(code==3)
            T.loadlib(a,2,~2)
            local n,p=T.doremote(a,[[
                local initial=_G
                local env=require('_G')
                assert(initial==nil and env==_G and math==nil)
                return require('math').abs(-k), type(require('io').read)
            ]])
            assert(n=="23" and p=="function")
            T.closestate(a)
            assert(not pcall(T.doremote,a,"return 42"))
            T.closestate(b)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn userdata_slots_hold_values_until_userdata_is_swept() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local u=T.newuserdata(10,2)
            local v,p=debug.getuservalue(u,2)
            assert(v==nil and p)
            assert(debug.setuservalue(u,function() return 3 end,2)==u)
            assert(debug.setuservalue(u,123,4)==nil)
            assert(debug.setuservalue(u,42,0x100000001)==u)
            assert(debug.getuservalue(u,-4294967295)==42)
            assert(debug.setuservalue(u,17,nil)==u and debug.getuservalue(u,nil)==17)
            collectgarbage()
            assert(debug.getuservalue(u,2)()==3)
            u=nil
            collectgarbage()
        "#,
        )?;
        assert!(vm.test_heap_mut().userdata.is_empty());
        Ok(())
    }
    #[test]
    fn test_handles_share_the_table_budget_once() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.set_allocation_budget(Some(2), None);
        vm.run(
            br#"
            T.alloccount(2)
            local u=T.newuserdata(128,2)
            local child=assert(T.newstate())
            T.alloccount()
            T.closestate(child)
            assert(not pcall(T.newuserdata,1))
            assert(not pcall(T.newstate))
        "#,
        )?;
        assert_eq!(vm.table_budget, Some(0));
        Ok(())
    }

    #[test]
    fn table_growth_keeps_protected_memory_status_in_named_chunks() -> Result<()> {
        let source = br#"
            local function check(store)
                local failures = 0
                for budget = 0, 64 do
                    T.alloccount(budget)
                    local result, status = T.testC("pcall 0 1 0; pushstatus; return 2", store)
                    T.alloccount()
                    if status == "OK" then
                        assert(result and failures >= 2)
                        return
                    end
                    assert(status == "not enough memory", status)
                    assert(result == "not enough memory", result)
                    failures = failures + 1
                end
                error("allocation budget exhausted")
            end
            check(function() local t = {} t[1] = 1 return t[1] == 1 end)
            check(function() local t = {} t.x = 1 return t.x == 1 end)
            check(function()
                local t = {}
                for i = 1, 10 do t[i] = i t[i .. "a"] = {} end
                return t[10] == 10
            end)
        "#;
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run_script_named(source, &[], b"@growth.lua")?;
        let proto = crate::codegen::compile_chunk(source, b"@growth.lua")?;
        for strip in [false, true] {
            vm.run_bytecode(&crate::chunk::dump(&proto, strip)?)?;
        }
        Ok(())
    }

    #[test]
    fn string_failure_does_not_publish_partial_results() -> Result<()> {
        let source = br#"
            local s=string.rep('x',100)
            local items={s,'abc'}
            local function check(op, expected)
                assert(op()==expected)
                T.alloccount(0)
                local ok,msg=pcall(op)
                T.alloccount()
                assert(not ok and msg=='not enough memory',msg)
                T.alloccount(1)
                local ok,v=pcall(op)
                T.alloccount()
                assert(ok and v==expected)
            end
            check(function() return s..42 end, s..'42')
            check(function() return string.rep(s,2,'!') end, s..'!'..s)
            check(function() return table.concat(items,'',1,1) end,s)
            local wrapped=coroutine.wrap(function() return string.rep(s,2) end)
            local function invoke() return (wrapped()) end
            T.alloccount(0)
            local ok,msg=pcall(invoke)
            T.alloccount()
            assert(not ok and msg=='not enough memory',msg)
            local explicit=coroutine.wrap(function() error('not enough memory',0) end)
            local ok,msg=pcall(function() return (explicit()) end)
            assert(not ok and msg:find(': not enough memory',1,true),'explicit '..tostring(msg))
            local o=setmetatable({},{__concat=function() return s end})
            T.alloccount(0)
            local x=o..s
            T.alloccount()
            assert(x==s)
        "#;
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run_script_named(source, &[], b"@oom.lua")
            .map_err(|e| format!("source {e}"))?;
        let proto = crate::codegen::compile_chunk(source, b"=strings")?;
        vm.run_bytecode(&crate::chunk::dump(&proto, false)?)
            .map_err(|e| format!("dump {e}"))?;
        Ok(())
    }

    #[test]
    fn string_capacity_overflow_returns_an_error_before_copying() {
        assert_eq!(
            crate::stdlib::string_buffer(usize::MAX, |_| Ok(())),
            Err("string length overflow".into())
        );
        assert_eq!(
            crate::stdlib::string_buffer(isize::MAX as usize + 1, |_| Ok(())),
            Err(OOM.into())
        );
        assert_eq!(
            crate::stdlib::string_buffer(0, |_| Err(OOM.into())),
            Ok(vec![])
        );
    }
}
