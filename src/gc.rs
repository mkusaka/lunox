//! Stop-the-world tracing from lexical slots, registers and live temporaries.
use super::{Env, Key, Lua, Slot, Value, Varargs};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum Object {
    Table(usize),
    Function(usize),
    Thread(usize),
}

impl Object {
    fn from_value(value: &Value) -> Option<Self> {
        match value {
            Value::Table(id) => Some(Self::Table(*id)),
            Value::Function(id) => Some(Self::Function(*id)),
            Value::Thread(id) => Some(Self::Thread(*id)),
            _ => None,
        }
    }

    fn from_key(key: &Key) -> Option<Self> {
        match key {
            Key::Table(id) => Some(Self::Table(*id)),
            Key::Function(id) => Some(Self::Function(*id)),
            Key::Thread(id) => Some(Self::Thread(*id)),
            _ => None,
        }
    }
}

/// An active lexical binding can be mutated by a nested call. Trace the slot
/// itself at collection time, while expression temporaries keep their values.
#[derive(Default)]
pub(super) struct Roots {
    slots: Vec<Slot>,
    objects: Vec<Object>,
}

#[derive(Clone, Copy, Default)]
pub(super) struct Mark {
    slots: usize,
    objects: usize,
}

impl Roots {
    pub(super) fn mark(&self) -> Mark {
        Mark { slots: self.slots.len(), objects: self.objects.len() }
    }

    pub(super) fn restore(&mut self, mark: Mark) {
        self.slots.truncate(mark.slots);
        self.objects.truncate(mark.objects);
    }

    pub(super) fn slot(&mut self, slot: &Slot) {
        self.slots.push(slot.clone());
    }

    pub(super) fn value(&mut self, value: &Value) {
        if let Some(object) = Object::from_value(value) {
            self.objects.push(object);
        }
    }

    pub(super) fn values(&mut self, values: &[Value]) {
        self.objects.extend(values.iter().filter_map(Object::from_value));
    }

    pub(super) fn env(&mut self, env: &Env) {
        self.slots.extend(env.locals.values().cloned());
        match &env.varargs {
            Varargs::Named(id) => self.objects.push(Object::Table(*id)),
            Varargs::Hidden(args) => self.values(args),
            Varargs::None => {}
        }
    }
}

#[derive(Default)]
pub(super) struct Finalizers {
    order: Vec<usize>,
    registered: BTreeSet<usize>,
    busy: bool,
}

impl Lua {
    pub(super) fn install_metatable(&mut self, id: usize, mt: usize) {
        self.metatables.insert(id, mt);
        // Adding __gc to a metatable later does not mark earlier instances.
        if self.tables[mt].contains_key(&Key::bytes(b"__gc".to_vec()))
            && self.finalizers.registered.insert(id)
        {
            self.finalizers.order.push(id);
        }
    }

    fn finalize(&mut self, pending: Vec<usize>) {
        if pending.is_empty() { return; }
        let original = self.pending_error.take();
        self.finalizers.busy = true;
        let mark = self.roots.mark();
        for id in pending.into_iter().rev() {
            self.finalizers.registered.remove(&id);
            let object = Value::Table(id);
            if let Some(handler) = self.metamethod(&object, "__gc") {
                // A failed finalizer does not abort the next one or replace
                // an exception already in flight.
                let _ = self.call(handler, vec![object]);
                self.pending_error = None;
                self.roots.restore(mark);
            }
        }
        self.finalizers.busy = false;
        self.pending_error = original;
    }

    /// Run pending table finalizers, including those for reachable objects,
    /// and return buffered output. Dropping a VM never executes guest code.
    pub fn close(mut self) -> Vec<u8> {
        let pending = std::mem::take(&mut self.finalizers.order);
        self.finalize(pending);
        self.take_output()
    }

    pub(super) fn control_gc(&mut self, option: Value) -> super::Result<Value> {
        if self.finalizers.busy { return Ok(Value::Nil); }
        let action: &[u8] = match &option {
            Value::Nil => b"collect",
            Value::Bytes(b) => b,
            _ => return Err("collectgarbage expects a string".into()),
        };
        match action {
            // Lower bound on VM-owned storage excluding allocator overhead,
            // callbacks and shared code.
            b"count" => {
                let mut bytes = self.tables.capacity() * std::mem::size_of::<super::Table>()
                    + self.functions.capacity() * std::mem::size_of::<Option<super::Rc<super::Closure>>>();
                for table in &self.tables {
                    bytes += table.len() * std::mem::size_of::<(Key, Value)>();
                    for (key, value) in table {
                        if let Key::Bytes(s) = key { bytes += s.capacity(); }
                        if let Value::Bytes(s) = value { bytes += s.capacity(); }
                    }
                }
                return Ok(Value::Float(bytes as f64 / 1024.0));
            }
            b"stop" => self.gc_paused = true,
            b"restart" => self.gc_paused = false,
            b"collect" => self.collect_live(),
            // One step currently runs a complete mark-and-sweep cycle.
            b"step" => {
                self.collect_live();
                return Ok(Value::Bool(true));
            }
            b"isrunning" => return Ok(Value::Bool(!self.gc_paused)),
            _ => return Err("unsupported collectgarbage option".into()),
        }
        Ok(Value::Int(0))
    }

    // Values already returned to Rust have no lifetime parameter, so keep those
    // object handles pinned until their VM is dropped.
    pub(super) fn collect_after_chunk(&mut self, returned: &[Value]) {
        self.pending_error = None;
        self.exported.extend(returned.iter().filter_map(Object::from_value));
        self.roots.restore(Mark::default());
        if !self.gc_paused {
            self.collect_live();
        }
    }

    fn collect_live(&mut self) {
        let mut queue: Vec<_> = self.exported.iter().copied().collect();
        queue.extend(self.roots.objects.iter().copied());
        for slot in &self.roots.slots {
            queue.extend(Object::from_value(&slot.borrow()));
        }
        queue.extend(self.pending_error.as_ref().and_then(Object::from_value));
        queue.extend(self.debug_state.stack.iter().filter_map(Object::from_value));
        queue.push(Object::Table(0));
        queue.push(Object::Thread(0));
        queue.push(Object::Table(self.stdout_id));
        queue.extend(self.debug_state.hook.as_ref().and_then(Object::from_value));
        queue.extend(self.modules.map(Object::Table));
        let mut marked = BTreeSet::new();
        let mut weak_tables = Vec::new();
        let mode_key = Key::bytes(b"__mode".to_vec());
        // A weak-key table's reference to its value becomes strong only
        // when the key is marked through some other path. Waiting on the
        // key lets chains converge without repeatedly scanning the heap.
        let mut pending: BTreeMap<Object, Vec<Object>> = BTreeMap::new();
        let mut finalizing = Vec::new();
        loop {
            while let Some(obj) = queue.pop() {
                if !marked.insert(obj) {
                    continue;
                }
                if let Some(values) = pending.remove(&obj) {
                    queue.extend(values);
                }
                match obj {
                    Object::Table(id) => {
                        let mut weak_keys = false;
                        let mut weak_values = false;
                        if let Some(&mt) = self.metatables.get(&id) {
                            queue.push(Object::Table(mt));
                            if let Some(Value::Bytes(mode)) = self.tables[mt].get(&mode_key) {
                                for &byte in mode.iter() {
                                    match byte {
                                        b'k' => weak_keys = true,
                                        b'v' => weak_values = true,
                                        0 => break,
                                        _ => {}
                                    }
                                }
                            }
                        }
                        if weak_keys || weak_values {
                            weak_tables.push((id, weak_values));
                        }
                        for (key, value) in &self.tables[id] {
                            let key = Object::from_key(key);
                            if !weak_keys {
                                queue.extend(key);
                            }
                            if weak_values {
                                continue;
                            }
                            let Some(target) = Object::from_value(value) else { continue };
                            if let Some(k) = key.filter(|k| weak_keys && !marked.contains(k)) {
                                pending.entry(k).or_default().push(target);
                            } else {
                                queue.push(target);
                            }
                        }
                    }
                    Object::Thread(id) => {
                        self.threads.trace(id, |v| queue.extend(Object::from_value(v)));
                    }
                    Object::Function(id) => {
                        if let Some(thread) = self.threads.wrapper(id) {
                            queue.push(Object::Thread(thread));
                        }
                        if let Some(f) = self.byte_functions.get(&id) {
                            for slot in &f.upvalues {
                                queue.extend(Object::from_value(&slot.borrow()));
                            }
                        }
                        if let Some(closure) = &self.functions[id] {
                            for slot in closure.locals.values() {
                                queue.extend(Object::from_value(&slot.borrow()));
                            }
                        }
                    }
                }
            }
            if !finalizing.is_empty() { break; }
            // Queue all unreachable finalizable objects together. A strong
            // link from one pending object to another cannot postpone it.
            self.finalizers.order.retain(|&id| {
                if marked.contains(&Object::Table(id)) {
                    true
                } else {
                    finalizing.push(id);
                    false
                }
            });
            if finalizing.is_empty() { break; }
            // Lua clears weak values before resurrection. Weak keys survive
            // until the next cycle so the finalizer can consult side data.
            for &(id, weak_values) in &weak_tables {
                if weak_values {
                    self.tables[id].retain(|_, v| {
                        Object::from_value(v).is_none_or(|o| marked.contains(&o))
                    });
                }
            }
            queue.extend(finalizing.iter().copied().map(Object::Table));
        }
        // Clear dead references before indices can be reused. Strong edges
        // are already marked. Strings and other scalar keys/values are
        // represented inline and are never dropped merely for being weak.
        for (id, _) in weak_tables {
            self.tables[id].retain(|key, value| {
                Object::from_key(key).is_none_or(|k| marked.contains(&k))
                    && Object::from_value(value).is_none_or(|v| marked.contains(&v))
            });
        }
        self.free_tables.clear();
        for (id, table) in self.tables.iter_mut().enumerate() {
            if !marked.contains(&Object::Table(id)) {
                table.clear();
                self.metatables.remove(&id);
                self.readers.remove(id);
                self.free_tables.push(id);
            }
        }
        self.threads.retain(|id| marked.contains(&Object::Thread(id)));
        self.free_functions.clear();
        for (id, closure) in self.functions.iter_mut().enumerate() {
            if !marked.contains(&Object::Function(id)) {
                *closure = None;
                self.callbacks.remove(&id);
                self.threads.forget_wrapper(id);
                self.byte_functions.remove(&id);
                self.free_functions.push(id);
            }
        }
        self.finalize(finalizing);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn collect_cycles_and_trace_keys_and_closed_upvalues() -> super::super::Result<()> {
        let mut lua = Lua::new();
        lua.run(b"local key={42}; local t={[key]=1}; function get() return next(t) end")?;
        let retained = lua.tables.len();
        for _ in 0..5 {
            lua.run(b"local t={}; t.self=t; t.fn=function() return t end")?;
            assert_eq!(lua.tables.len(), retained + 1);
            assert_eq!(lua.free_tables.len(), 1);
            assert_eq!(lua.free_functions.len(), 1);
        }
        assert_eq!(lua.run(b"return get()[1]")?, vec![Value::Int(42)]);
        Ok(())
    }

    #[test]
    fn all_three_node_graphs_match_transitive_closure() {
        // Every directed graph (including cycles and self-loops), crossed
        // with every subset of roots. The oracle uses bit-set propagation
        // instead of the collector's work queue.
        for edges in 0..512u16 {
            for roots in 0..8u16 {
                let mut vm = Lua::new();
                let nodes = [vm.alloc(), vm.alloc(), vm.alloc()];
                for (i, &source) in nodes.iter().enumerate() {
                    if roots & (1 << i) != 0 {
                        vm.set(0, Key::Int(i as i64), Value::Table(source));
                    }
                    for (j, &dest) in nodes.iter().enumerate() {
                        if edges & (1 << (3 * i + j)) != 0 {
                            vm.set(source, Key::Int(j as i64), Value::Table(dest));
                        }
                    }
                }

                let mut reachable = roots;
                for _ in 0..3 {
                    for i in 0..3 {
                        if reachable & (1 << i) != 0 {
                            reachable |= (edges >> (3 * i)) & 7;
                        }
                    }
                }

                vm.collect_after_chunk(&[]);
                for (i, id) in nodes.iter().enumerate() {
                    assert_eq!(
                        vm.free_tables.contains(id),
                        reachable & (1 << i) == 0,
                        "edges={edges} roots={roots} node={i}"
                    );
                }
                let reusable = vm.free_tables.clone();
                vm.collect_after_chunk(&[]);
                assert_eq!(vm.free_tables, reusable);
                let reclaimed: BTreeSet<_> = reusable.iter().map(|_| vm.alloc()).collect();
                assert_eq!(reclaimed, reusable.into_iter().collect::<BTreeSet<_>>());
            }
        }
    }

    #[test]
    fn errors_and_reuse_do_not_leak_metatables_or_closures() -> super::super::Result<()> {
        let mut vm = Lua::new();
        let initial = vm.tables.len();
        for _ in 0..64 {
            vm.set_budget(Some(200));
            vm.set_allocation_budget(Some(2), Some(1));
            assert!(vm.run(b"local t = setmetatable({}, {__call=function() end}); error(t)").is_err());
            assert_eq!(vm.tables.len(), initial + 2);
            assert_eq!(vm.free_tables.len(), 2);
            assert_eq!(vm.free_functions.len(), 1);
            assert!(vm.metatables.is_empty());
            assert!(vm.pending_error.is_none());
            vm.set_allocation_budget(Some(1), Some(0));
            vm.run(b"local t = {}; assert(getmetatable(t) == nil and next(t) == nil)")?;
        }
        Ok(())
    }

    #[test]
    fn exported_handles_keep_identity_across_repeated_collections() -> super::super::Result<()> {
        let mut vm = Lua::new();
        let exports = vm.run(b"local t = {123}; return t, function() return t end")?;
        let [Value::Table(t), Value::Function(f)] = exports.as_slice() else {
            return Err("missing exported objects".into());
        };
        for _ in 0..64 {
            vm.run(b"local t = {}; t.self = t; t.fn = function() return t end")?;
            assert!(!vm.free_tables.contains(t));
            assert!(!vm.free_functions.contains(f));
            assert_eq!(vm.get(*t, Value::Int(1)), Value::Int(123));
            assert_eq!(vm.call(Value::Function(*f), Vec::new())?, [Value::Table(*t)]);
        }
        Ok(())
    }

    #[test]
    fn weak_values_clear_dead_objects_before_slot_reuse() -> super::super::Result<()> {
        let mut vm = Lua::new();
        vm.run(br#"
            keep = {}
            weak = setmetatable({
                dead={}, live=keep, word='string', number=7, func=function() end
            }, {__mode='v'})
        "#)?;
        vm.run(br#"
            local recycled = {}
            assert(weak.live == keep and weak.dead == nil and weak.func == nil)
            assert(weak.word == 'string' and weak.number == 7)
            keep=nil
        "#)?;
        vm.run(b"assert(weak.live==nil)")?;
        Ok(())
    }

    #[test]
    fn ephemerons_reach_a_fixpoint_without_retaining_dead_cycles() -> super::super::Result<()> {
        let mut vm = Lua::new();
        vm.run(br#"
            root = {}
            weak = setmetatable({}, {__mode='k'})
            local a, b, dead = {}, {}, {}
            weak[root] = a
            weak[a] = b
            weak[b] = {answer=42}
            weak[dead] = {back=dead}
            weak.word = {answer=33}
        "#)?;
        vm.run(br#"
            assert(weak[weak[weak[root]]].answer==42)
            assert(weak.word.answer==33)
            local n=0
            for k, v in pairs(weak) do n=n+1 end
            assert(n==4)
            root=nil
        "#)?;
        vm.run(b"assert(next(weak)=='word' and next(weak,'word')==nil)")?;
        Ok(())
    }

    #[test]
    fn fully_weak_entries_require_both_ends_to_survive() -> super::super::Result<()> {
        let mut vm = Lua::new();
        vm.run(br#"
            k, v = {}, {}
            weak = setmetatable({}, {__mode='kv'})
            weak[k] = v
            weak[{}] = v
            weak.temp = {}
            weak[function() end] = 7
        "#)?;
        vm.run(b"assert(weak[k]==v and next(weak)==k and next(weak,k)==nil); v=nil")?;
        vm.run(b"assert(next(weak)==nil)")?;
        Ok(())
    }

    #[test]
    fn explicit_collection_rescans_locals_and_clears_weak_values_immediately() -> super::super::Result<()> {
        let mut vm = Lua::new();
        vm.run(br#"
            collectgarbage('stop')
            local refs=setmetatable({}, {__mode='v'})
            local live={n=42}
            refs[1]=live
            refs[2]={}
            collectgarbage()
            assert(refs[1]==live and refs[2]==nil)
            live=nil
            assert(collectgarbage('step'))
            assert(refs[1]==nil and not collectgarbage('isrunning'))
            collectgarbage('restart')
        "#)?;
        Ok(())
    }

    #[test]
    fn active_operands_and_close_results_survive_reentrant_collections() -> super::super::Result<()> {
        let mut vm = Lua::new();
        vm.run(br#"
            local function pressure()
                collectgarbage()
                local a,b,c,d={},{},{},{}
                return 3
            end
            local function pick(x,...) return x end
            local t = {x=pick({7},pressure()),z=pressure()}
            assert(t.x[1]==7 and t.z==3)
            local obj={method=function(self,arg) return arg+1 end}
            local function erase()
                obj.method=nil
                return pressure()
            end
            assert(obj:method(erase())==4)
            local function closed()
                local a <close> = setmetatable({}, {__close=pressure})
                return {n=42}
            end
            assert(closed().n==42)
            local token={n=5}
            local function swap()
                token={n=6}
                pressure()
            end
            swap()
            assert(token.n==6)
        "#)?;
        Ok(())
    }

    #[test]
    fn active_and_suspended_register_frames_keep_their_slots() -> super::super::Result<()> {
        let mut vm = Lua::new();
        vm.run(br#"
            local f=assert(load(string.dump(function()
                local a={x=17}
                collectgarbage()
                local b={x=8}
                return a.x+b.x
            end)))
            assert(f()==25)
            local function helper(n)
                collectgarbage()
                coroutine.yield(n)
                collectgarbage()
                local garbage={}
                return n+1
            end
            local co=coroutine.create(function()
                local live={n=10}
                local x=helper(7)
                return live.n+x
            end)
            assert(coroutine.resume(co))
            collectgarbage()
            local ok,v=coroutine.resume(co)
            assert(ok and v==18)
        "#)?;
        Ok(())
    }

    #[test]
    fn collection_reclaims_unreachable_objects_inside_a_long_chunk() -> super::super::Result<()> {
        let mut vm = Lua::new();
        let base = vm.tables.len();
        vm.run(br#"
            for i=1,100 do
                do
                    local t={}
                    t[1]=t
                    t.f=function() return t end
                end
                collectgarbage()
            end
        "#)?;
        assert!(vm.tables.len() <= base + 1);
        assert!(vm.functions.len() <= 1);
        Ok(())
    }

    #[test]
    fn finalizers_run_in_reverse_order_and_can_resurrect_objects() -> super::super::Result<()> {
        let mut vm = Lua::new();
        vm.run(br#"
            log=''
            local mt={__gc=function(t)
                log=log..t.id
                if t.id=='a' then saved=t end
            end}
            do
                local a=setmetatable({id='a',child={42}},mt)
                local b=debug.setmetatable({id='b'},mt)
                a.b=b
                b.a=a
            end
            collectgarbage()
            assert(log=='ba' and saved.child[1]==42)
            collectgarbage()
            assert(saved.b.a==saved)
            saved=nil
            collectgarbage()
            assert(log=='ba')
        "#)?;
        Ok(())
    }

    #[test]
    fn pending_finalizers_keep_weak_keys_but_not_weak_values() -> super::super::Result<()> {
        let mut vm=Lua::new();
        vm.run(br#"
            local keys=setmetatable({}, {__mode='k'})
            local vals=setmetatable({}, {__mode='v'})
            local observed=false
            local mt={__gc=function(t)
                observed=keys[t].n==42 and vals[1]==nil and collectgarbage()==nil
            end}
            do
                local t=setmetatable({},mt)
                keys[t]={n=42}
                vals[1]=t
            end
            collectgarbage()
            assert(observed and next(keys)~=nil)
            collectgarbage()
            assert(next(keys)==nil)
        "#)?;
        Ok(())
    }

    #[test]
    fn registration_requires_gc_field_and_shutdown_runs_remaining_handlers_once() -> super::super::Result<()> {
        let mut vm=Lua::new();
        vm.run(br#"
            local mt={}
            stale=setmetatable({id='stale'},mt)
            mt.__gc=function(t)
                print(t.id)
                if t.id=='b' then error('ignored') end
                if t.id=='once' then revived=t end
            end
            first=setmetatable({id='a'},mt)
            setmetatable(first,mt)
            last=setmetatable({id='b'},mt)
            do local t=setmetatable({id='once'},mt) end
            collectgarbage()
        "#)?;
        assert_eq!(vm.close(), b"once\nb\na\n");
        Ok(())
    }

    #[test]
    fn suspended_frame_keeps_its_function_alive() -> super::super::Result<()> {
        let mut vm=Lua::new();
        vm.run(br#"
            local weak=setmetatable({}, {__mode='v'})
            local function f() coroutine.yield() end
            weak[1]=f
            local thread=coroutine.create(f)
            f=nil
            assert(coroutine.resume(thread))
            collectgarbage()
            assert(weak[1]~=nil)
            assert(coroutine.resume(thread))
            collectgarbage()
            assert(weak[1]==nil)
        "#)?;
        Ok(())
    }
}
