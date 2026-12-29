//! Tracing at the point where no evaluator frames remain on the stack.
use super::{Key, Lua, Value};
use std::collections::BTreeSet;

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum Object {
    Table(usize),
    Function(usize),
}

impl Object {
    fn from_value(value: &Value) -> Option<Self> {
        match value {
            Value::Table(id) => Some(Self::Table(*id)),
            Value::Function(id) => Some(Self::Function(*id)),
            _ => None,
        }
    }

    fn from_key(key: &Key) -> Option<Self> {
        match key {
            Key::Table(id) => Some(Self::Table(*id)),
            Key::Function(id) => Some(Self::Function(*id)),
            _ => None,
        }
    }
}

impl Lua {
    // No active stack is traced, so explicit collection is deferred until
    // the current top-level chunk returns or unwinds.
    pub(super) fn control_gc(&mut self, option: Value) -> super::Result<Value> {
        let action: &[u8] = match &option {
            Value::Nil => b"collect",
            Value::Bytes(b) => b,
            _ => return Err("collectgarbage expects a string".into()),
        };
        match action {
            b"stop" => self.gc_paused = true,
            b"restart" => self.gc_paused = false,
            b"collect" => self.gc_requested = true,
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
        if self.gc_paused && !self.gc_requested {
            return;
        }
        self.gc_requested = false;
        let mut queue: Vec<_> = self.exported.iter().copied().collect();
        queue.push(Object::Table(0));
        let mut marked = BTreeSet::new();
        while let Some(obj) = queue.pop() {
            if !marked.insert(obj) {
                continue;
            }
            match obj {
                Object::Table(id) => {
                    if let Some(&mt) = self.metatables.get(&id) {
                        queue.push(Object::Table(mt));
                    }
                    for (key, value) in &self.tables[id] {
                        queue.extend(Object::from_key(key));
                        queue.extend(Object::from_value(value));
                    }
                }
                Object::Function(id) => {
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
        self.free_tables.clear();
        for (id, table) in self.tables.iter_mut().enumerate() {
            if !marked.contains(&Object::Table(id)) {
                table.clear();
                self.metatables.remove(&id);
                self.free_tables.push(id);
            }
        }
        self.free_functions.clear();
        for (id, closure) in self.functions.iter_mut().enumerate() {
            if !marked.contains(&Object::Function(id)) {
                *closure = None;
                self.callbacks.remove(&id);
                self.byte_functions.remove(&id);
                self.free_functions.push(id);
            }
        }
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
}
