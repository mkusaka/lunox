//! Measurements from Lunox's own storage for the optional test API.
//! Lunox has no C string buckets or native stack pointers. A retained
//! scratch set indexes observed short strings by content for each query.
use super::{Key, Lua, Rc, Result, Value, Values};

impl Lua {
    pub(super) fn test_stats(&mut self, name: &str) -> Result<Values> {
        let values = match name {
            "T.querystr" => {
                let mut strings = std::mem::take(&mut self.test_heap_mut().strings);
                let mut visit = |s: &Rc<Vec<u8>>| {
                    if s.len() <= 40 {
                        strings.insert(s.clone());
                    }
                };
                // Include nested and unreachable-but-not-yet-collected tables,
                // just as a string census before sweeping would.
                for table in &self.tables {
                    for (key, value) in table.stored_entries() {
                        if let Key::Bytes(s) = &key {
                            visit(&s.shared());
                        }
                        if let Value::Bytes(s) = value {
                            visit(s);
                        }
                    }
                }
                let locals = self
                    .debug_state
                    .locals
                    .iter()
                    .flat_map(|frame| frame.bindings.iter().map(|(_, slot)| slot));
                let captures = self
                    .functions
                    .iter()
                    .flatten()
                    .flat_map(|f| f.locals.values());
                let callbacks = self.callback_slots.values().flatten();
                for slot in locals.chain(captures).chain(callbacks) {
                    if let Value::Bytes(s) = &*slot.borrow() {
                        visit(s);
                    }
                }
                let result = vec![strings.capacity(), strings.len()];
                // Keep only the allocation. The query never pins guest strings.
                strings.clear();
                self.test_heap_mut().strings = strings;
                result
            }
            "T.stacklevel" => {
                // Logical frames and allocated slots, not the native process
                // stack. Return the byte offset of the top instead of an address.
                let (extra, reserved) = self.test_heap_mut().frames.usage();
                let stack = &self.debug_state.stack;
                let top = stack.len() + extra;
                vec![
                    top,
                    stack.capacity() + reserved,
                    self.native_depth,
                    self.debug_state.locals.capacity() + reserved,
                    top * size_of::<Value>(),
                ]
            }
            _ => return Err("unknown statistics query".into()),
        };
        Ok(values.into_iter().map(|n| Value::Int(n as i64)).collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Value::{Int, Table};

    #[test]
    fn string_census_deduplicates_short_values_without_pinning() -> Result<()> {
        let mut vm = Lua::new();
        let initial = vm.test_stats("T.querystr")?;
        let id = vm.guest_table()?;
        let s = Rc::new(b"an uncommon byte string\0".to_vec());
        let weak = Rc::downgrade(&s);
        vm.set(id, Key::Int(1), Value::Bytes(s.clone()));
        vm.set(id, Key::Int(2), Value::bytes(s.as_ref().clone()));
        vm.set(id, Key::shared(s), Table(id));
        vm.set(id, Key::Int(3), Value::bytes(vec![b'x'; 41]));
        let next = vm.test_stats("T.querystr")?;
        let Int(before) = initial[1] else { panic!() };
        assert_eq!(next[1], Int(before + 1));
        vm.run(b"collectgarbage()")?;
        assert!(weak.upgrade().is_none());
        assert_eq!(vm.test_stats("T.querystr")?[1], Int(before));
        Ok(())
    }

    #[test]
    fn collecting_under_allocation_pressure_preserves_storage() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local strings = {}
            for i = 1, 1000 do strings[i] = "sample" .. i end
            local cap, count = T.querystr()
            assert(cap >= count and count > 1000)
            local function recurse(n)
                if n > 0 then recurse(n-1) end
            end
            recurse(180)
            local _, frames = T.stacklevel()
            assert(frames > 180)
            strings = nil
            T.alloccount(0)
            collectgarbage()
            T.alloccount()
            assert(select(2, T.stacklevel()) == frames)
            local now, used = T.querystr()
            assert(now == cap and used < count)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn stack_tracks_actual_deep_calls() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local function descend(n)
                if n > 0 then descend(n - 1) else
                    local top, capacity, calls, frames, used = T.stacklevel()
                    assert(top >= 180 and capacity >= top and calls > 0)
                    assert(frames >= top and used >= top)
                end
            end
            local before = T.stacklevel()
            descend(180)
            local after, capacity = T.stacklevel()
            assert(after == before and capacity > 180)
        "#,
        )?;
        Ok(())
    }
}
