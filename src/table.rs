//! Sequence operations on Lua tables.
use super::{Key, Lua, Result, Value, Values, at, integer, render, table_id, truth};

fn optional_index(args: &[Value], index: usize, default: i64) -> Result<i64> {
    match at(args, index) {
        Value::Nil => Ok(default),
        n => integer(n),
    }
}

fn as_string(value: Value) -> Result<Vec<u8>> {
    match value {
        Value::Bytes(bytes) => Ok(std::rc::Rc::unwrap_or_clone(bytes)),
        Value::Int(_) | Value::Float(_) => Ok(render(&value)),
        _ => Err("expected a string or number".into()),
    }
}

impl Lua {
    fn less(&mut self, cmp: &Value, a: &Value, b: &Value) -> Result<bool> {
        self.tick()?;
        if *cmp == Value::Nil {
            Ok(truth(&self.binary_op("<", a.clone(), b.clone())?))
        } else {
            let result = self.call(cmp.clone(), vec![a.clone(), b.clone()])?;
            Ok(truth(&at(&result, 0)))
        }
    }

    // Use a fallible heap sort so a Lua comparator error is propagated
    // directly. The loop always descends, even for inconsistent predicates.
    fn sift(&mut self, values: &mut [Value], mut root: usize, cmp: &Value) -> Result<()> {
        while root < values.len() / 2 {
            let mut child = root * 2 + 1;
            if child + 1 < values.len() && self.less(cmp, &values[child], &values[child + 1])? {
                child += 1;
            }
            if !self.less(cmp, &values[root], &values[child])? {
                break;
            }
            values.swap(root, child);
            root = child;
        }
        Ok(())
    }

    fn move_sequence(&mut self, source: usize, args: &[Value]) -> Result<Values> {
        let first = integer(at(args, 1))?;
        let last = integer(at(args, 2))?;
        let target = integer(at(args, 3))?;
        let dest = match at(args, 4) {
            Value::Nil => source,
            value => table_id(value)?,
        };
        if first <= last {
            let span = last
                .checked_sub(first)
                .filter(|n| *n < i64::MAX)
                .ok_or("too many elements to move")?;
            let end = target.checked_add(span).ok_or("destination wrap around")?;

            if self.metamethod(&Value::Table(source), "__index").is_some()
                || self.metamethod(&Value::Table(dest), "__newindex").is_some()
            {
                let reverse = source == dest && target > first && target <= last;
                for n in 0..=span {
                    self.tick()?;
                    let i = if reverse { span - n } else { n };
                    let value = self.lookup(Value::Table(source), Value::Int(first + i))?;
                    self.assign(dest, Key::Int(target + i), value)?;
                }
                return Ok(vec![Value::Table(dest)]);
            }
            // Copy the populated keys first so overlapping moves preserve the
            // original values, including holes that clear destination keys.
            let mut entries = Vec::new();
            for (key, value) in self.tables[source].range(Key::Int(first)..=Key::Int(last)) {
                if let Key::Int(i) = *key {
                    entries.push((Key::Int(target + (i - first)), value.clone()));
                }
            }
            let keys: Vec<_> = self.tables[dest]
                .range(Key::Int(target)..=Key::Int(end))
                .map(|(key, _)| key.clone())
                .collect();
            for key in keys {
                self.tables[dest].remove(&key);
            }
            self.tables[dest].extend(entries);
        }
        Ok(vec![Value::Table(dest)])
    }

    pub(super) fn table_lib(&mut self, name: &str, args: Values) -> Result<Values> {
        if name == "table.create" {
            let array = integer(at(&args, 0))?;
            let hash = optional_index(&args, 1, 0)?;
            for hint in [array, hash] {
                if !(0..=i64::from(i32::MAX)).contains(&hint) {
                    return Err("table capacity out of range".into());
                }
            }
            let id = self.guest_table()?;
            self.tables[id].reserve(array as usize, hash as usize)?;
            return Ok(vec![Value::Table(id)]);
        }
        if name == "table.pack" {
            let id = self.guest_table()?;
            if self.test_limits_active() {
                self.test_alloc(args.len() * size_of::<(Key, Value)>())?;
                self.test_alloc(size_of::<(Key, Value)>())?;
                self.tables[id].reserve(args.len(), 1)?;
            }
            self.set(id, Key::bytes(b"n".to_vec()), Value::Int(args.len() as i64));
            for (index, value) in args.into_iter().enumerate() {
                self.set(id, Key::Int(index as i64 + 1), value);
            }
            return Ok(vec![Value::Table(id)]);
        }
        if name == "table.unpack" {
            let source = at(&args, 0);
            let start = optional_index(&args, 1, 1)?;
            let end = match at(&args, 2) {
                Value::Nil => integer(self.unary_op("#", source.clone())?)
                    .map_err(|_| "object length is not an integer")?,
                value => integer(value)?,
            };
            // Both endpoints are included. A result list cannot occupy the
            // entire Lua stack, even if the caller discards every result.
            if start <= end && start.abs_diff(end) >= 1_000_000 - 1 {
                return Err("too many results to unpack".into());
            }
            return (start..=end)
                .map(|i| {
                    self.tick()?;
                    let value = self.lookup(source.clone(), Value::Int(i))?;
                    self.roots.value(&value);
                    Ok(value)
                })
                .collect();
        }
        let id = table_id(at(&args, 0))
            .map_err(|_| self.bad_argument(name, 1, "table", &at(&args, 0)))?;
        if name == "table.move" {
            return self.move_sequence(id, &args);
        }
        let len = integer(self.unary_op("#", Value::Table(id))?)
            .map_err(|_| "object length is not an integer")?;
        match name {
            "table.sort" => {
                if len < 2 {
                    return Ok(Vec::new());
                }
                let cmp = at(&args, 1);
                if !matches!(cmp, Value::Nil | Value::Function(_) | Value::Native(_)) {
                    return Err("table.sort expects a comparator function".into());
                }
                if len > 1_000_000 {
                    return Err("array too big to sort".into());
                }
                let mut values: Values = (1..=len)
                    .map(|i| {
                        self.tick()?;
                        let value = self.lookup(Value::Table(id), Value::Int(i))?;
                        self.roots.value(&value);
                        Ok(value)
                    })
                    .collect::<Result<_>>()?;
                for i in (0..values.len() / 2).rev() {
                    self.sift(&mut values, i, &cmp)?;
                }
                for i in (1..values.len()).rev() {
                    values.swap(0, i);
                    self.sift(&mut values[..i], 0, &cmp)?;
                }
                // A heap sort terminates even when the predicate violates
                // strict ordering. Reject a result with a reversed pair.
                if cmp != Value::Nil {
                    for pair in values.windows(2) {
                        if self.less(&cmp, &pair[1], &pair[0])? {
                            return Err("invalid order function for sorting".into());
                        }
                    }
                }
                for (i, value) in values.into_iter().enumerate() {
                    self.assign(id, Key::Int(i as i64 + 1), value)?;
                }
                Ok(Vec::new())
            }
            "table.insert" => {
                let end = len.wrapping_add(1);
                let (pos, value) = match args.as_slice() {
                    [_, value] => {
                        self.assign(id, Key::Int(end), value.clone())?;
                        return Ok(Vec::new());
                    }
                    [_, index, value] => (integer(index.clone())?, value),
                    _ => return Err("wrong number of arguments to 'insert'".into()),
                };
                if !(1..=end).contains(&pos) {
                    return Err("position out of bounds".into());
                }
                for i in (pos..=len).rev() {
                    self.tick()?;
                    let v = self.lookup(Value::Table(id), Value::Int(i))?;
                    self.assign(id, Key::Int(i + 1), v)?;
                }
                self.assign(id, Key::Int(pos), value.clone())?;
                Ok(Vec::new())
            }
            "table.remove" => {
                let pos = optional_index(&args, 1, len)?;
                if pos != len && !(1..=len.saturating_add(1)).contains(&pos) {
                    return Err("position out of bounds".into());
                }
                let value = self.lookup(Value::Table(id), Value::Int(pos))?;
                self.roots.value(&value);
                for i in pos..len {
                    self.tick()?;
                    let v = self.lookup(Value::Table(id), Value::Int(i + 1))?;
                    self.assign(id, Key::Int(i), v)?;
                }
                self.assign(id, Key::Int(len.max(pos)), Value::Nil)?;
                Ok(vec![value])
            }
            "table.concat" => {
                let separator = match at(&args, 1) {
                    Value::Nil => Vec::new(),
                    value => as_string(value)?,
                };
                let start = optional_index(&args, 2, 1)?;
                let end = optional_index(&args, 3, len)?;
                let mut result = Vec::new();
                for i in start..=end {
                    self.tick()?;
                    let field = as_string(self.lookup(Value::Table(id), Value::Int(i))?)
                        .map_err(|_| format!("invalid value at index {i} in table for 'concat'"))?;
                    if self.test_heap.is_some() {
                        let need = field.len() + if i != start { separator.len() } else { 0 };
                        if result.capacity() - result.len() < need {
                            self.test_alloc(need)?;
                        }
                    }
                    if i != start {
                        result.extend_from_slice(&separator);
                    }
                    result.extend(field);
                }
                Ok(vec![Value::bytes(result)])
            }
            _ => Err(format!("unknown table function {name}")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sequence_operations_use_metamethods() {
        let source = br#"
            local t = setmetatable({}, {
                __index = function(t,k) return k end,
                __len = function() return 3 end
            })
            return table.concat(t, ",")
        "#;
        assert_eq!(
            Lua::new().run(source),
            Ok(vec![Value::bytes(b"1,2,3".to_vec())])
        );
    }

    #[test]
    fn sorts_with_custom_comparator() {
        let source = br#"
            local t = table.create(4)
            t[1], t[2], t[3], t[4] = 4, 1, 3, 2
            table.sort(t, function(a, b) return a > b end)
            return table.concat(t)
        "#;
        assert_eq!(
            Lua::new().run(source),
            Ok(vec![Value::bytes(b"4321".to_vec())])
        );
    }

    #[test]
    fn shifts_and_overlapping_ranges() {
        let source = br#"
            local t = {1, 3}
            table.insert(t, 2, 2)
            table.move(t, 1, 3, 2)
            return table.remove(t, 1), table.concat(t, ',')
        "#;
        assert_eq!(
            Lua::new().run(source),
            Ok(vec![Value::Int(1), Value::bytes(b"1,2,3".to_vec())])
        );
    }

    #[test]
    fn explicit_pack_size_preserves_nil_values() {
        let source = b"local t = table.pack(1,nil,2,nil) return table.unpack(t,1,t.n)";
        assert_eq!(
            Lua::new().run(source),
            Ok(vec![Value::Int(1), Value::Nil, Value::Int(2), Value::Nil])
        );
    }

    #[test]
    fn unpack_rejects_a_full_stack_before_indexing() -> Result<()> {
        Lua::new().run(
            br#"
            local t = setmetatable({}, {__index=function() error("unexpected access") end})
            for _,start in ipairs{1, -1000000} do
                local ok, msg = pcall(table.unpack, t, start, start + 999999)
                assert(not ok and msg:find("too many results to unpack"))
            end
            assert(not pcall(table.unpack, t, math.mininteger, math.maxinteger))
            assert(select('#', table.unpack(t, math.maxinteger, math.mininteger)) == 0)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn sequence_limits_and_metamethods() -> Result<()> {
        Lua::new().run(br#"
            local t=setmetatable({}, {__len=function() return math.maxinteger end})
            table.insert(t, 123)
            assert(t[math.mininteger]==123)
            local ok, message=pcall(table.sort, {3,1,2,4}, function() return true end)
            assert(not ok and message:find("invalid order function"))
            debug.setmetatable(0, {__len=function() return 3 end, __index=function(a,i) return i*a end})
            local a,b,c=table.unpack(2)
            assert(a==2 and b==4 and c==6)
        "#)?;
        Ok(())
    }
}
