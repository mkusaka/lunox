//! Sequence operations on Lua tables.
use super::{Key, Lua, Result, Value, Values, at, integer, render, table_id, truth};

#[cfg(kani)]
#[path = "unpack_proofs.rs"]
mod unpack_proofs;

// Both endpoints were checked against the result limit before the scan.
fn unpack_offset(start: i64, index: i64) -> usize {
    start.abs_diff(index) as usize
}

fn optional_index(args: &[Value], index: usize, default: i64) -> Result<i64> {
    match at(args, index) {
        Value::Nil => Ok(default),
        n => integer(n),
    }
}

pub(super) fn as_string(value: &Value) -> Result<std::borrow::Cow<'_, [u8]>> {
    match value {
        Value::Bytes(bytes) => Ok(std::borrow::Cow::Borrowed(bytes)),
        Value::Int(_) | Value::Float(_) => Ok(std::borrow::Cow::Owned(render(value))),
        _ => Err("expected a string or number".into()),
    }
}

impl Lua {
    // Resolve only after __len has run. A callable or non-table fallback
    // needs per-key lookup, as does a cycle (raw hits can still succeed).
    fn sparse_unpack_chain<'a>(
        &self,
        mut id: usize,
        count: usize,
        chain: &'a mut [usize],
    ) -> Option<&'a [usize]> {
        // Bound total scanning work, including holes and deleted keys.
        let mut remaining = count.checked_mul(size_of::<(Key, Value)>())?;
        for depth in 0..chain.len() {
            if chain[..depth].contains(&id) {
                return None;
            }
            remaining = remaining.checked_sub(self.tables[id].storage_bytes())?;
            chain[depth] = id;
            match self.metamethod(&Value::Table(id), "__index") {
                None => return Some(&chain[..=depth]),
                Some(Value::Table(next)) => id = next,
                Some(_) => return None,
            }
        }
        None
    }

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

    fn move_sequence(&mut self, source: Value, args: &[Value]) -> Result<Values> {
        let first = integer(at(args, 1))?;
        let last = integer(at(args, 2))?;
        let target = integer(at(args, 3))?;
        let dest = match at(args, 4) {
            Value::Nil => source.clone(),
            value => value,
        };
        for (v, n, event) in [(&source, 1, "__index"), (&dest, 5, "__newindex")] {
            if !matches!(v, Value::Table(_)) && self.metamethod(v, event).is_none() {
                return Err(self.bad_argument("table.move", n, "table", v));
            }
        }
        if first <= last {
            let span = last
                .checked_sub(first)
                .filter(|n| *n < i64::MAX)
                .ok_or("too many elements to move")?;
            let end = target.checked_add(span).ok_or("destination wrap around")?;

            let ordered = self.metamethod(&source, "__index").is_some()
                || self.metamethod(&dest, "__newindex").is_some();
            // A host allocator may refuse growth partway through the
            // move. Keep the same writes visible as the scalar loop.
            #[cfg(feature = "c-host")]
            let ordered = ordered || self.peer.is_some();
            if ordered {
                let reverse = target > first
                    && target <= last
                    && truth(&self.binary_op("==", source.clone(), dest.clone())?);
                for n in 0..=span {
                    self.tick()?;
                    let i = if reverse { span - n } else { n };
                    let value = self.lookup(source.clone(), Value::Int(first + i))?;
                    self.assign_value(dest.clone(), Key::Int(target + i), value)?;
                }
                return Ok(vec![dest]);
            }
            // Copy the populated keys first so overlapping moves preserve the
            // original values, including holes that clear destination keys.
            let source = table_id(source)?;
            let dest = table_id(dest.clone())?;
            let mut entries = Vec::new();
            for (key, value) in self.tables[source].integer_range(first, last) {
                if let Key::Int(i) = key {
                    entries.push((Key::Int(target + (i - first)), value));
                }
            }
            let keys: Vec<_> = self.tables[dest]
                .integer_range(target, end)
                .map(|(key, _)| key)
                .collect();
            for key in keys {
                self.tables[dest].remove(&key);
            }
            for (key, value) in entries {
                self.set(dest, key, value);
            }
        }
        Ok(vec![dest])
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
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if self.peer.is_some() {
                self.host_new_table(id, array as usize, hash as usize)?;
            }
            self.tables[id].reserve(array as usize, hash as usize)?;
            return Ok(vec![Value::Table(id)]);
        }
        if name == "table.pack" {
            let id = self.guest_table()?;
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if self.peer.is_some() {
                self.host_new_table(id, args.len(), 1)?;
            }
            if self.test_limits_active() {
                self.test_alloc(args.len() * size_of::<Value>())?;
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
            let Some(source) = args.first().cloned() else {
                return Err(self.argument_error(name, 1, "table expected, got no value"));
            };
            // Lua 5.5 tunpack validates the sequence and evaluates its
            // length before either index, even for an explicit empty range.
            if !matches!(source, Value::Table(_))
                && (self.metamethod(&source, "__index").is_none()
                    || (!matches!(source, Value::Bytes(_))
                        && self.metamethod(&source, "__len").is_none()))
            {
                return Err(self.bad_argument(name, 1, "table", &source));
            }
            let length = self.unary_op("#", source.clone())?;
            let len =
                crate::stdlib::integer(&length).map_err(|_| "object length is not an integer")?;
            let index = |i: usize, default| match args.get(i) {
                None | Some(Value::Nil) => Ok(default),
                Some(value) => crate::stdlib::integer(value).map_err(|err| {
                    if err == "integer expected" {
                        self.bad_argument(name, i + 1, "number", value)
                    } else {
                        self.argument_error(name, i + 1, &err)
                    }
                }),
            };
            let start = index(1, 1)?;
            let end = index(2, len)?;
            // Both endpoints are included. A result list cannot occupy the
            // entire Lua stack, even if the caller discards every result.
            if start <= end && start.abs_diff(end) >= 1_000_000 - 1 {
                return Err("too many results to unpack".into());
            }
            if start > end {
                return Ok(Vec::new());
            }
            let count = start.abs_diff(end) as usize + 1;
            let mut chain = [0; 8];
            if let Value::Table(id) = source
                && self.budget.is_none()
                && let Some(tables) = self.sparse_unpack_chain(id, count, &mut chain)
            {
                let mut values = Vec::new();
                values
                    .try_reserve_exact(count)
                    .map_err(|_| "not enough memory")?;
                // No guest code can run between the raw reads. Preserve
                // interrupt polls and populate holes without hash lookups.
                for _ in 0..count {
                    self.tick()?;
                    values.push(Value::Nil);
                }
                // Visit the source first. Only nil falls through to the
                // next table; false and zero are ordinary overrides.
                for &table in tables {
                    for (key, value) in self.tables[table].integer_range(start, end) {
                        if let Key::Int(index) = key {
                            let slot = &mut values[unpack_offset(start, index)];
                            if matches!(slot, Value::Nil) {
                                self.roots.value(&value);
                                *slot = value;
                            }
                        }
                    }
                }
                return Ok(values);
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
        let target = at(&args, 0);
        if name == "table.move" {
            return self.move_sequence(target, &args);
        }
        if !matches!(target, Value::Table(_))
            && (self.metamethod(&target, "__index").is_none()
                || self.metamethod(&target, "__len").is_none()
                || (name != "table.concat" && self.metamethod(&target, "__newindex").is_none()))
        {
            return Err(self.bad_argument(name, 1, "table", &target));
        }
        let len = integer(self.unary_op("#", target.clone())?)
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
                        let value = self.lookup(target.clone(), Value::Int(i))?;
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
                    self.assign_value(target.clone(), Key::Int(i as i64 + 1), value)?;
                }
                Ok(Vec::new())
            }
            "table.insert" => {
                let end = len.wrapping_add(1);
                let (pos, value) = match args.as_slice() {
                    [_, value] => {
                        self.assign_value(target.clone(), Key::Int(end), value.clone())?;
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
                    let v = self.lookup(target.clone(), Value::Int(i))?;
                    self.assign_value(target.clone(), Key::Int(i + 1), v)?;
                }
                self.assign_value(target.clone(), Key::Int(pos), value.clone())?;
                Ok(Vec::new())
            }
            "table.remove" => {
                let pos = optional_index(&args, 1, len)?;
                if pos != len && !(1..=len.saturating_add(1)).contains(&pos) {
                    return Err("position out of bounds".into());
                }
                let value = self.lookup(target.clone(), Value::Int(pos))?;
                self.roots.value(&value);
                for i in pos..len {
                    self.tick()?;
                    let v = self.lookup(target.clone(), Value::Int(i + 1))?;
                    self.assign_value(target.clone(), Key::Int(i), v)?;
                }
                self.assign_value(target.clone(), Key::Int(len.max(pos)), Value::Nil)?;
                Ok(vec![value])
            }
            "table.concat" => {
                let separator = match args.get(1) {
                    None | Some(Value::Nil) => std::borrow::Cow::Borrowed(&[][..]),
                    Some(value) => as_string(value)?,
                };
                let start = optional_index(&args, 2, 1)?;
                let end = optional_index(&args, 3, len)?;
                let mut result = Vec::new();
                for i in start..=end {
                    self.tick()?;
                    let value = self.lookup(target.clone(), Value::Int(i))?;
                    let field = as_string(&value)
                        .map_err(|_| format!("invalid value at index {i} in table for 'concat'"))?;
                    let extra = if i == start { 0 } else { separator.len() };
                    let need = field
                        .len()
                        .checked_add(extra)
                        .ok_or("string length overflow")?;
                    if result.capacity() - result.len() < need {
                        self.test_alloc(need)?;
                        result.try_reserve(need).map_err(|_| "not enough memory")?;
                    }
                    if i != start {
                        result.extend_from_slice(&separator);
                    }
                    result.extend_from_slice(&field);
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
    fn unpack_checks_length_before_indices_and_preserves_errors() -> Result<()> {
        Lua::new().run(
            br#"
            local function check()
                local calls=0
                local t=setmetatable({1}, {__len=function(self)
                    calls=calls+1
                    self[1]=9
                    return "1"
                end})
                assert(table.unpack(t,"1","1")==9 and calls==1)
                assert(select('#',table.unpack(t,2,1))==0 and calls==2)
                assert(table.unpack(t)==9 and calls==3)
                assert(not pcall(table.unpack,42,1,0))
                assert(not pcall(table.unpack))
                assert(select('#',table.unpack("abc",2,1))==0)
                local ok,msg=pcall(table.unpack,t,1,false)
                assert(not ok and msg:find("bad argument #3") and calls==4)
                ok,msg=pcall(table.unpack,t,"2.5")
                assert(not ok and msg:find("no integer representation") and calls==5)
                local mt=getmetatable(t)
                mt.__len=function() return 2.5 end
                ok,msg=pcall(table.unpack,t,1,0)
                assert(not ok and msg:find("object length is not an integer"))
                local token={}
                mt.__len=function() error(token) end
                ok,msg=pcall(table.unpack,t,false,0)
                assert(not ok and msg==token)
            end
            check()
            assert(load(string.dump(check)))()
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn unpack_sparse_intervals_preserve_holes_and_endpoint_values() -> Result<()> {
        Lua::new().run(
            br##"
            local function check()
                for _,first in ipairs{math.mininteger, -127, math.maxinteger-511} do
                    local last=first+511
                    local object={}
                    local t={[first]=false,[first+127]=object,[last]="end",other=true}
                    t[first+2]=42
                    t[first+2]=nil
                    local p=table.pack(table.unpack(t,first,last))
                    assert(p.n==512 and p[1]==false and p[128]==object and p[512]=="end")
                    for i=2,511 do
                        if i~=128 then assert(p[i]==nil) end
                    end
                end
                assert(select("#",table.unpack({},1,4096))==4096)
            end
            check()
            assert(load(string.dump(check)))()
        "##,
        )?;
        Ok(())
    }

    #[test]
    fn unpack_retains_index_side_effects_and_execution_budget() -> Result<()> {
        let mut lua = Lua::new();
        lua.run(
            br#"
            local calls=0
            local t=setmetatable({}, {__index=function(t,i)
                calls=calls+1
                if i==1 then t[512]=42 end
                return i
            end})
            local p=table.pack(table.unpack(t,1,512))
            assert(calls==511 and p.n==512 and p[511]==511 and p[512]==42)
        "#,
        )?;
        lua.set_budget(Some(200));
        let err = lua.run(b"table.unpack({},1,4096)").unwrap_err();
        assert!(err.contains("budget"), "{err}");
        Ok(())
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
    #[test]
    fn userdata_can_proxy_sequence_operations() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local t={2,1}
            local mt={__index=t,__newindex=t}
            local u=debug.setmetatable(T.newuserdata(),mt)
            assert(not pcall(table.insert,u,3))
            mt.__len=function() return #t end
            table.insert(u,3)
            assert(table.remove(u,1)==2 and #u==2)
            table.insert(u,1,4)
            table.sort(u)
            assert(table.concat(u,'-')=='1-3-4')
            local target={}
            local proxy=debug.setmetatable(T.newuserdata(),{__newindex=target})
            mt.__newindex=nil
            mt.__len=nil
            assert(table.move(u,1,3,1,proxy)==proxy)
            assert(table.concat(target,',')=='1,3,4')
        "#,
        )?;
        Ok(())
    }
}
