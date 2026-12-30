//! Sequence operations on Lua tables.
use super::{Key, Lua, Result, Value, Values, at, render, truth};

#[cfg(kani)]
#[path = "unpack_proofs.rs"]
mod unpack_proofs;

// Both endpoints were checked against the result limit before the scan.
fn unpack_offset(start: i64, index: i64) -> usize {
    start.abs_diff(index) as usize
}

// Validate both inclusive endpoints before running an equality handler
// or performing any reads. The error carries the Lua argument number.
fn move_count(first: i64, last: i64, target: i64) -> std::result::Result<i64, u8> {
    if last < first {
        return Ok(0);
    }
    if first <= 0 && last >= i64::MAX + first {
        return Err(3);
    }
    let count = last - first + 1;
    if target > i64::MAX - count + 1 {
        return Err(4);
    }
    Ok(count)
}

// Lua's library validates a position with unsigned arithmetic. A length
// metamethod can return negative values or the maximum signed integer.
fn sequence_position(pos: i64, end: i64, insert: bool) -> bool {
    let offset = (pos as u64).wrapping_sub(1);
    if insert {
        offset < end as u64
    } else {
        pos == end || offset <= end as u64
    }
}

fn gap_edges(start: i64, end: i64) -> [Option<i64>; 2] {
    if start == end {
        [None, None]
    } else if start + 1 == end {
        [Some(start), None]
    } else {
        [Some(start), Some(end - 1)]
    }
}

// The sort entry point bounds every index below INT_MAX. Re-randomize
// only after a badly skewed partition, without consuming math.random.
fn sort_pivot(lo: u32, hi: u32, seed: u32) -> u32 {
    if hi - lo < 100 || seed == 0 {
        lo + (hi - lo) / 2
    } else {
        let quarter = (hi - lo) / 4;
        lo + quarter + (seed ^ lo ^ hi) % (quarter * 2)
    }
}

fn sort_halves(lo: u32, pivot: u32, hi: u32) -> ((u32, u32), (u32, u32)) {
    let left = (lo, pivot - 1);
    let right = (pivot + 1, hi);
    if pivot - lo < hi - pivot {
        (left, right)
    } else {
        (right, left)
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
        let mark = self.roots.mark();
        let answer = if *cmp == Value::Nil {
            truth(&self.binary_op("<", a.clone(), b.clone())?)
        } else {
            let result = self.call(cmp.clone(), vec![a.clone(), b.clone()])?;
            truth(&at(&result, 0))
        };
        self.roots.restore(mark);
        Ok(answer)
    }

    // lua_geti produces exactly one live value. Drop any excess
    // metamethod results before a subsequent callback can run GC.
    fn sequence_read(&mut self, target: &Value, i: i64) -> Result<Value> {
        let mark = self.roots.mark();
        let value = self.lookup(target.clone(), Value::Int(i))?;
        self.roots.restore(mark);
        self.roots.value(&value);
        Ok(value)
    }

    fn sequence_length(&mut self, target: &Value) -> Result<i64> {
        let mark = self.roots.mark();
        let value = self.unary_op("#", target.clone())?;
        self.roots.restore(mark);
        crate::stdlib::integer(&value).map_err(|_| "object length is not an integer".into())
    }

    fn sort_get(&mut self, target: &Value, i: u32) -> Result<Value> {
        self.sequence_read(target, i64::from(i))
    }

    fn sort_swap(&mut self, target: &Value, i: u32, j: u32, a: Value, b: Value) -> Result<()> {
        let mark = self.roots.mark();
        self.assign_value(target.clone(), Key::Int(i64::from(i)), b)?;
        self.roots.restore(mark);
        self.assign_value(target.clone(), Key::Int(i64::from(j)), a)
    }

    fn partition(&mut self, target: &Value, cmp: &Value, lo: u32, hi: u32, p: u32) -> Result<u32> {
        const INVALID: &str = "invalid order function for sorting";
        let pivot = self.sort_get(target, p)?;
        let base = self.roots.mark();
        let last = self.sort_get(target, hi - 1)?;
        self.sort_swap(target, p, hi - 1, pivot.clone(), last)?;
        let (mut i, mut j) = (lo, hi - 1);
        loop {
            let left = loop {
                self.roots.restore(base);
                i += 1;
                let a = self.sort_get(target, i)?;
                if !self.less(cmp, &a, &pivot)? {
                    break a;
                }
                if i == hi - 1 {
                    return Err(INVALID.into());
                }
            };
            let keep = self.roots.mark();
            let right = loop {
                self.roots.restore(keep);
                j -= 1;
                let b = self.sort_get(target, j)?;
                if !self.less(cmp, &pivot, &b)? {
                    break b;
                }
                if j < i {
                    return Err(INVALID.into());
                }
            };
            if j < i {
                self.roots.restore(keep);
                self.sort_swap(target, hi - 1, i, pivot, left)?;
                return Ok(i);
            }
            self.sort_swap(target, i, j, left, right)?;
        }
    }

    // Match Lua's median-of-three and comparison order. Recurse only on
    // the shorter half, so even a malicious comparator cannot force a
    // linear call stack. Each completed step releases its temporary roots.
    fn sort_range(
        &mut self,
        target: &Value,
        cmp: &Value,
        mut lo: u32,
        mut hi: u32,
        mut seed: u32,
    ) -> Result<()> {
        use std::hash::{BuildHasher, RandomState};
        let base = self.roots.mark();
        while lo < hi {
            let left = self.sort_get(target, lo)?;
            let right = self.sort_get(target, hi)?;
            if self.less(cmp, &right, &left)? {
                self.sort_swap(target, lo, hi, left, right)?;
            }
            self.roots.restore(base);
            if hi - lo == 1 {
                break;
            }
            let p = sort_pivot(lo, hi, seed);
            let middle = self.sort_get(target, p)?;
            let keep = self.roots.mark();
            let left = self.sort_get(target, lo)?;
            if self.less(cmp, &middle, &left)? {
                self.sort_swap(target, p, lo, middle, left)?;
            } else {
                self.roots.restore(keep);
                let right = self.sort_get(target, hi)?;
                if self.less(cmp, &right, &middle)? {
                    self.sort_swap(target, p, hi, middle, right)?;
                }
            }
            self.roots.restore(base);
            if hi - lo == 2 {
                break;
            }
            let split = self.partition(target, cmp, lo, hi, p)?;
            self.roots.restore(base);
            let (small, large) = sort_halves(lo, split, hi);
            self.sort_range(target, cmp, small.0, small.1, seed)?;
            (lo, hi) = large;
            if (hi - lo) / 128 > small.1 + 1 - small.0 {
                seed = RandomState::new().hash_one(0_u64) as u32;
            }
        }
        Ok(())
    }

    // Lua consumes the read result and discards any __newindex
    // results before the next iteration. In particular, a proxy can
    // collect the previous object during the next __index callback.
    fn copy_index(&mut self, src: &Value, from: i64, dst: &Value, to: i64) -> Result<()> {
        self.tick()?;
        let mark = self.roots.mark();
        let value = self.sequence_read(src, from)?;
        self.assign_value(dst.clone(), Key::Int(to), value)?;
        self.roots.restore(mark);
        Ok(())
    }

    fn sequence_index(
        &self,
        name: &str,
        args: &[Value],
        i: usize,
        default: Option<i64>,
    ) -> Result<i64> {
        let value = args.get(i);
        if let Some(fallback) = default
            && matches!(value, None | Some(Value::Nil))
        {
            return Ok(fallback);
        }
        let Some(v) = value else {
            return Err(self.caller_location(self.base_type_error(name, i + 1, "number", None)));
        };
        crate::stdlib::integer(v).map_err(|err| {
            if err == "integer expected" {
                self.caller_location(self.base_type_error(name, i + 1, "number", value))
            } else {
                self.caller_location(self.argument_error(name, i + 1, &err))
            }
        })
    }

    fn move_sequence(&mut self, source: Value, args: &[Value]) -> Result<Values> {
        let name = "table.move";
        let first = self.sequence_index(name, args, 1, None)?;
        let last = self.sequence_index(name, args, 2, None)?;
        let target = self.sequence_index(name, args, 3, None)?;
        let (dest, dest_arg) = match at(args, 4) {
            Value::Nil => (source.clone(), 1),
            value => (value, 5),
        };
        for (v, n, event) in [(&source, 1, "__index"), (&dest, dest_arg, "__newindex")] {
            if !matches!(v, Value::Table(_)) && self.metamethod(v, event).is_none() {
                return Err(self.caller_location(self.base_type_error(name, n, "table", Some(v))));
            }
        }
        let count = move_count(first, last, target).map_err(|arg| {
            let reason = if arg == 3 {
                "too many elements to move"
            } else {
                "destination wrap around"
            };
            self.caller_location(self.argument_error(name, usize::from(arg), reason))
        })?;
        if count != 0 {
            let span = count - 1;
            let end = target + span;
            // Even two plain tables may have an equality handler. It
            // runs before the copy and can install indexing handlers.
            let mark = self.roots.mark();
            let reverse = target > first
                && target <= last
                && (dest_arg == 1 || truth(&self.binary_op("==", source.clone(), dest.clone())?));
            self.roots.restore(mark);
            let ordered = self.metamethod(&source, "__index").is_some()
                || self.metamethod(&dest, "__newindex").is_some()
                || self.test_limits_active();
            // A host allocator may refuse growth partway through the
            // move. Keep the same writes visible as the scalar loop.
            #[cfg(feature = "c-host")]
            let ordered = ordered || self.peer.is_some();
            let copy = |vm: &mut Self, n: i64| -> Result<()> {
                let i = if reverse { span - n } else { n };
                vm.copy_index(&source, first + i, &dest, target + i)
            };
            let sparse = match (&source, &dest) {
                (Value::Table(a), Value::Table(b)) if !ordered && self.budget.is_none() => {
                    let live = self.tables[*a].len().saturating_add(self.tables[*b].len());
                    (count as u64 / 2 > live as u64).then_some((*a, *b))
                }
                _ => None,
            };
            if let Some((a, b)) = sparse {
                // Rehash decisions depend on the order of live writes
                // and deletes. Keep the scalar order, skipping only
                // runs that read nil and overwrite absent entries.
                let mut steps = Vec::new();
                for (id, lo, hi) in [(a, first, last), (b, target, end)] {
                    for (key, _) in self.tables[id].integer_range(lo, hi) {
                        if let Key::Int(i) = key {
                            let offset = i - lo;
                            steps.push(if reverse { span - offset } else { offset });
                        }
                    }
                }
                steps.sort_unstable();
                steps.dedup();
                let mut start = 0;
                for step in steps.into_iter().chain([count]) {
                    // A missing-key store can update __newindex caches.
                    // A gap has fixed capacity, so checking both ends
                    // covers every excursion outside the array part.
                    for edge in gap_edges(start, step).into_iter().flatten() {
                        copy(self, edge)?;
                    }
                    if step < count {
                        copy(self, step)?;
                        start = step + 1;
                    }
                }
            } else {
                for n in 0..count {
                    copy(self, n)?;
                }
            }
        }
        Ok(vec![dest])
    }

    pub(super) fn table_lib(&mut self, name: &str, args: Values) -> Result<Values> {
        if name == "table.create" {
            let array = self.sequence_index(name, &args, 0, None)?;
            let hash = self.sequence_index(name, &args, 1, Some(0))?;
            for (arg, hint) in [(1, array), (2, hash)] {
                if !(0..=i64::from(i32::MAX)).contains(&hint) {
                    return Err(self.caller_location(self.argument_error(
                        name,
                        arg,
                        "out of range",
                    )));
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
            }
            self.tables[id].reserve(args.len(), 1)?;
            self.set(id, Key::bytes(b"n".to_vec()), Value::Int(args.len() as i64));
            for (index, value) in args.into_iter().enumerate() {
                self.set(id, Key::Int(index as i64 + 1), value);
            }
            return Ok(vec![Value::Table(id)]);
        }
        if name == "table.unpack" {
            let Some(source) = args.first().cloned() else {
                return Err(self.caller_location(self.argument_error(
                    name,
                    1,
                    "table expected, got no value",
                )));
            };
            // Lua 5.5 tunpack validates the sequence and evaluates its
            // length before either index, even for an explicit empty range.
            if !matches!(source, Value::Table(_))
                && (self.metamethod(&source, "__index").is_none()
                    || (!matches!(source, Value::Bytes(_))
                        && self.metamethod(&source, "__len").is_none()))
            {
                return Err(self.caller_location(self.base_type_error(
                    name,
                    1,
                    "table",
                    Some(&source),
                )));
            }
            let len = self.sequence_length(&source)?;
            let start = self.sequence_index(name, &args, 1, Some(1))?;
            let end = self.sequence_index(name, &args, 2, Some(len))?;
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
                    self.sequence_read(&source, i)
                })
                .collect();
        }
        let target = at(&args, 0);
        if name == "table.move" {
            return self.move_sequence(target, &args);
        }
        if args.is_empty()
            || (!matches!(target, Value::Table(_))
                && (self.metamethod(&target, "__index").is_none()
                    || (!matches!(target, Value::Bytes(_))
                        && self.metamethod(&target, "__len").is_none())
                    || (name != "table.concat"
                        && self.metamethod(&target, "__newindex").is_none())))
        {
            return Err(self.caller_location(self.base_type_error(name, 1, "table", args.first())));
        }
        let len = self.sequence_length(&target)?;
        match name {
            "table.sort" => {
                if len < 2 {
                    return Ok(Vec::new());
                }
                if len >= i64::from(i32::MAX) {
                    return Err(self.caller_location(self.argument_error(
                        name,
                        1,
                        "array too big",
                    )));
                }
                let cmp = at(&args, 1);
                if !matches!(cmp, Value::Nil | Value::Function(_) | Value::Native(_)) {
                    return Err(self.caller_location(self.base_type_error(
                        name,
                        2,
                        "function",
                        Some(&cmp),
                    )));
                }
                self.sort_range(&target, &cmp, 1, len as u32, 0)?;
                Ok(Vec::new())
            }
            "table.insert" => {
                let end = len.wrapping_add(1);
                let (pos, value) = match args.as_slice() {
                    [_, value] => {
                        self.assign_value(target.clone(), Key::Int(end), value.clone())?;
                        return Ok(Vec::new());
                    }
                    [_, _, value] => (self.sequence_index(name, &args, 1, None)?, value),
                    _ => return Err("wrong number of arguments to 'insert'".into()),
                };
                if !sequence_position(pos, end, true) {
                    return Err(self.caller_location(self.argument_error(
                        name,
                        2,
                        "position out of bounds",
                    )));
                }
                let mut i = end;
                while i > pos {
                    self.copy_index(&target, i - 1, &target, i)?;
                    i -= 1;
                }
                self.assign_value(target.clone(), Key::Int(pos), value.clone())?;
                Ok(Vec::new())
            }
            "table.remove" => {
                let pos = self.sequence_index(name, &args, 1, Some(len))?;
                if !sequence_position(pos, len, false) {
                    return Err(self.caller_location(self.argument_error(
                        name,
                        2,
                        "position out of bounds",
                    )));
                }
                let value = self.sequence_read(&target, pos)?;
                for i in pos..len {
                    self.copy_index(&target, i + 1, &target, i)?;
                }
                self.assign_value(target.clone(), Key::Int(len.max(pos)), Value::Nil)?;
                Ok(vec![value])
            }
            "table.concat" => {
                let separator = match args.get(1) {
                    None | Some(Value::Nil) => std::borrow::Cow::Borrowed(&[][..]),
                    Some(value) => as_string(value).map_err(|_| {
                        self.caller_location(self.base_type_error(name, 2, "string", Some(value)))
                    })?,
                };
                let start = self.sequence_index(name, &args, 2, Some(1))?;
                let end = self.sequence_index(name, &args, 3, Some(len))?;
                let mut result = Vec::new();
                for i in start..=end {
                    self.tick()?;
                    let mark = self.roots.mark();
                    let value = self.lookup(target.clone(), Value::Int(i))?;
                    let field = as_string(&value).map_err(|_| {
                        format!(
                            "invalid value ({}) at index {i} in table for 'concat'",
                            crate::stdlib::type_name(&value)
                        )
                    })?;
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
                    self.roots.restore(mark);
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
