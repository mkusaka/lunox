//! Queue admission for one table entry and index translation for the sweep bitmap.
use super::Object;

pub(super) enum Target {
    Skip,
    Ready(Object),
    Wait(Object, Object),
}

// Lua reads __mode as a C string, including when it contains embedded NULs.
pub(super) fn weak_mode(mode: &[u8]) -> (bool, bool) {
    let mut keys = false;
    let mut values = false;
    let mut i = 0usize;
    while i < mode.len() && mode[i] != 0 {
        if mode[i] == b'k' {
            keys = true;
        }
        if mode[i] == b'v' {
            values = true;
        }
        i += 1;
    }
    (keys, values)
}

// A missing endpoint is an inline primitive and cannot be collected.
#[inline]
pub(super) fn endpoint_live(object: Option<Object>, marked: impl FnOnce(Object) -> bool) -> bool {
    match object {
        Some(id) => marked(id),
        None => true,
    }
}

// Call the marked-set lookup only for a real weak key with a live value
// edge. Primitive keys cannot be collected and never delay a value.
#[inline]
pub(super) fn entry_edges(
    weak_keys: bool,
    weak_values: bool,
    key: Option<Object>,
    value: Option<Object>,
    marked: impl FnOnce(Object) -> bool,
) -> (Option<Object>, Target) {
    let strong_key = if weak_keys { None } else { key };
    let target = match value {
        None => Target::Skip,
        Some(_) if weak_values => Target::Skip,
        Some(v) => match key {
            Some(k) if weak_keys && !marked(k) => Target::Wait(k, v),
            _ => Target::Ready(v),
        },
    };
    (strong_key, target)
}

#[inline]
pub(super) fn slot(tables: usize, obj: Object) -> Option<usize> {
    match obj {
        Object::Table(i) => Some(i),
        Object::Function(i) => Some(tables + i),
        Object::Thread(_) => None,
    }
}

#[inline]
pub(super) fn object(tables: usize, slot: usize) -> Object {
    if slot < tables {
        Object::Table(slot)
    } else {
        Object::Function(slot - tables)
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;

    #[kani::proof]
    fn edge_admission_respects_key_liveness_and_both_weak_modes() {
        let wk: bool = kani::any();
        let wv: bool = kani::any();
        let marked: bool = kani::any();
        let key = kani::any::<bool>().then_some(Object::Table(kani::any()));
        let value = kani::any::<bool>().then_some(Object::Table(kani::any()));
        let mut looked_up = false;
        let (strong, action) = entry_edges(wk, wv, key, value, |k| {
            assert!(key == Some(k));
            looked_up = true;
            marked
        });
        assert!(strong == if wk { None } else { key });
        let follows = value.is_some() && !wv;
        assert_eq!(looked_up, follows && wk && key.is_some());
        let key_live = key.is_none() || !wk || marked;
        match action {
            Target::Skip => assert!(!follows),
            Target::Ready(v) => assert!(follows && key_live && value == Some(v)),
            Target::Wait(k, v) => {
                assert!(follows && !key_live && key == Some(k) && value == Some(v));
            }
        }
    }

    #[kani::proof]
    fn sweep_bitmap_uses_disjoint_table_and_function_ranges() {
        let tables: usize = kani::any();
        let functions: usize = kani::any();
        let i: usize = kani::any();
        assert!(slot(tables, Object::Thread(i)).is_none());
        if let Some(size) = tables.checked_add(functions) {
            if i < size {
                let id = object(tables, i);
                assert_eq!(slot(tables, id), Some(i));
                match id {
                    Object::Table(t) => assert!(t == i && t < tables),
                    Object::Function(f) => assert!(i >= tables && f < functions),
                    Object::Thread(_) => unreachable!(),
                }
            }
            if i < functions {
                let id = Object::Function(i);
                let j = slot(tables, id).unwrap();
                assert!(tables <= j && j < size && object(tables, j) == id);
            }
            if i < tables {
                let id = Object::Table(i);
                assert!(slot(tables, id) == Some(i) && object(tables, i) == id);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Key, Lua, Value};

    #[test]
    fn mode_stops_at_the_first_zero_byte() {
        assert_eq!(super::weak_mode(b"\0kv"), (false, false));
        assert_eq!(super::weak_mode(b"kk\0v"), (true, false));
        assert_eq!(super::weak_mode(b"v\xff\0k"), (false, true));
        assert_eq!(super::weak_mode(b"vk\0"), (true, true));
    }

    #[test]
    fn weak_graphs_match_a_synchronous_closure() {
        // Three objects. Choose roots, strong edges to predecessors and
        // optional entries mapping each object to its successor. In each
        // of the four weak modes compare with three synchronous rounds.
        for mode in ["", "k", "v", "kv"] {
            for bits in 0..512u16 {
                let mut vm = Lua::new();
                let nodes = [vm.alloc(), vm.alloc(), vm.alloc()];
                let weak = vm.alloc();
                let mt = vm.alloc();
                vm.set(
                    mt,
                    Key::bytes(b"__mode".to_vec()),
                    Value::bytes(mode.as_bytes().to_vec()),
                );
                vm.install_metatable(weak, mt);
                vm.set(0, Key::Int(4), Value::Table(weak));
                let roots = bits & 7;
                let strong = (bits >> 3) & 7;
                let entries = bits >> 6;
                for (i, &node) in nodes.iter().enumerate() {
                    if roots & (1 << i) != 0 {
                        vm.set(0, Key::Int(i as i64), Value::Table(node));
                    }
                    if strong & (1 << i) != 0 {
                        vm.set(node, Key::Int(1), Value::Table(nodes[(i + 2) % 3]));
                    }
                    if entries & (1 << i) != 0 {
                        vm.set(weak, Key::Table(node), Value::Table(nodes[(i + 1) % 3]));
                    }
                }
                let mut reached = roots;
                if !mode.contains('k') {
                    reached |= entries;
                }
                for _ in 0..3 {
                    let old = reached;
                    let prev = old & strong;
                    reached |= (prev >> 1) | ((prev & 1) << 2);
                    // Reading values from the previous round is sufficient.
                    if !mode.contains('v') {
                        let next = entries & old;
                        reached |= ((next << 1) & 7) | (next >> 2);
                    }
                }
                vm.collect_after_chunk(&[]);
                for (i, &node) in nodes.iter().enumerate() {
                    assert_eq!(
                        vm.free_tables.contains(&node),
                        reached & (1 << i) == 0,
                        "mode={mode} bits={bits} node={i}"
                    );
                    let retained =
                        entries & reached & (1 << i) != 0 && reached & (1 << ((i + 1) % 3)) != 0;
                    assert_eq!(
                        vm.tables[weak].get(&Key::Table(node)).is_some(),
                        retained,
                        "mode={mode} bits={bits} weak key {i}"
                    );
                }
            }
        }
    }

    #[test]
    fn suspended_upvalue_controls_ephemeron_retention() -> Result<(), String> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            weak = setmetatable({}, {__mode="k"})
            suspended = coroutine.create(function()
                local key = {}
                local function read() return weak[key] end
                local function clear() key = nil end
                weak[key] = {back = key, payload = 42}
                coroutine.yield()
                assert(read().payload == 42)
                clear()
                coroutine.yield()
            end)
            assert(coroutine.resume(suspended))
        "#,
        )?;
        vm.run(b"collectgarbage(); assert(next(weak)); assert(coroutine.resume(suspended))")?;
        vm.run(b"collectgarbage(); assert(next(weak)==nil)")?;
        Ok(())
    }
}
