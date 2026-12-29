//! End-to-end regression tests using only the public embedding API.
use lunox::{Lua, Value};
use Value::{Bool, Bytes, Int, Nil};

#[test]
fn shared_upvalues_and_shadowing_survive_separate_chunks() -> Result<(), String> {
    let mut lua = Lua::new();
    lua.run(
        br#"
        local function counter(n)
            return function(step) n = n + step end, function() return n end
        end
        add, read = counter(10)
        other_add, other_read = counter(20)
        do
            local add = other_add
            add(1)
        end
        "#,
    )?;
    lua.run(b"add(2); other_add(-1)")?;
    assert_eq!(lua.run(b"return read(), other_read()")?, [Int(12), Int(20)]);
    Ok(())
}

#[test]
fn metatable_chains_use_raw_access_and_preserve_identity() -> Result<(), String> {
    let mut lua = Lua::new();
    lua.run(
        br#"
        local store = {}
        local proxy = {__index=store, __newindex=store}
        local mt = {
            __index=setmetatable({}, proxy),
            __newindex=setmetatable({}, proxy),
            __eq=function(a,b) return a.key == b.key end,
            __metatable='sealed'
        }
        a, b = setmetatable({}, mt), setmetatable({}, mt)
        a.key = 23
        "#,
    )?;
    assert_eq!(
        lua.run(b"return a.key, rawget(a,'key'), a==b, rawequal(a,b), getmetatable(a)")?,
        [Int(23), Nil, Bool(true), Bool(false), Bytes(b"sealed".to_vec())]
    );
    assert_eq!(lua.run(b"return (pcall(setmetatable, a, {}))")?, [Bool(false)]);
    Ok(())
}

#[test]
fn cyclic_values_reachable_only_through_a_metatable_stay_live() -> Result<(), String> {
    let mut lua = Lua::new();
    lua.run(
        br#"
        local t = {answer=42}
        t.self = t
        obj = setmetatable({}, {__index=t})
        "#,
    )?;
    for _ in 0..16 {
        lua.run(b"local cycle = {}; cycle[cycle] = function() return cycle end")?;
    }
    assert_eq!(lua.run(b"return obj.self.self.answer")?, [Int(42)]);
    Ok(())
}

#[test]
fn callback_errors_unwind_to_protected_call_and_vm_remains_usable() -> Result<(), String> {
    let mut lua = Lua::new();
    assert_eq!(
        lua.run(
            br#"
            local function compare(a, b) error('comparator failed') end
            return pcall(table.sort, {2, 3, 1}, compare)
            "#,
        )?,
        [Bool(false), Bytes(b"comparator failed".to_vec())]
    );
    assert_eq!(
        lua.run(b"local a={2,3,1}; table.sort(a); return table.unpack(a)")?,
        [Int(1), Int(2), Int(3)]
    );
    Ok(())
}

#[test]
fn budget_exhaustion_preserves_prior_effects_and_releases_frames() -> Result<(), String> {
    let mut lua = Lua::new();
    lua.set_budget(Some(100));
    let failed = lua.run(b"ready=true; print('start'); repeat until false");
    assert_eq!(failed, Err("execution budget exceeded".to_owned()));
    assert_eq!(lua.take_output(), b"start\n");
    assert!(lua.take_output().is_empty());
    lua.set_budget(Some(10));
    assert_eq!(lua.run(b"return ready")?, [Bool(true)]);
    Ok(())
}

#[test]
fn script_parameters_preserve_binary_arguments() -> Result<(), String> {
    let mut lua = Lua::new();
    let argv = [b"lunox".to_vec(), b"app.lua".to_vec(), vec![0, 0xff]];
    lua.set_args(&argv, 1);
    assert_eq!(
        lua.run_script(b"return arg[-1], arg[0], arg[1], ...", &argv[2..])?,
        [
            Bytes(argv[0].clone()),
            Bytes(argv[1].clone()),
            Bytes(argv[2].clone()),
            Bytes(argv[2].clone()),
        ]
    );
    Ok(())
}

#[test]
fn host_callbacks_preserve_aliases_and_propagate_errors() -> Result<(), String> {
    let mut lua = Lua::new();
    lua.set_function("twice", |args| match args {
        [Int(n)] => Ok(vec![Int(n.wrapping_mul(2))]),
        _ => Err("expected one integer".to_owned()),
    });
    lua.run(b"old = twice")?;
    lua.set_function("twice", |_| Ok(vec![Int(0)]));
    assert_eq!(lua.run(b"return old(21), twice(21)")?, [Int(42), Int(0)]);
    assert_eq!(
        lua.run(b"return pcall(old, 'bad')")?,
        [Bool(false), Bytes(b"expected one integer".to_vec())]
    );
    lua.set_function("invalid", |_| Ok(vec![Value::Table(usize::MAX)]));
    assert_eq!(lua.run(b"return (pcall(invalid))")?, [Bool(false)]);
    Ok(())
}

#[test]
fn unreferenced_host_callbacks_release_captured_resources() -> Result<(), String> {
    let mut lua = Lua::new();
    let captured = std::rc::Rc::new(());
    let observer = std::rc::Rc::downgrade(&captured);
    lua.set_function("host", move |_| {
        let _keep_alive = &captured;
        Ok(vec![])
    });
    lua.run(b"alias = host; host = nil")?;
    assert!(observer.upgrade().is_some());
    lua.run(b"alias = nil")?;
    assert!(observer.upgrade().is_none());
    Ok(())
}
