//! End-to-end regression tests using only the public embedding API.
use Value::{Bool, Int, Nil};
use lunox::{Lua, Value};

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
        [
            Int(23),
            Nil,
            Bool(true),
            Bool(false),
            Value::bytes(b"sealed".to_vec())
        ]
    );
    assert_eq!(
        lua.run(b"return (pcall(setmetatable, a, {}))")?,
        [Bool(false)]
    );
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
        [Bool(false), Value::bytes(b"comparator failed".to_vec())]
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
            Value::bytes(argv[0].clone()),
            Value::bytes(argv[1].clone()),
            Value::bytes(argv[2].clone()),
            Value::bytes(argv[2].clone()),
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
        [Bool(false), Value::bytes(b"expected one integer".to_vec())]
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

#[test]
fn buffered_output_never_exceeds_limit_and_can_be_drained() -> Result<(), String> {
    let mut lua = Lua::default();
    lua.set_output_limit(Some(4));
    lua.run(b"print('a', 'b')")?;
    assert_eq!(lua.run(b"print()"), Err("output limit exceeded".into()));
    assert_eq!(lua.take_output(), b"a\tb\n");
    assert_eq!(
        lua.run(b"print('oversize')"),
        Err("output limit exceeded".into())
    );
    assert!(lua.take_output().is_empty());
    lua.run(b"print(123)")?;
    assert_eq!(lua.take_output(), b"123\n");
    Ok(())
}

#[test]
fn allocation_budgets_cover_library_constructors_and_recycled_slots() -> Result<(), String> {
    let mut lua = Lua::new();
    lua.set_allocation_budget(Some(2), Some(1));
    lua.run(b"local t={}; local f=function() return t end")?;
    lua.run(b"local t=table.pack(1,2)")?;
    for program in ["return table.create(1)", "return {}", "return table.pack()"] {
        assert_eq!(
            lua.run(program.as_bytes()),
            Err("table allocation budget exceeded".into())
        );
    }
    assert_eq!(
        lua.run(b"return function() end"),
        Err("function allocation budget exceeded".into())
    );
    lua.set_allocation_budget(None, None);
    lua.run(b"local f=function() return {} end; f()")?;
    Ok(())
}

#[test]
fn bytecode_and_source_share_host_limits() -> Result<(), String> {
    let block = lunox::compiler::compile(b"local t = {}; print(123)")?;
    let chunk = lunox::chunk::dump(&lunox::codegen::generate(&block)?, true)?;
    let mut lua = Lua::new();
    lua.set_output_limit(Some(6));
    lua.set_allocation_budget(Some(1), None);
    lua.run_bytecode(&chunk)?;
    assert_eq!(
        lua.run(b"return {}"),
        Err("table allocation budget exceeded".into())
    );
    assert_eq!(lua.run(b"print(456)"), Err("output limit exceeded".into()));
    assert_eq!(lua.take_output(), b"123\n");
    Ok(())
}

#[test]
fn load_honors_environment_varargs_and_mode() -> Result<(), String> {
    let mut lua = Lua::new();
    lua.run(
        br#"
        local env = {x=9}
        saved = assert(load("return x, ...", "loaded", "t", env))
        env.x = 42
        local bad, msg = load("return )", "bad")
        assert(bad == nil and type(msg) == "string")
        assert(load("return 1", nil, "b") == nil)
        "#,
    )?;
    assert_eq!(
        lua.run(b"return saved(1,nil,3)")?,
        [Int(42), Int(1), Nil, Int(3)]
    );
    Ok(())
}

#[test]
fn binary_load_receives_custom_environment() -> Result<(), String> {
    let block = lunox::compiler::compile(b"return x")?;
    let data = lunox::chunk::dump(&lunox::codegen::generate(&block)?, true)?;
    let mut lua = Lua::new();
    lua.set_function("getchunk", move |_| Ok(vec![Value::bytes(data.clone())]));
    let result = lua.run(
        br#"
        assert(load(getchunk(),nil,'t') == nil)
        local f=assert(load(getchunk(),nil,'b',{x=81}))
        return f()
        "#,
    )?;
    assert_eq!(result, [Int(81)]);
    Ok(())
}

#[test]
fn protected_calls_preserve_error_objects_and_multiple_results() -> Result<(), String> {
    let mut lua = Lua::new();
    let result = lua.run(
        br#"
        local t = {x=42}
        local good, obj = pcall(error, t)
        assert(not good and obj == t)
        local ok, n = xpcall(error, function(e) return e.x, 0 end, t)
        assert(not ok and n==42)
        local ok2, msg = xpcall(error,error,t)
        assert(not ok2 and msg=='error in error handling')
        return xpcall(function(...) return ... end, error, 1,nil,3)
        "#,
    )?;
    assert_eq!(result, [Bool(true), Int(1), Nil, Int(3)]);
    Ok(())
}

#[test]
fn paused_gc_only_reclaims_at_requested_chunk_boundary() -> Result<(), String> {
    let mut lua = Lua::new();
    let captured = std::rc::Rc::new(());
    let observer = std::rc::Rc::downgrade(&captured);
    lua.set_function("temporary", move |_| {
        let _keep_alive = &captured;
        Ok(vec![])
    });
    lua.run(b"collectgarbage('stop'); temporary=nil; assert(not collectgarbage('isrunning'))")?;
    assert!(observer.upgrade().is_some());
    lua.run(b"collectgarbage('collect')")?;
    assert!(observer.upgrade().is_none());
    lua.run(b"assert(not collectgarbage('isrunning')); collectgarbage('restart')")?;
    assert_eq!(
        lua.run(b"return collectgarbage('isrunning')")?,
        [Bool(true)]
    );
    Ok(())
}

#[test]
fn named_varargs_track_updates_across_both_execution_paths() -> Result<(), String> {
    let source = br#"
        local function f(head, ...rest)
            local old = rest.n
            rest[1] = head
            rest[4] = 40
            rest.n = 4
            return old, ...
        end
        return f(10, 11, nil, 30)
    "#;
    let expected = [Int(3), Int(10), Nil, Int(30), Int(40)];
    assert_eq!(Lua::new().run(source)?, expected);
    let block = lunox::compiler::compile(source)?;
    let data = lunox::chunk::dump(&lunox::codegen::generate(&block)?, true)?;
    assert_eq!(Lua::new().run_bytecode(&data)?, expected);
    Ok(())
}

#[test]
fn named_vararg_expansion_uses_raw_fields_and_original_binding() -> Result<(), String> {
    let mut lua = Lua::new();
    let values = lua.run(
        br#"
        local function sample(...args)
            setmetatable(args, {__index=function() return 100 end})
            local args = {42}
            return args[1], ...
        end
        return sample(nil,9)
        "#,
    )?;
    assert_eq!(values, [Int(42), Nil, Int(9)]);
    let values = lua.run(
        br#"
        local function bad(...args)
            args.n = 1.5
            return ...
        end
        return (pcall(bad,1))
        "#,
    )?;
    assert_eq!(values, [Bool(false)]);
    Ok(())
}

#[test]
fn sequence_proxies_support_sort_and_ipairs() -> Result<(), String> {
    let values = Lua::new().run(
        br#"
        local data = {4, 3, 1, 2}
        local proxy = setmetatable({}, {
            __index=data, __newindex=data, __len=function() return 4 end
        })
        table.sort(proxy)
        local n = 0
        for _, x in ipairs(proxy) do n = n * 10 + x end
        local callable = setmetatable({}, {__call=function() return true end})
        return n, rawlen(proxy), (pcall(table.sort, proxy, callable)), (pcall(ipairs))
        "#,
    )?;
    assert_eq!(values, [Int(1234), Int(0), Bool(false), Bool(false)]);
    Ok(())
}

#[test]
fn tail_recursion_reuses_the_frame_and_preserves_all_results() -> Result<(), String> {
    let source = br#"
        local function sum(n, acc, ...)
            if n==0 then return acc, ... end
            return sum(n-1, acc+n, ...)
        end
        return sum(10000, 0, nil, 7)
    "#;
    let mut lua = Lua::new();
    lua.set_budget(Some(300_000));
    assert_eq!(lua.run(source)?, [Int(50_005_000), Nil, Int(7)]);
    Ok(())
}

#[test]
fn mutual_tail_calls_through_methods_reach_host_callbacks() -> Result<(), String> {
    let mut lua = Lua::new();
    lua.set_function("finish", |args| Ok(args.to_vec()));
    let source = br#"
        local t={x=42}
        function t:a(n)
            if n==0 then return finish(self.x, 'a') end
            return self:b(n-1)
        end
        function t:b(n)
            if n==0 then return finish(self.x, 'b') end
            return self:a(n-1)
        end
        return t:a(1001)
    "#;
    assert_eq!(lua.run(source)?, [Int(42), Value::bytes(b"b".to_vec())]);
    Ok(())
}

#[test]
fn tail_calls_respect_limits_error_boundaries_and_parentheses() -> Result<(), String> {
    let mut lua = Lua::new();
    lua.set_budget(Some(5000));
    assert_eq!(
        lua.run(b"local function spin() return spin() end return spin()"),
        Err("execution budget exceeded".into())
    );
    lua.set_budget(None);
    let source = br#"
        local function fail(n)
            if n==0 then return error('stopped') end
            return fail(n-1)
        end
        local function pass() return 1,2 end
        local function single() return (pass()) end
        return select('#',single()),pcall(fail,1000)
    "#;
    assert_eq!(
        lua.run(source)?,
        [Int(1), Bool(false), Value::bytes(b"stopped".to_vec())]
    );
    Ok(())
}

#[test]
fn indexed_assignments_follow_register_lifetimes() -> Result<(), String> {
    // Locals can be read at store time, while captured keys are copied
    // when the assignment target is evaluated.
    for (source, expected) in [
        (
            "local t={}; local i=1; local function update() i=2 return 7 end; t[i],t.x=update(),3; print(t[1],t[2],t.x)",
            "nil\t7\t3\n",
        ),
        (
            "local t={}; local i=1; local function update() i=2 return 7 end; local function test() t[i],t.x=update(),3 end test(); print(t[1],t[2],t.x)",
            "7\tnil\t3\n",
        ),
        (
            "local t={}; local i=1; t[i],i=11,2; print(t[1],t[2],i)",
            "11\tnil\t2\n",
        ),
        (
            "local t={}; local i=1; i,t[i]=2,11; print(t[1],t[2],i)",
            "11\tnil\t2\n",
        ),
        (
            "local a={}; local t=a; t.x,t=1,{}; print(a.x,t.x)",
            "1\tnil\n",
        ),
        ("local t={}; t[1],t[1]=20,30; print(t[1])", "20\n"),
        (
            "local t={} local seq='' local function k(s) seq=seq..s return s end local function rhs() seq=seq..'R' return 3,4 end t[k('a')],t[k('b')]=rhs() print(seq,t.a,t.b)",
            "abR\t3\t4\n",
        ),
        (
            "local t={1,2}; t[1],t[2]=t[2],t[1]; print(t[1],t[2])",
            "2\t1\n",
        ),
    ] {
        let mut lua = Lua::new();
        lua.run(source.as_bytes())?;
        assert_eq!(lua.take_output(), expected.as_bytes(), "{source}");
    }
    Ok(())
}

#[test]
fn close_locals_unwind_after_return_values_in_reverse_order() -> Result<(), String> {
    let mut lua = Lua::new();
    let out = lua.run(
        br#"
        local log = ''
        local function resource(tag)
            return setmetatable({tag=tag}, {__close=function(self,err)
                assert(err==nil)
                log=log..self.tag
            end})
        end
        local function result() log=log..'r'; return 1,nil,3 end
        local function f()
            local a <close> = resource('a')
            do
                local unused, b <close> = 0,resource('b')
                return result()
            end
        end
        local x,y,z=f()
        return log,x,y,z
        "#,
    )?;
    assert_eq!(out, [Value::bytes(b"rba".to_vec()), Int(1), Nil, Int(3)]);
    Ok(())
}

#[test]
fn close_locals_propagate_error_objects_and_continue_after_close_errors() -> Result<(), String> {
    let mut lua = Lua::new();
    let out = lua.run(
        br#"
        local original, replacement = {}, {}
        local seen = false
        local function f()
            local outer <close> = setmetatable({}, {__close=function(t,e)
                seen = e == replacement
                pcall(error,'inner')
            end})
            local inner <close> = setmetatable({}, {__close=function(t,e)
                assert(e==original)
                error(replacement)
            end})
            error(original)
        end
        local ok, err = pcall(f)
        return ok, seen, err == replacement
        "#,
    )?;
    assert_eq!(out, [Bool(false), Bool(true), Bool(true)]);
    Ok(())
}

#[test]
fn close_locals_cover_break_repeat_and_iterator_state() -> Result<(), String> {
    let mut lua = Lua::new();
    lua.set_budget(Some(1000));
    let out = lua.run(
        br#"
        local n=0
        local function open()
            return setmetatable({}, {__close=function() n=n+1 end})
        end
        while true do local a <close> = open(); break end
        assert(n==1)
        repeat
            local b <close> = open()
        until b and n==1
        assert(n==2)
        for k,v in next, {one=1}, nil, open() do
            local c <close> = open()
            break
        end
        return n
        "#,
    )?;
    assert_eq!(out, [Int(4)]);
    Ok(())
}

#[test]
fn close_locals_accept_nil_and_false_but_reject_other_nonclosables() -> Result<(), String> {
    let mut lua = Lua::new();
    lua.run(b"local x <close> = nil; local y <close> = false")?;
    assert!(lua.run(b"local bad <close> = 1").is_err());
    assert!(lua.run(b"local bad <close> = {}").is_err());
    assert!(lua.run(b"local bad <close> = false; bad = nil").is_err());
    Ok(())
}

#[test]
fn backward_goto_rebinds_locals_and_unwinds_close_handlers() -> Result<(), String> {
    let mut lua = Lua::new();
    lua.set_budget(Some(2000));
    let out = lua.run(
        br#"
        local n, log, slots = 0, '', {}
        local x='base'
        ::again::
        n=n+1
        assert(x=='base')
        local x=n
        local a <close> = setmetatable({}, {__close=function() log=log..x end})
        slots[n]=function() return x end
        if n<3 then goto again end
        return log,slots[1](),slots[2](),slots[3]()
    "#,
    )?;
    assert_eq!(out, [Value::bytes(b"12".to_vec()), Int(1), Int(2), Int(3)]);
    Ok(())
}

#[test]
fn goto_can_reach_skipped_labels_and_exit_nested_scopes() -> Result<(), String> {
    let mut lua = Lua::new();
    lua.set_budget(Some(2000));
    let out = lua.run(
        br#"
        local n=0
        goto start
        ::skipped::
        n=n+10
        goto done
        ::start::
        while true do
            local a <close> = setmetatable({}, {__close=function() n=n+1 end})
            goto skipped
        end
        ::done::
        return n
    "#,
    )?;
    assert_eq!(out, [Int(11)]);
    lua.set_budget(Some(100));
    assert!(lua.run(b"::loop:: goto loop").is_err());
    Ok(())
}

#[test]
fn deep_non_tail_calls_preserve_capture_and_unwind() -> Result<(), String> {
    Lua::new().run(
        br#"
        local calls, closed = 0, 0
        local mt = {__close=function() closed=closed+1 end}
        local function recurse(n, fail)
            calls = calls+1
            local v <close> = setmetatable({}, mt)
            if n==0 then
                if fail then error('stop') end
                return 0
            end
            return recurse(n-1, fail)+1
        end
        assert(recurse(300,false)==300)
        assert(calls==301 and closed==301)
        assert(not pcall(recurse,300,true))
        assert(calls==602 and closed==602)
    "#,
    )?;
    Ok(())
}

#[test]
fn failed_integer_conversion_reports_the_field() -> Result<(), String> {
    Lua::new().run(
        br#"
        for _,s in ipairs{'math.huge << 1', '1 << math.huge'} do
            local ok,msg = pcall(assert(load('return '..s)))
            assert(not ok and msg:find("field 'huge'", 1, true))
        end
    "#,
    )?;
    Ok(())
}

#[test]
fn yield_through_file_and_pairs_continuations() -> Result<(), String> {
    let mut vm = Lua::new();
    vm.set_file_loader(|_| Ok(b"local a,b=coroutine.yield(1);return a+b".to_vec()));
    vm.run(
        br#"
        local file = coroutine.wrap(dofile)
        assert(file('example.lua')==1 and file(20,22)==42)
        local t=setmetatable({}, {__pairs=function()
            coroutine.yield('paused')
            return next,{a=1},nil,'extra'
        end})
        local f=coroutine.wrap(function() return pairs(t) end)
        assert(f()=='paused')
        assert(select('#',f())==4)
    "#,
    )?;
    Ok(())
}

#[test]
fn protected_coroutine_unwinding_detaches_failed_debug_frames() -> Result<(), String> {
    Lua::new().run(
        br#"
        local seen
        local function fail()
            local guard <close> = setmetatable({}, {__close=function(_,e)
                assert(e==43)
                seen=debug.getinfo(2).what
            end})
            error(43)
        end
        coroutine.wrap(function()
            local ok,err=pcall(fail)
            assert(not ok and err==43 and seen=='C')
            assert(select('#',pairs({}))==4)
        end)()
    "#,
    )?;
    Ok(())
}

#[test]
fn debug_mutations_affect_pending_arithmetic() -> Result<(), String> {
    Lua::new().run(
        br#"
        local function update()
            local n,x=debug.getlocal(2,3)
            assert(n=="(temporary)" and x==1)
            assert(not debug.getlocal(2,4))
            assert(debug.setlocal(2,3,10)==n)
            return 20
        end
        local function add(a,b) return (a+1)+update() end
        assert(add(0,0)==30)
    "#,
    )?;
    Ok(())
}

#[test]
fn main_function_identity_and_native_closure_slots() -> Result<(), String> {
    let input = br#"
        local main=debug.getinfo(1)
        assert(main.what=='main' and main.isvararg and main.nups==1)
        collectgarbage()
        assert(main.func==debug.getinfo(1,'f').func)
        local name,env=debug.getupvalue(main.func,1)
        assert(name=='_ENV' and env==_G)
        assert(debug.getinfo(string.gmatch('abc','a'),'u').nups>0)
    "#;
    Lua::new().run(input)?;
    let p = lunox::codegen::compile_chunk(input, b"@main.lua")?;
    Lua::new().run_bytecode(&lunox::chunk::dump(&p, false)?)?;
    Ok(())
}

#[test]
fn binary_close_error_names_the_offending_local() -> Result<(), String> {
    let p = lunox::codegen::compile_chunk(
        br#"
        local function f()
            local guard <close> = {}
        end
        local ok,msg=pcall(f)
        assert(not ok and msg:find("variable 'guard' got a non-closable value",1,true),msg)
    "#,
        b"@badclose.lua",
    )?;
    Lua::new().run_bytecode(&lunox::chunk::dump(&p, false)?)?;
    Ok(())
}
