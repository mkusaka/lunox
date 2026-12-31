//! Compare source loop execution to the ordinary path forced by a step budget.
use lunox::{Lua, Value};

fn compare(source: &str) -> Result<Vec<Value>, String> {
    let mut slow = Lua::new();
    slow.set_budget(Some(100_000));
    let expected = slow.run(source.as_bytes())?;
    let result = Lua::new().run(source.as_bytes())?;
    assert_eq!(result, expected, "{source}");
    Ok(result)
}

#[test]
fn preflight_resolves_leaf_parameters_and_keeps_local_aliases() -> Result<(), String> {
    for op in ["+", "-", "*", "&", "|", "~"] {
        for rhs in [
            "combine(x,i)",
            "combine(i,x)",
            "combine(x,x)",
            "combine(x,3)",
        ] {
            compare(&format!(
                r#"
                local function combine(a,b) return a {op} b end
                local x=math.maxinteger-1
                local function read() return x end
                for i=27,-9,-2 do x={rhs} end
                return x,read()
            "#
            ))?;
        }
    }
    compare(
        r#"
        local function f(x,x) return x+1 end
        local n=0
        for i=1,25 do n=f(i,n) end
        return n
    "#,
    )?;
    Ok(())
}

#[test]
fn table_writes_preserve_existing_sparse_keys_and_statement_order() -> Result<(), String> {
    for range in [
        "1,100",
        "1,21,2",
        "42,1,-1",
        "-12,25",
        "math.maxinteger-12,math.maxinteger",
    ] {
        compare(&format!(
            r#"
            local t={{[8]=10,[3]=20,old=27}}
            local alias=t
            local function mix(x,y) return x~y end
            local n=0
            for i={range} do t[i]=n n=mix(n,i) alias[i]=n+2 end
            local count,total=0,0
            for k,v in pairs(t) do count=count+1 total=total+v end
            return n,count,total,t[1],t[8],t[21],t[-5],t[math.maxinteger]
        "#
        ))?;
    }
    Ok(())
}

#[test]
fn fallback_retains_observable_calls_and_indexing() -> Result<(), String> {
    compare(
        r#"
        local t, calls, x = {}, 0, 0
        setmetatable(t, {__newindex=function(obj,k,v)
            calls=calls+1
            rawset(obj,k,v*2)
        end})
        local function add(v) return v+1 end
        local function side() calls=calls+1 end
        for i=1,30 do x=add(x,side()) end
        for i=1,30 do t[i]=x end
        assert(calls==60 and x==30 and t[4]==60)
        local f=add
        local ok=pcall(function() for f=1,20 do x=f(x) end end)
        assert(not ok)
        local index=t
        ok=pcall(function() for index=1,20 do index[index]=index end end)
        assert(not ok)
        for i=1,20 do x=add(x) calls=calls+1 side() end
        return x,calls,t[1]
    "#,
    )?;
    compare(
        r#"
        local n, calls = 0,0
        local function inc(a) return a+1 end
        debug.sethook(function() calls=calls+1 end,"c")
        for i=1,20 do n=inc(n) end
        debug.sethook()
        assert(calls>=20)
        return calls,n
    "#,
    )?;
    Ok(())
}

#[test]
fn byte_string_calls_resolve_current_bindings_and_do_not_hide_hooks() -> Result<(), String> {
    compare(
        r#"
        local s,old,calls="A\0b\255",string.reverse,0
        local preserved=s
        for i=1,15 do s=string.reverse(s) end
        assert(s=="\255b\0A" and preserved=="A\0b\255")
        local upper,lower=string.upper,string.lower
        local u=upper(s)
        assert(lower(u)=="\255b\0a" and string.len(u)==4)
        local proxy=setmetatable({}, {__index=function()
            calls=calls+1
            return old
        end})
        for i=1,12 do s=proxy.reverse(s) end
        assert(calls==12)
        string.reverse=function(v) return v,"second" end
        local a,b=string.reverse(s)
        assert(a==s and b=="second")
        string.reverse=old
        local env=setmetatable({}, {__index=function()
            calls=calls+1
            return string
        end})
        do local _ENV=env; s=string.reverse(s) end
        assert(calls==13)
        local seen=0
        debug.sethook(function(event)
            if event=="call" and debug.getinfo(2,"f").func==old then seen=seen+1 end
        end,"c")
        s=string.reverse(s)
        debug.sethook()
        assert(seen==1)
        return s,calls,seen
    "#,
    )?;
    Ok(())
}

#[test]
fn counted_batch_boundaries_include_the_last_iteration() -> Result<(), String> {
    for count in [1023, 1024, 1025, 2048, 2049] {
        compare(&format!(
            r#"
            local x, y, t = math.maxinteger, 0, {{}}
            local function increment(x) return x+1 end
            for i=1,{count} do x=increment(x) end
            for i={count},1,-1 do y=y+i end
            for i=1,{count} do t[i]=i end
            return x,y,#t,t[{count}]
        "#
        ))?;
    }
    Ok(())
}

#[test]
fn integer_leaf_return_preserves_argument_order_and_aliases() -> Result<(), String> {
    let result = compare(
        r#"
        local x,y,t=0,0,{}
        local function pick(a,a) return a end
        local function literal(_) return 33 end
        local function read() return x end
        for i=1,1025 do
            x=pick(x,i)
            y=literal(x)
            t[i]=pick(i,x)
        end
        assert(read()==1025 and y==33 and t[1024]==1024)
        local calls=0
        local function side() calls=calls+1 return 2 end
        local function identity(a) return a end
        for i=1,20 do x=identity(i,side()) end
        assert(calls==20 and x==20)
        for i=1,20 do x=pick(i) end
        return calls,x,read()
    "#,
    )?;
    assert_eq!(result, [Value::Int(20), Value::Nil, Value::Nil]);
    Ok(())
}

#[test]
fn integer_leaf_return_keeps_hooks_and_budgets_visible() -> Result<(), String> {
    let result = compare(
        r#"
        local function identity(x) return x end
        local seen,n=0,0
        debug.sethook(function(event)
            if event=="call" and debug.getinfo(2,"f").func==identity then
                seen=seen+1
            end
        end,"c")
        for i=1,20 do n=identity(i) end
        debug.sethook()
        return seen,n
    "#,
    )?;
    assert_eq!(result, [Value::Int(20), Value::Int(20)]);
    let mut vm = Lua::new();
    vm.set_budget(Some(200));
    let script = b"local function id(a) return a end local x=0 for i=1,500 do x=id(i) end return x";
    let error = vm.run(script).unwrap_err();
    assert!(error.contains("budget"), "{error}");
    vm.set_budget(None);
    assert_eq!(vm.run(script)?, [Value::Int(500)]);
    Ok(())
}

#[test]
fn nested_integer_calls_only_fold_single_pure_results() -> Result<(), String> {
    compare(
        r#"
        local function id(a) return a end
        local function plus(a) return a+1 end
        local function pick(a,a) return a end
        local function pair() return 1,2 end
        local x,y,z=math.maxinteger,0,0
        for i=13,1,-1 do
            x=id(plus(x))
            y=pick(x,id(i))
            z=plus(id(y))
        end
        assert(x==math.mininteger+12 and y==1 and z==2)
        for i=1,12 do x=pick(pair()) end
        assert(x==2)
        local function bad() error('must run') end
        assert(not pcall(function() for i=1,12 do x=id(i,bad()) end end))
        return x,y,z
    "#,
    )?;
    Ok(())
}

#[test]
fn captured_update_preserves_input_snapshot_and_binding_identity() -> Result<(), String> {
    compare(
        r#"
        local c=math.maxinteger
        local function bump(a) c=c+1 return a end
        local function shadow(c) c=c+1 return c end
        local last,t=0,{}
        for i=1,15 do last=bump(c) t[i]=bump(c) end
        assert(c==math.mininteger+29 and last==c-2 and t[15]==c-1)
        for i=1,16 do c=bump(c) end
        assert(c==math.mininteger+29)
        do
            local c=30
            for i=1,17 do c=bump(c) end
            assert(c==30)
        end
        assert(c==math.mininteger+46)
        for i=1,13 do last=shadow(i) end
        assert(last==14 and c==math.mininteger+46)
        local function id(x) return x end
        for i=1,15 do last=id(i,bump(c)) end
        assert(last==15 and c==math.mininteger+61)
        return c,last,t[1],t[15]
    "#,
    )?;
    Ok(())
}

#[test]
fn string_loop_preserves_aliases_and_rechecks_callee_after_collection() -> Result<(), String> {
    compare(
        r#"
        local initial="A\0b\255"
        local s=initial
        local t={[initial]=17}
        local reverse=string.reverse
        for i=1,11 do s=reverse(s) end
        assert(s=="\255b\0A" and t[initial]==17 and not t[s])
        for i=1,12 do s=string.lower(s) end
        assert(s=="\255b\0a")
        for i=1,12 do s=string.upper(s) end
        assert(s=="\255B\0A")
        assert(not pcall(function() for string=1,12 do s=string.reverse(s) end end))
        assert(not pcall(function() for reverse=1,12 do s=reverse(s) end end))
        local calls=0
        local function replace()
            string.reverse=function(v) calls=calls+1 return reverse(v) end
        end
        collectgarbage("stop")
        for i=1,300 do s=reverse(s) end
        assert(s=="\255B\0A")
        -- Use non-interned strings so the loop itself creates GC pressure.
        s=string.rep(s,32)
        local expected=reverse(s)
        collectgarbage()
        do local obj=setmetatable({}, {__gc=replace}) end
        collectgarbage("restart")
        for i=1,1001 do s=string.reverse(s) end
        string.reverse=reverse
        assert(calls>0 and s==expected)
        return s,initial,t[initial]
    "#,
    )?;
    Ok(())
}

#[test]
fn string_transform_hook_and_budget_guards() -> Result<(), String> {
    compare(
        r#"
        local seen,s=0,"abc"
        local reverse=string.reverse
        debug.sethook(function(event)
            if event=="call" and debug.getinfo(2,"f").func==reverse then seen=seen+1 end
        end,"c")
        for i=1,30 do s=reverse(s) end
        debug.sethook()
        assert(seen==30)
        return seen,s
    "#,
    )?;
    let mut vm = Lua::new();
    vm.set_budget(Some(200));
    let source = br#"local s="abc" for i=1,100 do s=string.reverse(s) end return s"#;
    assert!(vm.run(source).unwrap_err().contains("budget"));
    vm.set_budget(None);
    assert_eq!(vm.run(source)?, [Value::bytes(b"abc".to_vec())]);
    Ok(())
}

#[test]
fn single_projection_batches_publish_the_last_value() -> Result<(), String> {
    for count in [9, 1023, 1024, 1025, 2048, 2049] {
        compare(&format!(
            r#"
            local function id(x) return x end
            local x,y,z,w=0,0,17,0
            for i=1,{count} do x=id(id(i)) end
            for i=math.mininteger+{count}-1,math.mininteger,-1 do y=id(i) end
            for i=1,{count} do z=id(z) end
            for i=1,{count} do w=id(x) end
            assert(x=={count} and y==math.mininteger and z==17 and w==x)
            return x,y,z,w
        "#
        ))?;
    }
    Ok(())
}

#[test]
fn transformed_strings_match_ordinary_storage_accounting() -> Result<(), String> {
    compare(
        r#"
        local s=string.char(32,56,52)
        collectgarbage()
        local before=collectgarbage("count")
        for i=1,20 do s=string.reverse(s) end
        _G.dst=s
        collectgarbage()
        return s,collectgarbage("count")-before
    "#,
    )?;
    Ok(())
}

#[test]
fn string_transforms_keep_weak_reachability_and_collection_schedule() -> Result<(), String> {
    for count in [1050, 1079, 2115, 4095] {
        let source = format!(
            r#"
            local s = 'Abc'
            local alias = s
            local weak = setmetatable({{}}, {{__mode='v'}})
            local live = {{}}
            weak[1],weak[2] = live,{{}}
            collectgarbage()
            for i=1,{count} do s=string.reverse(s) end
            assert(weak[1]==live and weak[2]==nil and alias=='Abc')
            -- Keep the collector phase observable after leaving the fast loop.
            live=nil
            local n=0
            while weak[1] and n<200 do
                n=n+1
                local pad={{}}
            end
            assert(weak[1]==nil)
            return s,n
        "#
        );
        compare(&source)?;
        compare(&format!(
            "return load(string.dump(function() {source} end))()"
        ))?;
    }
    Ok(())
}

#[test]
fn weak_keys_and_library_bindings_are_rechecked_after_transform_gc() -> Result<(), String> {
    compare(
        r#"
        local weak = setmetatable({}, {__mode='v'})
        local witness = setmetatable({}, {__mode='v'})
        local s = 'abc'
        collectgarbage()
        do
            local key = {}
            weak[key] = {}
            witness[1] = key
        end
        for i=1,2001 do s=string.reverse(s) end
        assert(witness[1]==nil and s=='cba')
        local env = setmetatable({}, {__mode='v'})
        local function f()
            local _ENV = env
            for i=1,2000 do s=lib.reverse(s) end
        end
        collectgarbage('generational')
        collectgarbage('collect')
        env.lib = {reverse=string.reverse}
        local ok = pcall(f)
        assert(not ok and env.lib==nil)
        return ok
    "#,
    )?;
    Ok(())
}

#[test]
fn string_batches_match_scalar_loops_across_checkpoints() -> Result<(), String> {
    for operation in ["reverse", "lower", "upper"] {
        for bounds in [
            "1,1024",
            "1025,1,-1",
            "math.maxinteger-2046,math.maxinteger",
            "math.mininteger+2047,math.mininteger,-1",
            "0.25,10,0.5",
        ] {
            compare(&format!(
                r#"
                local s="aB\\0c\\255"
                local alias=s
                local t={{[s]=s}}
                for i={bounds} do s=string.{operation}(s) end
                return s,alias,t[alias]
            "#
            ))?;
        }
    }
    compare(
        r#"
        collectgarbage("stop")
        local s="aB"
        for i=1,3073 do s=string.reverse(s) end
        collectgarbage("restart")
        return s
    "#,
    )?;
    Ok(())
}
