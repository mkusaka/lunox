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
