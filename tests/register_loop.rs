//! The execution budget selects one-instruction dispatch, providing an
//! independent reference for batched execution of the same binary chunk.
use lunox::{Lua, Value, chunk, codegen};

fn compare(source: &str) -> Result<(), String> {
    let proto = codegen::compile_chunk(source.as_bytes(), b"=register-loop")?;
    for stripped in [false, true] {
        let chunk = chunk::dump(&proto, stripped)?;
        let mut plain = Lua::new();
        plain.set_budget(Some(2_000_000));
        let expected = plain.run_bytecode(&chunk)?;
        let actual = Lua::new().run_bytecode(&chunk)?;
        assert_eq!(actual, expected, "{source}");
    }
    Ok(())
}

#[test]
fn accumulator_extremes_and_partial_batches() -> Result<(), String> {
    for range in [
        "1,8",
        "1,9",
        "1,1024",
        "1,1025",
        "1,1026",
        "1,2051",
        "6,-5000,-3",
        "math.maxinteger-2050,math.maxinteger",
        "math.mininteger+2050,math.mininteger,-1",
        "math.mininteger,math.maxinteger,1<<59",
        "1,150,0.25",
    ] {
        compare(&format!(
            r#"
            local n,m,k,x=math.maxinteger,math.mininteger,-33,0
            local function captured() return n end
            for i={range} do n=n+i end
            for i={range} do m=m-2 end
            for i={range} do x=x+k end
            return n,captured(),m,x
        "#
        ))?;
    }
    Ok(())
}

#[test]
fn binding_nested_calls_and_counter_aliases() -> Result<(), String> {
    for (function, call) in [
        ("(x) return x", "f(i)"),
        ("(x) return x", "f(f(i))"),
        ("(x,x) return x", "f(n,i)"),
        ("(x) return -7", "f(i)"),
        ("(x) return x+1", "f(n)"),
        ("(x) c=c+1 return x", "f(i)"),
        ("(x) c=c+1 return x", "f(c)"),
        ("(x) n=n+1 return x", "f(i)"),
        ("(x) c=c+1 return x,c", "f(f(i))"),
        ("(x) return x+0.5", "f(n)"),
    ] {
        compare(&format!(
            r#"
            local c,n=math.maxinteger,math.maxinteger
            local function f{function} end
            for i=1,1027 do n={call} end
            return n,c
        "#
        ))?;
    }
    Ok(())
}

#[test]
fn identity_stores_cross_dense_boundaries_in_text_and_bytecode() -> Result<(), String> {
    for range in [
        "1,9",
        "1,1024",
        "1,1025",
        "1,1026",
        "-3,2051",
        "math.maxinteger-10,math.maxinteger",
    ] {
        let source = format!(
            r#"
            local t={{}}
            for i={range} do t[i]=i end
            local n,s=0,0
            for k,v in pairs(t) do
                assert(k==v)
                n=n+1
                s=s+v
            end
            return n,s,t[1],t[1024],t[1025],t[2051]
        "#
        );
        let mut plain = Lua::new();
        plain.set_budget(Some(2_000_000));
        let expected = plain.run(source.as_bytes())?;
        assert_eq!(Lua::new().run(source.as_bytes())?, expected, "{source}");
        compare(&source)?;
    }
    Ok(())
}

#[test]
fn stores_preserve_metamethods_and_raw_hits() -> Result<(), String> {
    compare(
        r#"
        local seen=0
        local t=setmetatable({[1]=88}, {__newindex=function(t,k,v)
            seen=seen+1
            rawset(t,k,v*3)
        end})
        for i=1,50 do t[i]=i end
        assert(seen==49)
        local s={[7]=2, [-11]=3}
        for i=2049,1,-1 do s[i]=i end
        local k=4
        for i=-18,-2 do s[i]=k end
        return t[1],t[50],s[1],s[7],s[2049],s[-11],#s
    "#,
    )
}

#[test]
fn reverse_rechecks_the_resolved_function_and_parity() -> Result<(), String> {
    compare(
        r#"
        local s="a\0b"
        for i=1,1025 do s=string.reverse(s) end
        local t=s
        for i=1,1026 do s=string.reverse(s) end
        local calls=0
        local old=string.reverse
        string.reverse=function(x) calls=calls+1 return old(x) end
        for i=1,101 do s=string.reverse(s) end
        assert(calls==101)
        return s,t
    "#,
    )
}

#[test]
fn hooks_and_budget_observe_each_iteration() -> Result<(), String> {
    let source = br#"
        local hits=0
        debug.sethook(function() hits=hits+1 end,"",1)
        local s=0
        for i=1,50 do s=s+i end
        debug.sethook()
        assert(hits>=100)
        return s,hits
    "#;
    compare(std::str::from_utf8(source).unwrap())?;
    let proto = codegen::compile_chunk(
        b"local s=0 for i=1,1025 do s=s+i end return s",
        b"=register-budget",
    )?;
    let chunk = chunk::dump(&proto, false)?;
    let mut vm = Lua::new();
    vm.set_budget(Some(50));
    let error = vm.run_bytecode(&chunk).unwrap_err();
    assert!(error.contains("execution budget exceeded"));
    vm.set_budget(None);
    assert_eq!(vm.run_bytecode(&chunk)?, [Value::Int(525825)]);
    Ok(())
}

#[test]
fn open_results_cross_calls_varargs_and_table_constructors() -> Result<(), String> {
    compare(
        r#"
        local data={[-1]=50,[0]=10,[2000]=42}
        local function relay(...) return ... end
        local function inspect(head, ...)
            assert(head==12 and select('#',...)==2002)
            assert(select(2002,...)==42)
            local values={head,...}
            assert(values[1]==12 and values[2]==50 and values[2003]==42)
            return ...
        end
        local list=table.pack(inspect(12,relay(table.unpack(data,-1,2000))))
        assert(list.n==2002 and list[1]==50 and list[2]==10 and list[2002]==42)
        local u=setmetatable({},{__mode="v"})
        local function capture(...)
            data[2000]=nil
            collectgarbage()
            return select(2002,...).tag
        end
        data[2000]={tag=33}
        u[1]=data[2000]
        local tag=capture(table.unpack(data,-1,2000))
        return tag,list.n
    "#,
    )
}

#[test]
fn open_results_remain_mutable_in_hooks() -> Result<(), String> {
    compare(
        r#"
        local data={[500]=9123456}
        local function inspect(...)
            local n=select(-1,...)
            return n
        end
        local touched=false
        debug.sethook(function()
            if touched or debug.getinfo(2,'f').func~=inspect then return end
            -- Compilers can use different numbers of temporary registers.
            for i=500,515 do
                local name,v=debug.getlocal(2,i)
                if v==9123456 then
                    assert(debug.setlocal(2,i,42)==name)
                    touched=i
                    break
                end
            end
        end,"",1)
        local last=inspect(table.unpack(data,1,500))
        debug.sethook()
        assert(touched and last==42 and data[500]==9123456)
        return last
    "#,
    )
}

#[test]
fn select_open_suffix_and_rebound_callee() -> Result<(), String> {
    let src = r#"
        local function inspect(...)
          local pick=select
          local a,b,c=pick(-3,...)
          assert(pick('#',...)==4096 and a==17 and b==nil and c==91)
          assert(pick(4096,...)==91 and pick(4097,...)==nil)
          pick=function(_,...) return select('#',...)+7 end
          assert(pick(-1,...)==4103)
          return a,c
        end
        return inspect(table.unpack({[4094]=17,[4096]=91},1,4096))
    "#;
    assert_eq!(
        Lua::new().run(src.as_bytes())?,
        [Value::Int(17), Value::Int(91)]
    );
    compare(src)
}

#[test]
fn selector_can_install_a_hook_before_select_dispatch() -> Result<(), String> {
    let src = r#"
        local touched=false
        local function choose()
            debug.sethook(function(event)
                if event=='call' and debug.getinfo(2,'f').func==select then
                    local name,n=debug.getlocal(2,501)
                    if n==19 then
                        assert(debug.setlocal(2,501,42)==name)
                        touched=true
                    end
                end
            end,'c')
            return -1
        end
        local function inspect(...)
            local last=select(choose(),...)
            debug.sethook()
            return last
        end
        local data={[500]=19}
        local last=inspect(table.unpack(data,1,500))
        assert(touched and last==42 and data[500]==19)
        return last
    "#;
    assert_eq!(Lua::new().run(src.as_bytes())?, [Value::Int(42)]);
    compare(src)
}
