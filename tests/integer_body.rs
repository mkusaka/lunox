use lunox::{Lua, Value};

#[test]
fn compare_counted_loops_to_budgeted_execution() -> Result<(), String> {
    for op in ["+", "-", "*", "&", "|", "~"] {
        for range in [
            "1,50",
            "135,1,-3",
            "-24,30,4",
            "1,12.99",
            "math.maxinteger-20,math.maxinteger",
            "math.mininteger+20,math.mininteger,-1",
        ] {
            for body in [
                "x=x OP i",
                "x=i OP x",
                "x=x OP i y=x~y x=y+1",
                "x=x OP y y=y OP i",
            ] {
                let body = body.replace("OP", op);
                let code = format!(
                    "local x,y=123,456 local function read() return x,y end for i={range} do {body} end return read()"
                );
                let mut slow = Lua::new();
                slow.set_budget(Some(10000));
                let expected = slow.run(code.as_bytes())?;
                assert_eq!(Lua::new().run(code.as_bytes())?, expected, "{code}");
            }
        }
    }
    Ok(())
}

#[test]
fn partial_preflight_does_not_mutate_or_skip_side_effects() -> Result<(), String> {
    let mut lua = Lua::new();
    let result = lua.run(
        br#"
        local i,x,y=41,0,0
        for i=1,20 do x=x+i y=y+0.5 end
        local z=setmetatable({},{__add=function(a,b) return b+100 end})
        for j=1,10 do x=x+j z=z+j end
        return i,x,y,z
    "#,
    )?;
    assert_eq!(
        result,
        vec![
            Value::Int(41),
            Value::Int(265),
            Value::Float(10.),
            Value::Int(155)
        ]
    );
    lua.set_budget(Some(500));
    assert!(lua.run(b"local x=0 for i=1,50000 do x=x+i end").is_err());
    Ok(())
}

#[test]
fn leaf_calls_observe_adjustment_errors_hooks_and_metamethods() -> Result<(), String> {
    let source = br#"
        local function f(x,x) return x+1 end
        local function g(x) return x//0 end
        local function h(x,y) return x-y end
        local function args() return 11,41,99 end
        assert(f(args())==42 and f(0,2.5)==3.5)
        assert(not pcall(f,1))
        assert(f(0,setmetatable({},{__add=function() return 'meta' end}))=='meta')
        local ok,msg=pcall(g,1)
        assert(not ok and msg:find("divide by zero"))
        local called=false
        debug.sethook(function() called=true end,"c")
        assert(h(10,5)==5)
        debug.sethook()
        assert(called)
        return f(args()), h(2,5)
    "#;
    assert_eq!(Lua::new().run(source)?, [Value::Int(42), Value::Int(-3)]);
    Ok(())
}
