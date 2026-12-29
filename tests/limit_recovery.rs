//! Deterministic quota failures through the public embedding API. These tests
//! exercise guest object counts, not host allocator exhaustion.
use lunox::{Lua, Value, chunk, codegen};

type Result<T = ()> = std::result::Result<T, String>;

// Install the functions before setting the failure point. Running the same
// scenarios with both kinds of closure also covers cross-chunk lifetime.
fn exercise(setup: &[u8], scenario: impl Fn(&mut Lua) -> Result) -> Result {
    let proto = codegen::compile_chunk(setup, b"=quota")?;
    let binary = chunk::dump(&proto, true)?;
    for bytecode in [false, true] {
        let mut vm = Lua::new();
        vm.set_budget(Some(100_000));
        if bytecode {
            vm.run_bytecode(&binary)?;
        } else {
            vm.run(setup)?;
        }
        scenario(&mut vm)?;
    }
    Ok(())
}

#[test]
fn interrupted_closure_factory_preserves_the_first_capture() -> Result {
    exercise(
        br#"
        function install(n)
            local state = {value=n}
            add = function() state.value=state.value+1 end
            read = function() return state.value end
        end
        "#,
        |vm| {
            vm.set_allocation_budget(Some(1), Some(1));
            vm.run(
                br#"
                local ok, msg = pcall(install, 40)
                assert(not ok and msg:find("function allocation budget exceeded"))
                collectgarbage()
                assert(type(add)=="function" and read==nil)
                add(); add()
                local _,state=debug.getupvalue(add,1)
                assert(state.value==42)
                previous=add
            "#,
            )?;
            vm.set_allocation_budget(Some(1), Some(2));
            vm.run(
                br#"
                install(7)
                previous()
                collectgarbage()
                assert(read()==7)
                add()
                assert(read()==8)
                local _,old=debug.getupvalue(previous,1)
                assert(old.value==43)
            "#,
            )?;
            Ok(())
        },
    )
}

#[test]
fn failing_finalizer_does_not_cancel_its_peers_or_replenish_the_budget() -> Result {
    exercise(
        br#"
        collectgarbage("stop")
        attempted,completed=0,0
        mt={__gc=function(t)
            attempted=attempted+1
            if t.allocate then saved={t.value} end
            completed=completed+1
        end}
        function enqueue()
            local a=setmetatable({},mt)
            local b=setmetatable({allocate=true,value=71},mt)
        end
        "#,
        |vm| {
            vm.set_allocation_budget(Some(2), Some(0));
            vm.run(b"enqueue()")?;
            vm.run(
                br#"
                collectgarbage(); collectgarbage()
                assert(attempted==2 and completed==1 and saved==nil)
                local ok,msg=pcall(table.pack,1)
                assert(not ok and msg:find("table allocation budget exceeded"))
            "#,
            )?;
            vm.set_allocation_budget(Some(3), Some(0));
            vm.run(b"enqueue()")?;
            vm.run(
                br#"
                collectgarbage(); collectgarbage(); collectgarbage("restart")
                assert(attempted==4 and completed==3 and saved[1]==71)
            "#,
            )?;
            Ok(())
        },
    )
}

#[test]
fn nested_handlers_keep_the_original_error_and_close_once() -> Result {
    exercise(
        br#"
        closes=0
        token={}
        guard=setmetatable({}, {__close=function(_,err)
            closes=closes+1
            closing_error=err
        end})
        function work()
            local resource <close> = guard
            return table.pack(42)
        end
        function protected_work()
            local ok,value=pcall(work)
            if not ok then error(value,0) end
            return value
        end
        function report(msg)
            primary=msg
            local ok,err=pcall(table.create,1)
            assert(not ok)
            secondary=err
            return token
        end
        "#,
        |vm| {
            vm.set_allocation_budget(Some(0), Some(0));
            vm.run(
                br#"
                local outer,ok,msg=pcall(xpcall,protected_work,report)
                assert(outer and not ok and msg==token)
                assert(primary:find("table allocation budget exceeded"))
                assert(secondary:find("table allocation budget exceeded"))
                assert(closes==1 and closing_error==primary)
                -- Without the inner pcall the message handler is active
                -- during unwinding, and __close observes its exact result.
                ok,msg=xpcall(work,report)
                assert(not ok and msg==token and closes==2 and closing_error==token)
            "#,
            )?;
            vm.set_allocation_budget(Some(1), Some(0));
            vm.run(
                br#"
                local ok,result=xpcall(protected_work,report)
                assert(ok and result[1]==42 and closes==3 and closing_error==nil)
            "#,
            )?;
            Ok(())
        },
    )
}

#[test]
fn suspended_thread_can_retry_after_host_replenishes_the_budget() -> Result {
    exercise(
        br#"
        co=coroutine.create(function()
            local state={n=41}
            coroutine.yield(state.n)
            local ok,reason=pcall(table.pack,state.n)
            assert(not ok and reason:find("table allocation budget exceeded"))
            local step=coroutine.yield("retry")
            return table.pack(state.n+step)[1]
        end)
        "#,
        |vm| {
            vm.set_allocation_budget(Some(1), Some(0));
            assert_eq!(
                vm.run(b"return coroutine.resume(co)")?,
                [Value::Bool(true), Value::Int(41)]
            );
            vm.run(
                br#"
                collectgarbage()
                local ok,phase=coroutine.resume(co)
                assert(ok and phase=="retry" and coroutine.status(co)=="suspended")
                collectgarbage()
            "#,
            )?;
            vm.set_allocation_budget(Some(1), Some(0));
            assert_eq!(
                vm.run(b"return coroutine.resume(co,1)")?,
                [Value::Bool(true), Value::Int(42)]
            );
            vm.run(b"assert(coroutine.status(co)=='dead' and coroutine.close(co))")?;
            Ok(())
        },
    )
}

#[test]
fn output_rollback_keeps_prior_writes_and_tostring_side_effects() -> Result {
    exercise(
        br#"
        calls=0
        obj=setmetatable({}, {__tostring=function()
            calls=calls+1
            collectgarbage()
            return "ab"
        end})
        "#,
        |vm| {
            vm.set_allocation_budget(Some(0), Some(0));
            vm.set_output_limit(Some(6));
            // The text and separator fit. Only the trailing newline exceeds the limit.
            vm.run(
                br#"
                io.write("ok")
                local ok,msg=pcall(print,"x",obj)
                assert(not ok and msg:find("output limit exceeded") and calls==1)
            "#,
            )?;
            vm.set_output_limit(Some(1));
            assert!(vm.run(b"print()").is_err());
            assert_eq!(vm.take_output(), b"ok");
            vm.set_output_limit(Some(5));
            vm.run(b"print('x',obj); assert(calls==2)")?;
            assert_eq!(vm.take_output(), b"x\tab\n");
            Ok(())
        },
    )
}
