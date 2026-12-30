//! Hooks and reference tables for the opt-in test API. References are
//! ordinary Lua table entries, so they participate in normal GC tracing.
use super::{Key, Lua, Result, Value, Values, at, bytes};
use crate::stdlib::integer;
use Value::{Bool, Bytes, Int, Nil, Table};

const CALL: i64 = 1;
const RET: i64 = 2;
const LINE: i64 = 4;
const COUNT: i64 = 8;
const EVENTS: [(u8, i64); 3] = [(b'c', CALL), (b'r', RET), (b'l', LINE)];

impl Lua {
    pub(super) fn test_yield(&mut self, results: Values, stack: &[Value]) -> Result<Values> {
        if self.threads.yield_depth != Some(self.depth) {
            return self.coroutine("coroutine.yield", results);
        }
        if self.debug_state.busy {
            if !self.debug_state.yieldable_hook || !results.is_empty() {
                return Err("attempt to yield across a C-call boundary".into());
            }
            self.debug_state.hook_yield = true;
        } else {
            let frame = self
                .debug_state
                .locals
                .last_mut()
                .ok_or("missing native frame")?;
            frame.bindings = std::rc::Rc::new(
                stack
                    .iter()
                    .cloned()
                    .map(|v| {
                        (
                            std::rc::Rc::from("(C temporary)"),
                            std::rc::Rc::new(std::cell::RefCell::new(v)),
                        )
                    })
                    .collect(),
            );
            self.debug_state.native_yield = true;
        }
        Ok(results)
    }

    pub(super) fn set_test_hook(&mut self, args: &[Value]) -> Result<Values> {
        match args.first() {
            None | Some(Nil) => self.install_test_hook(0, 0, Vec::new())?,
            Some(Bytes(script)) => {
                let Some(Bytes(mask)) = args.get(1) else {
                    return Err("hook mask expected".into());
                };
                let count = match args.get(2) {
                    None | Some(Nil) => 0,
                    Some(n) => integer(n)?,
                };
                let mut bits = if count > 0 { COUNT } else { 0 };
                for (letter, flag) in EVENTS {
                    if mask.contains(&letter) {
                        bits |= flag;
                    }
                }
                self.install_test_hook(bits, count, script.as_ref().clone())?;
            }
            _ => return Err("hook script expected".into()),
        }
        Ok(vec![])
    }

    pub(super) fn install_test_hook(&mut self, mask: i64, count: i64, code: Vec<u8>) -> Result<()> {
        if code.is_empty() {
            self.debug_library("debug.sethook", &[])?;
            return Ok(());
        }
        let hooks = match self.get(self.registry, bytes("C_HOOK")) {
            Table(t) => t,
            _ => {
                let id = self.guest_table()?;
                self.set(self.registry, Key::bytes(b"C_HOOK".to_vec()), Table(id));
                id
            }
        };
        // Keep per-thread programs separate without exposing host pointers.
        let script = Value::bytes(code);
        self.set(
            hooks,
            Key::UpvalueId(self.threads.current as u64),
            script.clone(),
        );
        let function = self.api_closure(vec![script], true)?;
        let letters = EVENTS
            .into_iter()
            .filter_map(|(letter, bit)| (mask & bit != 0).then_some(letter))
            .collect();
        let count = if mask & COUNT != 0 { count.max(0) } else { 0 };
        // The first installation can collect while allocating _HOOKKEY.
        // Once installed, the registry handles the hook's lifetime.
        let mark = self.roots.mark();
        self.roots.value(&function);
        let result = self.debug_library(
            "debug.sethook",
            &[function, Value::bytes(letters), Int(count)],
        );
        self.roots.restore(mark);
        result.map(|_| ())
    }

    pub(super) fn test_ref(&mut self, name: &str, args: Values) -> Result<Values> {
        if name == "T.upvalue" {
            if !matches!(args.first(), Some(Value::Function(_) | Value::Native(_))) {
                return Err("function expected".into());
            }
            integer(&at(&args, 1))?;
            if args.len() > 2 {
                let result = self.debug_library("debug.setupvalue", &args)?;
                return Ok(vec![at(&result, 0)]);
            }
            let mut result = self.debug_library("debug.getupvalue", &args)?;
            // debug.getupvalue returns (name,value); T.upvalue returns (value,name).
            result.reverse();
            return Ok(result);
        }
        let table = match args.get(1) {
            Some(Table(id)) => *id,
            _ => self.registry,
        };
        let first = args.first().ok_or("value expected")?;
        match name {
            "T.getref" => Ok(vec![self.get(table, Int(integer(first)?))]),
            "T.ref" if *first == Nil => Ok(vec![Int(-1)]),
            "T.ref" => {
                // In Lua 5.5 slot 1 is a free-list head and zero ends the
                // chain. The ordinary registry already uses slots 2 and 3.
                let head = match self.get(table, Int(1)) {
                    Nil | Bool(false) => {
                        self.checked_set(table, Key::Int(1), Int(0))?;
                        0
                    }
                    Int(n) if n >= 0 => n,
                    _ => return Err("invalid reference list".into()),
                };
                let id = if head == 0 {
                    self.len(table)
                        .checked_add(1)
                        .ok_or("too many references")?
                } else {
                    let next = self.get(table, Int(head));
                    if !matches!(next, Int(n) if n >= 0) {
                        return Err("invalid reference list".into());
                    }
                    self.checked_set(table, Key::Int(1), next)?;
                    head
                };
                self.checked_set(table, Key::Int(id), first.clone())?;
                Ok(vec![Int(id)])
            }
            "T.unref" => {
                let id = integer(first)?;
                if id >= 0 {
                    let head = self.get(table, Int(1));
                    if !matches!(head, Int(n) if n >= 0) {
                        return Err("invalid reference list".into());
                    }
                    self.checked_set(table, Key::Int(id), head)?;
                    self.checked_set(table, Key::Int(1), Int(id))?;
                }
                Ok(vec![])
            }
            _ => Err("unknown reference operation".into()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn references_use_the_requested_table_and_recycle_lifo() -> Result<()> {
        let mut vm = Lua::new();
        let table = Table(vm.guest_table()?);
        let mut ids = vec![];
        for item in [7, 8, 9] {
            ids.push(
                vm.test_ref("T.ref", vec![Int(item), table.clone()])?
                    .remove(0),
            );
        }
        assert_eq!(ids, [Int(2), Int(3), Int(4)]);
        for id in [2, 4] {
            vm.test_ref("T.unref", vec![Int(id), table.clone()])?;
        }
        assert_eq!(vm.test_ref("T.ref", vec![Int(5), table.clone()])?, [Int(4)]);
        assert_eq!(vm.test_ref("T.ref", vec![Int(6), table.clone()])?, [Int(2)]);
        assert_eq!(vm.test_ref("T.getref", vec![Int(3), table])?, [Int(8)]);
        assert_eq!(vm.test_ref("T.getref", vec![Int(3)])?, [Value::Thread(0)]);
        assert_eq!(vm.test_ref("T.ref", vec![Nil])?, [Int(-1)]);
        vm.test_ref("T.unref", vec![Int(-1)])?;
        assert_eq!(vm.test_ref("T.getref", vec![Int(-1)])?, [Nil]);
        Ok(())
    }

    #[test]
    fn upvalues_report_the_value_before_the_name() -> Result<()> {
        let mut vm = Lua::new();
        let f = vm
            .run(b"local x=123; return function() return x end")?
            .remove(0);
        assert_eq!(
            vm.test_ref("T.upvalue", vec![f.clone(), Int(1)])?,
            [Int(123), bytes("x")]
        );
        assert_eq!(
            vm.test_ref("T.upvalue", vec![f.clone(), Int(1), Nil])?,
            [bytes("x")]
        );
        assert_eq!(
            vm.test_ref("T.upvalue", vec![f.clone(), Int(1)])?,
            [Nil, bytes("x")]
        );
        assert!(
            vm.test_ref("T.upvalue", vec![f.clone(), Int(2)])?
                .is_empty()
        );
        assert_eq!(
            vm.test_ref("T.upvalue", vec![f, Int(2), Bool(true)])?,
            [Nil]
        );
        Ok(())
    }

    #[test]
    fn line_hook_and_disable() -> Result<()> {
        let mut vm = Lua::new();
        vm.set_test_hook(&[bytes("setglobal last_line; setglobal event"), bytes("l")])?;
        vm.run(b"x=1\nx=2")?;
        vm.set_test_hook(&[])?;
        assert_eq!(
            vm.run(b"\n\n\nreturn event,last_line,debug.gethook()")?,
            [bytes("line"), Int(2), Nil]
        );
        Ok(())
    }

    #[test]
    fn count_hook_enabling_line_events_starts_on_next_instruction() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            lines = {}
            T.sethook("sethook 4 0 'getglobal lines; pushvalue -2; append -2'", "", 2)
            local x = 10
            x = 11
            local first = x
            T.sethook()
            assert(#lines == 2 and lines[1] == 6 and lines[2] == 7)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn hook_suspends_before_instruction_and_preserves_registers() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local c=coroutine.create(function(a,...)
                T.sethook("setglobal line; yield 0", "l")
                local b=a
                return b,...
            end)
            assert(coroutine.resume(c,1,2,3) and line==4)
            assert(debug.setlocal(c,0,1,7)=="a")
            assert(not debug.getinfo(c,1))
            assert(T.resume(c) and line==5)
            local n,v=debug.getlocal(c,0,3)
            assert(n=="b" and v==7)
            local ok,x,y,z=coroutine.resume(c,88)
            assert(ok and x==7 and y==2 and z==3)
            local bad=coroutine.create(function() error("boom") end)
            local ok,thread=T.resume(bad)
            assert(not ok and thread==bad)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn count_yields_preserve_open_results_and_metamethods() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local count=0
            local c=coroutine.wrap(function()
                local t=setmetatable({}, {__add=function(x,b) count=count+1 return b end})
                T.sethook("pushint 123; yield 0","",1)
                local values={table.unpack({t+7,2,3})}
                return values
            end)
            for i=1,80 do
                local out=c(99)
                if out then
                    assert(i>=5 and count==1 and #out==3 and out[1]==7 and out[3]==3)
                    return
                end
            end
            error("hook did not advance")
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn native_yield_uses_resume_values_and_exposes_suspended_slots() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local c=coroutine.create(function()
                return T.testC("yield 1", {}, 13)
            end)
            local ok,v=coroutine.resume(c)
            assert(ok and v==13)
            collectgarbage()
            local name,t=debug.getlocal(c,0,2)
            assert(name=="(C temporary)" and type(t)=="table")
            t.x=1
            local ok,x,y=coroutine.resume(c,"a","b")
            assert(ok and x=="a" and y=="b")
            local f=coroutine.wrap(T.makeCfunc("pushint 5; yield 1; error"))
            assert(f()==5 and f(33)==33)
            assert(not pcall(T.testC,"yield 0"))
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn api_moves_results_reuses_thread_and_reports_resume_errors() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local a,b,c,d=T.testC([[
                newthread
                pushvalue 2; pushint 11; xmove 0 3 2; resume 3 1
                pushstatus; xmove 3 0 0
                pushvalue 2; pushint 22; xmove 0 3 2; resume 3 1
                pushstatus; xmove 3 0 0; return 4
            ]],function(x) return x+1 end)
            assert(a=="OK" and b==12 and c=="OK" and d==23)
            local msg,status=T.testC("rawgeti R !M; resume -1 0; pushstatus; return 2")
            assert(msg:find("non%-suspended") and status=="ERRRUN")
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn protected_continuation_keeps_closers_live_until_return() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local closed=0
            local c=coroutine.wrap(T.testC)
            local value=c("toclose 3; pushvalue 2; pushint 7; pcallk 1 1 4; error",
                coroutine.yield, setmetatable({}, {__close=function() closed=closed+1 end}),
                "getglobal status; getglobal ctx; return 3")
            assert(value==7 and closed==0)
            collectgarbage()
            local n,status,ctx=c(42)
            assert(n==42 and status=="YIELD" and ctx==4 and closed==1)
            local f=coroutine.wrap(T.testC)
            local e,status=f("pushint 77; pcallk 1 1 2; error","getglobal status; return 2",error)
            assert(e==77 and status=="ERRRUN")
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn chained_continuations_use_upvalues_and_suspend_exactly_once() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_test_api()?;
        vm.run(
            br#"
            local f=T.makeCfunc("pushint 8; yieldk 1 U2; error","pushvalue U3; return 2",99)
            local wrapped=coroutine.wrap(T.testC)
            assert(wrapped("callk 0 2 2; error","pushint 5; return 3",f)==8)
            local a,b,c=wrapped(42)
            assert(a==42 and b==99 and c==5)
            local direct=coroutine.wrap(T.testC)
            local n=direct("callk 0 1 2; pushint 6; return 1","error",function() return 4 end)
            assert(n==6)
        "#,
        )?;
        Ok(())
    }
}
