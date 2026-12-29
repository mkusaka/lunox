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
        self.debug_library(
            "debug.sethook",
            &[function, Value::bytes(letters), Int(count)],
        )?;
        Ok(())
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
                        self.set(table, Key::Int(1), Int(0));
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
                    self.set(table, Key::Int(1), next);
                    head
                };
                self.set(table, Key::Int(id), first.clone());
                Ok(vec![Int(id)])
            }
            "T.unref" => {
                let id = integer(first)?;
                if id >= 0 {
                    let head = self.get(table, Int(1));
                    if !matches!(head, Int(n) if n >= 0) {
                        return Err("invalid reference list".into());
                    }
                    self.set(table, Key::Int(id), head);
                    self.set(table, Key::Int(1), Int(id));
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
}
