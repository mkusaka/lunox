use lunox::{CommandStatus, Lua, WritePipe};
use std::{
    cell::RefCell,
    io::{self, Write},
    rc::Rc,
};

#[derive(Default)]
struct Events {
    writes: Vec<u8>,
    flushes: usize,
    closes: usize,
    drops: usize,
    opens: usize,
    nonblocking: bool,
}

struct Pipe(Rc<RefCell<Events>>);

impl Drop for Pipe {
    fn drop(&mut self) {
        self.0.borrow_mut().drops += 1;
    }
}

impl Write for Pipe {
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        let mut events = self.0.borrow_mut();
        let n = data
            .len()
            .min(2)
            .min(7usize.saturating_sub(events.writes.len()));
        if n == 0 {
            return Err(io::Error::from_raw_os_error(11));
        }
        events.writes.extend_from_slice(&data[..n]);
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.0.borrow_mut().flushes += 1;
        Ok(())
    }
}

impl WritePipe for Pipe {
    fn set_nonblocking(&mut self) -> io::Result<()> {
        self.0.borrow_mut().nonblocking = true;
        Ok(())
    }
    fn close(self: Box<Self>) -> io::Result<CommandStatus> {
        self.0.borrow_mut().closes += 1;
        Ok(CommandStatus::Exit(3))
    }
}

fn open(vm: &mut Lua) -> Rc<RefCell<Events>> {
    let state = Rc::new(RefCell::new(Events::default()));
    let inner = state.clone();
    vm.set_write_pipe_handler(move |key| {
        if key != b"sink" {
            return Err("denied".into());
        }
        inner.borrow_mut().opens += 1;
        Ok(Box::new(Pipe(inner.clone())))
    });
    state
}

#[test]
fn writes_count_only_current_call_and_report_child_status() -> Result<(), String> {
    let mut vm = Lua::new();
    vm.run(b"assert(io.popen==nil and T==nil)")?;
    let state = open(&mut vm);
    vm.install_pipe_nonblocking("enable");
    vm.run(
        br#"
        assert(T==nil and not pcall(enable,io.stdout))
        assert(not pcall(io.popen, "sink", "rw"))
        assert(not io.popen("unknown", "w"))
        local f=assert(io.popen("sink","w"))
        assert(not f:seek() and not f:read("a"))
        assert(f:setvbuf("no"))
        enable(f)
        assert(f:write("a") == f)
        assert(f:flush())
        local ok, msg, code, count=f:write("bc", 34, "efgh")
        assert(ok==nil and type(msg)=="string" and code==11 and count==6)
        local _,_,_,none=f:write("x")
        assert(none==0)
        local ok,what,status=f:close()
        assert(not ok and what=="exit" and status==3)
        assert(not pcall(f.close,f) and not pcall(enable,f))
    "#,
    )?;
    let state = state.borrow();
    assert_eq!(state.writes, b"abc34ef");
    assert!(state.nonblocking);
    assert_eq!(
        (state.opens, state.flushes, state.closes, state.drops),
        (1, 2, 1, 1)
    );
    Ok(())
}

#[test]
fn gc_replacement_and_teardown_release_without_submitting() -> Result<(), String> {
    let mut vm = Lua::new();
    let state = open(&mut vm);
    vm.set_io_limits(Some(1), None);
    vm.run(
        br#"
        do local f <close> = assert(io.popen("sink","w")) end
        do local f=assert(io.popen("sink","w")) end
        collectgarbage()
        f=assert(io.popen("sink","w"))
        assert(not pcall(io.popen,"sink","w"))
    "#,
    )?;
    assert_eq!(state.borrow().opens, 3);
    assert_eq!(state.borrow().drops, 2);
    let next = open(&mut vm);
    vm.run(b"assert(io.type(f)=='closed file'); g=assert(io.popen('sink','w'))")?;
    drop(vm);
    assert_eq!(state.borrow().closes, 1);
    assert_eq!(state.borrow().drops, 3);
    assert_eq!(next.borrow().closes, 0);
    assert_eq!(next.borrow().drops, 1);
    Ok(())
}
