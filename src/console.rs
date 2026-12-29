//! A caller-provided terminal for Lua's debug.debug(). The VM never
//! opens a terminal or reads the host environment on its own.
use super::{Lua, Result, Value, Values, at, bytes};
use std::io::{BufRead, Read, Write};

pub(super) struct Console {
    input: Box<dyn BufRead>,
    output: Box<dyn Write>,
}

impl Lua {
    /// Allow debug.debug() to evaluate text from a trusted console.
    /// Each command shares globals with the suspended caller.
    pub fn set_debug_console(
        &mut self,
        input: impl BufRead + 'static,
        output: impl Write + 'static,
    ) {
        self.console = Some(Console {
            input: Box::new(input),
            output: Box::new(output),
        });
    }

    pub(super) fn debug_console(&mut self) -> Result<Values> {
        let mut buf = Vec::new();
        loop {
            self.tick()?;
            let console = self.console.as_mut().ok_or("debug console disabled")?;
            console
                .output
                .write_all(b"lua_debug> ")
                .and_then(|()| console.output.flush())
                .map_err(|e| e.to_string())?;
            buf.clear();
            let count = console
                .input
                .by_ref()
                .take(249)
                .read_until(b'\n', &mut buf)
                .map_err(|e| e.to_string())?;
            if count == 0 || buf == b"cont\n" {
                return Ok(vec![]);
            }
            let mark = self.roots.mark();
            let loaded = self.load_value(&[
                Value::bytes(buf.clone()),
                bytes("=(debug command)"),
                bytes("t"),
            ])?;
            let message = match at(&loaded, 0) {
                Value::Nil => Some(at(&loaded, 1)),
                f => self
                    .call(f, vec![])
                    .err()
                    .map(|e| self.pending_error.take().unwrap_or_else(|| bytes(&e))),
            };
            self.roots.restore(mark);
            if let Some(error) = message {
                let console = self.console.as_mut().ok_or("debug console disabled")?;
                console
                    .output
                    .write_all(&crate::ops::render(&error))
                    .and_then(|()| console.output.write_all(b"\n"))
                    .map_err(|e| e.to_string())?;
            }
        }
    }
}

#[test]
fn commands_share_globals_recover_and_resume() -> Result<()> {
    let mut vm = Lua::new();
    vm.run(b"assert(not pcall(debug.debug))")?;
    vm.set_debug_console(
        std::io::Cursor::new(b"no +\nerror('intentional')\nx=x+1\ncont\nx=-1\n"),
        Vec::new(),
    );
    vm.run(b"x=41; debug.debug(); assert(x==42); debug.debug(); assert(x==-1)")?;
    Ok(())
}
