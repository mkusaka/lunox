//! Render snapshots of suspended threads and active calls. Decode line tables
//! only for frames that survive traceback truncation.
use super::{DebugState, Lua, Position, Result, Value, at, integer, render, short_source};

impl Lua {
    pub(super) fn traceback(&self, args: &[Value]) -> Result<Value> {
        let (debug, args, default) = match args {
            [Value::Thread(id), tail @ ..] if *id != self.threads.current => {
                (self.threads.saved_debug(*id), tail, 0)
            }
            [Value::Thread(_), tail @ ..] => (Some(&self.debug_state), tail, 1),
            _ => (Some(&self.debug_state), args, 1),
        };
        let message = at(args, 0);
        let mut text = match message {
            Value::Nil => Vec::new(),
            Value::Bytes(_) | Value::Int(_) | Value::Float(_) => {
                let mut s = render(&message);
                s.push(b'\n');
                s
            }
            _ => return Ok(message),
        };
        let level = match args.get(1) {
            None | Some(Value::Nil) => default,
            Some(v) => integer(v)?.max(0) as usize,
        };
        text.extend_from_slice(b"stack traceback:");
        let Some(debug) = debug else {
            return Ok(Value::bytes(text));
        };
        if let Some(failed) = &debug.failed {
            for (line, description) in failed {
                text.extend_from_slice(format!("\n\t?:{line}: {description}").as_bytes());
            }
        }
        let count = debug.stack.len().saturating_sub(level);
        for n in 0..count {
            if count > 21 && n >= 10 && n < count - 11 {
                if n == 10 {
                    text.extend_from_slice(
                        format!("\n\t...\t(skipping {} levels)", count - 21).as_bytes(),
                    );
                }
                continue;
            }
            text.extend_from_slice(b"\n\t");
            self.describe_frame(debug, count - 1 - n, &mut text);
        }
        Ok(Value::bytes(text))
    }

    fn describe_frame(&self, debug: &DebugState, index: usize, out: &mut Vec<u8>) {
        let caller = &debug.stack[index];
        let position = &debug.positions[index];
        let name = debug.names[index]
            .as_ref()
            .map(|(s, k)| (s.as_bytes(), *k))
            .or_else(|| {
                let Position::Byte(parent, pc) = debug.positions.get(index.checked_sub(1)?)? else {
                    return None;
                };
                super::super::symbols::call_site(&parent.proto, *pc)
            });
        let (source, first) = match position {
            Position::Byte(f, _) => (f.proto.source.as_deref(), f.proto.line_defined),
            _ => match caller {
                Value::Function(id) => {
                    let Some(Some(f)) = self.functions.get(*id) else {
                        out.extend_from_slice(b"[C]: in ?");
                        return;
                    };
                    (f.lines.source.as_deref().map(Vec::as_slice), f.lines.first)
                }
                Value::Nil => (debug.root_source.as_deref().map(Vec::as_slice), 0),
                Value::Native(native) => {
                    let label = native.rsplit('.').next().unwrap_or(native);
                    out.extend_from_slice(format!("[C]: in function '{label}'").as_bytes());
                    return;
                }
                _ => {
                    out.extend_from_slice(b"[C]: in ?");
                    return;
                }
            },
        };
        let source = short_source(source.unwrap_or(b"=?"));
        out.extend_from_slice(&source);
        let line = position.line();
        if line > 0 {
            out.extend_from_slice(format!(":{line}").as_bytes());
        }
        if let Some((name, kind)) = name {
            out.extend_from_slice(format!(": in {kind} '").as_bytes());
            out.extend_from_slice(name);
            out.push(b'\'');
        } else if first == 0 {
            out.extend_from_slice(b": in main chunk");
        } else {
            out.extend_from_slice(b": in function <");
            out.extend_from_slice(&source);
            out.extend_from_slice(format!(":{first}>").as_bytes());
        }
    }
}

#[test]
fn inspect_suspended_and_failed_coroutines() -> Result<()> {
    Lua::new().run(
        br#"
        local function worker(x)
            local a=1
            coroutine.yield(debug.getinfo(1,'l').currentline)
            assert(a==2 and x==10)
            error(1)
        end
        local thread=coroutine.create(worker)
        local ok,line=coroutine.resume(thread,10)
        assert(ok)
        local info=debug.getinfo(thread,1,'lf')
        assert(info.func==worker and info.currentline==line)
        assert(debug.traceback(thread):match("'yield'"))
        assert(not debug.traceback(thread,nil,1):match("'yield'"))
        assert(debug.setlocal(thread,1,2,2)=='a')
        assert(not coroutine.resume(thread))
        assert(debug.traceback(thread):match("'error'"))
        assert(not coroutine.close(thread))
        assert(debug.traceback(thread)=='stack traceback:')
    "#,
    )?;
    Ok(())
}
