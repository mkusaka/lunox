//! VM-buffered standard output. No direct host descriptors are exposed.
use super::{Lua, Result, Value, Values, bytes, gc, meta::NativeCallbackSlots, render};

pub(super) fn output_fits(limit: Option<usize>, written: usize, count: usize) -> bool {
    limit.is_none_or(|max| count <= max.saturating_sub(written))
}

// In the direct path the output is empty before the call. Buffered print
// checks the text first, then the newline, rolling back on either error.
#[cfg(kani)]
#[kani::proof]
fn direct_print_checks_the_same_budget_as_two_buffered_appends() {
    let limit = kani::any::<bool>().then_some(kani::any::<usize>());
    let text = kani::any::<usize>();
    kani::assume(text < usize::MAX);
    let direct = output_fits(limit, 0, text + 1);
    let buffered = output_fits(limit, 0, text) && output_fits(limit, text, 1);
    assert_eq!(direct, buffered);
    assert_eq!(direct, limit.is_none_or(|max| text < max));
}

// A primitive field includes its separator (the final one is a newline).
// Prove the append and budget step for any prefix of a short line.
#[cfg(kani)]
#[kani::proof]
fn direct_print_field_preserves_capacity_and_budget() {
    let limit = kani::any::<bool>().then_some(kani::any::<usize>());
    let used = kani::any::<usize>();
    let size = kani::any::<usize>();
    kani::assume(used <= 64);
    if size < 64 - used {
        let end = used + size;
        assert!(end < 64 && end >= used);
        let buffered = output_fits(limit, 0, used)
            && output_fits(limit, used, size)
            && output_fits(limit, end, 1);
        assert_eq!(output_fits(limit, 0, end + 1), buffered);
    } else {
        assert!(used as u128 + size as u128 >= 64);
    }
}

// One base-ten quotient and the corresponding ASCII digit.
fn decimal_step(magnitude: u64) -> (u64, u8) {
    (magnitude / 10, b'0' + (magnitude % 10) as u8)
}

// A signed 64-bit number needs at most 19 digits and one sign. Work
// with the unsigned magnitude so the most negative value is representable.
fn integer_text(n: i64, buffer: &mut [u8; 20]) -> &[u8] {
    let mut magnitude = n.unsigned_abs();
    let mut i = buffer.len();
    loop {
        i -= 1;
        (magnitude, buffer[i]) = decimal_step(magnitude);
        if magnitude == 0 {
            break;
        }
    }
    if n < 0 {
        i -= 1;
        buffer[i] = b'-';
    }
    &buffer[i..]
}

fn primitive_text<'a>(value: &'a Value, digits: &'a mut [u8; 20]) -> Option<&'a [u8]> {
    match value {
        Value::Nil => Some(b"nil"),
        Value::Bool(true) => Some(b"true"),
        Value::Bool(false) => Some(b"false"),
        Value::Int(n) => Some(integer_text(*n, digits)),
        Value::Bytes(s) => Some(s.as_slice()),
        _ => None,
    }
}

const IO_LIBRARY: &super::Library = super::library(super::Builtin::Io.id()).unwrap();

impl Lua {
    /// Route io.stderr writes and flushes to an explicit host sink.
    /// Without this opt-in, stdout and stderr share the buffered output.
    /// The output buffer limit does not apply to an external sink.
    pub fn set_stderr(&mut self, stream: impl std::io::Write + 'static) {
        self.stderr = Some(Box::new(stream));
    }

    #[inline]
    pub(super) const fn open_io(factories: &mut super::TableFactories) {
        use super::Builtin;
        let module = Builtin::Io.id();
        Self::create_file_metatable(factories);
        factories[module] = || {
            let mut table = super::Table::new();
            table.reserve_fields(IO_LIBRARY.hint);
            table.install_field(b"stderr", Value::Userdata(Builtin::Stderr.id()));
            table.install_field(b"stdout", Value::Userdata(Builtin::Stdout.id()));
            table.install_natives(IO_LIBRARY.name.len() + 1, IO_LIBRARY.fields);
            table
        };
    }

    fn plain_text<'a>(&self, value: &'a Value, digits: &'a mut [u8; 20]) -> Option<&'a [u8]> {
        // A host can supply display text and observe string allocations.
        #[cfg(feature = "c-host")]
        if self.peer.is_some() {
            return None;
        }
        let text = primitive_text(value, digits)?;
        self.metamethod(value, "__tostring")
            .is_none()
            .then_some(text)
    }

    pub(super) fn print_values(
        &mut self,
        mut args: Values,
        caller: Option<gc::Mark>,
    ) -> Result<Values> {
        let mut slots = NativeCallbackSlots::new(caller);
        let outcome = self.print_arguments(&mut args, &mut slots);
        slots.finish(self);
        outcome
    }

    fn print_arguments(
        &mut self,
        args: &mut [Value],
        slots: &mut NativeCallbackSlots,
    ) -> Result<Values> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() && self.host_print(args, slots)? {
            return Ok(vec![]);
        }
        if self.print_direct(args)? {
            return Ok(vec![]);
        }
        let mark = self.output.len();
        for i in 0..args.len() {
            let a = &args[i];
            let mut digits = [0; 20];
            let converted;
            let text = if let Some(text) = self.plain_text(a, &mut digits) {
                text
            } else {
                let Value::Bytes(bytes) = slots.convert(self, a.clone(), args)? else {
                    unreachable!("tostring produces a string");
                };
                converted = bytes;
                &converted
            };
            if i > 0 {
                self.append_marked(mark, b"\t")?;
            }
            self.append_marked(mark, text)?;
        }
        self.append_marked(mark, b"\n")?;
        if let Some(sink) = &mut self.print_sink {
            let result = sink.write_all(&self.output).and_then(|()| sink.flush());
            self.output.clear();
            result.map_err(|e| e.to_string())?;
        }
        Ok(vec![])
    }

    // Build a short primitive line without growing the VM output vector.
    // Nothing is committed until all fields fit and none needs guest code.
    fn print_direct(&mut self, args: &[Value]) -> Result<bool> {
        if self.print_sink.is_none() || !self.output.is_empty() {
            return Ok(false);
        }
        let mut buffer = [0; 64];
        let mut used = 0;
        let mut digits = [0; 20];
        for arg in args {
            let Some(text) = self.plain_text(arg, &mut digits) else {
                return Ok(false);
            };
            if text.len() >= buffer.len() - used {
                return Ok(false);
            }
            let end = used + text.len();
            buffer[used..end].copy_from_slice(text);
            buffer[end] = b'\t';
            used = end + 1;
        }
        // Replace the final tab, or emit a bare newline for print().
        let end = used.saturating_sub(1);
        buffer[end] = b'\n';
        let line = &buffer[..=end];
        if !output_fits(self.output_limit, 0, line.len()) {
            return Err("output limit exceeded".into());
        }
        let Some(sink) = &mut self.print_sink else {
            return Ok(false);
        };
        sink.write_all(line)
            .and_then(|()| sink.flush())
            .map_err(|e| e.to_string())?;
        Ok(true)
    }

    pub(super) fn io_library(&mut self, name: &str, args: &[Value]) -> Result<Values> {
        let stdout = Value::Userdata(self.stdout_id);
        if name == "io.output" {
            return Ok(vec![self.default_stream(true, args.first())?]);
        }
        let output = self.readers.output;
        #[cfg(feature = "c-host")]
        let output =
            if !self.readers.host_streams.is_empty() && matches!(name, "io.write" | "io.flush") {
                match self.default_stream(true, None)? {
                    Value::Userdata(id) => Some(id),
                    _ => return Err(self.caller_location("default output file is closed".into())),
                }
            } else {
                output
            };
        if matches!(name, "io.write" | "io.flush")
            && let Some(id) = output
        {
            let file = Value::Userdata(id);
            if self.readers.file_type(&file) == Some("closed file") {
                return Err(self.caller_location("default output file is closed".into()));
            }
            let mut call = vec![file];
            call.extend_from_slice(args);
            return self.read_io_inner(
                if name == "io.write" {
                    "reader.write"
                } else {
                    "reader.flush"
                },
                &call,
                super::reader::FileCall::Default,
            );
        }
        let mut destination = stdout.clone();
        let mut role = 1;
        let args = if name.starts_with("io.file.") {
            let Some(Value::Userdata(id)) = args.first() else {
                return Err("file expected".into());
            };
            #[cfg(feature = "c-host")]
            let id = self.readers.host_streams.get(id).unwrap_or(id);
            if self.readers.stderr_id == Some(*id) {
                role = 2;
            } else if self.readers.stdin_id == Some(*id) {
                role = 0;
            } else if *id != self.stdout_id {
                return Err("file expected".into());
            }
            destination = args[0].clone();
            &args[1..]
        } else {
            args
        };
        let result = match name {
            "io.type" => match args.first() {
                Some(value) if !self.has_file_metatable(value) => Value::Nil,
                Some(value) if *value == stdout => bytes("file"),
                Some(value) => self.readers.file_type(value).map_or(Value::Nil, bytes),
                None => {
                    return Err(self.caller_location(self.argument_error(
                        "type",
                        1,
                        "value expected",
                    )));
                }
            },
            "io.flush" | "io.file.flush" => {
                #[cfg(feature = "c-host")]
                if !self.readers.host_streams.is_empty()
                    && let Err(err) = self.host_write_stream(role, true, &[], &mut 0)
                {
                    return Ok(super::reader::io_failure(err));
                }
                if role == 2
                    && let Some(stream) = self.stderr.as_mut()
                    && let Err(err) = stream.flush()
                {
                    return Ok(super::reader::io_failure(err));
                }
                Value::Bool(true)
            }
            "io.write" | "io.file.write" => {
                let mark = self.output.len();
                #[cfg(feature = "c-host")]
                let mut count = 0;
                for (index, arg) in args.iter().enumerate() {
                    let mut digits = [0; 20];
                    let number;
                    let data = match arg {
                        Value::Bytes(s) => s.as_slice(),
                        Value::Int(n) => integer_text(*n, &mut digits),
                        Value::Float(_) => {
                            number = render(arg);
                            number.as_slice()
                        }
                        _ => return Err(self.bad_argument(name, index + 1, "string", arg)),
                    };
                    #[cfg(feature = "c-host")]
                    if !self.readers.host_streams.is_empty() {
                        if let Err(err) = self.host_write_stream(role, false, data, &mut count) {
                            let mut result = super::reader::io_failure(err);
                            result.push(Value::Int(count));
                            return Ok(result);
                        }
                        continue;
                    }
                    if role == 2
                        && let Some(stream) = self.stderr.as_mut()
                    {
                        if let Err(err) = stream.write_all(data) {
                            return Ok(super::reader::io_failure(err));
                        }
                    } else {
                        self.append_marked(mark, data)?;
                    }
                }
                destination
            }
            _ => return Err("unsupported I/O operation".into()),
        };
        Ok(vec![result])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone, Default)]
    struct Sink(std::rc::Rc<std::cell::RefCell<Vec<u8>>>);

    impl std::io::Write for Sink {
        fn write(&mut self, data: &[u8]) -> std::io::Result<usize> {
            self.0.borrow_mut().extend_from_slice(data);
            Ok(data.len())
        }

        fn flush(&mut self) -> std::io::Result<()> {
            self.0.borrow_mut().push(b'|');
            Ok(())
        }
    }

    #[test]
    fn print_observes_metatable_changes_from_a_self_removing_hook() -> Result<()> {
        let mut vm = Lua::new();
        let sink = Sink::default();
        vm.set_print_sink(sink.clone());
        vm.run(
            br#"
            local function f()
                local hits = 0
                debug.sethook(function(event)
                    if event == "call" and debug.getinfo(2,"f").func == print then
                        hits = hits + 1
                        debug.sethook()
                        debug.setmetatable(0, {__tostring=function(x)
                            io.write("before:")
                            return x == 9 and "nine" or "other"
                        end})
                    end
                end, "c")
                print(9)
                debug.setmetatable(0,nil)
                assert(hits==1)
                print(42)
            end
            f()
            assert(load(string.dump(f)))()
        "#,
        )?;
        assert_eq!(&*sink.0.borrow(), b"before:nine\n|42\n|before:nine\n|42\n|");
        Ok(())
    }

    #[test]
    fn integer_output_matches_decimal_across_width_changes() {
        let mut digits = [0; 20];
        let mut check = |n: i64| {
            assert_eq!(integer_text(n, &mut digits), n.to_string().as_bytes());
        };
        check(i64::MIN);
        check(i64::MAX);
        for power in 0..=18 {
            let x = 10_i64.pow(power);
            for n in [x - 1, x, x + 1] {
                check(n);
                check(-n);
            }
        }
        for n in i16::MIN..=i16::MAX {
            check(i64::from(n));
        }
    }

    #[test]
    fn output_rechecks_metatables_before_each_argument() -> Result<()> {
        let code = br#"
            local one = setmetatable({}, {__tostring=function()
                debug.setmetatable(0, {__tostring=function() return "changed" end})
                return "first"
            end})
            print(one, 77)
            debug.setmetatable(0,nil)
            print(math.mininteger, 0, math.maxinteger)
            io.write(math.mininteger, "/", 0, "/", math.maxinteger, "\n")
        "#;
        for compiled in [false, true] {
            let mut vm = Lua::new();
            if compiled {
                let proto = crate::codegen::compile_chunk(code, b"=numbers")?;
                vm.run_bytecode(&crate::chunk::dump(&proto, false)?)?;
            } else {
                vm.run(code)?;
            }
            assert_eq!(
                vm.take_output(),
                b"first\tchanged\n-9223372036854775808\t0\t9223372036854775807\n\
                  -9223372036854775808/0/9223372036854775807\n"
            );
        }
        Ok(())
    }

    #[test]
    fn direct_print_preserves_bytes_order_and_budgets() -> Result<()> {
        let mut vm = Lua::new();
        let sink = Sink::default();
        vm.set_print_sink(sink.clone());
        vm.set_output_limit(Some(3));
        vm.run(br#"print(12) assert(not pcall(print,123)) io.write("a") print(0)"#)?;
        assert_eq!(&*sink.0.borrow(), b"12\n|a0\n|");
        assert!(vm.take_output().is_empty());
        vm.set_output_limit(None);
        for value in [
            Value::Nil,
            Value::Bool(true),
            Value::Bool(false),
            Value::Int(i64::MIN),
            Value::Int(i64::MAX),
            Value::Int(0),
            Value::bytes(vec![0; 63]),
            Value::bytes(vec![255; 64]),
            Value::bytes(vec![0, 1, 255]),
            Value::Float(-0.0),
        ] {
            sink.0.borrow_mut().clear();
            vm.call(Value::Native("print"), vec![value.clone()])?;
            let mut expected = render(&value);
            expected.extend_from_slice(b"\n|");
            assert_eq!(*sink.0.borrow(), expected);
        }
        Ok(())
    }

    #[test]
    fn short_primitive_lines_use_no_vm_output_storage() -> Result<()> {
        let sink = Sink::default();
        let mut vm = Lua::new();
        vm.set_print_sink(sink.clone());
        vm.run(br#"print() print(1, false, nil, "x\0y", "")"#)?;
        assert_eq!(&*sink.0.borrow(), b"\n|1\tfalse\tnil\tx\0y\t\n|");
        for n in [1, 2, 63, 64, 65] {
            sink.0.borrow_mut().clear();
            let args = vec![bytes(""); n];
            vm.set_output_limit(Some(n - 1));
            assert!(vm.print_values(args.clone(), None).is_err());
            assert!(sink.0.borrow().is_empty());
            vm.set_output_limit(Some(n));
            vm.print_values(args, None)?;
            let mut expected = vec![b'\t'; n - 1];
            expected.extend_from_slice(b"\n|");
            assert_eq!(*sink.0.borrow(), expected);
            if n <= 64 {
                assert_eq!(vm.output.capacity(), 0);
            }
        }
        Ok(())
    }

    #[test]
    fn buffered_retry_preserves_guest_conversion_order() -> Result<()> {
        let sink = Sink::default();
        let mut vm = Lua::new();
        vm.set_print_sink(sink.clone());
        vm.run(
            br#"
            local object = setmetatable({}, {__tostring = function()
                debug.setmetatable(0, {__tostring = function() return "changed" end})
                return "middle"
            end})
            print(7, object, 7)
            debug.setmetatable(0, nil)
        "#,
        )?;
        assert_eq!(&*sink.0.borrow(), b"7\tmiddle\tchanged\n|");
        Ok(())
    }

    #[test]
    fn output_aliases_use_original_functions_and_flush_in_order() -> Result<()> {
        let code = br#"
            local send, write = print, io.write
            print = function(s) write("alias=", s) end
            io.write = false
            print("text")
            send(7, true)
            send()
        "#;
        for compiled in [false, true] {
            let mut vm = Lua::new();
            let sink = Sink::default();
            vm.set_print_sink(sink.clone());
            if compiled {
                let proto = crate::codegen::compile_chunk(code, b"=output")?;
                vm.run_bytecode(&crate::chunk::dump(&proto, false)?)?;
            } else {
                vm.run(code)?;
            }
            assert_eq!(&*sink.0.borrow(), b"alias=text7\ttrue\n|\n|");
            assert!(vm.take_output().is_empty());
        }
        Ok(())
    }

    #[test]
    fn numeric_tostring_results_are_convertible_by_lua_auxlib() -> Result<()> {
        let code = br#"
            local t = setmetatable({}, {__tostring=function() return 42 end})
            assert(tostring(t) == "42" and string.format("%s", t) == "42")
            print(t)
            getmetatable(t).__tostring = function() return 1.25 end
            print(string.format("%s", t), t)
            getmetatable(t).__tostring = function() return false end
            assert(not pcall(tostring, t))
            assert(not pcall(string.format, "%s", t))
            assert(not pcall(print, t))
        "#;
        for compiled in [false, true] {
            let mut vm = Lua::new();
            if compiled {
                let proto = crate::codegen::compile_chunk(code, b"=numeric")?;
                vm.run_bytecode(&crate::chunk::dump(&proto, true)?)?;
            } else {
                vm.run(code)?;
            }
            assert_eq!(vm.take_output(), b"42\n1.25\t1.25\n");
        }
        Ok(())
    }

    #[test]
    fn stdout_capture_preserves_bytes_and_order() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            assert(type(io.stdout) == 'userdata' and not pcall(rawlen,io.stdout))
            assert(not pcall(rawset,io.stdout,'write',false))
            assert(io.output() == io.stdout and io.type(io.stdout) == 'file')
            assert(io.write('a',0):write('\0') == io.stdout)
            print('x')
            assert(io.stdout:flush() and io.flush())
            assert(not pcall(io.write, 'b', false))
        "#,
        )?;
        assert_eq!(vm.take_output(), b"a0\0x\nb");
        Ok(())
    }
}
