//! Snapshots from an explicit FileLoader. Writes require a separate callback.
//! Lua handles are opaque userdata. The bytes and cursor stay private to this VM.
use super::{Key, Lua, Rc, RefCell, Result, Value, Values, bytes, render};
use std::ops::ControlFlow;

pub(super) type LoadPiece = ControlFlow<Values, Option<Rc<Vec<u8>>>>;
use crate::stdlib::{integer, numeric};
use crate::writer::{FileChange, MAX_SIZE, Writer, failure};
use std::cell::Cell;
use std::collections::HashMap;

/// A virtual command operation requested by the guest. Command bytes are
/// untrusted. Hosts should match allowed commands explicitly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CommandRequest<'a> {
    Execute(&'a [u8]),
    Read(&'a [u8]),
    Write { command: &'a [u8], input: &'a [u8] },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CommandStatus {
    Exit(i32),
    Signal(i32),
}

impl CommandStatus {
    fn values(self) -> Values {
        let (kind, code) = match self {
            Self::Exit(n) => ("exit", n),
            Self::Signal(n) => ("signal", n),
        };
        vec![
            if self == Self::Exit(0) {
                Value::Bool(true)
            } else {
                Value::Nil
            },
            bytes(kind),
            Value::Int(code.into()),
        ]
    }
}

type Commands = Box<dyn Fn(CommandRequest<'_>) -> Result<(CommandStatus, Vec<u8>)>>;

/// A host-owned unbuffered output pipe. Lua writes reach the host immediately.
/// Explicit and lexical close flush and consume the pipe. GC, VM teardown and
/// handler replacement only drop it. Implement Drop to release resources on
/// those paths, without starting new work or waiting indefinitely.
pub trait WritePipe: std::io::Write {
    fn set_nonblocking(&mut self) -> std::io::Result<()> {
        Err(std::io::ErrorKind::Unsupported.into())
    }

    fn close(self: Box<Self>) -> std::io::Result<CommandStatus>;
}

type OpenPipe = Box<dyn Fn(&[u8]) -> Result<Box<dyn WritePipe>>>;

pub(super) fn io_failure(error: std::io::Error) -> Values {
    if error.raw_os_error() == Some(0) {
        return failure("(no extra info)", 0);
    }
    let text = error.to_string();
    let Some(code) = error.raw_os_error() else {
        return failure(&text, 5);
    };
    // Lua returns strerror and the errno separately. Keep custom errors intact.
    let suffix = format!(" (os error {code})");
    failure(text.strip_suffix(&suffix).unwrap_or(&text), i64::from(code))
}

fn write_live(pipe: &mut dyn WritePipe, id: usize, args: &[Value]) -> Result<Values> {
    use std::io::{Error, ErrorKind};
    let mut count = 0i64;
    for arg in args {
        let number;
        let mut part = match arg {
            Value::Bytes(bytes) => bytes.as_slice(),
            Value::Int(_) | Value::Float(_) => {
                number = render(arg);
                number.as_slice()
            }
            _ => return Err("string expected".into()),
        };
        while !part.is_empty() {
            let error = match pipe.write(part) {
                Ok(0) => Error::from(ErrorKind::WriteZero),
                Ok(n) if n <= part.len() => {
                    count = count.saturating_add(n as i64);
                    part = &part[n..];
                    continue;
                }
                Ok(_) => Error::from(ErrorKind::InvalidData),
                Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                Err(e) => e,
            };
            let mut values = io_failure(error);
            values.push(Value::Int(count));
            return Ok(values);
        }
    }
    Ok(vec![Value::Userdata(id)])
}

// A FILE callback sees the C library function's argument layout. The
// registry lookup appends the default file, a method receives self first,
// and a lines iterator keeps its control argument and closure cells.
pub(super) enum FileCall {
    Method,
    Default,
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    Cookie,
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    Lines(Value, Vec<super::Slot>),
}

#[cfg(all(feature = "c-host", target_os = "linux"))]
fn callback_values(
    file: &Value,
    fields: &[Value],
    control: Option<&Value>,
    default: bool,
    write: bool,
) -> Values {
    let mut frame = Vec::with_capacity(fields.len() + if write && !default { 2 } else { 1 });
    if !default {
        frame.push(control.unwrap_or(file).clone());
    }
    frame.extend_from_slice(fields);
    if default || write {
        frame.push(file.clone());
    }
    frame
}

impl FileCall {
    fn first_field(&self) -> usize {
        if matches!(self, Self::Default) { 1 } else { 2 }
    }

    fn is_cookie(&self) -> bool {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        {
            matches!(self, Self::Cookie)
        }
        #[cfg(not(all(feature = "c-host", target_os = "linux")))]
        {
            false
        }
    }

    #[cfg(all(feature = "c-host", target_os = "linux"))]
    fn callback_stack(
        &self,
        registry: usize,
        args: &[Value],
        write: bool,
    ) -> Result<super::test_stack::ApiStack> {
        let (file, fields) = args.split_first().ok_or("missing file receiver")?;
        let control = match self {
            Self::Lines(control, _) => Some(control),
            _ => None,
        };
        let values = callback_values(file, fields, control, matches!(self, Self::Default), write);
        let mut stack = super::test_stack::ApiStack::new(&[], values)?;
        stack.registry = Value::Table(registry);
        if let Self::Lines(_, slots) = self {
            stack.upvalues.clone_from(slots);
        }
        Ok(stack)
    }
}

enum Pipe {
    Live(Box<dyn WritePipe>),
    Read(CommandStatus),
    Write(Vec<u8>),
}

type Handle = Rc<RefCell<Option<Cursor>>>;

#[cfg(feature = "c-host")]
type WorkspaceLookup = Box<dyn Fn(&[u8]) -> Option<Rc<crate::writer::WorkspaceFile>>>;

// The reservation follows a cursor, including iterators that outlive its
// userdata. Releasing the last handle automatically returns the quota.
#[derive(Default)]
struct Usage {
    handles: Cell<usize>,
    bytes: Cell<usize>,
    handle_limit: Cell<Option<usize>>,
    byte_limit: Rc<Cell<Option<usize>>>,
}

impl Usage {
    fn permits(&self, old: usize, new: usize) -> bool {
        new <= old
            || self
                .byte_limit
                .get()
                .is_none_or(|cap| new - old <= cap.saturating_sub(self.bytes.get()))
    }

    fn check_open(&self, bytes: usize) -> Result<()> {
        if self
            .handle_limit
            .get()
            .is_some_and(|cap| self.handles.get() >= cap)
        {
            return Err("open file limit exceeded".into());
        }
        if !self.permits(0, bytes) {
            return Err("file data limit exceeded".into());
        }
        Ok(())
    }
}

#[derive(Default)]
pub(super) struct Readers {
    pub(super) file_metatable: Option<usize>,
    // Public luaL_Stream handles refer to the existing VM channels.
    #[cfg(feature = "c-host")]
    pub(super) host_streams: HashMap<usize, usize>,
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) c_files: HashMap<usize, i64>,
    // Plain scripts need neither the shared cursor counters nor the
    // separately shared writer byte limit until quotas or files are used.
    usage: std::cell::OnceCell<Rc<Usage>>,
    handles: HashMap<usize, Handle>,
    stdin: Option<Handle>,
    pub(super) stdin_id: Option<usize>,
    pub(super) stderr_id: Option<usize>,
    input: Option<usize>,
    pub(super) output: Option<usize>,
    writer: Option<Writer>,
    #[cfg(feature = "c-host")]
    workspace_lookup: Option<WorkspaceLookup>,
    commands: Option<Commands>,
    open_pipe: Option<OpenPipe>,
    virtual_sinks: bool,
    environment: HashMap<Vec<u8>, Vec<u8>>,
    sequence: u64,
}

fn standard_stream(
    id: usize,
    stdout: usize,
    stdin: Option<usize>,
    stderr: Option<usize>,
) -> (bool, bool) {
    (stdin == Some(id), stdout == id || stderr == Some(id))
}

fn plain_stream(
    direction: (bool, bool),
    include_input: bool,
    expected: usize,
    actual: Option<usize>,
) -> bool {
    (direction.1 || include_input && direction.0) && actual == Some(expected)
}

// A standard reader.finish returns before any loader, pipe, cursor or
// warning path. The batch separately checks the canonical handler once.
#[cfg(kani)]
#[kani::proof]
fn plain_finalizer_receivers_match_the_native_stream_guard() {
    let id = kani::any::<usize>();
    let stdout = kani::any::<usize>();
    let stdin = kani::any::<bool>().then_some(kani::any::<usize>());
    let stderr = kani::any::<bool>().then_some(kani::any::<usize>());
    let expected = kani::any::<usize>();
    let actual = kani::any::<bool>().then_some(kani::any::<usize>());
    let input = kani::any::<bool>();
    let direction = standard_stream(id, stdout, stdin, stderr);
    let admitted = plain_stream(direction, input, expected, actual);
    let output = id == stdout || Some(id) == stderr;
    assert_eq!(
        admitted,
        (output || input && Some(id) == stdin) && actual == Some(expected)
    );
    if admitted {
        assert!(direction.0 || direction.1);
        assert_eq!(actual, Some(expected));
    }
}

impl Readers {
    fn usage(&self) -> &Rc<Usage> {
        self.usage.get_or_init(Rc::default)
    }

    pub(super) fn is_userdata(&self, id: usize) -> bool {
        self.stdin_id == Some(id) || self.stderr_id == Some(id) || self.handles.contains_key(&id)
    }

    pub(super) fn roots(&self) -> impl Iterator<Item = usize> {
        [
            self.file_metatable,
            self.stdin_id,
            self.stderr_id,
            self.input,
            self.output,
        ]
        .into_iter()
        .flatten()
    }

    pub(super) fn remove(&mut self, id: usize) {
        #[cfg(feature = "c-host")]
        self.host_streams.remove(&id);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        self.c_files.remove(&id);
        // The in-memory output stream may have been replaced by io.output
        // without an explicit close. Publish any pending bytes on collection.
        if let Some(handle) = self.handles.remove(&id)
            && self.virtual_sinks
            && let Some(cursor) = handle.borrow_mut().as_mut()
        {
            let _ = cursor.flush(self.writer.as_ref());
        }
        if self.stdin_id == Some(id) {
            self.stdin_id = None;
        }
    }

    // Querying an open/closed stream internally needs no guest string.
    // Absent userdata is distinct from a handle that has been closed.
    pub(super) fn file_type(&self, value: &Value) -> Option<&'static str> {
        let Value::Userdata(id) = value else {
            return None;
        };
        #[cfg(feature = "c-host")]
        if self.host_streams.contains_key(id) {
            return Some("file");
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if let Some(raw) = self.c_files.get(id) {
            return Some(if Lua::external_file_open(*raw).ok()? {
                "file"
            } else {
                "closed file"
            });
        }
        if self.stdin_id == Some(*id) || self.stderr_id == Some(*id) {
            return Some("file");
        }
        Some(if self.handles.get(id)?.borrow().is_some() {
            "file"
        } else {
            "closed file"
        })
    }
}

#[cfg(feature = "c-host")]
#[path = "host_input.rs"]
mod host_input;

enum Format {
    Count(usize),
    Line(bool),
    All,
    Number,
}

fn read_format(arg: &Value) -> Result<Format> {
    match arg {
        Value::Int(_) | Value::Float(_) => Ok(Format::Count(integer(arg)? as usize)),
        Value::Bytes(text) => match text.strip_prefix(b"*").unwrap_or(text).first() {
            Some(b'l') => Ok(Format::Line(false)),
            Some(b'L') => Ok(Format::Line(true)),
            Some(b'a') => Ok(Format::All),
            Some(b'n') => Ok(Format::Number),
            _ => Err("invalid format".into()),
        },
        _ => Err("string or integer expected".into()),
    }
}

// Reserved output streams exist only in the opt-in memory workspace.
#[derive(Clone, Copy, PartialEq)]
enum Sink {
    Discard,
    Full,
}

#[cfg(feature = "c-host")]
#[derive(Clone, Copy)]
enum Input {
    Standard(u8),
    #[cfg(target_os = "linux")]
    File(i64),
}

struct Cursor {
    #[cfg(feature = "c-host")]
    workspace: Option<Rc<crate::writer::WorkspaceFile>>,
    #[cfg(feature = "c-host")]
    observed: Cell<u64>,
    #[cfg(feature = "c-host")]
    host_input: Option<Input>,
    usage: Rc<Usage>,
    pipe: Option<Pipe>,
    sink: Option<Sink>,
    data: Vec<u8>,
    position: usize,
    readable: bool,
    writable: bool,
    append: bool,
    path: Option<Vec<u8>>,
    pending: usize,
    buffer_size: usize,
    line_buffered: bool,
}

impl Drop for Cursor {
    fn drop(&mut self) {
        self.usage.handles.set(self.usage.handles.get() - 1);
        self.usage
            .bytes
            .set(self.usage.bytes.get() - self.data.len());
    }
}

impl Cursor {
    fn handle(data: Vec<u8>, usage: &Rc<Usage>) -> Result<Handle> {
        usage.check_open(data.len())?;
        usage.handles.set(usage.handles.get() + 1);
        usage.bytes.set(usage.bytes.get() + data.len());
        Ok(Rc::new(RefCell::new(Some(Self {
            #[cfg(feature = "c-host")]
            host_input: None,
            #[cfg(feature = "c-host")]
            workspace: None,
            #[cfg(feature = "c-host")]
            observed: Cell::new(0),
            usage: usage.clone(),
            data,
            position: 0,
            sink: None,
            pipe: None,
            readable: true,
            writable: false,
            append: false,
            path: None,
            pending: 0,
            buffer_size: 0,
            line_buffered: false,
        }))))
    }

    fn replace_data(&mut self, data: Vec<u8>) {
        self.usage
            .bytes
            .set(self.usage.bytes.get() - self.data.len() + data.len());
        self.data = data;
    }

    fn commit(&self, writer: Option<&Writer>, data: &[u8]) -> Result<()> {
        #[cfg(feature = "c-host")]
        if let Some(entry) = &self.workspace {
            entry.replace(data, self.usage.byte_limit.get().unwrap_or(MAX_SIZE))?;
            self.observed.set(entry.version());
            return Ok(());
        }
        if let Some(name) = &self.path {
            let save = writer.ok_or("file writing disabled")?;
            save(FileChange::Write { name, data })?;
        }
        Ok(())
    }

    // Refresh only an entry changed by another handle. The counter
    // saturates, so wraparound cannot make a stale snapshot look current.
    #[cfg(feature = "c-host")]
    fn refresh_workspace(&mut self) -> Result<()> {
        let Some(entry) = &self.workspace else {
            return Ok(());
        };
        let version = entry.version();
        if self.observed.get() == version && version != u64::MAX {
            return Ok(());
        }
        let mut latest = entry.snapshot();
        let end = if self.pending == 0 {
            self.position
        } else {
            // Unflushed bytes are contiguous at the end of the last
            // write. An append must follow a sibling's published bytes.
            let start = self
                .position
                .checked_sub(self.pending)
                .ok_or("invalid pending write")?;
            let bytes = self
                .data
                .get(start..self.position)
                .ok_or("invalid pending write")?;
            let target = if self.append { latest.len() } else { start };
            let end =
                write_end(target, 0, bytes.len(), MAX_SIZE).ok_or("file data limit exceeded")?;
            latest.resize(latest.len().max(end), 0);
            latest[target..end].copy_from_slice(bytes);
            end
        };
        if !self.usage.permits(self.data.len(), latest.len()) {
            return Err("file data limit exceeded".into());
        }
        self.replace_data(latest);
        self.position = end;
        self.observed.set(version);
        Ok(())
    }

    fn flush(&mut self, writer: Option<&Writer>) -> Result<()> {
        if self.sink == Some(Sink::Full) && self.pending > 0 {
            self.pending = 0;
            return Err("no space left on device".into());
        }
        if self.pending > 0 {
            #[cfg(feature = "c-host")]
            self.refresh_workspace()?;
            self.commit(writer, &self.data)?;
            self.pending = 0;
        }
        Ok(())
    }

    // Validate only the format being consumed. A failed allocation, EOF
    // or an I/O error stops the read before later formats are examined.
    fn read_checked(
        &mut self,
        args: &[Value],
        host: Option<&mut Lua>,
        origin: &FileCall,
    ) -> Result<Values> {
        Self::read_fields(args, host, origin, |format, _vm, _capacity, _previous| {
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            let mut vm = _vm;
            self.read_one(format, |_used| {
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if let Some(vm) = vm.as_deref_mut() {
                    vm.host_read_chunk(_used, _capacity, &[])?;
                }
                Ok(())
            })
        })
    }

    fn read_fields(
        args: &[Value],
        host: Option<&mut Lua>,
        origin: &FileCall,
        mut read: impl FnMut(
            Format,
            Option<&mut Lua>,
            &mut usize,
            &[Value],
        ) -> Result<std::io::Result<Value>>,
    ) -> Result<Values> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let host = host.filter(|vm| vm.peer.is_some());
        let mut host = host;
        let mut values = Vec::new();
        for i in 0..args.len().max(1) {
            let format = match args.get(i) {
                None => Format::Line(false),
                Some(arg) => read_format(arg).map_err(|cause| {
                    let Some(vm) = host.as_deref() else {
                        return cause;
                    };
                    let index = origin.first_field() + i;
                    let name = "read";
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    let name = if matches!(origin, FileCall::Lines(..)) {
                        "?"
                    } else {
                        name
                    };
                    let detail = match arg {
                        Value::Bytes(_) | Value::Int(_) | Value::Float(_) => {
                            vm.argument_error(name, index, &cause)
                        }
                        _ => vm.base_type_error(name, index, "string", Some(arg)),
                    };
                    vm.caller_location(detail)
                })?,
            };
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            let boxed = if let (Some(vm), Format::Count(n)) = (host.as_deref_mut(), &format) {
                vm.host_read_box(*n)?
            } else {
                false
            };
            let mut capacity = 1024;
            let result =
                read(format, host.as_deref_mut(), &mut capacity, &values)?.map_err(io_failure);
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if let Some(vm) = host.as_deref_mut() {
                if boxed || capacity > 1024 {
                    vm.host_publish_read(result.as_ref().ok())?;
                }
                match &result {
                    Ok(value) => vm.host_string_result(value)?,
                    Err(failure) => {
                        for value in failure {
                            vm.host_string_result(value)?;
                        }
                    }
                }
            }
            let value = match result {
                Ok(value) => value,
                Err(failure) => return Ok(failure),
            };
            let stop = value == Value::Nil;
            values.push(value);
            if stop {
                break;
            }
        }
        Ok(values)
    }

    // An allocation failure raises, whereas a device error returns
    // nil, a diagnostic and errno. Keep these outcomes separate.
    fn read_one(
        &mut self,
        format: Format,
        mut reserve: impl FnMut(usize) -> Result<()>,
    ) -> Result<std::io::Result<Value>> {
        #[cfg(feature = "c-host")]
        if let Some(stream) = self.host_input {
            return match stream {
                Input::Standard(0) => host_input::one(&[], &format, reserve),
                Input::Standard(role) => host_input::one(&[role], &format, reserve),
                #[cfg(target_os = "linux")]
                Input::File(id) => host_input::one(&id.to_le_bytes(), &format, reserve),
            };
        }
        let start = self.position;
        let rest = self.data.get(self.position..).unwrap_or_default();
        Ok(Ok(match format {
            Format::All => {
                for used in (1024..=rest.len()).step_by(1024) {
                    self.position = start + used;
                    reserve(used)?;
                }
                self.position = start + rest.len();
                Value::bytes(rest.to_vec())
            }
            _ if rest.is_empty() => Value::Nil,
            Format::Count(count) => {
                let n = count.min(rest.len());
                self.position += n;
                Value::bytes(rest[..n].to_vec())
            }
            Format::Line(include_newline) => {
                let n = rest.iter().position(|&b| b == b'\n').unwrap_or(rest.len());
                let newline = n < rest.len();
                for used in (1024..=n).step_by(1024) {
                    self.position = start + used;
                    reserve(used)?;
                }
                self.position = start + n + usize::from(newline);
                Value::bytes(rest[..n + usize::from(include_newline && newline)].to_vec())
            }
            Format::Number => self.number(),
        }))
    }

    fn number(&mut self) -> Value {
        let Some(rest) = self.data.get(self.position..) else {
            return Value::Nil;
        };
        let (start, end, fits) = number_span(rest);
        self.position += end;
        if fits {
            numeric(&Value::bytes(rest[start..end].to_vec())).unwrap_or(Value::Nil)
        } else {
            Value::Nil
        }
    }
}

// Lua 5.5 reads the longest candidate numeral, even if conversion will
// fail (for example an unfinished exponent). Only the lookahead stays
// in the stream. The 200-byte limit excludes initial whitespace.
#[derive(Clone, Copy)]
enum Numeral {
    Start,
    Signed,
    Zero,
    HexPrefix,
    Integer,
    HexInteger,
    Point,
    HexPoint,
    Fraction,
    HexFraction,
    Exponent,
    Scale,
}

enum NumberStep {
    Space,
    Take(Numeral),
    End,
    TooLong,
}

#[allow(clippy::manual_is_ascii_check)] // Explicit C-locale ranges shared with Verus.
fn number_step(state: Numeral, used: usize, byte: u8) -> NumberStep {
    if matches!(state, Numeral::Start) && matches!(byte, 9..=13 | 32) {
        return NumberStep::Space;
    }
    let sign = matches!(byte, b'+' | b'-');
    let decimal = matches!(byte, b'0'..=b'9');
    let next = match state {
        Numeral::Start if sign => Numeral::Signed,
        s if matches!(s, Numeral::Start | Numeral::Signed) && byte == b'0' => Numeral::Zero,
        Numeral::Zero if matches!(byte, b'x' | b'X') => Numeral::HexPrefix,
        Numeral::Exponent if sign => Numeral::Scale,
        s if matches!(s, Numeral::Exponent | Numeral::Scale) && decimal => Numeral::Scale,
        Numeral::Exponent | Numeral::Scale => return NumberStep::End,
        _ => {
            let hex = matches!(
                state,
                Numeral::HexPrefix | Numeral::HexInteger | Numeral::HexPoint | Numeral::HexFraction
            );
            let point = matches!(
                state,
                Numeral::Point | Numeral::HexPoint | Numeral::Fraction | Numeral::HexFraction
            );
            let digits = matches!(
                state,
                Numeral::Zero
                    | Numeral::Integer
                    | Numeral::HexInteger
                    | Numeral::Fraction
                    | Numeral::HexFraction
            );
            if decimal || (hex && matches!(byte, b'a'..=b'f' | b'A'..=b'F')) {
                match (hex, point) {
                    (false, false) => Numeral::Integer,
                    (true, false) => Numeral::HexInteger,
                    (false, true) => Numeral::Fraction,
                    (true, true) => Numeral::HexFraction,
                }
            } else if !point && byte == b'.' {
                match (hex, digits) {
                    (false, false) => Numeral::Point,
                    (true, false) => Numeral::HexPoint,
                    (false, true) => Numeral::Fraction,
                    (true, true) => Numeral::HexFraction,
                }
            } else if digits
                && ((!hex && matches!(byte, b'e' | b'E')) || (hex && matches!(byte, b'p' | b'P')))
            {
                Numeral::Exponent
            } else {
                return NumberStep::End;
            }
        }
    };
    if used < 200 {
        NumberStep::Take(next)
    } else {
        NumberStep::TooLong
    }
}

fn number_span(data: &[u8]) -> (usize, usize, bool) {
    let mut state = Numeral::Start;
    let mut start = 0;
    let mut end = 0;
    while end < data.len() {
        match number_step(state, end - start, data[end]) {
            NumberStep::Space => start += 1,
            NumberStep::Take(next) => state = next,
            NumberStep::End => return (start, end, true),
            NumberStep::TooLong => return (start, end, false),
        }
        end += 1;
    }
    (start, end, true)
}

impl Cursor {
    fn seek_request(args: &[Value]) -> Result<(i64, i64)> {
        let base = match args.first() {
            None | Some(Value::Nil) => 1,
            Some(Value::Bytes(s)) => match crate::stdlib::option_name(s) {
                b"set" => 0,
                b"cur" => 1,
                b"end" => 2,
                _ => return Err("invalid seek origin".into()),
            },
            _ => return Err("seek origin must be a string".into()),
        };
        let offset = match args.get(1) {
            None | Some(Value::Nil) => 0,
            Some(n) => integer(n)?,
        };
        Ok((base, offset))
    }

    fn seek(&mut self, origin: i64, offset: i64) -> Values {
        let base = match origin {
            0 => 0,
            1 => self.position,
            _ => self.data.len(),
        };
        let target = base as i128 + i128::from(offset);
        if let (Ok(pos), Ok(n)) = (usize::try_from(target), i64::try_from(target)) {
            self.position = pos;
            vec![Value::Int(n)]
        } else if cfg!(target_os = "linux") {
            // Match EINVAL from the native stream without moving the cursor.
            io_failure(std::io::Error::from_raw_os_error(22))
        } else {
            failure("invalid seek position", 22)
        }
    }
}

fn write_end(start: usize, pending: usize, len: usize, limit: usize) -> Option<usize> {
    if start > limit || pending > limit - start || len > limit - start - pending {
        None
    } else {
        Some(start + pending + len)
    }
}

// A newline comes from rposition on the pending write.
fn line_tail(length: usize, newline: Option<usize>, capacity: usize) -> usize {
    match newline {
        Some(i) if capacity > 0 => {
            let suffix = length - i - 1;
            if suffix < capacity {
                suffix
            } else {
                suffix % capacity
            }
        }
        _ => 0,
    }
}

#[cfg(feature = "c-host")]
pub(crate) fn write_progress(
    before: i64,
    requested: usize,
    written: i64,
    success: bool,
) -> Option<i64> {
    if before < 0
        || written < 0
        || written as u64 > requested as u64
        || (success && written as u64 != requested as u64)
        || before > i64::MAX - written
    {
        None
    } else {
        Some(before + written)
    }
}

// Write and buffering commands put the stream in the low digit. Seek
// commands put the origin there instead. Each digit has three choices.
#[cfg(feature = "c-host")]
pub(crate) fn stream_pair(low: i64, high: i64) -> Option<i64> {
    if matches!(low, 0..=2) && matches!(high, 0..=2) {
        Some(low + 3 * high)
    } else {
        None
    }
}

#[cfg(all(feature = "c-host", target_os = "linux"))]
fn standard_operation(role: i64, action: i64) -> Option<i64> {
    if role == 0 && action == 3 {
        Some(9)
    } else {
        stream_pair(action, role)
    }
}

#[cfg(all(feature = "c-host", target_os = "linux"))]
fn temporary_error(code: i64) -> Values {
    let error = std::io::Error::from_raw_os_error(super::host_api::stream_errno(-code));
    io_failure(error)
}

#[cfg(all(feature = "c-host", target_os = "linux"))]
fn host_buffer_size(size: Option<i64>) -> i64 {
    size.unwrap_or(1024)
}

#[cfg(all(feature = "c-host", target_os = "linux"))]
fn host_buffering(args: &[Value]) -> Result<(i64, i64)> {
    let (mode, size) = buffer_options(args)?;
    // Preserve every Lua integer bit. The client converts to LP64 size_t.
    Ok((mode, host_buffer_size(size)))
}

fn buffer_options(args: &[Value]) -> Result<(i64, Option<i64>)> {
    let mode = match crate::stdlib::option_name(&filename(args.first())?) {
        b"no" => 0,
        b"full" => 1,
        b"line" => 2,
        _ => return Err("invalid buffer mode".into()),
    };
    let size = match args.get(1) {
        None | Some(Value::Nil) => None,
        Some(n) => Some(integer(n)?),
    };
    Ok((mode, size))
}

fn buffer_mode(args: &[Value]) -> Result<(usize, bool)> {
    let (mode, size) = buffer_options(args)?;
    let size = usize::try_from(size.unwrap_or(8192)).map_err(|_| "invalid buffer size")?;
    Ok((if mode == 0 { 0 } else { size }, mode == 2))
}

// Lua 5.5 accepts [rwa], an optional plus and zero or more binary
// extensions. Return the access mode prefix before extensions.
fn file_mode(mode: &[u8]) -> Option<usize> {
    if mode.is_empty() || !matches!(mode[0], b'r' | b'w' | b'a') {
        return None;
    }
    let core = if mode.len() > 1 && mode[1] == b'+' {
        2
    } else {
        1
    };
    let mut i = core;
    while i < mode.len() {
        if mode[i] == 0 {
            return Some(core);
        }
        if mode[i] != b'b' {
            return None;
        }
        i += 1;
    }
    Some(core)
}

fn filename(arg: Option<&Value>) -> Result<Vec<u8>> {
    match arg {
        Some(Value::Bytes(s)) => Ok(s.to_vec()),
        Some(n @ (Value::Int(_) | Value::Float(_))) => Ok(render(n)),
        _ => Err("filename expected".into()),
    }
}

impl Lua {
    /// Set optional ceilings for open cursors and their combined contents.
    /// The same byte ceiling independently limits each file load, load(reader)
    /// and stored temporary workspace contents. Existing data is retained.
    /// Host callback allocations and Lua values are outside these counters.
    pub fn set_io_limits(&mut self, handles: Option<usize>, bytes: Option<usize>) {
        self.readers.usage().handle_limit.set(handles);
        self.readers.usage().byte_limit.set(bytes);
    }

    pub(crate) fn io_byte_limit(&self) -> Rc<Cell<Option<usize>>> {
        self.readers.usage().byte_limit.clone()
    }

    pub(super) fn input_fits(&self, bytes: usize) -> bool {
        self.readers
            .usage
            .get()
            .and_then(|usage| usage.byte_limit.get())
            .is_none_or(|limit| bytes <= limit)
    }

    pub(super) fn read_load_piece(
        &mut self,
        reader: &Value,
        slots: Option<&super::meta::NativeCallbackSlots>,
        parser_levels: usize,
    ) -> Result<LoadPiece> {
        self.tick()?;
        let trace_len = self.debug_state.failed.as_ref().map_or(0, Vec::len);
        // generic_reader uses lua_call in addition to the active parser levels.
        self.sync_dispatches += parser_levels;
        let result = if super::native_call_full(self.native_depth, self.sync_dispatches) {
            Err("C stack overflow".into())
        } else {
            self.sync_dispatches += 1;
            let reader = slots.and_then(|slots| slots.get(0)).unwrap_or_else(|| reader.clone());
            let result = self.call(reader, Vec::new());
            self.sync_dispatches -= 1;
            result
        };
        self.sync_dispatches -= parser_levels;
        let values = match result {
            Ok(values) => values,
            Err(message) => return self.reader_error(message, trace_len).map(ControlFlow::Break),
        };
        let next = match values.first() {
            None | Some(Value::Nil) => None,
            Some(Value::Bytes(chunk)) => (!chunk.is_empty()).then(|| chunk.clone()),
            Some(n @ (Value::Int(_) | Value::Float(_))) => {
                let number = Rc::new(render(n));
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if let Err(error) = self.host_string_result(&Value::Bytes(number.clone())) {
                    return self.reader_error(error, trace_len).map(ControlFlow::Break);
                }
                Some(number)
            }
            _ => {
                let mut message = "reader function must return a string".into();
                // Command diagnostics add the location with the traceback.
                if !self.command_reader() {
                    message = self.caller_location(message);
                }
                return self.reader_error(message, trace_len).map(ControlFlow::Break);
            }
        };
        Ok(ControlFlow::Continue(next))
    }

    pub(super) fn parse_text_reader(
        &mut self,
        first: &[u8],
        label: Rc<Vec<u8>>,
        mut refill: impl FnMut(&mut Self, usize) -> Result<LoadPiece>,
    ) -> Result<ControlFlow<Values, Result<crate::compiler::ParsedChunk>>> {
        let depth = self.native_depth + self.sync_dispatches;
        let mut bytes_read = first.len();
        let mut failure = None;
        let parsed = crate::compiler::parse_reader(
            first,
            label,
            self.depth < 10,
            self.test_heap.is_some(),
            depth,
            &mut |level| {
                match refill(self, level - depth) {
                    Ok(ControlFlow::Continue(piece)) => {
                        if let Some(piece) = &piece {
                            bytes_read = bytes_read.saturating_add(piece.len());
                            if !self.input_fits(bytes_read) {
                                failure = Some(Ok(vec![Value::Nil, bytes("reader data limit exceeded")]));
                                return None;
                            }
                        }
                        piece
                    }
                    Ok(ControlFlow::Break(values)) => { failure = Some(Ok(values)); None }
                    Err(error) => { failure = Some(Err(error)); None }
                }
            },
        );
        if let Some(failure) = failure {
            return failure.map(ControlFlow::Break);
        }
        self.test_alloc(bytes_read)?;
        Ok(ControlFlow::Continue(parsed))
    }

    /// Supply host-defined operations for os.execute and io.popen. No shell
    /// or process is started by Lunox. Read pipes receive a snapshot. Write
    /// pipes deliver their buffered input on explicit or lexical close only.
    /// The returned bytes are stdout for Execute and Read operations.
    /// Changing the handler invalidates all open pipes.
    pub fn set_command_handler(
        &mut self,
        handler: impl Fn(CommandRequest<'_>) -> Result<(CommandStatus, Vec<u8>)> + 'static,
    ) {
        for handle in self.readers.handles.values() {
            if handle
                .borrow()
                .as_ref()
                .is_some_and(|file| file.pipe.is_some())
            {
                *handle.borrow_mut() = None;
            }
        }
        self.readers.open_pipe = None;
        self.readers.commands = Some(Box::new(handler));
        self.install_os_entry("execute", "reader.execute");
        self.install_popen();
    }

    /// Opt in to immediate writes for io.popen(command, "w"). Install after
    /// set_command_handler, which resets this permission. The opener must
    /// validate untrusted command bytes and enforce any traffic limits.
    /// An opener error never falls back to buffered command delivery.
    pub fn set_write_pipe_handler(
        &mut self,
        open: impl Fn(&[u8]) -> Result<Box<dyn WritePipe>> + 'static,
    ) {
        for handle in self.readers.handles.values() {
            let mut state = handle.borrow_mut();
            if matches!(
                state.as_ref().and_then(|c| c.pipe.as_ref()),
                Some(Pipe::Live(_) | Pipe::Write(_))
            ) {
                *state = None;
            }
        }
        self.readers.open_pipe = Some(Box::new(open));
        self.install_popen();
    }

    /// Explicitly expose a named Lua callback for switching an open host
    /// write pipe to nonblocking mode. Other file handles are rejected.
    pub fn install_pipe_nonblocking(&mut self, name: &str) {
        self.set(
            0,
            Key::bytes(name.as_bytes().to_vec()),
            Value::Native("reader.nonblock"),
        );
    }

    fn install_popen(&mut self) {
        if let Value::Table(io) = self.get_literal(0, b"io") {
            self.set(io, Key::literal(b"popen"), Value::Native("reader.popen"));
            self.set(io, Key::literal(b"close"), Value::Native("reader.io_close"));
        }
    }

    fn command(&mut self, name: &str, args: &[Value]) -> Result<Values> {
        let handler = self.readers.commands.as_ref();
        if name == "reader.execute" && matches!(args.first(), None | Some(Value::Nil)) {
            return Ok(vec![Value::Bool(true)]);
        }
        let command = filename(args.first()).map_err(|_| "command must be a string")?;
        if command.contains(&0) {
            return Err("command contains a zero byte".into());
        }
        if name == "reader.execute" {
            let handler = handler.ok_or("command access disabled")?;
            let (status, output) = match handler(CommandRequest::Execute(&command)) {
                Ok(result) => result,
                Err(message) => return Ok(failure(&message, 13)),
            };
            self.append_output(&output)?;
            return Ok(status.values());
        }
        let read = match args.get(1) {
            None | Some(Value::Nil) => true,
            Some(Value::Bytes(mode)) if mode.as_slice() == b"r" => true,
            Some(Value::Bytes(mode)) if mode.as_slice() == b"w" => false,
            _ => return Err("invalid mode".into()),
        };
        let (pipe, data) = if read {
            let handler = handler.ok_or("command access disabled")?;
            match handler(CommandRequest::Read(&command)) {
                Ok((status, data)) if data.len() <= MAX_SIZE => (Pipe::Read(status), data),
                Ok(_) => return Ok(failure("command output too large", 27)),
                Err(message) => return Ok(failure(&message, 13)),
            }
        } else if let Some(open) = &self.readers.open_pipe {
            self.readers.usage().check_open(0)?;
            match open(&command) {
                Ok(pipe) => (Pipe::Live(pipe), Vec::new()),
                Err(message) => return Ok(failure(&message, 13)),
            }
        } else {
            handler.ok_or("command access disabled")?;
            (Pipe::Write(command), Vec::new())
        };
        let (file, handle) = self.add_reader(data)?;
        let mut state = handle.borrow_mut();
        let cursor = state.as_mut().ok_or("closed file")?;
        cursor.writable = !read;
        cursor.readable = !cursor.writable;
        cursor.pipe = Some(pipe);
        Ok(vec![file])
    }

    fn install_os_entry(&mut self, key: &'static str, action: &'static str) {
        let os = match self.get_literal(0, b"os") {
            Value::Table(os) => os,
            _ => {
                let id = self.alloc();
                self.set(0, Key::literal(b"os"), Value::Table(id));
                self.set(self.modules[2], Key::literal(b"os"), Value::Table(id));
                id
            }
        };
        self.set(os, Key::literal(key.as_bytes()), Value::Native(action));
    }

    /// Supply the entire virtual environment used by os.getenv.
    /// There is no fallback to the host process.
    pub fn set_virtual_environment(&mut self, vars: impl IntoIterator<Item = (Vec<u8>, Vec<u8>)>) {
        self.readers.environment = vars.into_iter().collect();
        self.install_os_entry("getenv", "reader.getenv");
    }

    /// Enable write-through virtual files after set_file_loader. The callback
    /// receives complete snapshots and must validate each name and operation.
    /// Replacing the file loader revokes write access.
    pub fn set_file_writer<F>(&mut self, writer: F)
    where
        F: Fn(FileChange<'_>) -> Result<()> + 'static,
    {
        if self.readers.writer.is_some() {
            for handle in self.readers.handles.values() {
                if handle
                    .borrow()
                    .as_ref()
                    .is_some_and(|cursor| cursor.writable)
                {
                    *handle.borrow_mut() = None;
                }
            }
        }
        #[cfg(feature = "c-host")]
        {
            self.readers.workspace_lookup = None;
        }
        self.readers.virtual_sinks = false;
        self.readers.writer = Some(Box::new(writer));
        for (key, native) in [
            ("remove", "reader.remove"),
            ("rename", "reader.rename"),
            ("tmpname", "reader.tmpname"),
        ] {
            self.install_os_entry(key, native);
        }
        if let Value::Table(io) = self.get_literal(0, b"io") {
            self.set(
                io,
                Key::literal(b"tmpfile"),
                Value::Native("reader.tmpfile"),
            );
        }
    }

    #[cfg(feature = "c-host")]
    pub(crate) fn set_workspace_lookup(&mut self, lookup: WorkspaceLookup) {
        self.readers.workspace_lookup = Some(lookup);
    }

    pub(crate) fn enable_virtual_sinks(&mut self) {
        self.readers.virtual_sinks = true;
    }

    pub(super) fn install_readers(&mut self) {
        #[cfg(feature = "c-host")]
        {
            self.readers.workspace_lookup = None;
        }
        self.readers.virtual_sinks = false;
        self.readers.stdin = None;
        self.readers.writer = None;
        self.readers.input = None;
        self.readers.output = None;
        for handle in self.readers.handles.values() {
            *handle.borrow_mut() = None;
        }
        if let Value::Table(io) = self.get_literal(0, b"io") {
            let stdin = self.readers.stdin_id.unwrap_or_else(|| self.alloc());
            self.readers.stdin_id = Some(stdin);
            if let Some(mt) = self.readers.file_metatable {
                self.install_metatable(stdin, mt);
            }
            self.set(io, Key::literal(b"stdin"), Value::Userdata(stdin));
            for (key, name) in [
                ("open", "reader.open"),
                ("input", "reader.input"),
                ("read", "reader.stdin"),
                ("close", "reader.io_close"),
                ("lines", "reader.io_lines"),
            ] {
                self.set(io, Key::literal(key.as_bytes()), Value::Native(name));
            }
        }
    }

    // The registry keeps the canonical FILE* metatable alive even if
    // debug.setmetatable replaces it on every currently open stream.
    #[inline]
    pub(super) const fn create_file_metatable(factories: &mut super::TableFactories) {
        let mt = super::Builtin::FileMeta.id();
        let methods = super::Builtin::FileMethods.id();
        factories[methods] = || {
            let mut table = super::Table::new();
            table.reserve_fields(7);
            table.install_natives(
                "reader.".len(),
                &[
                    "reader.read",
                    "reader.lines",
                    "reader.seek",
                    "reader.write",
                    "reader.flush",
                    "reader.setvbuf",
                    "reader.close",
                ],
            );
            table
        };
        factories[mt] = || {
            let mut table = super::Table::new();
            table.reserve_fields(5);
            table.install_field(b"__index", Value::Table(super::Builtin::FileMethods.id()));
            table.install_field(b"__name", bytes("FILE*"));
            table.install_field(b"__close", Value::Native("reader.finish"));
            table.install_field(b"__tostring", Value::Native("reader.describe"));
            table.install_field(b"__gc", Value::Native("reader.finish"));
            table
        };
    }

    // An untouched stream metatable has the registration and no-op
    // handler above. Looking up or changing any field opens the slot.
    pub(super) fn unopened_file_metatable(&self, mt: usize) -> bool {
        mt == super::Builtin::FileMeta.id()
            && self.readers.file_metatable == Some(mt)
            && super::TableSlot::get(&self.tables[mt]).is_none()
    }

    // Check the entire snapshot before omitting any calls. If even one
    // handler runs Lua, it can replace the next stream's metatable or __gc.
    pub(super) fn plain_stream_finalizers(&self, pending: &[usize], include_input: bool) -> bool {
        if pending.is_empty() {
            return true;
        }
        let Some(mt) = self.readers.file_metatable else {
            return false;
        };
        if !self.unopened_file_metatable(mt)
            && !matches!(
                self.get_literal(mt, b"__gc"),
                Value::Native("reader.finish")
            )
        {
            return false;
        }
        pending.iter().all(|&id| {
            let direction = standard_stream(
                id,
                self.stdout_id,
                self.readers.stdin_id,
                self.readers.stderr_id,
            );
            plain_stream(direction, include_input, mt, self.table_metatable(id))
        })
    }

    pub(super) fn has_file_metatable(&self, value: &Value) -> bool {
        matches!((value, self.readers.file_metatable), (Value::Userdata(id), Some(mt))
            if self.table_metatable(*id) == Some(mt))
    }

    // Only explicit C API metatable assignments register foreign bytes.
    // A guest calling debug.setmetatable cannot mint a C stream.
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) fn register_c_file(&mut self, id: usize, raw: i64, active: bool) -> Result<()> {
        if !active {
            if self.readers.c_files.remove(&id).is_some() {
                self.readers.handles.remove(&id);
            }
            return Ok(());
        }
        if !self.readers.c_files.contains_key(&id) {
            let handle = Cursor::handle(Vec::new(), self.readers.usage())?;
            {
                let mut state = handle.borrow_mut();
                let cursor = state.as_mut().ok_or("closed file")?;
                cursor.writable = true;
            }
            self.readers.handles.insert(id, handle);
            self.readers.c_files.insert(id, raw);
        }
        Ok(())
    }

    fn add_reader(&mut self, data: Vec<u8>) -> Result<(Value, Handle)> {
        self.readers.usage().check_open(data.len())?;
        let reserved = self.reserve_host_file()?;
        self.finish_reader(reserved, data)
    }

    fn reserve_host_file(&mut self) -> Result<Option<usize>> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if !self.readers.host_streams.is_empty() {
            let id = self.guest_table()?;
            self.allocate_host_stream(id, 3)?;
            return Ok(Some(id));
        }
        Ok(None)
    }

    fn finish_reader(&mut self, reserved: Option<usize>, data: Vec<u8>) -> Result<(Value, Handle)> {
        let id = match reserved {
            Some(id) => id,
            None => self.guest_table()?,
        };
        let mt = self
            .readers
            .file_metatable
            .ok_or("file library unavailable")?;
        self.install_metatable(id, mt);
        let handle = Cursor::handle(data, self.readers.usage())?;
        self.readers.handles.insert(id, handle.clone());
        Ok((Value::Userdata(id), handle))
    }

    fn read_lines(
        &mut self,
        handle: Option<Handle>,
        args: &[Value],
        file: Value,
        auto: bool,
    ) -> Result<Values> {
        if handle.as_ref().is_some_and(|h| h.borrow().is_none()) {
            return Err(self.caller_location("attempt to use a closed file".into()));
        }
        if args.len() > 250 {
            return Err(self.caller_location(self.argument_error(
                "lines",
                252,
                "too many arguments",
            )));
        }
        let id = self.guest_function(None)?;
        // FILE* must remain reachable through the iterator even if the
        // fourth result of io.lines is discarded by the caller.
        let slots: Vec<_> = [
            file.clone(),
            Value::Int(args.len() as i64),
            Value::Bool(auto),
        ]
        .into_iter()
        .chain(args.iter().cloned())
        .map(|value| Rc::new(RefCell::new(value)))
        .collect();
        let iterator = Value::Function(id);
        let results = if auto {
            vec![iterator, Value::Nil, Value::Nil, file]
        } else {
            vec![iterator]
        };
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            self.host_line_iterator(id, slots.len())?;
            self.callback_slots.insert(id, slots);
            return Ok(results);
        }
        let formats = args.to_vec();
        self.callback_slots.insert(id, slots);
        self.callbacks.insert(
            id,
            super::Callback::Rust(Box::new(move |_| {
                let mut file = handle.as_ref().ok_or("bad file descriptor")?.borrow_mut();
                let cursor = file.as_mut().ok_or("file is already closed")?;
                if !cursor.readable {
                    return Err("file not open for reading".into());
                }
                let values = cursor.read_checked(&formats, None, &FileCall::Method)?;
                if values.first() == Some(&Value::Nil) {
                    if auto {
                        *file = None;
                    }
                    return Ok(Vec::new());
                }
                Ok(values)
            })),
        );
        Ok(results)
    }

    fn open_file(&mut self, path: Vec<u8>, mode: &[u8], _raise: bool) -> Result<Values> {
        let path = self.workspace_path(path);
        // io.open reserves its userdata before checking the mode or path.
        // In particular, denial must never truncate an existing file.
        let reserved = self.reserve_host_file()?;
        let Some(width) = file_mode(mode) else {
            return Err(self.caller_location(self.argument_error("open", 2, "invalid mode")));
        };
        let mode = &mode[..width];
        if self.readers.virtual_sinks
            && matches!(mode, b"w" | b"a")
            && matches!(path.as_slice(), b"/dev/null" | b"/dev/full")
        {
            let (file, handle) = self.finish_reader(reserved, Vec::new())?;
            let mut state = handle.borrow_mut();
            let cursor = state.as_mut().ok_or("closed file")?;
            cursor.sink = Some(if path == b"/dev/null" {
                Sink::Discard
            } else {
                Sink::Full
            });
            cursor.readable = false;
            cursor.writable = true;
            cursor.buffer_size = 8192;
            return Ok(vec![file]);
        }
        let writable = mode != b"r";
        let read = self.file_loader.as_ref().ok_or("file loading disabled")?;
        let mut create = false;
        let data = if mode[0] == b'w' {
            Vec::new()
        } else {
            match read(Some(&path)) {
                Ok(data) => data,
                Err(_) if mode[0] == b'a' => {
                    create = true;
                    Vec::new()
                }
                #[cfg(feature = "c-host")]
                Err(message) if self.peer.is_some() && message == "no such file" => {
                    // The workspace never opens a host path. Keep the caller's
                    // filename as raw bytes when reporting a lookup failure.
                    let mut values = io_failure(std::io::Error::from_raw_os_error(2));
                    let reason = render(&values[1]);
                    if _raise {
                        let mut error = self.error_location(1).unwrap_or_default();
                        error.extend_from_slice(b"cannot open file '");
                        error.extend_from_slice(&path);
                        error.extend_from_slice(b"' (");
                        error.extend_from_slice(&reason);
                        error.push(b')');
                        return self.raise(Value::bytes(error));
                    }
                    let mut error = path;
                    error.extend_from_slice(b": ");
                    error.extend_from_slice(&reason);
                    values[1] = Value::bytes(error);
                    return Ok(values);
                }
                Err(message) => return Ok(failure(&message, 2)),
            }
        };
        // Refuse before invoking a writer that could truncate an existing file.
        if let Err(message) = self.readers.usage().check_open(data.len()) {
            return Ok(failure(&message, 24));
        }
        if writable {
            // The userdata needs one slot. Its metatable and methods are shared.
            if reserved.is_none() && self.table_budget == Some(0) {
                return Err("table allocation budget exceeded".into());
            }
            let writer = self
                .readers
                .writer
                .as_ref()
                .ok_or("file writing disabled")?;
            let request = if create {
                FileChange::Create(&path)
            } else {
                FileChange::Write {
                    name: &path,
                    data: &data,
                }
            };
            if let Err(e) = writer(request) {
                return Ok(failure(&e, 13));
            }
        }
        let (file, handle) = self.finish_reader(reserved, data)?;
        let mut state = handle.borrow_mut();
        let cursor = state.as_mut().ok_or("closed file")?;
        cursor.readable = mode[0] == b'r' || mode.ends_with(b"+");
        cursor.writable = writable;
        cursor.append = mode[0] == b'a';
        if mode == b"a" {
            cursor.position = cursor.data.len();
        }
        // Bind an open workspace handle to the file, not its name.
        // Custom loaders and writers retain their path-based callbacks.
        #[cfg(feature = "c-host")]
        if self.peer.is_some()
            && let Some(lookup) = &self.readers.workspace_lookup
            && let Some(entry) = lookup(&path)
        {
            cursor.observed.set(entry.version());
            cursor.workspace = Some(entry);
        }
        cursor.path = Some(path);
        Ok(vec![file])
    }

    pub(super) fn default_stream(&mut self, output: bool, arg: Option<&Value>) -> Result<Value> {
        #[cfg(feature = "c-host")]
        let field: &[u8] = if output { b"_IO_output" } else { b"_IO_input" };
        #[cfg(feature = "c-host")]
        if !self.readers.host_streams.is_empty() && matches!(arg, None | Some(Value::Nil)) {
            return self.lookup(Value::Table(self.registry), Key::literal(field).value());
        }
        let default = if output {
            self.stdout_id
        } else {
            self.readers.stdin_id.ok_or("input disabled")?
        };
        let id = match arg {
            Some(Value::Userdata(id))
                if self.has_file_metatable(&Value::Userdata(*id))
                    && (*id == self.stdout_id
                        || self.readers.file_type(&Value::Userdata(*id)) == Some("file")) =>
            {
                *id
            }
            None | Some(Value::Nil) => {
                return Ok(Value::Userdata(
                    if output {
                        self.readers.output
                    } else {
                        self.readers.input
                    }
                    .unwrap_or(default),
                ));
            }
            _ => {
                let path = filename(arg).map_err(|msg| match arg {
                    Some(value)
                        if self.has_file_metatable(value)
                            && self.readers.file_type(value) == Some("closed file") =>
                    {
                        self.caller_location("attempt to use a closed file".into())
                    }
                    Some(value) => self.caller_location(self.bad_argument(
                        if output { "output" } else { "input" },
                        1,
                        "FILE*",
                        value,
                    )),
                    None => msg,
                })?;
                let opened = self.open_file(path, if output { b"w" } else { b"r" }, true)?;
                let Some(Value::Userdata(id)) = opened.first() else {
                    return Err(opened
                        .get(1)
                        .map(|v| String::from_utf8_lossy(&render(v)).into_owned())
                        .unwrap_or_default());
                };
                // A workspace commit replaces the full file. Batch small
                // writes rather than copying the accumulated file each time.
                // Explicit file handles, host callbacks and quota-controlled
                // writes retain their original error and visibility timing.
                if output
                    && self.readers.virtual_sinks
                    && self.readers.usage().byte_limit.get().is_none()
                    && let Some(handle) = self.readers.handles.get(id)
                    && let Some(cursor) = handle.borrow_mut().as_mut()
                {
                    cursor.buffer_size = 8192;
                }
                *id
            }
        };
        #[cfg(feature = "c-host")]
        if !self.readers.host_streams.is_empty() {
            self.assign(self.registry, Key::literal(field), Value::Userdata(id))?;
            return Ok(Value::Userdata(id));
        }
        if output {
            self.readers.output = (id != default).then_some(id);
        } else {
            self.readers.input = (id != default).then_some(id);
        }
        Ok(Value::Userdata(id))
    }

    fn mutate_file(&mut self, name: &str, args: &[Value]) -> Result<Values> {
        let writer = self
            .readers
            .writer
            .as_ref()
            .ok_or("file writing disabled")?;
        if name == "reader.tmpname" {
            for _ in 0..=4096 {
                self.readers.sequence = self
                    .readers
                    .sequence
                    .checked_add(1)
                    .ok_or("no temporary names available")?;
                let path = format!("lunox-{:016x}.tmp", self.readers.sequence).into_bytes();
                match writer(FileChange::Create(&path)) {
                    Ok(()) => return Ok(vec![Value::bytes(path)]),
                    Err(e) if self.readers.virtual_sinks && e == "file already exists" => continue,
                    Err(e) => return Err(e),
                }
            }
            return Err("no temporary names available".into());
        }
        if name == "reader.tmpfile" {
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if !self.readers.host_streams.is_empty() {
                self.readers.usage().check_open(0)?;
                let id = self.guest_table()?;
                if let Some(error) = self.prepare_host_stream(id, 4)? {
                    return Ok(temporary_error(error));
                }
                let (file, handle) = self.finish_reader(Some(id), Vec::new())?;
                let mut state = handle.borrow_mut();
                let cursor = state.as_mut().ok_or("closed file")?;
                cursor.writable = true;
                cursor.host_input = Some(Input::File(
                    self.host_file_handle(&file)
                        .ok_or("missing temporary stream")?,
                ));
                return Ok(vec![file]);
            }
            let (file, handle) = self.add_reader(Vec::new())?;
            handle.borrow_mut().as_mut().ok_or("closed file")?.writable = true;
            return Ok(vec![file]);
        }
        let rename = name == "reader.rename";
        let function = if rename { "rename" } else { "remove" };
        let path = self.workspace_path(self.io_string(function, 1, args.first())?);
        let status = if rename {
            let target = self.workspace_path(self.io_string(function, 2, args.get(1))?);
            writer(FileChange::Rename {
                from: &path,
                to: &target,
            })
        } else {
            writer(FileChange::Remove(&path))
        };
        Ok(match status {
            Ok(()) => vec![Value::Bool(true)],
            #[cfg(feature = "c-host")]
            Err(e) if self.peer.is_some() && e == "no such file" => {
                // luaL_fileresult receives the name for remove, but
                // rename passes NULL and reports only the errno text.
                let mut values = io_failure(std::io::Error::from_raw_os_error(2));
                if !rename {
                    let mut detail = path;
                    detail.extend_from_slice(b": ");
                    detail.extend_from_slice(&render(&values[1]));
                    values[1] = Value::bytes(detail);
                }
                values
            }
            Err(e) => failure(&e, 2),
        })
    }

    #[cfg(all(feature = "c-host", target_os = "linux"))]
    fn native_control(&self, name: &str, fields: &[Value]) -> Result<(i64, i64)> {
        let request = if name == "seek" {
            Cursor::seek_request(fields)
        } else {
            host_buffering(fields)
        };
        self.control_request(name, fields, request)
    }

    fn control_request<T>(&self, name: &str, fields: &[Value], request: Result<T>) -> Result<T> {
        request.map_err(|reason| {
            let message = match reason.as_str() {
                "invalid buffer size" => return reason,
                "integer expected" => self.base_type_error(name, 3, "number", fields.get(1)),
                "number has no integer representation" => self.argument_error(name, 3, &reason),
                _ => match filename(fields.first()) {
                    Ok(option) => {
                        // luaL_checkoption quotes bytes through the first
                        // NUL, even when the option is not valid UTF-8.
                        let detail = [
                            b"invalid option '".as_slice(),
                            crate::stdlib::option_name(&option),
                            b"'",
                        ]
                        .concat();
                        self.argument_detail(name, 2, &detail)
                    }
                    Err(_) => self.base_type_error(name, 2, "string", fields.first()),
                },
            };
            self.caller_location(message)
        })
    }

    // No borrow of a registered cursor can cross a call into libc.
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    fn caller_io(
        &mut self,
        name: &str,
        raw: i64,
        args: &[Value],
        standard: bool,
        origin: &FileCall,
    ) -> Result<Values> {
        let mut stack = origin.callback_stack(self.registry, args, name == "reader.write")?;
        if standard && matches!(name, "reader.write" | "reader.flush") {
            self.flush_print_output()?;
        }
        let fields = &args[1..];
        let (op, offset) = match name {
            "reader.read" => {
                return Cursor::read_fields(
                    fields,
                    Some(self),
                    origin,
                    |format, vm, capacity, previous| {
                        if let Some(value) = previous.last() {
                            stack.values.push(value.clone());
                        }
                        let vm = vm.ok_or("no host")?;
                        let buffered = !matches!(format, Format::Number | Format::Count(0));
                        let top = stack.values.len();
                        let result = host_input::read_field(
                            vm,
                            &format,
                            |vm, prior| vm.host_read_chunk(prior.len(), capacity, prior),
                            |vm, request| vm.caller_input(raw, &mut stack, request, buffered),
                        );
                        // Keep a promoted box rooted over every block of
                        // this field. The next field sees only the result.
                        stack.values.truncate(top);
                        let result = result?;
                        // Negative one is reserved for catalog rejection.
                        // Real device errors have positive errno values.
                        if matches!(&result,Err(err) if err.raw_os_error()==Some(-1)) {
                            vm.host_quota_error()?;
                        }
                        Ok(result)
                    },
                );
            }
            "reader.write" => {
                let mut count = 0;
                for (index, arg) in fields.iter().enumerate() {
                    let number;
                    let data = match arg {
                        Value::Bytes(bytes) => bytes.as_slice(),
                        Value::Int(_) | Value::Float(_) => {
                            number = render(arg);
                            number.as_slice()
                        }
                        _ => {
                            return Err(self.caller_location(self.base_type_error(
                                "write",
                                index + origin.first_field(),
                                "string",
                                Some(arg),
                            )));
                        }
                    };
                    let end = write_end(0, count as usize, data.len(), MAX_SIZE);
                    if !standard && !end.is_some_and(|n| self.readers.usage().permits(0, n)) {
                        let mut values = failure("file data limit exceeded", 27);
                        values.push(Value::Int(count));
                        return Ok(values);
                    }
                    let result = self.caller_write(raw, &mut stack, arg, data, &mut count)?;
                    if result < 0 {
                        let mut values = temporary_error(result);
                        values.push(Value::Int(count));
                        return Ok(values);
                    }
                }
                return Ok(vec![args[0].clone()]);
            }
            "reader.seek" => self.native_control("seek", fields)?,
            "reader.flush" => (3, 0),
            "reader.setvbuf" => {
                let (mode, size) = self.native_control("setvbuf", fields)?;
                (6 + mode, size)
            }
            _ => return Err("unsupported file operation".into()),
        };
        let result = self.caller_operation(raw, &mut stack, op, offset)?;
        Ok(if result < 0 {
            temporary_error(result)
        } else if name == "reader.seek" {
            vec![Value::Int(result)]
        } else {
            vec![Value::Bool(true)]
        })
    }

    fn io_string(&self, name: &str, index: usize, arg: Option<&Value>) -> Result<Vec<u8>> {
        filename(arg)
            .map_err(|_| self.caller_location(self.base_type_error(name, index, "string", arg)))
    }

    pub(super) fn read_io(&mut self, name: &str, args: &[Value]) -> Result<Values> {
        let result = self.read_io_inner(name, args, FileCall::Method);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if matches!(name, "reader.close" | "reader.finish")
            && let Some(value) = args.first()
            && let Some(raw) = self.host_file_handle(value)
            && self.readers.file_type(value) == Some("closed file")
        {
            Self::close_host_file(raw)?;
        }
        result
    }

    pub(super) fn read_io_inner(
        &mut self,
        name: &str,
        args: &[Value],
        origin: FileCall,
    ) -> Result<Values> {
        match name {
            "reader.execute" | "reader.popen" => return self.command(name, args),
            "reader.getenv" => {
                let key = filename(args.first())?;
                return Ok(vec![
                    self.readers
                        .environment
                        .get(&key)
                        .cloned()
                        .map(Value::bytes)
                        .unwrap_or(Value::Nil),
                ]);
            }
            "reader.remove" | "reader.rename" | "reader.tmpname" | "reader.tmpfile" => {
                return self.mutate_file(name, args);
            }
            "reader.open" => {
                let path = self.io_string("open", 1, args.first())?;
                let mode = match args.get(1) {
                    None | Some(Value::Nil) => b"r".to_vec(),
                    m => self.io_string("open", 2, m)?,
                };
                return self.open_file(path, &mode, false);
            }
            "reader.input" => return Ok(vec![self.default_stream(false, args.first())?]),
            "reader.io_close" => {
                let file = match args.first() {
                    None => self.default_stream(true, None)?,
                    Some(v) => v.clone(),
                };
                return self.read_io("reader.close", &[file]);
            }
            "reader.stdin" | "reader.io_lines" => {
                let is_lines = name == "reader.io_lines";
                let (file, auto) = if is_lines && !matches!(args.first(), None | Some(Value::Nil)) {
                    let path = self.io_string("lines", 1, args.first())?;
                    let opened = self.open_file(path, b"r", true)?;
                    let Some(Value::Userdata(id)) = opened.first() else {
                        return Err(opened
                            .get(1)
                            .map(|v| String::from_utf8_lossy(&render(v)).into_owned())
                            .unwrap_or_default());
                    };
                    (Value::Userdata(*id), true)
                } else {
                    (self.default_stream(false, None)?, false)
                };
                if self.readers.file_type(&file) == Some("closed file") {
                    let message = if is_lines {
                        "attempt to use a closed file"
                    } else {
                        "default input file is closed"
                    };
                    return Err(self.caller_location(message.into()));
                }
                let mut call = vec![file];
                call.extend_from_slice(if is_lines {
                    args.get(1..).unwrap_or_default()
                } else {
                    args
                });
                return self.read_io_inner(
                    if auto {
                        "reader.auto_lines"
                    } else if is_lines {
                        "reader.lines"
                    } else {
                        "reader.read"
                    },
                    &call,
                    FileCall::Default,
                );
            }
            _ => {}
        }
        let Some(value @ Value::Userdata(id)) =
            args.first().filter(|value| self.has_file_metatable(value))
        else {
            let method = name.strip_prefix("reader.").unwrap_or(name);
            return Err(self.caller_location(self.base_type_error(
                method,
                1,
                "FILE*",
                args.first(),
            )));
        };
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if name == "reader.describe"
            && let Some(text) = self.host_file_description(*id)?
        {
            return Ok(vec![text]);
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if let Some(&raw) = self.readers.c_files.get(id) {
            if !Self::external_file_open(raw)? {
                return if name == "reader.finish" {
                    Ok(Vec::new())
                } else {
                    Err(self.caller_location("attempt to use a closed file".into()))
                };
            }
            if matches!(name, "reader.close" | "reader.finish") {
                let result = self.close_c_file(raw, args)?;
                return Ok(if name == "reader.finish" {
                    Vec::new()
                } else {
                    result
                });
            }
            if !matches!(name, "reader.lines" | "reader.auto_lines") {
                return self.caller_io(name, raw, args, false, &origin);
            }
        }
        #[cfg(feature = "c-host")]
        let channel = *self.readers.host_streams.get(id).unwrap_or(id);
        #[cfg(not(feature = "c-host"))]
        let channel = *id;
        let (stdin, stdout) = standard_stream(
            channel,
            self.stdout_id,
            self.readers.stdin_id,
            self.readers.stderr_id,
        );
        if stdin || stdout {
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if self.readers.host_streams.contains_key(id) {
                if matches!(
                    name,
                    "reader.write"
                        | "reader.flush"
                        | "reader.read"
                        | "reader.setvbuf"
                        | "reader.seek"
                ) && let Some(raw) = self.standard_handle(*id)
                {
                    return self.caller_io(name, raw, args, true, &origin);
                }
                let role = if stdin {
                    0
                } else if channel == self.stdout_id {
                    1
                } else {
                    2
                };
                let operation = match name {
                    "reader.read" if stdout => {
                        let handle = Cursor::handle(Vec::new(), self.readers.usage())?;
                        let mut file = handle.borrow_mut();
                        let cursor = file.as_mut().ok_or("closed file")?;
                        cursor.host_input = Some(Input::Standard(role as u8));
                        return cursor.read_checked(&args[1..], Some(self), &origin);
                    }
                    "reader.write" if stdin => return self.io_library("io.file.write", args),
                    "reader.seek" => Some(self.native_control("seek", &args[1..])?),
                    "reader.flush" if stdin => Some((3, 0)),
                    "reader.setvbuf" => {
                        let (mode, size) = self.native_control("setvbuf", &args[1..])?;
                        return Ok(match self.host_setvbuf(role, mode, size) {
                            Ok(()) => vec![Value::Bool(true)],
                            Err(error) => io_failure(error),
                        });
                    }
                    _ => None,
                };
                if let Some((action, offset)) = operation {
                    let op = standard_operation(role, action).ok_or("invalid stream operation")?;
                    let result = Self::temporary_operation(0, op, offset)?;
                    return Ok(if result < 0 {
                        temporary_error(result)
                    } else if name == "reader.seek" {
                        vec![Value::Int(result)]
                    } else {
                        vec![Value::Bool(true)]
                    });
                }
            }
            match name {
                "reader.finish" => return Ok(Vec::new()),
                "reader.describe" => return Ok(vec![bytes(&format!("file ({id:#x})"))]),
                "reader.close" => return Ok(vec![Value::Nil, bytes("cannot close standard file")]),
                "reader.seek" => return Ok(failure("illegal seek", 29)),
                "reader.setvbuf" => {
                    self.control_request("setvbuf", &args[1..], buffer_mode(&args[1..]))?;
                    return Ok(vec![Value::Bool(true)]);
                }
                "reader.flush" if stdin => return Ok(vec![Value::Bool(true)]),
                "reader.write" if stdin => {
                    let mut result = failure("bad file descriptor", 9);
                    result.push(Value::Int(0));
                    return Ok(result);
                }
                "reader.write" => return self.io_library("io.file.write", args),
                "reader.flush" => return self.io_library("io.file.flush", args),
                "reader.read" if stdout => return Ok(failure("bad file descriptor", 9)),
                "reader.lines" if stdout => {
                    return self.read_lines(None, &args[1..], value.clone(), false);
                }
                _ => {}
            }
        }
        let handle = if stdin {
            if self.readers.stdin.is_none() {
                let reader = self.file_loader.as_ref().ok_or("file loading disabled")?;
                let input = Cursor::handle(reader(None)?, self.readers.usage())?;
                #[cfg(feature = "c-host")]
                if !self.readers.host_streams.is_empty() {
                    input.borrow_mut().as_mut().unwrap().host_input = Some(Input::Standard(0));
                }
                self.readers.stdin = Some(input);
            }
            self.readers.stdin.clone().ok_or("closed input")?
        } else {
            self.readers.handles.get(id).ok_or("file expected")?.clone()
        };
        let args = &args[1..];
        if matches!(name, "reader.lines" | "reader.auto_lines") {
            return self.read_lines(
                Some(handle),
                args,
                Value::Userdata(*id),
                name == "reader.auto_lines",
            );
        }
        let mut file = handle.borrow_mut();
        let writer = self.readers.writer.as_ref();
        if file.as_ref().is_some_and(|cursor| cursor.pipe.is_some()) {
            if name == "reader.seek" {
                return Ok(failure("illegal seek", 29));
            }
            if matches!(name, "reader.close" | "reader.finish") {
                let mut cursor = file.take().ok_or("file is already closed")?;
                // A GC cycle must never initiate a host command.
                if name == "reader.finish" && self.finalizing() {
                    return Ok(Vec::new());
                }
                let result = match cursor.pipe.take() {
                    Some(Pipe::Live(mut pipe)) => {
                        let flush = pipe.flush();
                        let closed = pipe.close();
                        Ok(match flush.and(closed) {
                            Ok(status) => status.values(),
                            Err(error) => io_failure(error),
                        })
                    }
                    Some(Pipe::Read(status)) => Ok(status.values()),
                    Some(Pipe::Write(command)) => {
                        let handler = self
                            .readers
                            .commands
                            .as_ref()
                            .ok_or("command access disabled")?;
                        Ok(
                            match handler(CommandRequest::Write {
                                command: &command,
                                input: &cursor.data,
                            }) {
                                Ok((status, _)) => status.values(),
                                Err(message) => failure(&message, 13),
                            },
                        )
                    }
                    None => Err("missing pipe".into()),
                };
                return if name == "reader.finish" {
                    Ok(Vec::new())
                } else {
                    result
                };
            }
        }
        if let Some(Pipe::Live(pipe)) = file.as_mut().and_then(|cursor| cursor.pipe.as_mut()) {
            match name {
                "reader.nonblock" => {
                    pipe.set_nonblocking().map_err(|e| e.to_string())?;
                    return Ok(Vec::new());
                }
                "reader.write" => return write_live(pipe.as_mut(), *id, args),
                "reader.flush" => {
                    return Ok(match pipe.flush() {
                        Ok(()) => vec![Value::Bool(true)],
                        Err(error) => io_failure(error),
                    });
                }
                "reader.setvbuf"
                    if self.control_request("setvbuf", args, buffer_mode(args))?.0 != 0 =>
                {
                    return Ok(failure("live pipes are unbuffered", 22));
                }
                _ => {}
            }
        }
        if name == "reader.nonblock" {
            return Err("live write pipe expected".into());
        }
        if name == "reader.finish" {
            if let Some(mut cursor) = file.take() {
                cursor.flush(writer)?;
            }
            return Ok(Vec::new());
        }
        if name == "reader.describe" {
            return Ok(vec![if file.is_some() {
                bytes(&format!("file ({id:#x})"))
            } else {
                bytes("file (closed)")
            }]);
        }
        let cursor = file
            .as_mut()
            .ok_or_else(|| self.caller_location("attempt to use a closed file".into()))?;
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if let Some(Input::File(stream)) = cursor.host_input {
            let command = match name {
                "reader.seek" => Some(self.native_control("seek", args)?),
                "reader.flush" => Some((3, 0)),
                "reader.write" => Some((4, 0)),
                "reader.read" => Some((5, 0)),
                "reader.setvbuf" => {
                    let (mode, size) = self.native_control("setvbuf", args)?;
                    Some((6 + mode, size))
                }
                _ => None,
            };
            if let Some((op, offset)) = command {
                let result = Self::temporary_operation(stream, op, offset)?;
                if result < 0 {
                    return Ok(temporary_error(result));
                }
                match name {
                    "reader.seek" => return Ok(vec![Value::Int(result)]),
                    "reader.write" => cursor.position = result as usize,
                    "reader.read" if result as usize > MAX_SIZE => {
                        return Ok(failure("file data limit exceeded", 27));
                    }
                    "reader.read" => {}
                    _ => return Ok(vec![Value::Bool(true)]),
                }
            }
        }
        // Invalid control arguments must not publish pending output.
        // Check the file first, then validate before touching the cursor.
        enum Control {
            Seek((i64, i64)),
            Buffer((usize, bool)),
        }
        let control = match name {
            "reader.seek" => Some(Control::Seek(self.control_request(
                "seek",
                args,
                Cursor::seek_request(args),
            )?)),
            "reader.setvbuf" => Some(Control::Buffer(self.control_request(
                "setvbuf",
                args,
                buffer_mode(args),
            )?)),
            _ => None,
        };
        if (control.is_some() || matches!(name, "reader.close" | "reader.flush"))
            && let Err(err) = cursor.flush(writer)
        {
            if cursor.sink == Some(Sink::Full) {
                if name == "reader.close" {
                    *file = None;
                }
                return Ok(failure(&err, 28));
            }
            return Ok(failure(&err, 13));
        }
        // A custom reader may have changed its contents after EOF.
        let refresh = !cursor.writable
            && (name == "reader.seek"
                || (name == "reader.read" && cursor.position >= cursor.data.len()));
        #[cfg(feature = "c-host")]
        let refresh = if cursor.workspace.is_some() {
            if matches!(name, "reader.seek" | "reader.read" | "reader.write")
                && let Err(err) = cursor.refresh_workspace()
            {
                return Ok(failure(&err, 27));
            }
            false
        } else {
            refresh
        };
        if refresh
            && self.readers.writer.is_some()
            && let Some(path) = &cursor.path
            && let Some(read) = self.file_loader.as_ref()
            && let Ok(latest) = read(Some(path))
        {
            if !cursor.usage.permits(cursor.data.len(), latest.len()) {
                return Ok(failure("file data limit exceeded", 27));
            }
            cursor.replace_data(latest);
        }
        if let Some(control) = control {
            return Ok(match control {
                Control::Seek((origin, offset)) => cursor.seek(origin, offset),
                Control::Buffer(mode) => {
                    (cursor.buffer_size, cursor.line_buffered) = mode;
                    vec![Value::Bool(true)]
                }
            });
        }
        match name {
            "reader.close" => {
                *file = None;
                Ok(vec![Value::Bool(true)])
            }
            #[cfg(feature = "c-host")]
            "reader.read" if !cursor.readable && self.peer.is_some() => {
                // g_read checks ferror after processing formats. Only 'a'
                // succeeds on an empty failing read and permits the next
                // format to raise an argument error first.
                let vm = (!origin.is_cookie()).then_some(self);
                let values = Cursor::read_fields(args, vm, &origin, |format, _, _, _| {
                    Ok(if matches!(format, Format::All) {
                        Ok(Value::bytes(Vec::new()))
                    } else {
                        Err(std::io::Error::from_raw_os_error(9))
                    })
                })?;
                if values.first() == Some(&Value::Nil) {
                    Ok(values)
                } else {
                    Ok(io_failure(std::io::Error::from_raw_os_error(9)))
                }
            }
            "reader.read" if !cursor.readable => Ok(failure("file not open for reading", 9)),
            "reader.read" => {
                cursor.read_checked(args, (!origin.is_cookie()).then_some(self), &origin)
            }
            #[cfg(feature = "c-host")]
            "reader.write" if !cursor.writable && self.peer.is_some() => {
                for (index, arg) in args.iter().enumerate() {
                    match arg {
                        Value::Bytes(text) if text.is_empty() => continue,
                        Value::Bytes(_) | Value::Int(_) | Value::Float(_) => {
                            let mut result = io_failure(std::io::Error::from_raw_os_error(9));
                            result.push(Value::Int(0));
                            return Ok(result);
                        }
                        _ => {
                            return Err(self.caller_location(self.base_type_error(
                                "write",
                                index + origin.first_field(),
                                "string",
                                Some(arg),
                            )));
                        }
                    }
                }
                Ok(vec![Value::Userdata(*id)])
            }
            "reader.write" if !cursor.writable => Ok(failure("file not open for writing", 9)),
            "reader.write" if cursor.sink.is_some() => {
                for arg in args {
                    let part = filename(Some(arg))?;
                    cursor.pending = cursor.pending.saturating_add(part.len());
                    if (cursor.pending >= cursor.buffer_size
                        || (cursor.line_buffered && part.contains(&b'\n')))
                        && let Err(msg) = cursor.flush(writer)
                    {
                        let mut values = failure(&msg, 28);
                        values.push(Value::Int(0));
                        return Ok(values);
                    }
                }
                Ok(vec![Value::Userdata(*id)])
            }
            "reader.write" => {
                let start = if cursor.append {
                    cursor.data.len()
                } else {
                    cursor.position
                };
                let mut parts = Vec::new();
                let mut pending = 0;
                let mut invalid = None;
                for (index, arg) in args.iter().enumerate() {
                    let number;
                    let data = match arg {
                        Value::Bytes(bytes) => bytes.as_slice(),
                        Value::Int(_) | Value::Float(_) => {
                            number = render(arg);
                            number.as_slice()
                        }
                        _ => {
                            // Lua writes earlier fields before converting this
                            // one. Keep batching the valid prefix for the sink.
                            invalid = Some((index, arg));
                            break;
                        }
                    };
                    let Some(end) = write_end(start, pending, data.len(), MAX_SIZE) else {
                        return Ok(failure("virtual file too large", 27));
                    };
                    if !cursor.usage.permits(cursor.data.len(), end) {
                        return Ok(failure("file data limit exceeded", 27));
                    }
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    if let Some(Input::File(stream)) = cursor.host_input {
                        let mut count = pending as i64;
                        let result = Self::temporary_write(stream, data, &mut count)?;
                        if result < 0 {
                            let mut values = temporary_error(result);
                            values.push(Value::Int(count));
                            return Ok(values);
                        }
                        pending = end - start;
                        continue;
                    }
                    pending = end - start;
                    parts
                        .try_reserve(data.len())
                        .map_err(|_| "file allocation failed")?;
                    parts.extend_from_slice(data);
                }
                if !parts.is_empty() {
                    let end = start + parts.len();
                    let pending = cursor.pending.saturating_add(parts.len());
                    let newline = cursor
                        .line_buffered
                        .then(|| parts.iter().rposition(|&b| b == b'\n'))
                        .flatten();
                    let flush = pending >= cursor.buffer_size || newline.is_some();
                    // Keep the suffix following the last complete line
                    // private until the next flush, even after a seek.
                    let tail = line_tail(parts.len(), newline, cursor.buffer_size);
                    let old = cursor.data.len();
                    let growth = end.saturating_sub(old);
                    if flush && cursor.path.is_some() {
                        // Submit a full candidate snapshot. A denied write must
                        // leave the live cursor and its reservation untouched.
                        let mut updated = Vec::new();
                        updated
                            .try_reserve_exact(old.max(end))
                            .map_err(|_| "file allocation failed")?;
                        updated.extend_from_slice(&cursor.data);
                        updated.resize(old.max(end), 0);
                        let visible = end - tail;
                        updated[start..visible].copy_from_slice(&parts[..parts.len() - tail]);
                        if let Err(err) = cursor.commit(writer, &updated[..old.max(visible)]) {
                            return Ok(failure(&err, 13));
                        }
                        updated[visible..end].copy_from_slice(&parts[parts.len() - tail..]);
                        cursor.replace_data(updated);
                    } else {
                        cursor
                            .data
                            .try_reserve(growth)
                            .map_err(|_| "file allocation failed")?;
                        cursor.data.resize(old + growth, 0);
                        cursor.data[start..end].copy_from_slice(&parts);
                        cursor.usage.bytes.set(cursor.usage.bytes.get() + growth);
                    }
                    cursor.pending = if flush { tail } else { pending };
                    cursor.position = end;
                }
                if let Some((index, arg)) = invalid {
                    return Err(self.caller_location(self.base_type_error(
                        "write",
                        index + origin.first_field(),
                        "string",
                        Some(arg),
                    )));
                }
                Ok(vec![Value::Userdata(*id)])
            }
            "reader.flush" => Ok(vec![Value::Bool(true)]),
            _ => Err("unsupported read operation".into()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn open_mode_matches_reverse_extension_scan() {
        // Every five-byte word from the grammar plus NUL and one invalid
        // byte. NUL also represents every shorter input.
        let alphabet = b"rwa+b\0x";
        for mut word in 0..alphabet.len().pow(5) {
            let mut mode = [0; 5];
            for byte in &mut mode {
                *byte = alphabet[word % alphabet.len()];
                word /= alphabet.len();
            }
            let mut prefix = crate::stdlib::option_name(&mode);
            while let Some(shorter) = prefix.strip_suffix(b"b") {
                prefix = shorter;
            }
            let expected = matches!(prefix, b"r" | b"w" | b"a" | b"r+" | b"w+" | b"a+")
                .then_some(prefix.len());
            assert_eq!(file_mode(&mode), expected, "{mode:?}");
        }
    }

    fn input(path: Option<&[u8]>) -> Result<Vec<u8>> {
        match path {
            Some(b"sample") => Ok(b"  -3.5e1 0x1p+2\nA\0B\nlast".to_vec()),
            None => Ok(b"x\ny\nz".to_vec()),
            _ => Err("denied".into()),
        }
    }

    #[test]
    fn file_methods_are_shared_and_writable_on_first_use() -> Result<()> {
        let mut vm = Lua::new();
        let mt = vm.readers.file_metatable.unwrap();
        let Value::Table(id) = vm.get_literal(mt, b"__index") else {
            panic!("missing file methods")
        };
        assert!(super::super::TableSlot::get(&vm.tables[id]).is_none());
        vm.run(
            br#"
            local methods = debug.getmetatable(io.stdout).__index
            methods.read = nil
            assert(io.stderr.read == nil)
            assert(type(io.stdout.write) == "function")
            "#,
        )?;
        Ok(())
    }

    #[test]
    fn c_options_stop_at_nul() -> Result<()> {
        assert_eq!(buffer_mode(&[bytes("no\0full")])?, (0, false));
        assert_eq!(buffer_mode(&[bytes("line\0no")])?, (8192, true));
        assert!(buffer_mode(&[bytes("full"), Value::Int(-1)]).is_err());
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        {
            assert_eq!(host_buffering(&[bytes("line")])?, (2, 1024));
            assert_eq!(host_buffering(&[bytes("full"), Value::Int(-1)])?, (1, -1));
            assert_eq!(
                host_buffering(&[bytes("no"), Value::Int(i64::MIN)])?,
                (0, i64::MIN)
            );
        }
        let mut vm = Lua::new();
        vm.set_file_loader(input);
        vm.run(
            br#"
            local f = assert(io.open("sample","rb"))
            assert(f:seek("set\0cur", 2) == 2)
            assert(f:seek("cur\0set", 2) == 4)
            assert(not pcall(f.seek, f, "cu\0r"))
            for _,method in ipairs{f.seek,f.setvbuf} do
                local ok,msg=pcall(method,f,"\255(\0ignored")
                assert(not ok and msg:find("invalid option '\255('",1,true))
                assert(not msg:find("ignored",1,true))
            end
            f:close()
            "#,
        )?;
        Ok(())
    }

    #[test]
    fn read_seek_and_close() -> Result<()> {
        let mut vm = Lua::new();
        vm.set_file_loader(input);
        vm.run(
            br#"
            local f = assert(io.open("sample","rb"))
            assert(io.type(f)=="file" and f:read(0)=="" and f:seek()==0)
            local n,m,line = f:read("*n","n","L")
            assert(n==-35 and m==4 and line=="\n")
            assert(f:read()=="A\0B")
            assert(f:read("a")=="last")
            assert(f:read(0)==nil and f:read("*a")=="")
            assert(f:read(1,"?")==nil)
            local iter = f:lines(1,"?")
            assert(iter()==nil)
            assert(f:seek("set")==0 and not pcall(iter) and f:seek()==1)
            assert(f:seek("end",-4) and f:read(2)=="la")
            assert(f:seek("cur",-1) and f:read(5)=="ast")
            assert(f:seek("set",0)==0 and f:read(1)==" ")
            assert(f:seek("set",-1)==nil)
            for _,origin in ipairs{"set","cur","end"} do
                local pos,message,code=f:seek(origin,math.mininteger)
                assert(pos==nil and type(message)=="string" and code==22 and f:seek()==1)
            end
            assert(io.close(f) and io.type(f)=="closed file")
            assert(not pcall(f.close,f) and not pcall(f.read,f))
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn lines_have_distinct_close_policies() -> Result<()> {
        let mut vm = Lua::new();
        vm.set_file_loader(input);
        vm.run(
            br#"
            local iter,a,b,handle = io.lines("sample","L")
            assert(a==nil and b==nil and io.type(handle)=="file")
            assert(iter()=="  -3.5e1 0x1p+2\n")
            assert(iter()=="A\0B\n" and iter()=="last" and iter()==nil)
            assert(io.type(handle)=="closed file" and not pcall(iter))
            local f = assert(io.open("sample"))
            for line in f:lines() do break end
            assert(f:read()=="A\0B")
            assert(f:close())
            local next_line, _, _, closing = io.lines("sample")
            for line in next_line,nil,nil,closing do break end
            assert(io.type(closing)=="closed file")
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn file_accounting_is_lazy_and_shared_across_limit_changes() -> Result<()> {
        for mut vm in [Lua::new(), Lua::new_command()] {
            vm.mark_final_script();
            vm.run(b"print(42)")?;
            assert!(vm.input_fits(usize::MAX));
            assert!(vm.readers.usage.get().is_none());
            let writer_limit = vm.io_byte_limit();
            assert_eq!(writer_limit.get(), None);
            vm.set_io_limits(Some(1), Some(2));
            assert_eq!(writer_limit.get(), Some(2));
            assert!(vm.input_fits(2) && !vm.input_fits(3));
            let cursor = Cursor::handle(vec![1, 2], vm.readers.usage())?;
            assert!(Cursor::handle(vec![], vm.readers.usage()).is_err());
            vm.set_io_limits(None, Some(1));
            assert_eq!(writer_limit.get(), Some(1));
            assert!(Cursor::handle(vec![3], vm.readers.usage()).is_err());
            drop(cursor);
            assert!(Cursor::handle(vec![3], vm.readers.usage()).is_ok());
        }
        Ok(())
    }

    #[test]
    fn access_requires_reader_and_gc_releases_snapshots() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(b"assert(io.open==nil and io.read==nil and io.lines==nil)")?;
        vm.set_file_loader(input);
        vm.run(
            br#"
            assert(not pcall(io.open,"sample","w"))
            local f,reason = io.open("missing")
            assert(f==nil and reason=="denied")
            assert(not pcall(io.lines,"missing"))
            assert(io.type(io.stdin)=="file" and io.stdin:read()=="x")
            for line in io.lines() do assert(line=="y") break end
            assert(io.read("l")=="z")
            remaining = assert(io.open("sample")):lines()
        "#,
        )?;
        vm.run(br#"collectgarbage();assert(remaining()=="  -3.5e1 0x1p+2")"#)?;
        assert_eq!(vm.readers.handles.len(), 1);
        vm.run(b"remaining=nil;collectgarbage();collectgarbage()")?;
        assert!(vm.readers.handles.is_empty());
        Ok(())
    }
}
