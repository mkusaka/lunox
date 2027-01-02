//! A state-local stack protocol. Only the C client ever sees
//! pointers. Handles referring to C code are opaque positive integers.
#[path = "host_reply.rs"]
mod host_reply;
use super::host_lifetime::{Handle, Kind};
use super::{
    Callback, Key, LoadPiece, Lua, Result, Value, Values, at, bytes, render, table_id,
    test_stack::ApiStack, truth,
};
use crate::kernels::host_entries::native_handle;
#[cfg(target_os = "linux")]
use crate::kernels::host_entries::{object_reply, resize_token};
use crate::kernels::host_input::stdin_reply_fits;
pub(crate) use crate::kernels::host_input::stream_errno;
use crate::kernels::host_load::load_splits;
use crate::kernels::host_stack::{
    call_prefix, caller_slots, frame_target, replace_thread, thread_baseline, thread_prefix,
    transfer_prefix,
};
#[cfg(target_os = "linux")]
use crate::kernels::host_stack::{callback_target, worker_room};
use crate::kernels::host_threads::continuation_boundary;
use crate::stdlib::{as_float, integer};
use Value::*;
pub(super) use host_reply::Reply;

#[cfg(target_os = "linux")]
#[derive(Clone, Copy)]
#[repr(u8)]
pub(super) enum ParserCode {
    Initial,
    FinishEmpty,
    Grow,
    FinishTwoIntegers,
}
use std::{
    cell::RefCell,
    io::{Read, Write},
    ops::ControlFlow,
    rc::Rc,
};

use super::test_memory::LIBRARIES;
#[cfg(target_os = "linux")]
#[path = "host_files.rs"]
mod host_files;

const WRAP_ENTRY: &str = "coroutine.wrap closure";

// A native FILE callback may make nested API requests before returning
// the result of the interrupted stdio operation.
struct FileReply {
    name: &'static str,
    #[cfg(target_os = "linux")]
    marker: bool,
    received: Option<(i64, i64, Vec<u8>)>,
}

#[derive(Default)]
pub(super) struct LoadScope {
    pub(super) source: Option<Rc<Vec<u8>>>,
    pub(super) cache: Option<(usize, usize, u64)>,
    #[cfg(target_os = "linux")]
    contiguous_thread: Option<usize>,
    #[cfg(target_os = "linux")]
    loaded: bool,
}

pub(super) struct Peer {
    #[cfg(target_os = "linux")]
    pub(super) windows: super::host_windows::Windows,
    #[cfg(target_os = "linux")]
    files: std::collections::HashMap<i64, usize>,
    #[cfg(target_os = "linux")]
    caller_userdata: std::collections::HashSet<i64>,
    catalog: usize,
    pub(super) templates: Vec<bool>,
    string_mt: usize,
    #[cfg(target_os = "linux")]
    file_methods: usize,
    natives: Vec<&'static str>,
    // Keep the raised object distinct from a message handler's result.
    allocation_error: std::rc::Weak<Vec<u8>>,
    external: Vec<(Handle, std::rc::Weak<Vec<u8>>, bool)>,
    copies: host_copies::Copies,
    // C protected loads can nest within a reader.
    pub(super) loads: Vec<LoadScope>,
    pub(super) custom_allocator: bool,
    pub(super) extra_string_kib: u32,
    streams: std::collections::HashMap<i64, host_random::Stream>,
    patterns: std::collections::HashMap<i64, host_gmatch::IteratorFn>,
    thread_handles: std::collections::HashSet<usize>,
    // The bool identifies an active C lua_gc request.
    gc_top: Option<(usize, bool)>,
    #[cfg(target_os = "linux")]
    api_concat_depth: Option<usize>,
    stack_bytes: std::collections::HashMap<usize, (usize, usize)>,
    // Coroutine and stack prefix beneath a direct host call.
    call_bases: Vec<(usize, usize)>,
    // Only collectable slots below a direct call. Each is inserted
    // before its callee during an incremental propagation snapshot.
    pub(super) call_roots: Vec<(usize, usize, Value)>,
    identities: std::collections::BTreeMap<super::gc::Object, i64>,
    next_identity: i64,
    released_identities: Vec<i64>,
    #[cfg(target_os = "linux")]
    upvalue_cells:
        std::collections::BTreeMap<*const RefCell<Value>, (i64, std::rc::Weak<RefCell<Value>>)>,
    #[cfg(target_os = "linux")]
    next_upvalue_cell: i64,
    #[cfg(target_os = "linux")]
    released_upvalue_cells: Vec<i64>,
    pub(super) swept: bool,
    pub(super) disposed: Vec<i64>,
    pub(super) closing: std::collections::HashMap<usize, Vec<usize>>,
    // Values use the GC-visible thread slot map. The remaining metadata
    // shares the lifetime of the enclosing, suspended C request.
    parked: std::collections::HashMap<usize, (String, Vec<super::Slot>)>,
    pub(super) objects: std::collections::HashMap<usize, (Handle, usize, usize)>,
}

impl Peer {
    pub(super) fn gc_prefix(&self, thread: usize, frames: usize) -> usize {
        let prefix = thread_prefix(&self.call_bases, thread);
        caller_slots(&self.call_bases, thread, prefix, frames)
    }

    // Count all initial stacks, including those without a C handle.
    // A reset can shrink a stack below its initial 40 slots.
    pub(super) fn thread_cost(&self, threads: &super::coroutine::Threads) -> u128 {
        let mut total = thread_baseline(threads.test_count() - 1);
        for (&id, &(bytes, frames)) in &self.stack_bytes {
            if threads.has_thread(id) {
                total = replace_thread(total, bytes, frames);
            }
        }
        total
    }

    pub(super) fn is_external(&self, value: &Rc<Vec<u8>>) -> bool {
        self.external
            .iter()
            .any(|(_, weak, _)| weak.as_ptr() == Rc::as_ptr(value))
    }

    pub(super) fn string_exports(&self) -> impl Iterator<Item = (usize, Option<super::ByteKey>)> {
        self.copies.lengths()
    }

    pub(super) fn external_layout(&self) -> impl Iterator<Item = (*const Vec<u8>, bool)> {
        self.external
            .iter()
            .map(|(_, weak, owned)| (weak.as_ptr(), *owned))
    }

    // Wire IDs 0 and 2 denote non-objects and light functions. An object
    // slot can be reused before its old release reaches the client.
    fn identity(&mut self, object: super::gc::Object) -> Result<i64> {
        if let Some(&id) = self.identities.get(&object) {
            return Ok(id);
        }
        let id = self
            .next_identity
            .checked_add(1)
            .ok_or("too many C identities")?;
        self.next_identity = id;
        self.identities.insert(object, id);
        Ok(id)
    }

    pub(super) fn record_sweep(&mut self) {
        self.swept = true;
        #[cfg(target_os = "linux")]
        self.upvalue_cells.retain(|_, (id, slot)| {
            if slot.strong_count() != 0 {
                return true;
            }
            self.released_upvalue_cells.push(*id);
            false
        });
    }

    pub(super) fn forget_identity(&mut self, object: super::gc::Object) {
        if let super::gc::Object::Table(id) = object
            && let Some(hidden) = self.templates.get_mut(id)
        {
            *hidden = false;
        }
        if let Some(id) = self.identities.remove(&object) {
            self.released_identities.push(id);
        }
    }
}

#[path = "host_control.rs"]
mod host_control;
#[path = "host_copies.rs"]
mod host_copies;
#[path = "host_debug.rs"]
mod host_debug;
pub(super) use host_debug::unchanged;
#[path = "host_display.rs"]
mod host_display;
#[path = "host_gmatch.rs"]
mod host_gmatch;
#[path = "host_libraries.rs"]
mod host_libraries;
#[path = "host_lines.rs"]
mod host_lines;
#[path = "host_random.rs"]
mod host_random;
#[path = "host_strings.rs"]
mod host_strings;
pub(crate) const MAX: usize = 1_000_000;

#[cfg(target_os = "linux")]
thread_local! {
    static HOOK_POLL: std::cell::OnceCell<HookPoll> = const { std::cell::OnceCell::new() };
    static CHANNEL: std::cell::OnceCell<std::os::unix::net::UnixStream> = const { std::cell::OnceCell::new() };
}

#[cfg(target_os = "linux")]
struct HookPoll {
    pending: extern "C" fn(usize) -> i32,
    token: usize,
    low: usize,
    high: usize,
}

#[cfg(target_os = "linux")]
pub(super) fn worker_has_room(here: usize) -> bool {
    HOOK_POLL.with(|cell| cell.get().is_some_and(|p| worker_room(p.low, p.high, here)))
}

#[cfg(target_os = "linux")]
impl Lua {
    /// Internal entry point for the adapter's dedicated pthread. The build
    /// selects the Rust symbol from the matching archive. No foreign address
    /// is dereferenced here. The caller owns the descriptor after publication.
    #[doc(hidden)]
    pub extern "C" fn lunox_host_entry(
        ready: extern "C" fn(usize, i32),
        token: usize,
        pending: extern "C" fn(usize) -> i32,
        state: usize,
        low: usize,
        high: usize,
    ) {
        use std::os::{fd::IntoRawFd, unix::net::UnixStream};
        let mut published = false;
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let Ok((client, vm)) = UnixStream::pair() else {
                return;
            };
            if CHANNEL.with(|ch| ch.set(vm)).is_err() {
                return;
            }
            if HOOK_POLL
                .with(|cell| {
                    cell.set(HookPoll {
                        pending,
                        token: state,
                        low,
                        high,
                    })
                })
                .is_err()
            {
                return;
            }
            published = true;
            ready(token, client.into_raw_fd());
            let _ = Self::serve_c_host();
        }));
        if !published {
            ready(token, -1)
        }
    }
}

fn receive() -> std::io::Result<(String, i64, i64, Vec<u8>)> {
    #[cfg(target_os = "linux")]
    if let Some(result) = CHANNEL.with(|ch| ch.get().map(read_request)) {
        return result;
    }
    read_request(std::io::stdin().lock())
}

fn read_request(mut input: impl Read) -> std::io::Result<(String, i64, i64, Vec<u8>)> {
    let mut h = [0; 40];
    input.read_exact(&mut h)?;
    let word = |n: usize| i64::from_le_bytes(h[n..n + 8].try_into().unwrap());
    let n = usize::try_from(word(32)).map_err(|_| std::io::Error::other("invalid frame length"))?;
    let mut data = Vec::new();
    data.try_reserve_exact(n).map_err(std::io::Error::other)?;
    data.resize(n, 0);
    input.read_exact(&mut data)?;
    Ok((
        String::from_utf8_lossy(&h[..16])
            .trim_end_matches('\0')
            .to_string(),
        word(16),
        word(24),
        data,
    ))
}
fn send(reply: Reply, value: i64, data: &[u8]) -> Result<()> {
    let status = reply as i64;
    #[cfg(target_os = "linux")]
    if let Some(result) = CHANNEL.with(|ch| {
        ch.get()
            .map(|socket| write_reply(socket, status, value, data))
    }) {
        return result;
    }
    write_reply(std::io::stdout().lock(), status, value, data)
}

pub(super) fn read_stream(stream: &[u8], request: i64) -> std::io::Result<Vec<u8>> {
    send(Reply::Input, request, stream).map_err(std::io::Error::other)?;
    let (op, error, _, chunk) = receive()?;
    if op != "stdin" {
        return Err(std::io::Error::other("invalid input reply"));
    }
    input_result(request, error, chunk)
}

fn input_result(request: i64, error: i64, chunk: Vec<u8>) -> std::io::Result<Vec<u8>> {
    if !stdin_reply_fits(request, chunk.len()) {
        return Err(std::io::Error::other("invalid input reply"));
    }
    if error != 0 {
        return Err(std::io::Error::from_raw_os_error(stream_errno(error)));
    }
    Ok(chunk)
}

fn write_reply(mut out: impl Write, status: i64, value: i64, data: &[u8]) -> Result<()> {
    let mut write = || -> std::io::Result<()> {
        for w in [status, value, data.len() as i64] {
            out.write_all(&w.to_le_bytes())?
        }
        out.write_all(data)?;
        out.flush()
    };
    write().map_err(|e| e.to_string())
}

fn kind(v: &Value) -> i64 {
    match v {
        Nil => 0,
        Bool(_) => 1,
        UpvalueId(_) => 2,
        Int(_) | Float(_) => 3,
        Bytes(_) => 4,
        Table(_) => 5,
        Native(_) | Function(_) => 6,
        Userdata(_) => 7,
        Thread(_) => 8,
    }
}

fn reserve_stack(s: &mut ApiStack, prefix: usize, n: i64, capacity: i64) -> i64 {
    let (Ok(extra), Ok(capacity)) = (usize::try_from(n), usize::try_from(capacity)) else {
        return 0;
    };
    let Some(target) = frame_target(prefix, s.values.len(), extra, capacity) else {
        return 0;
    };
    if s.values.try_reserve_exact(extra).is_err() {
        0
    } else if target > capacity {
        target as i64
    } else {
        1
    }
}

fn count(n: i64) -> Result<usize> {
    usize::try_from(n)
        .ok()
        .filter(|&n| n <= MAX)
        .ok_or_else(|| "stack overflow".into())
}

impl Lua {
    /// Run a trusted C client session on the worker's standard streams.
    /// Do not multiplex other input or output on these streams.
    pub fn serve_c_host() -> Result<()> {
        let mut vm = Self::new();
        // Embedders do not enter through the command driver's two calls.
        vm.native_depth = 0;
        // Only the standalone CLI explicitly selects generational GC.
        vm.control_gc(&[bytes("incremental")])?;
        let mut s = ApiStack::new(&[], vec![])?;
        s.registry = Table(vm.registry);
        // luaL_newstate starts with empty globals. Keep library objects rooted
        // independently until the caller explicitly opens them.
        vm.enable_os();
        vm.temporary_workspace(true);
        // Assign the same one-based native IDs in every state before the
        // client can change any library tables. Include functions returned
        // by iterators or installed lazily, absent from the initial tables.
        let mut natives = vec![
            "ipairsaux",
            "utf8.codes.strict",
            "utf8.codes.lax",
            host_gmatch::NAME,
            host_lines::NAME,
            WRAP_ENTRY,
        ];
        for table in &vm.tables {
            for (_, value) in table.stored_entries() {
                if let Native(name) = value {
                    natives.push(*name);
                }
            }
        }
        natives.sort_unstable();
        natives.dedup();
        let string_mt = vm
            .raw_metatable(&bytes(""))
            .ok_or("missing string metatable")?;
        vm.roots.value(&Table(string_mt));
        vm.set_raw_metatable(&bytes(""), None);
        #[cfg(target_os = "linux")]
        let file_methods = {
            let mt = vm
                .raw_metatable(&Userdata(vm.stdout_id))
                .ok_or("missing file metatable")?;
            let methods = table_id(vm.get_literal(mt, b"__index"))?;
            vm.roots.value(&Table(methods));
            if CHANNEL.with(|ch| ch.get().is_some()) {
                // The bootstrap streams are internal routing targets.
                // Only the handles published by luaopen_io run guest finalizers.
                let io = table_id(vm.get_literal(0, b"io"))?;
                for key in [b"stdin".as_slice(), b"stdout", b"stderr"] {
                    vm.set_raw_metatable(&vm.get_literal(io, key), None);
                }
                // Clearing a metatable does not undo its registration.
                // No guest has run yet. The only registrations so far
                // belong to the private stdin, stdout and stderr slots.
                vm.finalizers = Default::default();
            }
            methods
        };
        let saved = vm.alloc();
        vm.peer = Some(Box::new(Peer {
            catalog: saved,
            templates: (0..vm.tables.len())
                .map(|id| id != 0 && id != vm.registry)
                .collect(),
            string_mt,
            #[cfg(target_os = "linux")]
            file_methods,
            natives,
            allocation_error: std::rc::Weak::new(),
            external: vec![],
            copies: host_copies::Copies::initial()?,
            loads: Vec::new(),
            custom_allocator: false,
            extra_string_kib: 0,
            #[cfg(target_os = "linux")]
            files: Default::default(),
            #[cfg(target_os = "linux")]
            caller_userdata: Default::default(),
            streams: Default::default(),
            patterns: Default::default(),
            thread_handles: Default::default(),
            gc_top: None,
            #[cfg(target_os = "linux")]
            api_concat_depth: None,
            stack_bytes: Default::default(),
            #[cfg(target_os = "linux")]
            windows: super::host_windows::Windows::default(),
            call_bases: Vec::new(),
            call_roots: Vec::new(),
            // The client reserves these two addresses before publishing
            // the state. Keep the ordinals synchronized with init_roots.
            identities: [
                (super::gc::Object::Table(vm.registry), 3),
                (super::gc::Object::Table(0), 4),
            ]
            .into(),
            next_identity: 4,
            released_identities: vec![],
            #[cfg(target_os = "linux")]
            upvalue_cells: Default::default(),
            #[cfg(target_os = "linux")]
            next_upvalue_cell: 0,
            #[cfg(target_os = "linux")]
            released_upvalue_cells: vec![],
            swept: false,
            disposed: vec![],
            closing: Default::default(),
            parked: Default::default(),
            objects: Default::default(),
        }));
        vm.tables[vm.modules[2]] = super::TableSlot::default();
        vm.isolate_globals(saved);
        vm.roots.value(&Table(saved));
        for k in ["_LOADED", "_PRELOAD", "_IO_output"] {
            let value = vm.get(vm.registry, bytes(k));
            vm.roots.value(&value);
        }
        // Drop the bootstrap library keys and their spare hash capacity.
        // Registry slot four must trigger the first public array growth.
        vm.tables[vm.registry].clear();
        vm.tables[vm.registry].reserve(3, 0)?;
        vm.set(vm.registry, Key::Int(1), Bool(false));
        vm.set(vm.registry, Key::Int(2), Table(0));
        vm.set(vm.registry, Key::Int(3), Thread(0));
        s.status = "ROOT".into();
        vm.host_session(&mut s)?;
        let exit = vm.take_exit_request();
        if let Some(request) = exit
            && !request.close
        {
            return send(Reply::Exit, request.status, &[]);
        }
        let (output, final_exit) = vm.close_with_exit();
        if !output.is_empty() {
            send(Reply::Output, 0, &output)?
        }
        if let Some(request) = final_exit.or(exit) {
            return send(Reply::ExitClose, request.status, &[]);
        }
        send(Reply::Done, 0, &[])
    }
    #[cfg(target_os = "linux")]
    pub(super) fn host_wrapper(&mut self, function: usize, thread: usize) -> Result<()> {
        self.capture_native(function, WRAP_ENTRY, Thread(thread))
    }

    fn native_id(&self, name: &str) -> Result<i64> {
        let index = self
            .peer
            .as_ref()
            .ok_or("no host")?
            .natives
            .binary_search(&name)
            .map_err(|_| "unknown builtin")?;
        native_handle(index).ok_or_else(|| "too many C builtins".into())
    }

    fn capture_native(&mut self, function: usize, name: &str, state: Value) -> Result<()> {
        let handle = self.native_id(name)?;
        #[cfg(target_os = "linux")]
        self.host_register_object(super::gc::Object::Function(function), [1, 1], None)?;
        self.callbacks.insert(function, Callback::Peer(handle));
        self.callback_slots
            .insert(function, vec![Rc::new(RefCell::new(state))]);
        Ok(())
    }

    // Only the standard wrapper consumes these operands. Its thread
    // is resolved from the live cell after the call hook, not here.
    pub(super) fn is_host_wrapper(&self, function: usize) -> bool {
        matches!(self.callbacks.get(&function), Some(Callback::Peer(handle))
            if *handle < 0 && self.native_id(WRAP_ENTRY) == Ok(*handle))
    }

    // lua_setupvalue can redirect a wrapper before or after a yield.
    // A native clone owns different cells, even when it resumes the same
    // thread. Resolve the thread once, as luaB_auxwrap does on entry.
    fn call_host_wrapper(
        &mut self,
        cells: &[super::Slot],
        args: Values,
        caller: Option<super::gc::Mark>,
    ) -> Result<Values> {
        let slot = cells.first().ok_or("missing wrapped coroutine")?;
        let Thread(id) = slot.borrow().clone() else {
            return Err("thread expected".into());
        };
        if let Some(caller) = caller {
            self.transfer_resume(id, caller);
        }
        self.resume_wrapped_from(id, args, Some(cells))
    }

    #[cfg(target_os = "linux")]
    pub(super) fn callback_space(
        &mut self,
        id: usize,
        prefix: usize,
        values: usize,
    ) -> Result<bool> {
        let peer = self.peer.as_ref().ok_or("no host")?;
        let bytes = peer.stack_bytes.get(&id).map_or(720, |sizes| sizes.0);
        let capacity = (bytes / 16).checked_sub(5).ok_or("invalid stack size")?;
        let target = callback_target(prefix, values, capacity).ok_or("stack overflow")?;
        if target == capacity {
            return Ok(true);
        }
        self.grow_host_stack(id, target)
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_call_reentered(&self) -> bool {
        self.peer.as_ref().is_some_and(|peer| {
            peer.call_bases.len() > 1
                && peer
                    .call_bases
                    .last()
                    .is_some_and(|(id, _)| *id == self.threads.current)
        })
    }

    pub(super) fn host_callback(
        &mut self,
        handle: i64,
        id: usize,
        args: Values,
        caller: super::gc::Mark,
    ) -> Result<Values> {
        if handle < 0 {
            // Bound library functions never enter the client callback path.
            #[cfg(target_os = "linux")]
            if self.peer.as_ref().is_some_and(|peer| peer.custom_allocator) {
                self.host_enter_frames()?;
            }
            let name = *self
                .peer
                .as_ref()
                .ok_or("no host")?
                .natives
                .get(count(!handle)?)
                .ok_or("invalid host builtin")?;
            if matches!(name, host_lines::NAME | WRAP_ENTRY) {
                let slots = self
                    .callback_slots
                    .get(&id)
                    .ok_or("missing closure cells")?
                    .clone();
                return if name == WRAP_ENTRY {
                    self.call_host_wrapper(&slots, args, Some(caller))
                } else {
                    self.call_lines(&slots, args.first())
                };
            }
            let pattern = name == host_gmatch::NAME;
            let state = self
                .callback_slots
                .get(&id)
                .and_then(|slots| slots.get(if pattern { 2 } else { 0 }))
                .ok_or("missing builtin state")?;
            if host_libraries::package_entry(name) {
                let cell = state.clone();
                return self.call_package(name, &cell, &args);
            }
            let state = state.borrow().clone();
            if pattern {
                return self.call_gmatch(state, &args);
            }
            // Captured random closures run here without a host_finish
            // round trip. Both append results above all input arguments.
            let results = self.call_random(name, state, &args)?;
            if self.debug_state.hook_mask & 2 != 0
                && !self.debug_state.busy
                && self.debug_state.stack.last() == Some(&Function(id))
                && let Some(frame) = self.debug_state.locals.last_mut()
            {
                let temporary: Rc<str> = Rc::from("(C temporary)");
                let slots = Rc::make_mut(&mut frame.bindings);
                slots.clear();
                slots.extend(
                    args.into_iter()
                        .map(|value| (temporary.clone(), Rc::new(RefCell::new(value)))),
                );
            }
            return Ok(results);
        }
        let mut s = ApiStack::new(&[], vec![])?;
        if args.len() > MAX {
            return Err("stack overflow".into());
        }
        // Direct requests park a function position in call_bases. A
        // fresh resume checked its complete base before moving arguments.
        #[cfg(target_os = "linux")]
        {
            let thread = self.threads.current;
            let prefix = thread_prefix(&self.peer.as_ref().unwrap().call_bases, thread);
            if prefix != 0 && !self.callback_space(thread, prefix, args.len())? {
                self.host_forget_frames();
                self.host_quota_error()?;
            }
        }
        s.values = args;
        s.registry = Table(self.registry);
        s.upvalues = self.callback_slots[&id].clone();
        let [levels, peak] = self.host_call_levels();
        let mut entry = [0; 24];
        for (field, value) in
            entry
                .as_chunks_mut::<8>()
                .0
                .iter_mut()
                .zip([self.threads.current, levels, peak])
        {
            field.copy_from_slice(&(value as i64).to_le_bytes());
        }
        send(Reply::Call, handle, &entry)?;
        // Each request now traces the current row, including any edits.
        self.roots.restore(caller);
        self.roots.value(&Function(id));
        self.host_callback_session(&mut s, vec![])
    }
    pub(super) fn host_allocation_error(&self, error: &Value) -> bool {
        matches!(error, Bytes(s) if self.peer.as_ref().is_some_and(|peer| {
            peer.allocation_error.as_ptr() == Rc::as_ptr(s)
        }))
    }
    pub(super) fn host_error_dispatch(status: i64) -> Reply {
        match status {
            5 => Reply::ResumeHandler,
            4 => Reply::ResumeMemory,
            _ => Reply::ResumeError,
        }
    }
    pub(super) fn host_error_status(&mut self, error: &Value, exhausted: bool) -> i64 {
        let oom = self.host_allocation_error(error);
        self.peer.as_mut().unwrap().allocation_error = std::rc::Weak::new();
        if exhausted {
            5
        } else if oom {
            4
        } else {
            2
        }
    }
    fn mark_allocation_error(&mut self, message: &Rc<Vec<u8>>) {
        self.peer.as_mut().unwrap().allocation_error = Rc::downgrade(message);
        // Lua skips the message handler on a memory error.
        if let Some(handler) = &mut self.close_handler {
            handler.transformed = true;
        }
    }
    // An external string with the same bytes is a distinct error.
    fn host_memory_message(&self, message: &Rc<Vec<u8>>) -> bool {
        message.as_slice() == b"not enough memory"
            && !self.peer.as_ref().unwrap().is_external(message)
    }

    pub(super) fn host_thrown_value(&mut self, value: &Value) {
        if let Bytes(message) = value
            && self.host_memory_message(message)
        {
            self.mark_allocation_error(message);
        }
    }

    fn host_finish(
        &mut self,
        s: &mut ApiStack,
        results: i64,
        closing: Vec<usize>,
        has_record: bool,
    ) -> Result<Values> {
        // The client can refuse the callback's own record on entry.
        #[cfg(target_os = "linux")]
        if results == -5 {
            self.host_forget_frames();
        }
        // Lua 5.5.1 lua_error treats its interned memory message specially.
        // External strings are never interned, even for the same bytes.
        // A failed diagnostic reservation uses one temporary transport
        // slot. An explicit lua_error can throw the same interned message.
        // Only the client knows which jump path delivered the slot.
        // Another failed coroutine can retain this same interned string.
        let allocation_failed = results == -5;
        let outcome = if results < 0 {
            let error = s.get(-1);
            self.host_thrown_value(&error);
            self.raise(error)
        } else {
            let start =
                transfer_prefix(s.values.len(), count(results)?).ok_or("invalid result count")?;
            // Lua's return transfer starts at the first result, above
            // all surviving C stack slots. Preserve their actual values
            // for lua_getlocal, including arguments to a continuation.
            if start != 0
                && self.debug_state.hook_mask & 2 != 0
                && !self.debug_state.busy
                && let Some(Function(id)) = self.debug_state.stack.last()
                && matches!(self.callbacks.get(id), Some(Callback::Peer(h)) if *h > 0)
                && let Some(frame) = self.debug_state.locals.last_mut()
            {
                let temporary: Rc<str> = Rc::from("(C temporary)");
                let slots = Rc::make_mut(&mut frame.bindings);
                slots.clear();
                slots.extend(
                    s.values[..start]
                        .iter()
                        .map(|value| (temporary.clone(), Rc::new(RefCell::new(value.clone())))),
                );
            }
            if closing.is_empty() {
                return Ok(s.values.split_off(start));
            }
            Ok(s.values[start..].to_vec())
        };
        let resetting = self.threads.closing_self();
        if results < 0 && self.debug_state.guards.is_some() && (resetting || self.unrecoverable()) {
            // lua_resume exposes the innermost failed frame. Keep its
            // stack even when it has no pending close method. A self-close
            // bypasses every protection boundary and discards that stack.
            let rows = &self.debug_state.stack;
            let innermost = !self.threads.unwinding()
                && (s.status == "HOOK"
                    || matches!(rows.last(), Some(Function(id))
                        if matches!(self.callbacks.get(id), Some(Callback::Peer(h)) if *h > 0)));
            // A self-close has already dropped the debug slots.
            let index = if resetting {
                None
            } else if s.status == "HOOK" {
                rows.len().checked_sub(1)
            } else {
                self.failed_callback_index()
            };
            if !resetting {
                if has_record {
                    // Commit only unprotected errors. A pcall can recover and
                    // immediately reuse the record of its failed callee.
                    send(Reply::RetainFrame, self.threads.current as i64, &[])?;
                }
                if !innermost || allocation_failed {
                    // The forwarded callee error and client_oom's own
                    // slot are not caller temporaries.
                    s.values.pop();
                }
            }
            if !resetting || !closing.is_empty() {
                let stack = std::mem::replace(s, ApiStack::new(&[], vec![])?);
                self.retain_row(stack, closing, index.unwrap_or(0));
            }
            return outcome;
        }
        if closing.is_empty() {
            return outcome;
        }
        // Keep the returning callback's record busy until its last
        // implicit closer completes, including across nested yields.
        let returning = has_record && results >= 0;
        if returning {
            send(Reply::RetainFrame, self.threads.current as i64, &[])?;
        }
        // Preserve the return list even if a closer calls the collector.
        let mark = self.roots.mark();
        self.roots.host_stack(s);
        let result = if results >= 0
            && (self.threads.yield_depth != Some(self.depth) || self.debug_state.busy)
        {
            // A synchronous return copies its result suffix after __close.
            let start = s.values.len() - results as usize;
            self.host_close_slots(s, closing)
                .map(|()| s.values.split_off(start))
        } else {
            let values = closing
                .into_iter()
                .map(|slot| (slot as i64, s.get(slot as i64)))
                .collect();
            self.finish_api(s, values, outcome)
        };
        self.roots.restore(mark);
        if returning {
            super::test_api::ApiContinuation::finish_held(self)?;
        }
        // lua_close runs all remaining close methods and discards errors.
        if result.is_err() && self.debug_state.stack.is_empty() {
            self.pending_error = None;
            return Ok(vec![]);
        }
        result
    }
    pub(super) fn host_cancel_frame(&self, handle: i64) -> Result<()> {
        let tid = i64::try_from(self.threads.current).map_err(|_| "invalid callback thread")?;
        send(Reply::CancelFrame, handle, &tid.to_le_bytes())
    }

    pub(super) fn host_release_frame(&self) -> Result<()> {
        send(Reply::ReleaseFrame, self.threads.current as i64, &[])
    }

    pub(super) fn host_continue(
        &mut self,
        s: &mut ApiStack,
        closing: Vec<usize>,
        handle: i64,
        dispatch: Reply,
        args: Values,
    ) -> Result<Values> {
        if s.values.len().saturating_add(args.len()) > MAX {
            s.values.push(bytes("stack overflow"));
            return self.host_finish(s, -1, closing, false);
        }
        s.values.extend(args);
        send(
            dispatch,
            handle,
            &(self.threads.current as i64).to_le_bytes(),
        )?;
        self.host_callback_session(s, closing)
    }

    fn host_callback_session(&mut self, s: &mut ApiStack, closing: Vec<usize>) -> Result<Values> {
        let depth = self.native_depth;
        let result = self.host_callback_scope(s, closing);
        self.native_depth = depth;
        result
    }

    // Direct calls already park the callee's function slot. A resumed
    // callback instead gets its own base, including any pre-resume
    // values. A nested call sees this base even after a continuation.
    fn host_callback_scope(&mut self, s: &mut ApiStack, closing: Vec<usize>) -> Result<Values> {
        let id = self.threads.current;
        let resumed = self.debug_state.guards.is_some();
        let peer = self.peer.as_mut().ok_or("no host")?;
        if !resumed || thread_prefix(&peer.call_bases, id) != 0 {
            return self.host_run(s, closing, None);
        }
        peer.call_bases.push((id, self.threads.resumed_prefix(id)));
        let outcome = self.host_run(s, closing, None);
        self.peer.as_mut().unwrap().call_bases.pop();
        outcome
    }
    // A yielding call unwinds the original C invocation. A protected error
    // in a yieldable function also resumes through k, even without a yield.
    fn host_callk(
        &mut self,
        s: &mut ApiStack,
        closing: &mut Vec<usize>,
        protected: bool,
        nargs: i64,
        results: i64,
        continuation: (i64, i64),
    ) -> Result<(i64, Values)> {
        let (handle, errslot) = continuation;
        if handle <= 0 {
            return Err("invalid continuation".into());
        }
        let handler = s.pop()?;
        let base = s
            .values
            .len()
            .checked_sub(count(nargs)? + 1)
            .ok_or("missing function")?;
        if results != -1 && base + count(results)? > MAX {
            return Err("stack overflow".into());
        }
        let args = s.values.split_off(base + 1);
        let target = s.pop()?;
        let handler = (handler != Nil).then_some(handler);
        let previous = std::mem::take(&mut self.handler_exhausted);
        let call = |vm: &mut Self, slots: Option<&super::locals::Bindings>| {
            let prefix = slots.map(|slots| (vm.debug_state.locals.len() - 1, slots.clone()));
            let handler_slot = count(errslot)
                .ok()
                .and_then(|ordinal| ordinal.checked_sub(1))
                .and_then(|index| slots?.get(index))
                .map(|(_, cell)| cell.clone());
            let result = vm.host_nested_call(target, args, handler, handler_slot, protected)?;
            Ok((result, prefix))
        };
        let result = if s.values.is_empty() {
            // All request operands have moved into the protected call.
            self.roots.clear_host_stack(s);
            call(self, None)
        } else {
            self.with_host_slot_view(s, call)
        };
        let exhausted = std::mem::replace(&mut self.handler_exhausted, previous);
        let ((paused, mut values), prefix) = result?;
        if paused {
            let slots = std::mem::replace(s, ApiStack::new(&[], vec![])?);
            let frame = super::test_api::ApiContinuation::peer_call(
                self,
                slots,
                prefix,
                std::mem::take(closing),
                handle,
                results,
                protected,
            );
            self.threads.api_request = Some((None, Box::new(frame)));
            self.debug_state.native_yield = true;
            return Ok((1, values));
        }
        if values.is_empty() || values.remove(0) != Bool(true) {
            let error = at(&values, 0);
            let status = self.host_error_status(&error, exhausted);
            s.values.push(error);
            return Ok((status, vec![]));
        }
        if results >= 0 {
            values.resize(count(results)?, Nil)
        }
        s.values.extend(values);
        Ok((0, vec![]))
    }
    // Poll only the C client's atomic latch at instruction boundaries.
    // The call to the client for the actual updates is a cold path.
    #[inline]
    pub(super) fn host_poll_hooks(&mut self) -> Result<bool> {
        #[cfg(target_os = "linux")]
        if HOOK_POLL.with(|cell| cell.get().is_some_and(|p| (p.pending)(p.token) != 0)) {
            return self.host_apply_hooks();
        }
        Ok(true)
    }

    #[cfg(target_os = "linux")]
    #[cold]
    fn host_apply_hooks(&mut self) -> Result<bool> {
        send(Reply::PollHooks, 0, &[])?;
        loop {
            let (op, tid, handle, data) = receive().map_err(|e| e.to_string())?;
            if op == "hookdone" {
                return Ok(tid == 0);
            }
            if op != "hookchange" {
                return Err("invalid hook update".into());
            }
            let tid = usize::try_from(tid).map_err(|_| "invalid thread")?;
            let fields: [u8; 8] = data.try_into().map_err(|_| "invalid hook data")?;
            let count = i32::from_le_bytes([fields[4], fields[5], fields[6], fields[7]]);
            if self.threads.has_thread(tid) {
                let state = self.threads.debug_for(tid, &mut self.debug_state);
                state.set_host_hook(handle, fields[0], count);
            }
        }
    }

    // Constructors run inside an active guest frame. The C peer can
    // allocate and acknowledge, but must never issue a nested VM request
    // until this exchange completes. No Rust address crosses the channel.
    #[cfg(target_os = "linux")]
    fn host_register_object(
        &mut self,
        object: super::gc::Object,
        layout: [u64; 2],
        child: Option<[u64; 2]>,
    ) -> Result<()> {
        if !CHANNEL.with(|ch| ch.get().is_some()) {
            return Ok(());
        }
        self.host_enter_frames()?;
        let status = match object {
            super::gc::Object::Table(_) => Reply::NewTable,
            super::gc::Object::Function(_) => Reply::NewClosure,
            super::gc::Object::Thread(_) => return Err("unexpected thread".into()),
        };
        let peer = self.peer.as_mut().ok_or("no host")?;
        let wire = peer.identity(object)?;
        let accepted = if let Some(child) = child {
            let mut payload = [0; 32];
            for (slot, field) in payload
                .as_chunks_mut::<8>()
                .0
                .iter_mut()
                .zip(layout.into_iter().chain(child))
            {
                slot.copy_from_slice(&field.to_le_bytes());
            }
            Self::host_reserve(status, wire, &payload)?
        } else {
            Self::host_approve(status, wire, layout)?
        };
        if !accepted {
            peer.identities.remove(&object);
            return self.host_quota_error();
        }
        Ok(())
    }

    #[cfg(target_os = "linux")]
    fn host_approve(status: Reply, wire: i64, layout: [u64; 2]) -> Result<bool> {
        let mut payload = [0; 16];
        payload[..8].copy_from_slice(&layout[0].to_le_bytes());
        payload[8..].copy_from_slice(&layout[1].to_le_bytes());
        Self::host_reserve(status, wire, &payload)
    }

    // Native calls run inside the guest's protected call. Publish only
    // newly created string results, without charging for borrowed values
    // returned by functions such as assert or select.
    #[cfg(target_os = "linux")]
    pub(super) fn host_native_result(&mut self, name: &str, values: &[Value]) -> Result<()> {
        // Only the Lua library publishes this table. The C lua_getinfo
        // descriptor is internal and must not allocate a guest object.
        if name == "debug.getinfo"
            && self.peer.is_some()
            && let [Table(id)] = values
        {
            let fields = self.tables[*id].stored_entries().count();
            return self.host_new_table(*id, 0, fields);
        }
        if self.peer.is_none()
            || !matches!(
                name,
                "type"
                    | "math.type"
                    | "io.type"
                    | "coroutine.status"
                    | "debug.traceback"
                    | "reader.getenv"
                    | "reader.tmpname"
                    | "package.loadlib"
                    | "package.searchpath"
                    | "package.lua_searcher"
                    | "package.native_searcher"
                    | "package.root_searcher"
            )
        {
            return Ok(());
        }
        for value in values {
            self.host_string_result(value)?;
        }
        Ok(())
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_string_result(&mut self, value: &Value) -> Result<()> {
        if let (Some(peer), Bytes(text)) = (&self.peer, value)
            && peer.custom_allocator
        {
            self.host_string_handle(text)?;
        }
        Ok(())
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_fixed_literals(
        &mut self,
        literals: crate::chunk::FixedLiterals,
    ) -> Result<()> {
        if !CHANNEL.with(|ch| ch.get().is_some()) {
            return Ok(());
        }
        for (offset, text) in literals {
            send(
                Reply::FixedLiteral,
                offset as i64,
                &(text.len() as i64).to_le_bytes(),
            )?;
            let (op, id, _, data) = receive().map_err(|e| e.to_string())?;
            if op != "literalready" || !data.is_empty() {
                return Err("invalid fixed literal reply".into());
            }
            if id == -1 {
                continue;
            }
            if id == 0 {
                return self.host_quota_error();
            }
            let handle = Handle::new(id).ok_or("invalid external handle")?;
            let peer = self.peer.as_mut().ok_or("no host")?;
            peer.external.push((handle, Rc::downgrade(&text), false));
        }
        Ok(())
    }

    #[cfg(target_os = "linux")]
    fn host_string_handle(&mut self, text: &Rc<Vec<u8>>) -> Result<i64> {
        let peer = self.peer.as_mut().ok_or("no host")?;
        if let Some((handle, _, _)) = peer
            .external
            .iter()
            .find(|(_, weak, _)| weak.as_ptr() == Rc::as_ptr(text))
        {
            return Ok(handle.wire(Kind::External));
        }
        self.host_copy_string(text, Some(text))
    }

    #[cfg(target_os = "linux")]
    fn host_copy_string(&mut self, bytes: &[u8], owner: Option<&Rc<Vec<u8>>>) -> Result<i64> {
        if let Some(wire) = self.host_try_copy_string(bytes, owner)? {
            return Ok(wire);
        }
        self.host_quota_error()?;
        Err("not enough memory".into())
    }

    // lua_pushvfstring can return NULL without raising a memory error.
    #[cfg(target_os = "linux")]
    pub(super) fn host_try_copy_string(
        &mut self,
        bytes: &[u8],
        owner: Option<&Rc<Vec<u8>>>,
    ) -> Result<Option<i64>> {
        if !self.host_reserve_frames()? {
            return Ok(None);
        }
        let peer = self.peer.as_mut().ok_or("no host")?;
        let (wire, payload, fresh) = peer.copies.expose_bytes(bytes, owner)?;
        if fresh && !Self::host_reserve(Reply::StringCopy, wire, payload)? {
            peer.copies.forget(wire);
            return Ok(None);
        }
        Ok(Some(wire))
    }

    #[cfg(target_os = "linux")]
    fn host_reserve(status: Reply, wire: i64, payload: &[u8]) -> Result<bool> {
        send(status, wire, payload)?;
        let (op, accepted, _, data) = receive().map_err(|e| e.to_string())?;
        object_reply(wire, accepted, op == "objectready", data.is_empty())
            .ok_or_else(|| "invalid object reply".into())
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_quota_error(&mut self) -> Result<()> {
        let message = Rc::new(b"not enough memory".to_vec());
        self.mark_allocation_error(&message);
        self.raise(Bytes(message)).map(|_| ())
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_prepare_growth(
        &mut self,
        id: usize,
        change: super::storage::Growth<'_>,
    ) -> Result<()> {
        if self.peer.as_ref().is_some_and(|peer| peer.custom_allocator) {
            self.host_enter_frames()?;
        }
        let peer = self.peer.as_ref().ok_or("no host")?;
        let mut approved = None;
        let result = self.tables[id].prepare_with(change, |array, slots| {
            let table = super::gc::Object::Table(id);
            let Some(&wire) = peer.identities.get(&table) else {
                return Ok(());
            };
            if !CHANNEL.with(|ch| ch.get().is_some()) {
                return Ok(());
            }
            let layout = super::storage::capacity_blocks(array, slots);
            let ok = Self::host_approve(Reply::BeginResize, wire, layout)?;
            approved = Some((wire, ok));
            if ok {
                Ok(())
            } else {
                Err("not enough memory".into())
            }
        });
        self.host_finish_resize(approved, result)
    }

    #[cfg(target_os = "linux")]
    fn host_finish_resize(
        &mut self,
        approved: Option<(i64, bool)>,
        result: Result<()>,
    ) -> Result<()> {
        match approved {
            None => (),
            Some((_, false)) => return self.host_quota_error(),
            // No guest code runs during migration. The client retains
            // both allocations until we confirm the Rust reservation.
            Some((wire, true)) => send(Reply::EndResize, resize_token(wire, result.is_ok()), &[])?,
        }
        result
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_new_table(&mut self, id: usize, array: usize, hash: usize) -> Result<()> {
        let layout = super::storage::host_capacity(array, hash)?;
        self.host_register_object(super::gc::Object::Table(id), layout, None)
    }

    // lua_createtable publishes the empty table after the header
    // allocation and before the initial array or hash reservation.
    // A failed resize leaves that first identity available for inspection.
    #[cfg(target_os = "linux")]
    pub(super) fn host_create_table(
        &mut self,
        id: usize,
        array: usize,
        hash: usize,
        args: &[Value],
    ) -> Result<()> {
        if let Err(message) = self.host_new_table(id, 0, 0) {
            self.host_error_frame(|| args.to_vec())?;
            return Err(message);
        }
        if array == 0 && hash == 0 {
            return Ok(());
        }
        let layout = super::storage::host_capacity(array, hash)?;
        let wire = self
            .peer
            .as_ref()
            .and_then(|p| p.identities.get(&super::gc::Object::Table(id)))
            .copied();
        let Some(wire) = wire else {
            return self.tables[id].reserve(array, hash);
        };
        if !Self::host_approve(Reply::BeginResize, wire, layout)? {
            self.host_error_frame(|| args.iter().cloned().chain([Table(id)]).collect())?;
            return self.host_quota_error();
        }
        let result = self.tables[id].reserve(array, hash);
        self.host_finish_resize(Some((wire, true)), result)
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_new_closure(
        &mut self,
        id: usize,
        slots: usize,
        child: Option<(usize, usize)>,
    ) -> Result<()> {
        // Lowering may place the closure at a different index from its
        // source prototype's position in the parent's parser vector.
        let child = child.and_then(|(owner, index)| {
            let wire = self
                .peer
                .as_ref()?
                .identities
                .get(&super::gc::Object::Function(owner))?;
            Some([*wire as u64, index as u64])
        });
        self.host_register_object(super::gc::Object::Function(id), [slots as u64, 0], child)
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_new_parser_closure(
        &mut self,
        id: usize,
        slots: usize,
        anchor: usize,
    ) -> Result<()> {
        let wire = self
            .peer
            .as_ref()
            .and_then(|peer| peer.identities.get(&super::gc::Object::Table(anchor)))
            .ok_or("missing parser anchor")?;
        self.host_register_object(
            super::gc::Object::Function(id),
            [slots as u64, *wire as u64],
            None,
        )
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_parser_child(&mut self, closure: usize, close: bool) -> Result<()> {
        let peer = self.peer.as_ref().ok_or("no host")?;
        let wire = *peer
            .identities
            .get(&super::gc::Object::Function(closure))
            .ok_or("missing parser closure")?;
        let payload = [u8::from(close)];
        if Self::host_reserve(Reply::ParserChild, wire, &payload)? {
            return Ok(());
        }
        self.host_parser_retry()?;
        if Self::host_reserve(Reply::ParserChild, wire, &payload)? {
            return Ok(());
        }
        self.host_quota_error()
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_parser_code(
        &mut self,
        closure: Option<usize>,
        lineinfo: bool,
        operation: ParserCode,
    ) -> Result<()> {
        let wire = if let Some(id) = closure {
            *self
                .peer
                .as_ref()
                .and_then(|peer| peer.identities.get(&super::gc::Object::Function(id)))
                .ok_or("missing parser closure")?
        } else {
            1 // An unpublished C load uses the active reader's prototype.
        };
        let payload = [u8::from(lineinfo) | ((operation as u8) << 1)];
        if Self::host_reserve(Reply::ParserCode, wire, &payload)? {
            return Ok(());
        }
        self.host_parser_retry()?;
        if Self::host_reserve(Reply::ParserCode, wire, &payload)? {
            return Ok(());
        }
        self.host_quota_error()
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_finish_parser(
        &mut self,
        closure: Option<usize>,
        instructions: usize,
        grows_at_eof: bool,
    ) -> Result<()> {
        let peer = self.peer.as_ref().ok_or("no host")?;
        let custom_allocator = peer.custom_allocator;
        let small = (1..=4).contains(&instructions);
        let grows_at_eof = grows_at_eof && instructions == 5;
        let wire = if let Some(id) = closure {
            *peer
                .identities
                .get(&super::gc::Object::Function(id))
                .ok_or("missing parser closure")?
        } else {
            1 // An unpublished C load uses the active reader's prototype.
        };
        // The pointer vector is between line info and _ENV descriptors.
        let count = instructions as u8;
        let initial = [[1, count], [2, count], [4, 1], [3, 1]];
        let vectors: &[[u8; 2]] = if small && custom_allocator {
            &initial
        } else if grows_at_eof && custom_allocator {
            &[[1, 8], [2, 8], [1, 5], [2, 5], [4, 1], [3, 1]]
        } else {
            &[[4, 1]]
        };
        for payload in vectors {
            if !Self::host_reserve(Reply::ParserFinish, wire, payload)? {
                self.host_parser_retry()?;
                if !Self::host_reserve(Reply::ParserFinish, wire, payload)? {
                    return self.host_quota_error();
                }
            }
        }
        if let Some(id) = closure
            && !small
            && !grows_at_eof
            && custom_allocator
        {
            return self.host_parser_upvalues(id, true);
        }
        Ok(())
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_parser_cells(&mut self, slots: &[super::Slot]) -> Result<()> {
        if !self.peer.as_ref().is_some_and(|peer| peer.custom_allocator) {
            return Ok(());
        }
        let mark = self.roots.mark();
        for slot in slots {
            self.roots.slot(slot);
        }
        let result = self.host_reserve_upvalue_cells(slots.iter());
        self.roots.restore(mark);
        result
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_open_cells(&mut self, child: &super::bytevm::ByteFn) -> Result<()> {
        if !CHANNEL.with(|ch| ch.get().is_some()) {
            return Ok(());
        }
        // Inherited descriptors already point at a cell in the enclosing
        // closure. Only a stack descriptor can create a new open cell.
        let locals = child
            .proto
            .upvalues
            .iter()
            .zip(&child.upvalues)
            .filter_map(|(capture, slot)| capture.in_stack.then_some(slot));
        self.host_reserve_upvalue_cells(locals)
    }

    #[cfg(target_os = "linux")]
    fn host_reserve_upvalue_cells<'a>(
        &mut self,
        slots: impl Iterator<Item = &'a super::Slot>,
    ) -> Result<()> {
        for slot in slots {
            let peer = self.peer.as_mut().ok_or("no host")?;
            let key = Rc::as_ptr(slot);
            // The identity is the register cell, not the capturing closure.
            if peer.upvalue_cells.contains_key(&key) {
                continue;
            }
            let id = peer
                .next_upvalue_cell
                .checked_add(1)
                .ok_or("upvalue cell limit")?;
            peer.next_upvalue_cell = id;
            if !Self::host_reserve(Reply::UpvalueCell, id, &[])? {
                self.host_parser_retry()?;
                if !Self::host_reserve(Reply::UpvalueCell, id, &[])? {
                    return self.host_quota_error();
                }
            }
            self.peer
                .as_mut()
                .unwrap()
                .upvalue_cells
                .insert(key, (id, Rc::downgrade(slot)));
        }
        Ok(())
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_parser_upvalues(&mut self, closure: usize, finish: bool) -> Result<()> {
        let peer = self.peer.as_ref().ok_or("no host")?;
        if !peer.custom_allocator {
            return Ok(());
        }
        let wire = *peer
            .identities
            .get(&super::gc::Object::Function(closure))
            .ok_or("missing parser closure")?;
        let payload = [u8::from(finish)];
        if Self::host_reserve(Reply::ParserUpvalues, wire, &payload)? {
            return Ok(());
        }
        self.host_parser_retry()?;
        if Self::host_reserve(Reply::ParserUpvalues, wire, &payload)? {
            return Ok(());
        }
        self.host_quota_error()
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_parser_lexer(
        &mut self,
        closure: Option<usize>,
        capacity: usize,
    ) -> Result<()> {
        let wire = if let Some(closure) = closure {
            *self
                .peer
                .as_ref()
                .and_then(|peer| peer.identities.get(&super::gc::Object::Function(closure)))
                .ok_or("missing parser closure")?
        } else {
            1 // The active C load owns its lexer outside the identity catalog.
        };
        let payload = (capacity as u64).to_le_bytes();
        if Self::host_reserve(Reply::ParserLexer, wire, &payload)? {
            return Ok(());
        }
        if capacity != 0 {
            self.host_parser_retry()?;
            if Self::host_reserve(Reply::ParserLexer, wire, &payload)? {
                return Ok(());
            }
        }
        self.host_quota_error()
    }

    #[cfg(target_os = "linux")]
    fn host_parser_cache(&mut self) -> Result<usize> {
        let cache = self.guest_table()?;
        // Keep the cache live until the guest parser finishes or the C
        // parser anchors it, including collection between attempts.
        self.roots.value(&Table(cache));
        let object = super::gc::Object::Table(cache);
        let wire = self.peer.as_mut().ok_or("no host")?.identity(object)?;
        if Self::host_reserve(Reply::ParserCache, wire, &[])? {
            return Ok(cache);
        }
        self.host_parser_retry()?;
        if Self::host_reserve(Reply::ParserCache, wire, &[])? {
            return Ok(cache);
        }
        self.peer.as_mut().unwrap().identities.remove(&object);
        self.host_quota_error().map(|()| cache)
    }

    #[cfg(target_os = "linux")]
    fn host_c_parser_cache(&mut self, anchor: usize, old_hash_bytes: u64) -> Result<()> {
        let mut hash_bytes = old_hash_bytes;
        let cache = self.host_add_parser_cache(anchor, &mut hash_bytes)?;
        let scope = self
            .peer
            .as_mut()
            .and_then(|peer| peer.loads.last_mut())
            .ok_or("missing load scope")?;
        scope.cache = Some((anchor, cache, hash_bytes));
        Ok(())
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_add_parser_cache(
        &mut self,
        anchor: usize,
        hash_bytes: &mut u64,
    ) -> Result<usize> {
        let mark = self.roots.mark();
        let result = self.host_parser_cache().and_then(|cache| {
            self.host_anchor_parser_cache(anchor, cache, hash_bytes)?;
            Ok(cache)
        });
        self.roots.restore(mark);
        result
    }

    #[cfg(target_os = "linux")]
    fn host_anchor_parser_cache(
        &mut self,
        anchor: usize,
        cache: usize,
        hash_bytes: &mut u64,
    ) -> Result<()> {
        let key = Key::Table(cache);
        let layout = self.tables[anchor].parser_cache_blocks()?;
        let wire = *self
            .peer
            .as_ref()
            .and_then(|peer| peer.identities.get(&super::gc::Object::Table(anchor)))
            .ok_or("missing parser anchor")?;
        let approved = if layout[0] > *hash_bytes {
            Some((wire, self.host_approve_parser_resize(wire, layout)?))
        } else {
            None
        };
        let result = if matches!(approved, Some((_, false))) {
            Ok(())
        } else {
            self.tables[anchor].prepare_insert(&key)
        };
        self.host_finish_resize(approved, result)?;
        *hash_bytes = (*hash_bytes).max(layout[0]);
        self.set(anchor, key, Table(cache));
        Ok(())
    }

    #[cfg(target_os = "linux")]
    fn host_approve_parser_resize(&mut self, wire: i64, layout: [u64; 2]) -> Result<bool> {
        if Self::host_approve(Reply::ParserResize, wire, layout)? {
            return Ok(true);
        }
        self.host_parser_retry()?;
        Self::host_approve(Reply::ParserResize, wire, layout)
    }

    #[cfg(target_os = "linux")]
    fn host_parser_retry(&mut self) -> Result<()> {
        // Parser roots still own the partly constructed closure and anchor.
        // The client has acknowledged the refusal and can process frees.
        if self.finalizing() {
            self.interrupt_finalizers();
        } else {
            self.emergency_collection();
            self.host_release_swept_identities()?;
            self.host_dispose_swept()?;
        }
        Ok(())
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_reset_frames(&self) -> Result<()> {
        let id = self.threads.current;
        if let Some(peer) = &self.peer
            && peer.thread_handles.contains(&id)
        {
            let tid = i64::try_from(id).map_err(|_| "invalid reset thread")?;
            send(Reply::ResetFrames, tid, &[])?;
        }
        Ok(())
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_reset_stack(&mut self, id: usize) -> Result<()> {
        let Some(peer) = self.peer.as_mut() else {
            return Ok(());
        };
        if !peer.thread_handles.contains(&id) {
            return Ok(());
        }
        let tid = i64::try_from(id).map_err(|_| "invalid reset thread")?;
        send(Reply::ResetStack, tid, &[])?;
        let (op, actual, reserved, data) = receive().map_err(|e| e.to_string())?;
        let sizes = peer.stack_bytes.entry(id).or_insert((720, 0));
        // A refused shrink retains the previous capacity. Keep cached
        // CallInfo bytes independent of the resized stack.
        if op != "resetstack"
            || reserved != 0
            || !data.is_empty()
            || (actual != 416 && usize::try_from(actual) != Ok(sizes.0))
        {
            return Err("invalid stack reset reply".into());
        }
        sizes.0 = actual as usize;
        Ok(())
    }

    // In-process clients need a stable thread address and a copy of the
    // main state's extraspace before Lua can publish the new coroutine.
    #[cfg(target_os = "linux")]
    pub(super) fn host_register_thread(&mut self, id: usize) -> Result<()> {
        if !CHANNEL.with(|ch| ch.get().is_some()) {
            return Ok(());
        }
        let wire = i64::try_from(id).map_err(|_| "too many threads")?;
        send(Reply::NewThread, wire, &[])?;
        let (op, accepted, _, data) = receive().map_err(|e| e.to_string())?;
        if op != "threadready" || !data.is_empty() || (accepted != 0 && accepted != wire) {
            return Err("invalid thread reply".into());
        }
        if accepted == 0 {
            let message = Rc::new(b"not enough memory".to_vec());
            self.mark_allocation_error(&message);
            return self.raise(Bytes(message)).map(|_| ());
        }
        self.peer.as_mut().unwrap().thread_handles.insert(id);
        Ok(())
    }

    // The selected stack is the source. Any other thread, including a
    // parked caller, has its visible row in test_slots. Keep the transfer
    // in a single request so no callback can see an unrooted suffix.
    fn host_move(&mut self, from: usize, src: &mut Values, to: usize, n: usize) -> Result<()> {
        if from == to || n == 0 {
            return Ok(());
        }
        let start = transfer_prefix(src.len(), n).ok_or("stack underflow")?;
        if !self.threads.has_thread(to) {
            return Err("invalid thread".into());
        }
        let dst = self.host_slots(to);
        dst.try_reserve(n).map_err(|_| "not enough memory")?;
        let mut row = std::mem::take(dst);
        let loaded = if (to != self.threads.current || self.depth == 0)
            && let Some(frame) = self.threads.failed_lua(to)
        {
            Some((frame, frame.load_error_slots(&mut row)))
        } else {
            None
        };
        row.extend(src.drain(start..));
        if let Some((frame, before)) = loaded {
            frame.sync_error_slots(&mut row, &before);
        }
        *self.host_slots(to) = row;
        Ok(())
    }

    fn host_session(&mut self, s: &mut ApiStack) -> Result<Values> {
        self.host_run(s, vec![], None)
    }
    // A Lua coroutine library call has its own native argument frame.
    // A callback running on the child can inspect the caller through its
    // lua_State. Save any outer C frame independently of this one.
    pub(super) fn host_coroutine_caller<T>(
        &mut self,
        mut values: Values,
        wrapped: Option<&[super::Slot]>,
        run: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let caller = self.threads.current;
        let mark = self.roots.mark();
        std::mem::swap(self.host_slots(caller), &mut values);
        self.roots.values(&values);
        let upvalues = wrapped.unwrap_or_default().to_vec();
        let peer = self.peer.as_mut().unwrap();
        let parked = peer.parked.insert(caller, ("OK".into(), upvalues));
        let closing = peer.closing.remove(&caller);
        if let Some((_, cells)) = &parked {
            for cell in cells {
                self.roots.value(&cell.borrow());
            }
        }
        let result = run(self);
        *self.host_slots(caller) = values;
        let peer = self.peer.as_mut().unwrap();
        peer.parked.remove(&caller);
        peer.closing.remove(&caller);
        if let Some(frame) = parked {
            peer.parked.insert(caller, frame);
        }
        if let Some(markers) = closing {
            peer.closing.insert(caller, markers);
        }
        self.roots.restore(mark);
        result
    }

    // A marker belongs to the slot, even when lua_copy replaces its value.
    fn host_run(
        &mut self,
        s: &mut ApiStack,
        mut closing: Vec<usize>,
        mut file: Option<&mut FileReply>,
    ) -> Result<Values> {
        // A Lua-created coroutine can enter a C callback without any
        // preceding lua_newthread or lua_tothread call from the host.
        let peer = self.peer.as_mut().ok_or("no host")?;
        peer.thread_handles.insert(self.threads.current);
        let mut hook = host_debug::HookSlots::capture(self, s);
        let mut other = ApiStack::new(&[], vec![])?;
        loop {
            let (mut op, mut a, mut b, mut data) = receive().map_err(|e| e.to_string())?;
            #[cfg(target_os = "linux")]
            if let Some(waiting) = file.as_deref_mut()
                && waiting.marker
                && op == "readmarker"
                && a < 0
                && b == 0
                && data.is_empty()
            {
                waiting.marker = false;
                s.values.push(UpvalueId(a as u64));
                continue;
            }
            let mut id = 0;
            if op == "context" {
                let peer = self.peer.as_mut().ok_or("no host")?;
                peer.extra_string_kib = u32::try_from(b >> 1).map_err(|_| "bad string table")?;
                self.host_replace_allocator(b & 1 != 0);
                id = usize::try_from(a).map_err(|_| "bad thread")?;
                (op, a, b, data) = receive().map_err(|e| e.to_string())?;
            }
            if let Some(waiting) = file.as_deref_mut()
                && op == waiting.name
            {
                waiting.received = Some((a, b, data));
                // A failed path expansion can leave a registered UBox.
                // Close it with the original error before pcall returns.
                if matches!(op.as_str(), "pathready" | "readtext") && a != 0 {
                    return Ok(closing.into_iter().map(|slot| s.get(slot as i64)).collect());
                }
                return Ok(vec![]);
            }
            // stdio callbacks run under a FILE lock. No guest callbacks,
            // GC, hook delivery, or Lua errors may cross this boundary.
            #[cfg(target_os = "linux")]
            if matches!(op.as_str(), "vread" | "vwrite" | "vseek" | "vclose") {
                let (result, payload) = self.host_file(&op, a, b, data);
                send(Reply::Done, result, &payload)?;
                continue;
            }
            if op == "finish" {
                return self.host_end_request(s, closing, a, b, data);
            }
            let mark = self.roots.mark();
            // Hold the request target across reentrant calls and GC.
            // Between calls the client must root the thread in Lua.
            self.roots.value(&Thread(id));
            let caller = self.threads.current;
            let current = id == caller;
            if current {
                self.roots.host_stack(s);
            } else {
                // The parked thread traces its own editable row below.
                // A snapshot would retain values replaced by reentry.
                self.roots.value(&Thread(caller));
                self.roots.clear_host_stack(s);
            }
            for cell in &s.upvalues {
                self.roots.slot(cell)
            }

            let mut markers = vec![];
            let mut borrowed = false;
            let mut saved_close = None;
            // A call on another Lua thread can enter a native callback,
            // which can use the original lua_State again before we return.
            // Publish the caller's live stack, including its close markers,
            // and exchange it back after any reentrant writes.
            if !current {
                std::mem::swap(self.host_slots(caller), &mut s.values);
                let peer = self.peer.as_mut().unwrap();
                saved_close = peer.closing.insert(caller, std::mem::take(&mut closing));
                peer.parked.insert(
                    caller,
                    (
                        std::mem::take(&mut s.status),
                        std::mem::take(&mut s.upvalues),
                    ),
                );
                if let Some((status, cells)) = peer.parked.remove(&id) {
                    borrowed = true;
                    other.status = status;
                    other.upvalues = cells;
                }
            }
            let (stack, close) = if current {
                (&mut *s, &mut closing)
            } else {
                other.registry = Table(self.registry);
                other.values = std::mem::take(self.host_slots(id));
                self.roots.host_stack(&other);
                if let Some(v) = self.peer.as_mut().unwrap().closing.remove(&id) {
                    markers = v
                }
                (&mut other, &mut markers)
            };
            let loaded = if (!current || self.depth == 0)
                && let Some(frame) = self.threads.failed_lua(id)
            {
                frame.load_error_slots(&mut stack.values)
            } else {
                vec![]
            };
            let mut paused = None;
            let direct = matches!(op.as_str(), "call" | "pcall" | "pcallk" | "callk");
            let prefix = if direct || op == "checkstack" {
                thread_prefix(&self.peer.as_ref().unwrap().call_bases, id)
            } else {
                0
            };
            let saved_roots = if direct {
                // The wire includes the error handler after the arguments.
                // The callee begins above the caller's function slot.
                let base = call_prefix(prefix, stack.values.len(), count(a)?);
                let peer = self.peer.as_mut().unwrap();
                let saved = peer.call_roots.len();
                let keep = base.saturating_sub(prefix).saturating_sub(1);
                for value in stack.values.iter().take(keep) {
                    if matches!(
                        value,
                        Table(_) | Userdata(_) | Function(_) | Thread(_) | Bytes(_)
                    ) {
                        peer.call_roots
                            .push((id, self.debug_state.stack.len(), value.clone()));
                    }
                }
                peer.call_bases.push((id, base));
                Some(saved)
            } else {
                None
            };
            // Moving or closing an exposed slot also changes the saved
            // callback's pending closes. A reentrant close method has
            // its own stack and must use its own markers.
            let mut exposed = if matches!(op.as_str(), "resize" | "toclose" | "closeslot")
                && (!current || self.depth == 0)
                && self.threads.visible_callback(id)
            {
                self.threads
                    .direct_frame(id)
                    .map(|frame| frame.take_peer_closing())
            } else {
                None
            };
            let close = exposed.as_mut().unwrap_or(close);
            #[cfg(target_os = "linux")]
            let base_row = !borrowed
                && stack.status != "HOOK"
                && if current {
                    self.debug_state.stack.is_empty()
                } else {
                    self.threads
                        .saved_debug(id)
                        .is_none_or(|d| d.stack.is_empty())
                };
            // The C API may re-enter Lua from a native callback.  The
            // visible debug rows then make `base_row` false, but the
            // callback still owns an independent inactive suffix.
            #[cfg(target_os = "linux")]
            let api_frame = self.debug_state.stack.len();
            #[cfg(target_os = "linux")]
            let leaf_call = if base_row
                && current
                && op == "call"
                && a == 0
                && matches!(b, 0 | 1)
                && self
                    .peer
                    .as_ref()
                    .is_some_and(|peer| peer.windows.has_api(id, api_frame))
            {
                self.leaf_api_call_slots(stack)
            } else {
                None
            };
            #[cfg(target_os = "linux")]
            if base_row || api_frame > 0 {
                let suffix = (current && api_frame == 2 && op == "call")
                    .then(|| self.nested_api_suffix(id, stack, count(a).ok()?))
                    .flatten();
                let existing_string = op == "tostring" && matches!(stack.get(a), Bytes(_));
                let plain_field = base_row
                    && matches!(op.as_str(), "get" | "setfield")
                    && matches!(stack.get(-1), Bytes(_))
                    && matches!(if a == 0 { self.host_globals() } else { stack.get(a) },
                        table @ Table(_) if self.raw_metatable(&table).is_none());
                let contiguous = base_row
                    .then(|| self.peer.as_ref()?.loads.last())
                    .flatten()
                    .filter(|scope| scope.contiguous_thread == Some(id));
                let loaded_contiguous = contiguous.is_some_and(|scope| scope.loaded);
                let contiguous = contiguous.is_some();
                let windows = &mut self.peer.as_mut().unwrap().windows;
                if let Some((absolute, local, count)) = suffix {
                    windows.inherit_api_suffix(id, api_frame, absolute, local, count);
                } else if api_frame > 0
                    && !existing_string
                    && !matches!(
                        op.as_str(),
                        "top"
                            | "type"
                            | "dbhook"
                            | "callhandler"
                            | "framebytes"
                            | "stackbytes"
                            | "setwarn"
                    )
                {
                    // A deeper API write may use the pending base call's retired slots.
                    windows.discard_pending_api_suffix(id);
                }
                match op.as_str() {
                    "resize" if close.is_empty() => {
                        let size = if a < 0 { stack.top() + 1 + a } else { a };
                        if let Ok(size) = count(size) {
                            match stack.values.get(size..) {
                                Some(popped) if !popped.is_empty() => {
                                    windows.save_api(id, api_frame, size, popped);
                                }
                                Some(_) => {}
                                None => windows.overwrite_api(
                                    id,
                                    api_frame,
                                    stack.values.len(),
                                    size - stack.values.len(),
                                ),
                            }
                        }
                    }
                    "call" | "pcall" | "callk" | "pcallk" => {
                        let base = count(a)
                            .ok()
                            .and_then(|nargs| stack.values.len().checked_sub(nargs + 1));
                        if let Some(base) = base.filter(|base| *base > 0)
                            && let Some(Function(owner)) = stack.values.get(base - 1)
                            && self.byte_functions.contains_key(owner)
                        {
                            windows.enter_api(id, api_frame, *owner, base);
                        } else {
                            windows.discard_api(id, api_frame);
                        }
                    }
                    "push" if matches!(a, 0 | 1 | 2 | 3 | 5) => {
                        windows.overwrite_api(id, api_frame, stack.values.len(), 1);
                    }
                    "rawgeti" => {
                        windows.overwrite_api(id, api_frame, stack.values.len(), 1);
                    }
                    "closure" if base_row && b == 0 => {
                        windows.overwrite_api(id, api_frame, stack.values.len(), 1);
                    }
                    "cstring" | "createtable" | "tablelayout" | "ud" if base_row => {
                        windows.overwrite_api(id, api_frame, stack.values.len(), 1);
                    }
                    "setmt" if base_row => {
                        // Attaching a metatable retires the top slot without clearing it.
                        if let Some((metatable, prefix)) = stack.values.split_last() {
                            windows.save_api(
                                id,
                                api_frame,
                                prefix.len(),
                                std::slice::from_ref(metatable),
                            );
                        }
                    }
                    "get" if plain_field => {
                        // A plain lookup replaces the field name with its result.
                        windows.overwrite_api(id, api_frame, stack.values.len() - 1, 1);
                    }
                    "setfield" if plain_field => {
                        // The wire already holds the name above the value.
                        // A slow plain-table write can also anchor the table.
                        windows.overwrite_api(id, api_frame, stack.values.len(), 1);
                    }
                    "allocationgc" | "tablecommit" if base_row => {}
                    "loadtop" if base_row && a != 0 => {
                        // A successful readerless parse uses the anchor and
                        // one temporary above the caller's existing stack.
                        windows.overwrite_api(id, api_frame, stack.values.len(), 2);
                    }
                    "parseranchor" | "binarymore" | "binarystring" | "parsersource"
                    | "parsercache" | "loadbuffer"
                        if contiguous => {}
                    "loadend" if loaded_contiguous => {}
                    // Encoding the dump does not write the C API stack.
                    // The C writer and its anchor use ordinary API requests.
                    "dump" if base_row && b == 1 => {}
                    "tostring" if existing_string => {}
                    "open" => {}
                    // These requests leave inactive slots intact.
                    "copy" | "rotate" | "resume" | "callhandler" | "top" | "dbhook"
                    | "dbgethook" | "dbcount" | "dbmask" | "dbptr" | "status" | "gc"
                    | "gcparam" | "setwarn" | "emergency" | "type" | "integer" | "truth"
                    | "toint" | "tonum" | "rawlen" | "equal" | "isc" | "cfunc" | "rawget"
                    | "checkstack" | "stackbytes" | "framebytes" => {}
                    _ => windows.discard_api(id, api_frame),
                }
            }

            let result = match op.as_str() {
                // The caller has drained its previous reply. Keep both
                // stacks rooted, skip hooks and defer guest finalizers.
                // The normal release queue below runs before the retry.
                "emergency" => {
                    if self.finalizing() {
                        self.interrupt_finalizers();
                    } else {
                        self.emergency_collection();
                    }
                    Ok((0, vec![]))
                }
                // A drained, rejected export must disappear before any
                // hook update can fail or a later sweep can release it.
                "forgetstring" => {
                    self.peer.as_mut().ok_or("no host")?.copies.forget(a);
                    Ok((0, vec![]))
                }
                // Restore the argument before any hook or diagnostic
                // can inspect the failed numeric conversion.
                "restorenumber" => {
                    let bits =
                        i64::from_le_bytes(data.try_into().map_err(|_| "invalid number payload")?);
                    let number = match b {
                        0 => Int(bits),
                        1 => Float(super::host_number::decode(bits)),
                        _ => return Err("invalid number kind".into()),
                    };
                    stack.put(a, number).map(|()| (0, vec![]))
                }
                // The client has already committed a successful resize.
                // Record it before any hook update can raise an error.
                "stackbytes" | "framebytes" => {
                    let bytes = usize::try_from(a).map_err(|_| "invalid stack size")?;
                    let sizes = self
                        .peer
                        .as_mut()
                        .unwrap()
                        .stack_bytes
                        .entry(id)
                        .or_insert((720, 0));
                    if op == "stackbytes" {
                        sizes.0 = bytes;
                    } else {
                        sizes.1 = bytes;
                    }
                    Ok((0, vec![]))
                }
                _ if !self.host_poll_hooks()? => Err("not enough memory".into()),
                "pcallk" | "callk"
                    if current
                        && self.threads.yield_depth == Some(self.depth)
                        && !self.debug_state.busy =>
                {
                    let (handle_bytes, handler_bytes) =
                        data.split_at_checked(8).ok_or("invalid continuation")?;
                    let handle = i64::from_le_bytes(
                        handle_bytes
                            .try_into()
                            .map_err(|_| "invalid continuation")?,
                    );
                    let errslot = if handler_bytes.is_empty() {
                        0
                    } else {
                        i64::from_le_bytes(
                            handler_bytes
                                .try_into()
                                .map_err(|_| "invalid handler index")?,
                        )
                    };
                    let protected = op == "pcallk";
                    // A fresh call from inside a recovering continuation
                    // must not inherit its caller's unwind.
                    let outer = std::mem::take(&mut self.threads.peer_recovered);
                    let call = self.host_callk(stack, close, protected, a, b, (handle, errslot));
                    let recovered = std::mem::replace(&mut self.threads.peer_recovered, outer);
                    call.map(|(status, values)| {
                        if continuation_boundary(status, protected, recovered) {
                            paused = Some((status, handle, values));
                            (1, vec![])
                        } else {
                            (status, vec![])
                        }
                    })
                }
                "pcallk" | "callk" => {
                    let handler = data.get(8..).unwrap_or_default().to_vec();
                    let op = op.trim_end_matches('k');
                    self.on_host_thread(id, |vm| vm.host_step(stack, op, a, b, handler, close))
                }
                "xmove" => self
                    .host_move(id, &mut stack.values, count(b)?, count(a)?)
                    .map(|()| (0, vec![])),
                "resume" => self.host_resume(id, stack, count(a)?, close),
                "reset" => self
                    .host_reset(id, &mut stack.values, close, false)
                    .map(|v| (v, vec![])),
                "status" => Ok((self.host_status(id), vec![])),
                "pushthread" => {
                    stack.values.push(Thread(id));
                    Ok((i64::from(id == 0), vec![]))
                }
                "traceback" if !current => self
                    .traceback(&[
                        Thread(id),
                        if b == 0 { Nil } else { Value::bytes(data) },
                        Int(a),
                    ])
                    .map(|v| {
                        stack.values.push(v);
                        (0, vec![])
                    }),
                "dbhook" | "dbgethook" | "dbmask" | "dbcount" => {
                    self.host_hook_op(id, &op, a, b, data)
                }
                "dbstack" | "dbinfo" | "dbgetlocal" | "dbsetlocal" if !current => {
                    host_debug::step(self, id, stack, &op, a, b, data)
                }
                "dbyield" if !current => {
                    let r = self.coroutine("coroutine.isyieldable", vec![Thread(id)])?;
                    Ok((i64::from(truth(&at(&r, 0))), vec![]))
                }
                "checkstack" => Ok((reserve_stack(stack, prefix, a, b), vec![])),
                #[cfg(target_os = "linux")]
                "open" if base_row || api_frame > 0 => self
                    .on_host_thread(id, |vm| vm.host_open_base(a, stack.values.len(), api_frame))
                    .map(|()| (0, vec![])),
                _ => self.on_host_thread(id, |vm| vm.host_step(stack, &op, a, b, data, close)),
            };
            #[cfg(target_os = "linux")]
            if (base_row || api_frame > 0) && (direct || op == "resume") {
                let windows = &mut self.peer.as_mut().unwrap().windows;
                if let Some((start, count)) = leaf_call
                    && result.as_ref().is_ok_and(|(status, _)| *status == 0)
                {
                    windows.finish_api_call(id, api_frame, start, count);
                } else {
                    windows.discard_api(id, api_frame);
                }
            }
            if let Some(indices) = exposed
                && let Some(frame) = self.threads.direct_frame(id)
            {
                frame.restore_peer_closing(indices);
            }
            if let Some(saved) = saved_roots {
                let peer = self.peer.as_mut().unwrap();
                peer.call_bases.pop();
                peer.call_roots.truncate(saved);
            }
            let mut error_status = 0;
            if let Err(e) = &result {
                let error = self.pending_error.take().unwrap_or_else(|| {
                    // A self-close unwinds past this request. Its private
                    // signal must never allocate a guest diagnostic.
                    if self.threads.closing_self() {
                        bytes(e)
                    } else {
                        self.generated_diagnostic(e)
                    }
                });
                if self.host_allocation_error(&error) {
                    error_status = 4;
                }
                stack.values.push(error);
            }
            if (!current || self.depth == 0)
                && let Some(frame) = self.threads.failed_lua(id)
            {
                frame.sync_error_slots(&mut stack.values, &loaded);
            }
            if !current {
                *self.host_slots(id) = std::mem::take(&mut other.values);
                std::mem::swap(self.host_slots(caller), &mut s.values);
                self.roots.update_host_stack(s);
                let peer = self.peer.as_mut().unwrap();
                peer.closing.insert(id, markers);
                closing = peer.closing.remove(&caller).unwrap_or_default();
                if let Some(saved) = saved_close {
                    peer.closing.insert(caller, saved);
                }
                (s.status, s.upvalues) =
                    peer.parked.remove(&caller).ok_or("missing caller frame")?;
                if borrowed {
                    peer.parked.insert(
                        id,
                        (
                            std::mem::take(&mut other.status),
                            std::mem::take(&mut other.upvalues),
                        ),
                    );
                }
            }
            if let Some(hook) = &mut hook {
                hook.sync(s);
            }
            self.roots.restore(mark);
            self.host_flush_releases(s)?;
            // The request may have nested deeper without any allocation.
            // It has finished, so a refusal here has nothing to interrupt.
            #[cfg(target_os = "linux")]
            if self.debug_state.call_peak > self.debug_state.stack.len() {
                self.host_reserve_frames()?;
            }
            // Unwind nested callback sessions to the root before closing.
            // Only the C caller can terminate the embedding process.
            if self.exit_request.is_some() {
                return Ok(vec![]);
            }
            match result {
                Ok((n, p)) => send(Reply::Done, n, &p)?,
                Err(e) => send(Reply::Error, error_status, e.as_bytes())?,
            }
            if let Some((status, handle, values)) = paused {
                let (op, code, _, _) = receive().map_err(|e| e.to_string())?;
                if op != "finish" || code != -4 {
                    return Err("missing continuation boundary".into());
                }
                if status == 1 {
                    return Ok(values);
                }
                // The C caller has unwound. A successful child recovered
                // below this frame, so unroll the parent with LUA_YIELD.
                self.threads.peer_recovered = true;
                self.native_depth = self.threads.peer_resume_depth;
                let dispatch = if status == 0 {
                    Reply::ResumeYield
                } else {
                    Self::host_error_dispatch(status)
                };
                send(dispatch, handle, &(id as i64).to_le_bytes())?;
            }
        }
    }
    // Run a C reader on the stack that lua_load exposes, with the native
    // levels of the parser frames that wait for its next block.
    fn host_read_text(
        &mut self,
        s: &mut ApiStack,
        parser_levels: usize,
        event: crate::lexer::ParseEvent,
    ) -> Result<LoadPiece> {
        let event = match event {
            crate::lexer::ParseEvent::Refill => 0,
            crate::lexer::ParseEvent::ChildPrototype => 1,
            crate::lexer::ParseEvent::CloseChild => 2,
            crate::lexer::ParseEvent::ChildVarargPrep
            | crate::lexer::ParseEvent::ChildVarargFinish
            | crate::lexer::ParseEvent::ChildVarargFinishWithGrowth
            | crate::lexer::ParseEvent::GrowLexer(_) => {
                unreachable!()
            }
        };
        let mut response = FileReply {
            #[cfg(target_os = "linux")]
            marker: false,
            name: "readtext",
            received: None,
        };
        self.roots.update_host_stack(s);
        self.sync_dispatches += parser_levels;
        self.depth += parser_levels / 2;
        let outcome = send(Reply::ReadText, event, &[])
            .and_then(|()| self.host_run(s, vec![], Some(&mut response)));
        self.depth -= parser_levels / 2;
        self.sync_dispatches -= parser_levels;
        self.roots.update_host_stack(s);
        let closing = outcome?;
        let result = match response.received {
            Some((0, 0, data)) if event == 0 || data.is_empty() => {
                return Ok(ControlFlow::Continue(Rc::new(data)));
            }
            #[cfg(target_os = "linux")]
            Some((4, 0, data)) if data.is_empty() => self.host_quota_error(),
            Some((2, 0, data)) if data.is_empty() => self.raise(s.get(-1)).map(|_| ()),
            _ => Err("invalid reader reply".into()),
        };
        self.unwind(closing, result)
            .map(|()| ControlFlow::Continue(Rc::default()))
    }

    // An active call never needs the finish or reclamation temporaries
    // until after nested requests have returned.
    #[inline(never)]
    fn host_end_request(
        &mut self,
        s: &mut ApiStack,
        mut closing: Vec<usize>,
        a: i64,
        b: i64,
        data: Vec<u8>,
    ) -> Result<Values> {
        if matches!(a, -2 | -3 | -6) {
            let handle = if a == -3 {
                let handle =
                    i64::from_le_bytes(data.try_into().map_err(|_| "invalid continuation")?);
                if handle <= 0 {
                    return Err("invalid continuation".into());
                }
                Some(handle)
            } else {
                None
            };
            let start = transfer_prefix(s.values.len(), count(b)?).ok_or("invalid yield count")?;
            if closing.last().is_some_and(|&slot| slot > start) {
                return Err("yield across a closing slot".into());
            }
            let values = s.values.split_off(start);
            if s.status == "HOOK" {
                if !self.host_hook_yieldable() || handle.is_some() || !values.is_empty() {
                    return Err("invalid hook yield".into());
                }
                self.debug_state.hook_yield = true;
                return Ok(values);
            }
            let values = self.test_yield(values, &s.values)?;
            if !self.debug_state.busy {
                let slots = std::mem::replace(s, ApiStack::new(&[], vec![])?);
                let continuation = if a == -6 {
                    send(Reply::RetainFrame, self.threads.current as i64, &[])?;
                    super::test_api::ApiContinuation::bare_yield(slots, closing)
                } else {
                    super::test_api::ApiContinuation::peer(slots, closing, handle)
                };
                self.threads.api_request = Some((None, Box::new(continuation)));
            }
            return Ok(values);
        }
        if s.status == "ROOT" && self.host_status(0) != 0 {
            // lua_close unwinds only the main stack. Errors raised
            // during this protected shutdown do not escape to C.
            self.host_reset(0, &mut s.values, &mut closing, true)?;
            return Ok(vec![]);
        }
        self.host_finish(s, a, closing, b == 1)
    }

    #[inline(never)]
    fn host_flush_releases(&mut self, s: &ApiStack) -> Result<()> {
        // Deliver reclamation only at a request boundary. Finalizers
        // can reenter the client and resurrect userdata before sweep.
        if let Some(peer) = &mut self.peer
            && std::mem::take(&mut peer.swept)
        {
            // Dead iterator cursors can own the last reference to
            // an external source or pattern. Drop them before sweep.
            for handle in &peer.disposed {
                peer.patterns.remove(handle);
            }
            peer.external.retain(|(handle, bytes, _)| {
                handle.retain_external(bytes.strong_count(), |wire| peer.disposed.push(wire))
            });
            let mut released = vec![];
            let mut copies = std::mem::take(&mut peer.copies);
            let external = self.peer.as_ref().unwrap().external_layout().map(|p| p.0);
            copies.sweep(&mut released, Some(self), &s.values, external);
            let peer = self.peer.as_mut().unwrap();
            peer.copies = copies;
            for id in released {
                send(Reply::ReleaseCopy, id, &[])?;
            }
            let handles = &mut peer.thread_handles;
            let dead = handles.extract_if(|id| !self.threads.has_thread(*id));
            for id in dead {
                peer.closing.remove(&id);
                peer.stack_bytes.remove(&id);
                send(Reply::ReleaseThread, id as i64, &[])?;
            }
            self.host_release_swept_identities()?;
            self.host_dispose_swept()?;
        }
        let output = self.take_output();
        if !output.is_empty() {
            send(Reply::Output, 0, &output)?
        }
        Ok(())
    }

    fn host_release_swept_identities(&mut self) -> Result<()> {
        let peer = self.peer.as_mut().ok_or("no host")?;
        #[cfg(target_os = "linux")]
        for id in peer.released_upvalue_cells.drain(..) {
            send(Reply::ReleaseUpvalueCell, id, &[])?;
        }
        for id in peer.released_identities.drain(..) {
            send(Reply::ReleaseIdentity, id, &[])?;
        }
        Ok(())
    }

    fn host_dispose_swept(&mut self) -> Result<()> {
        let peer = self.peer.as_mut().ok_or("no host")?;
        for handle in peer.disposed.drain(..) {
            peer.patterns.remove(&handle);
            #[cfg(target_os = "linux")]
            peer.files.remove(&handle);
            #[cfg(target_os = "linux")]
            peer.caller_userdata.remove(&handle);
            peer.streams.remove(&handle);
            send(Reply::Dispose, handle, &[])?;
        }
        Ok(())
    }

    // LUA_RIDX_GLOBALS can be replaced independently of the original
    // environment. Existing closures keep their own _ENV upvalue.
    fn host_globals(&self) -> Value {
        self.get(self.registry, Int(2))
    }

    #[cfg(target_os = "linux")]
    fn host_concat_convert(&mut self, slot: &mut Value) -> Result<bool> {
        match slot {
            Bytes(_) => Ok(true),
            Int(_) | Float(_) => {
                let converted = Value::bytes(render(slot));
                self.host_concat_operand(&converted)?;
                *slot = converted;
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    #[cfg(target_os = "linux")]
    fn host_concat_prepare(&mut self, values: &mut [Value], base: usize) -> Result<()> {
        let end = values.len();
        let left = end - 2;
        let right = end - 1;
        // A non-stringlike left operand reaches __concat with both
        // original values. Otherwise convert the right operand first.
        if !matches!(values[left], Bytes(_) | Int(_) | Float(_))
            || !self.host_concat_convert(&mut values[right])?
        {
            return Ok(());
        }
        let empty = |value: &Value| {
            matches!(value, Bytes(text)
                if text.is_empty() && !self.peer.as_ref().unwrap().is_external(text))
        };
        let start = if empty(&values[left]) || empty(&values[right]) {
            left
        } else {
            base
        };
        for slot in values[start..right].iter_mut().rev() {
            if !self.host_concat_convert(slot)? {
                break;
            }
        }
        Ok(())
    }

    fn host_finish_operator(
        &mut self,
        s: &mut ApiStack,
        operation: super::meta::Operation,
    ) -> Result<Value> {
        if let super::meta::Operation::Ready(value) = operation {
            return Ok(value);
        }
        self.with_host_caller_slots(s, |vm| operation.finish(vm))
    }

    #[inline(never)]
    fn with_host_caller_slots<T>(
        &mut self,
        s: &mut ApiStack,
        run: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        self.with_host_slot_view(s, |vm, _| run(vm))
    }

    fn with_host_slot_view<T>(
        &mut self,
        s: &mut ApiStack,
        run: impl FnOnce(&mut Self, Option<&super::locals::Bindings>) -> Result<T>,
    ) -> Result<T> {
        let Some(index) = self
            .debug_state
            .locals
            .len()
            .checked_sub(1)
            .filter(|&index| {
                s.status != "HOOK"
                    && self
                        .debug_state
                        .stack
                        .get(index)
                        .is_some_and(|f| self.native_target(f))
            })
        else {
            // The C main frame has no visible caller. A hook may run on
            // a Lua frame whose registers already have their own view.
            // Root just the remaining row after moving the operands.
            self.roots.update_host_stack(s);
            return run(self, None);
        };
        let mark = self.roots.mark();
        let name = Rc::<str>::from("(C temporary)");
        let slots: super::locals::Bindings = Rc::new(
            s.values
                .iter_mut()
                .map(|value| {
                    let slot = Rc::new(RefCell::new(std::mem::replace(value, Nil)));
                    self.roots.slot(&slot);
                    (name.clone(), slot)
                })
                .collect(),
        );
        let previous =
            std::mem::replace(&mut self.debug_state.locals[index].bindings, slots.clone());
        self.roots.clear_host_stack(s);
        // The collector can now read the caller directly from the
        // debug view instead of the saved direct-call projection.
        if let Some(peer) = &mut self.peer {
            for (thread, depth, value) in &mut peer.call_roots {
                if *thread == self.threads.current && *depth == index + 1 {
                    *value = Nil;
                }
            }
        }
        let result = run(self, Some(&slots));
        for (value, (_, slot)) in s.values.iter_mut().zip(slots.iter()) {
            *value = slot.borrow().clone();
        }
        if let Some(frame) = self.debug_state.locals.get_mut(index) {
            frame.bindings = previous;
        }
        self.roots.restore(mark);
        self.roots.update_host_stack(s);
        result
    }

    // Keep pending close targets live. A later slot can change the value
    // of an earlier one through lua_setlocal before its turn to close.
    fn host_close_slots(&mut self, s: &mut ApiStack, closing: Vec<usize>) -> Result<()> {
        let targets: Vec<_> = closing
            .into_iter()
            .map(|i| (i - 1, s.get(i as i64)))
            .collect();
        // luaF_close runs each method through one more native call.
        self.with_native_call(|vm| {
            vm.with_host_slot_view(s, |vm, slots| {
                if let Some(slots) = slots {
                    let cells = targets
                        .into_iter()
                        .map(|(i, _)| slots[i].1.clone())
                        .collect();
                    vm.unwind(cells, Ok(()))
                } else {
                    vm.unwind(targets.into_iter().map(|(_, v)| v).collect(), Ok(()))
                }
            })
        })
    }

    // Keep the C stack prefix intact. Use the same run selection,
    // number interning and empty-string shortcuts as the interpreters.
    fn host_concat(&mut self, s: &mut ApiStack, count: usize) -> Result<()> {
        let base = s.values.len().checked_sub(count).ok_or("missing values")?;
        if count == 0 {
            let value = bytes("");
            #[cfg(target_os = "linux")]
            self.host_string_result(&value)?;
            s.values.push(value);
        }
        while s.values.len() - base > 1 {
            #[cfg(target_os = "linux")]
            self.host_concat_prepare(&mut s.values, base)?;
            if let Some((start, value)) =
                self.concat_run(base, s.values.len(), |i| Ok(s.values[i].clone()))?
            {
                s.values.truncate(start);
                s.values.push(value);
            } else {
                let operation = self.prepare_binary("..", s.get(-2), s.get(-1))?;
                let value = match operation {
                    super::meta::Operation::Ready(value) => value,
                    operation => self.host_finish_operator(s, operation)?,
                };
                s.values.truncate(s.values.len() - 2);
                s.values.push(value);
            }
        }
        Ok(())
    }

    // An interned short string or a live C cache hit does not add
    // an allgc head. Distinct long strings have distinct copy IDs.
    fn observe_string_allocation(&mut self, text: &Rc<Vec<u8>>) {
        if !self.collector.recent_slots.is_empty()
            && self
                .peer
                .as_ref()
                .is_some_and(|p| p.copies.published(text).is_none())
        {
            self.collector.recent_slots.clear();
        }
    }

    #[cfg(target_os = "linux")]
    fn host_concat_debt(&self, value: &Value) -> usize {
        match (&self.peer, value) {
            (Some(peer), Bytes(text)) if peer.api_concat_depth == Some(self.depth) => {
                self.host_string_allocation_bytes(text)
            }
            _ => 0,
        }
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_concat_operand(&mut self, text: &Value) -> Result<()> {
        let bytes = self.host_concat_debt(text);
        self.host_string_result(text)?;
        if bytes != 0 {
            self.host_allocation_due(bytes);
        }
        if self.peer.is_some()
            && let Bytes(bytes) = text
        {
            self.collector.numeric_operand(bytes);
        }
        Ok(())
    }

    #[cfg(target_os = "linux")]
    pub(super) fn host_concat_result(&mut self, value: &Value) -> Result<()> {
        let bytes = self.host_concat_debt(value);
        let fresh = matches!(value, Bytes(text)
            if !self.collector.recent_slots.is_empty()
                && self.peer.as_ref().is_some_and(|p| p.copies.published(text).is_none()));
        self.host_string_result(value)?;
        if bytes != 0 {
            self.host_allocation_due(bytes);
        }
        if fresh {
            self.collector.recent_slots.clear();
        }
        Ok(())
    }

    #[cfg(target_os = "linux")]
    fn leaf_api_call_slots(&self, stack: &ApiStack) -> Option<(usize, usize)> {
        use crate::opcode::{Instruction, Opcode};

        // The wire includes the handler after the function, with no
        // arguments for this call. Neither a hook nor the leaf may call Lua.
        if self.debug_state.hook_mask != 0 || stack.get(-1) != Nil {
            return None;
        }
        let start = stack.values.len().checked_sub(2)?;
        let Function(owner) = stack.values.get(start)? else {
            return None;
        };
        let proto = &self.byte_functions.get(owner)?.proto;
        if proto.num_params != 0 {
            return None;
        }
        let (code, relocated) = match (proto.flags & 3, proto.code.split_first()?) {
            (0, _) => (proto.code.as_slice(), 0),
            (1, (&prep, body)) if Instruction(prep).opcode() == Ok(Opcode::Varargprep) => (body, 1),
            _ => return None,
        };
        let width = usize::from(proto.max_stack);
        let returns = |ins: Instruction| {
            matches!(
                ins.opcode(),
                Ok(Opcode::Return0 | Opcode::Return1 | Opcode::Return)
            )
        };
        // In the supported straight-line subset all writes are confined
        // to the frame. The hidden-vararg prologue copies the function.
        let bounded = code.last().is_some_and(|&word| returns(Instruction(word)))
            && code.iter().all(|&word| {
                let ins = Instruction(word);
                match ins.opcode() {
                    Ok(Opcode::Loadi | Opcode::Loadk | Opcode::Return1) => ins.a() < width,
                    Ok(Opcode::Return0) => true,
                    Ok(Opcode::Return) => {
                        ins.b() != 0 && !ins.k() && ins.a().saturating_add(ins.b() - 1) <= width
                    }
                    _ => false,
                }
            });
        bounded.then_some((start, 1 + relocated + width))
    }

    #[cfg(target_os = "linux")]
    fn nested_api_suffix(
        &self,
        thread: usize,
        stack: &ApiStack,
        nargs: usize,
    ) -> Option<(usize, usize, usize)> {
        let peer = self.peer.as_ref()?;
        let [(root_thread, root), (inner_thread, _)] = peer.call_bases.as_slice() else {
            return None;
        };
        let [Function(_), Function(caller)] = self.debug_state.stack.as_slice() else {
            return None;
        };
        let [root_locals, _] = self.debug_state.locals.as_slice() else {
            return None;
        };
        if *root_thread != thread || *inner_thread != thread || stack.status == "HOOK" {
            return None;
        }
        let (register_base, callback_args, root_width) =
            root_locals.fixed_register_call(*caller)?;
        let local = stack.values.len().checked_sub(nargs + 1)?;
        if local > callback_args {
            return None;
        }
        let Function(target) = stack.values.get(local.checked_sub(1)?)? else {
            return None;
        };
        let proto = &self.byte_functions.get(target)?.proto;
        let first_inactive = usize::from(proto.num_params).max(nargs);
        let inactive = usize::from(proto.max_stack).checked_sub(first_inactive)?;
        // The outer C call records the Lua function's physical position.
        // The register CALL contributes its callee position relative to
        // that function. The nested API row adds the inner function and
        // skips its live arguments before exposing retired stack cells.
        let absolute = root + register_base + local + first_inactive;
        (proto.flags & 3 == 0 && inactive != 0 && absolute >= root + root_width).then_some((
            absolute,
            local + first_inactive,
            inactive,
        ))
    }

    // A direct C callback can recursively enter the worker many times.
    // Keep unrelated API temporaries off that path, even without LTO.
    fn host_step(
        &mut self,
        s: &mut ApiStack,
        op: &str,
        a: i64,
        b: i64,
        data: Vec<u8>,
        closing: &mut Vec<usize>,
    ) -> Result<(i64, Vec<u8>)> {
        if !matches!(op, "call" | "pcall") {
            return self.host_noncall(s, op, a, b, data, closing);
        }
        let mut n = 0;
        let handler = s.pop()?;
        let index = s
            .values
            .len()
            .checked_sub(count(a)? + 1)
            .ok_or("missing function")?;
        let mut args = s.values.split_off(index);
        let handler_index = if data.is_empty() || s.status == "HOOK" {
            None
        } else {
            let ordinal = i64::from_le_bytes(data.try_into().map_err(|_| "invalid handler index")?);
            usize::try_from(ordinal)
                .ok()
                .and_then(|ordinal| ordinal.checked_sub(1))
                .filter(|&slot| slot < index)
        };
        let f = if handler == Nil {
            "pcall"
        } else {
            args.insert(1, handler);
            "xpcall"
        };
        let outer = std::mem::take(&mut self.handler_exhausted);
        // lua_call adds no recovery point. A failure ends the coroutine
        // with the callee's frames in place.
        let open = op == "call" && self.unrecoverable();
        #[cfg(target_os = "linux")]
        let native_caller = self.debug_state.locals.len().checked_sub(1).filter(|&row| {
            open && s.status != "HOOK" && self.native_target(&self.debug_state.stack[row])
        });
        #[cfg(target_os = "linux")]
        if let Some(row) = native_caller
            && let Some(Function(owner)) = args.first()
        {
            self.prepare_call_window(*owner, index + 1, count(a)?, &[]);
            self.debug_state.locals[row].direct_call = Some((*owner, index + 1));
        }
        // The prefix is the caller's only visible part of this request.
        // Select the handler by its absolute slot, even if two slots
        // initially hold the same function.
        let call = |vm: &mut Self, slots: Option<&super::locals::Bindings>| {
            if open {
                return vm.native_protected("call", args, None, None);
            }
            let slot = handler_index.and_then(|i| slots?.get(i).map(|(_, slot)| slot.clone()));
            if slot.is_some() {
                vm.native_protected(f, args, None, slot)
            } else {
                vm.native(f, args)
            }
        };
        let result = if s.values.is_empty() {
            // All request operands have moved into the protected call.
            self.roots.clear_host_stack(s);
            call(self, None)
        } else {
            self.with_host_slot_view(s, call)
        };
        #[cfg(target_os = "linux")]
        if let Some(caller) = native_caller.and_then(|row| self.debug_state.locals.get_mut(row)) {
            caller.direct_call = None;
        }
        let exhausted = std::mem::replace(&mut self.handler_exhausted, outer);
        let mut r = result?.into_iter();
        if r.next() == Some(Bool(true)) {
            if b == -1 {
                s.values.extend(r)
            } else {
                let len = count(b)?;
                s.values.extend(r.take(len));
                s.values.resize(index + len, Nil)
            }
        } else {
            let error = r.next().unwrap_or(Nil);
            n = self.host_error_status(&error, f == "xpcall" && exhausted);
            s.values.push(error)
        }
        Ok((n, vec![]))
    }

    #[inline(never)]
    fn host_noncall(
        &mut self,
        s: &mut ApiStack,
        op: &str,
        a: i64,
        b: i64,
        data: Vec<u8>,
        closing: &mut Vec<usize>,
    ) -> Result<(i64, Vec<u8>)> {
        let x = s.get(a);
        let mut n = 0;
        let mut payload = vec![];
        match op {
            "open" => self.host_open(a)?,
            "library" => s.values.push(self.peer_library(Value::bytes(data))?),
            "createtable" | "parseranchor" | "tablelayout" | "tablecommit" => {
                let array = usize::try_from(a).map_err(|_| "negative array size")?;
                let hash = usize::try_from(b).map_err(|_| "negative hash size")?;
                let layout = super::storage::host_capacity(array, hash)?;
                #[cfg(target_os = "linux")]
                let bytes = usize::try_from(layout[0] + layout[1]).unwrap_or(usize::MAX);
                if op == "tablecommit" {
                    let id = table_id(s.get(-1))?;
                    self.tables[id].reserve(array, hash)?;
                    #[cfg(target_os = "linux")]
                    if self.host_allocation_due(bytes) {
                        self.host_allocation_step(s)?;
                    }
                    return Ok((0, payload));
                }
                let id = self.guest_table()?;
                if op == "tablelayout" {
                    for size in layout {
                        payload.extend_from_slice(&size.to_le_bytes());
                    }
                } else {
                    self.tables[id].reserve(array, hash)?;
                }
                s.values.push(Table(id));
                let peer = self.peer.as_mut().ok_or("no host")?;
                n = peer.identity(super::gc::Object::Table(id))?;
                #[cfg(target_os = "linux")]
                if op == "createtable" && self.host_allocation_due(bytes) {
                    // The client still needs to allocate the C identity.
                    // Only then can an automatic step invoke finalizers.
                    n = -n;
                }
            }
            #[cfg(target_os = "linux")]
            "allocationgc" => {
                if self.host_allocation_due(0) {
                    self.host_allocation_step(s)?;
                }
            }
            "ud" | "readud" => {
                let slots = count(b)?;
                if slots > 65535 {
                    return Err("invalid userdata slot count".into());
                }
                let size = usize::try_from(a).map_err(|_| "invalid userdata size")?;
                // A single frame keeps an unpublished handle off the Lua
                // stack. The standalone driver also accepts the old form.
                let raw = if data.is_empty() {
                    integer(&s.pop()?)?
                } else {
                    let bytes = data.try_into().map_err(|_| "invalid userdata handle")?;
                    i64::from_le_bytes(bytes)
                };
                let handle = Handle::new(raw).ok_or("invalid userdata handle")?;
                let id = self.guest_table()?;
                #[cfg(target_os = "linux")]
                if op == "ud" && size >= std::mem::size_of::<[usize; 2]>() {
                    self.peer
                        .as_mut()
                        .ok_or("no host")?
                        .caller_userdata
                        .insert(raw);
                }
                self.peer
                    .as_mut()
                    .ok_or("no host")?
                    .objects
                    .insert(id, (handle, size, slots));
                s.values.push(Userdata(id));
                #[cfg(target_os = "linux")]
                if op == "ud" {
                    // The arena already accounts for the backing slot.
                    // Check GC only after the C block is visible and rooted.
                    let payload = size.saturating_add(slots * 16);
                    if self.host_allocation_due(payload) {
                        self.host_allocation_step(s)?;
                    }
                }
            }
            "udid" => {
                if let Userdata(id) = x
                    && let Some(obj) = self.peer.as_ref().and_then(|p| p.objects.get(&id))
                {
                    n = obj.0.wire(Kind::Userdata);
                    if let Some(stream) = self.peer.as_mut().unwrap().streams.get_mut(&n)
                        && !stream.exposed
                    {
                        payload.extend_from_slice(&stream.rng.host_bytes());
                        stream.exposed = true;
                    }
                }
            }
            "getuv" => {
                let r = self.debug_library("debug.getuservalue", &[x, Int(b)])?;
                n = if r.len() > 1 { kind(&r[0]) } else { -1 };
                s.values.push(at(&r, 0))
            }
            "setuv" => {
                n = i64::from(
                    at(
                        &self.debug_library("debug.setuservalue", &[x, s.pop()?, Int(b)])?,
                        0,
                    ) != Nil,
                )
            }
            "numstr" => {
                if matches!(x, Int(_) | Float(_)) {
                    payload = render(&x);
                    n = payload.len() as i64 + 1
                }
            }
            "strnum" => {
                let len = data.len();
                if let Some(v) = crate::stdlib::numeric(&Value::bytes(data)) {
                    s.values.push(v);
                    n = len as i64 + 1
                }
            }
            "where" => s.values.push(Value::bytes(
                self.error_location(a as usize).unwrap_or_default(),
            )),
            "traceback" => s
                .values
                .push(self.traceback(&[if b == 0 { Nil } else { Value::bytes(data) }, Int(a)])?),
            "newthread" | "tothread" => {
                let value = if op == "newthread" {
                    #[cfg(target_os = "linux")]
                    if self.host_allocation_due(0) {
                        self.host_allocation_step(s)?;
                    }
                    self.api_thread(s, "newthread")?;
                    self.collector.recent_slots.clear();
                    s.get(-1)
                } else {
                    x
                };
                n = if let Thread(id) = value {
                    let peer = self.peer.as_mut().ok_or("no host")?;
                    peer.thread_handles.insert(id);
                    id as i64
                } else {
                    -1
                }
            }
            "top" | "loadtop" => {
                #[cfg(target_os = "linux")]
                if op == "loadtop" && self.host_allocation_due(0) {
                    self.host_allocation_step(s)?;
                }
                if op == "loadtop" {
                    // lua_load catches every error up to "loadend".
                    self.debug_state.add_guards(1);
                    if let Some(peer) = &mut self.peer {
                        peer.loads.push(LoadScope {
                            #[cfg(target_os = "linux")]
                            contiguous_thread: (a != 0).then_some(self.threads.current),
                            ..LoadScope::default()
                        });
                    }
                }
                n = s.top();
            }
            "loadend" => {
                self.debug_state.drop_guard();
                if let Some(peer) = &mut self.peer {
                    peer.loads.pop();
                }
                n = s.top();
            }
            "parsersource" => {
                let peer = self.peer.as_mut().ok_or("no host")?;
                let slot = &mut peer.loads.last_mut().ok_or("missing load scope")?.source;
                // An allocation retry reuses the same source object.
                let label = match slot {
                    Some(label) => label.clone(),
                    None => {
                        let label = peer.copies.c_string(a, data)?;
                        *slot = Some(label.clone());
                        label
                    }
                };
                return peer.copies.expose(&label);
            }
            #[cfg(target_os = "linux")]
            "parsercache" => {
                let anchor = table_id(s.get(-1))?;
                let hash_bytes = u64::try_from(a).map_err(|_| "invalid parser anchor layout")?;
                self.host_c_parser_cache(anchor, hash_bytes)?;
            }
            "toclose" | "closeslot" => {
                let slot = count(if a < 0 { s.top() + 1 + a } else { a })?;
                if slot == 0 || slot > s.values.len() {
                    return Err("invalid closing slot".into());
                }
                if op == "toclose" {
                    if closing.last().is_some_and(|&last| last >= slot) {
                        return Err("invalid closing order".into());
                    }
                    let mut registered = vec![];
                    self.register_close(&mut registered, "(C temporary)", x)?;
                    if !registered.is_empty() {
                        closing.push(slot)
                    }
                } else {
                    if closing.last() != Some(&slot) {
                        return Err("invalid closing slot".into());
                    }
                    closing.pop();
                    self.host_close_slots(s, vec![slot])?;
                    s.put(a, Nil)?
                }
            }
            "resize" => {
                let size = count(if a < 0 { s.top() + 1 + a } else { a })?;
                if closing.last().is_some_and(|&last| last > size) {
                    let start = closing.partition_point(|&slot| slot <= size);
                    self.host_close_slots(s, closing.split_off(start))?;
                }
                s.values.resize(size, Nil)
            }
            "callhandler" => {
                // Transport metadata is not a physical Lua stack write.
                s.values.push(x);
            }
            "copy" => s.put(b, x)?,
            "rotate" => {
                let i = count(if a < 0 {
                    s.top() + a
                } else {
                    a.checked_sub(1).ok_or("bad index")?
                })?;
                let t = s.values.get_mut(i..).ok_or("bad index")?;
                if !t.is_empty() {
                    t.rotate_right(b.rem_euclid(t.len() as i64) as usize)
                }
            }
            "type" => n = if s.valid(a) { kind(&x) } else { -1 },
            "integer" => n = i64::from(matches!(x, Int(_))),
            "truth" => n = i64::from(truth(&x)),
            "toint" | "tonum" => {
                if let Ok(v) = if op == "toint" {
                    integer(&x)
                } else {
                    as_float(&x).map(super::host_number::encode)
                } {
                    n = v;
                    payload.push(1)
                }
            }
            "external" => {
                let handle = Handle::new(a).ok_or("invalid external handle")?;
                self.collector.recent_slots.clear();
                let value = Rc::new(data);
                self.peer.as_mut().ok_or("no host")?.external.push((
                    handle,
                    Rc::downgrade(&value),
                    b != 0,
                ));
                s.values.push(Bytes(value));
                #[cfg(target_os = "linux")]
                if self.host_allocation_due(if b == 0 { 32 } else { 48 }) {
                    self.host_allocation_step(s)?;
                }
            }
            "cstring" => {
                let peer = self.peer.as_mut().ok_or("no host")?;
                let text = peer.copies.c_string(a, data)?;
                self.observe_string_allocation(&text);
                #[cfg(target_os = "linux")]
                if b != 0 {
                    n = i64::from(self.host_string_allocation_due(&text));
                }
                s.values.push(Bytes(text));
            }
            "tostring" => {
                #[cfg(target_os = "linux")]
                let conversion = match x {
                    Int(bits) => Some((0, bits)),
                    Float(value) => Some((1, super::host_number::encode(value))),
                    _ => None,
                };
                let value = match x {
                    Bytes(value) => value,
                    Int(_) | Float(_) => {
                        let value = Rc::new(render(&x));
                        s.put(a, Bytes(value.clone()))?;
                        self.observe_string_allocation(&value);
                        value
                    }
                    _ => return Ok((0, vec![])),
                };
                #[cfg(target_os = "linux")]
                if let Some((kind, bits)) = conversion
                    && CHANNEL.with(|channel| channel.get().is_some())
                {
                    let step = i64::from(self.host_string_allocation_due(&value));
                    send(Reply::NumberString, kind | (step << 1), &bits.to_le_bytes())?;
                }
                let peer = self.peer.as_mut().ok_or("no host")?;
                // Equal byte strings can have distinct external owners.
                if let Some((handle, _, _)) = peer
                    .external
                    .iter()
                    .find(|(_, weak, _)| weak.as_ptr() == Rc::as_ptr(&value))
                {
                    n = handle.wire(Kind::External);
                } else {
                    return peer.copies.expose(&value);
                }
            }
            "push" => s.values.push(match a {
                0 => {
                    #[cfg(target_os = "linux")]
                    if b != 0 {
                        n = i64::from(self.host_allocation_due(0));
                    }
                    Nil
                }
                1 => Bool(b != 0),
                2 => UpvalueId(b as u64),
                3 => Int(b),
                4 => {
                    let text = Rc::new(data);
                    self.observe_string_allocation(&text);
                    #[cfg(target_os = "linux")]
                    if b != 0 {
                        n = i64::from(self.host_string_allocation_due(&text));
                    }
                    Bytes(text)
                }
                5 => Float(super::host_number::decode(b)),
                6 => Table(self.guest_table()?),
                _ => return Err("bad tag".into()),
            }),
            "ptr" => {
                if let UpvalueId(id) = x {
                    n = id as i64
                }
            }
            "isc" => {
                n = i64::from(
                    matches!(x, Native(_))
                        || matches!(x,Function(id) if self.callbacks.contains_key(&id)),
                )
            }
            "cfunc" => n = self.host_cfunction(&x)?,
            "native" => {
                let name = self
                    .peer
                    .as_ref()
                    .ok_or("no host")?
                    .natives
                    .get(count(a)?)
                    .ok_or("invalid builtin")?;
                if b != 0
                    && (matches!(*name, host_gmatch::NAME | host_lines::NAME | WRAP_ENTRY)
                        || host_libraries::package_entry(name))
                {
                    let results = if host_libraries::package_entry(name) {
                        let cell = s.upvalues.first().ok_or("missing package state")?;
                        self.call_package(name, cell, &s.values)?
                    } else if *name == WRAP_ENTRY {
                        self.call_host_wrapper(&s.upvalues, s.values.clone(), None)?
                    } else if *name == host_lines::NAME {
                        self.call_lines(&s.upvalues, s.values.first())?
                    } else {
                        let state = s.upvalues.get(2).ok_or("missing pattern state")?;
                        let state = state.borrow().clone();
                        self.call_gmatch(state, &s.values)?
                    };
                    // Zero already requests ordinary builtin dispatch.
                    n = if results.is_empty() {
                        -1
                    } else {
                        results.len() as i64
                    };
                    s.values.extend(results);
                } else if b != 0
                    && matches!(*name, "math.random" | "math.randomseed")
                    && let Some(state) = s.upvalues.first()
                {
                    let state = state.borrow().clone();
                    let results = self.call_random(name, state, &s.values)?;
                    n = results.len() as i64;
                    s.values.extend(results);
                } else {
                    s.values.push(Native(name));
                }
            }
            "closure" => {
                if a <= 0 {
                    return Err("invalid C callback".into());
                }
                // Light C functions compare by address. The client interns that
                // address locally. Reuse a live function with the same handle.
                if b == 0
                    && let Some((&id, _)) = self.callbacks.iter().find(|(id, cb)| {
                        matches!(cb,Callback::Peer(h) if *h==a)
                            && self.callback_slots.get(id).is_some_and(Vec::is_empty)
                    })
                {
                    s.values.push(Function(id));
                    return Ok((0, vec![]));
                }
                let base = s
                    .values
                    .len()
                    .checked_sub(count(b)?)
                    .ok_or("missing upvalues")?;
                let slots = s
                    .values
                    .drain(base..)
                    .map(|v| Rc::new(RefCell::new(v)))
                    .collect();
                let id = self.alloc_function();
                self.callbacks.insert(id, Callback::Peer(a));
                self.callback_slots.insert(id, slots);
                s.values.push(Function(id));
                if b > 0 {
                    let peer = self.peer.as_mut().ok_or("no host")?;
                    n = peer.identity(super::gc::Object::Function(id))?;
                    self.collector.recent_slots.clear();
                    #[cfg(target_os = "linux")]
                    if self.host_allocation_due(32 + count(b)? * 16) {
                        n = -n;
                    }
                }
            }
            "isloadmem" => {
                if let Bytes(message) = x
                    && self.host_memory_message(&message)
                {
                    self.peer.as_mut().unwrap().allocation_error = std::rc::Weak::new();
                    n = 1;
                }
            }
            "binarymore" => n = crate::chunk::binary_threshold(&data) as i64,
            "binarystring" => {
                n = i64::from(crate::chunk::binary_has_saved_string(&data, a != 0));
            }
            "fixedmore" => n = i64::from(crate::chunk::fixed_needs_more(&data)),
            "load" | "loadbuffer" | "loadreader" => {
                let (source, name, mode) = if op == "load" {
                    let mode = s.pop()?;
                    (Value::bytes(data), s.pop()?, mode)
                } else {
                    let mut data = data;
                    let (label, flags) = load_splits(data.len(), a, b)?;
                    let mode = if b < 0 {
                        Nil
                    } else {
                        Value::bytes(data.split_off(flags))
                    };
                    let name = (a >= 0).then(|| Value::bytes(data.split_off(label)));
                    let source = Value::bytes(data);
                    let name = name.unwrap_or_else(|| source.clone());
                    (source, name, mode)
                };
                let args = [source, name, mode, self.host_globals()];
                let reader = op == "loadreader";
                let parser_events = cfg!(target_os = "linux")
                    && op == "loadbuffer"
                    && self.peer.as_ref().is_some_and(|peer| {
                        peer.loads.last().is_some_and(|scope| scope.cache.is_some())
                    });
                let r = if reader || parser_events {
                    let flags = match &args[2] {
                        Bytes(mode) => crate::stdlib::option_name(mode),
                        _ => b"bt",
                    };
                    let mut refill = |vm: &mut Self, levels, event| {
                        if !reader && matches!(event, crate::lexer::ParseEvent::Refill) {
                            return Ok(ControlFlow::Continue(Rc::default()));
                        }
                        vm.host_read_text(s, levels, event)
                    };
                    self.parse_input(&args, flags, true, None, Some(&mut refill), None)?
                } else {
                    self.load_input(&args, true)?
                };
                if at(&r, 0) == Nil {
                    n = 3;
                    s.values.push(at(&r, 1))
                } else {
                    let function = at(&r, 0);
                    if op != "load" {
                        let Function(id) = function else {
                            return Err("missing loaded function".into());
                        };
                        if let Some((anchor, cache, _)) = self
                            .peer
                            .as_mut()
                            .and_then(|peer| peer.loads.last_mut()?.cache.take())
                        {
                            // Closing the parser clears the key. When it aborts,
                            // a reader that retained the anchor keeps the cache.
                            self.set(anchor, Key::Table(cache), Nil);
                        }
                        #[cfg(target_os = "linux")]
                        self.host_loaded_literals(id)?;
                        n = -self
                            .peer
                            .as_mut()
                            .ok_or("no host")?
                            .identity(super::gc::Object::Function(id))?;
                    }
                    s.values.push(function);
                    #[cfg(target_os = "linux")]
                    if op == "loadbuffer"
                        && let Some(scope) =
                            self.peer.as_mut().and_then(|peer| peer.loads.last_mut())
                    {
                        scope.loaded = true;
                    }
                }
            }
            "get" | "rawget" | "set" | "rawset" | "setfield" | "geti" | "rawgeti" | "seti"
            | "rawseti" => {
                // A failed lua_resume exposes the operands in their
                // original order. Integer keys never occupy a stack slot.
                let set = matches!(op, "set" | "rawset" | "setfield" | "seti" | "rawseti");
                let integer_key = op.ends_with('i');
                let consumed = usize::from(set) + usize::from(!integer_key);
                let base = s
                    .values
                    .len()
                    .checked_sub(consumed)
                    .ok_or("stack underflow")?;
                let key = if integer_key {
                    Int(b)
                } else if op == "setfield" {
                    s.get(-1)
                } else {
                    s.values[base].clone()
                };
                let table = if a == 0 { self.host_globals() } else { x };
                if set {
                    let value = s.get(if op == "setfield" { -2 } else { -1 });
                    if op.starts_with("raw") {
                        self.raw_set(table_id(table)?, Key::writable(key)?, value, integer_key)?
                    } else {
                        let operation = self.assign_op(table.clone(), key, value);
                        if operation.is_err()
                            && let Some(anchor) = self.slow_set_anchor(&table)
                        {
                            s.values.push(anchor);
                        }
                        self.host_finish_operator(s, operation?)?;
                    }
                    s.values.truncate(base);
                } else {
                    let v = if op.starts_with("raw") {
                        self.get(table_id(table)?, key)
                    } else {
                        let operation = self.lookup_op(table, key)?;
                        self.host_finish_operator(s, operation)?
                    };
                    n = kind(&v);
                    s.values.truncate(base);
                    s.values.push(v);
                }
            }
            "getmt" => {
                if let Some(mt) = self.raw_metatable(&x) {
                    s.values.push(Table(mt));
                    n = 1
                }
            }
            "setmt" => {
                let mt = s.pop()?;
                self.set_raw_metatable(&x, if mt == Nil { None } else { Some(table_id(mt)?) });
                #[cfg(target_os = "linux")]
                if let Userdata(id) = x
                    && let Some(peer) = self.peer.as_ref()
                    && let Some((handle, _, _)) = peer.objects.get(&id)
                {
                    let raw = handle.wire(Kind::Userdata);
                    if peer.caller_userdata.contains(&raw) {
                        self.register_c_file(id, raw, self.has_file_metatable(&x))?;
                    }
                }
                n = 1
            }
            "rawlen" => {
                n = match x {
                    Bytes(v) => v.len() as i64,
                    Table(i) => self.len(i),
                    Userdata(i) => self.test_userdata_len(i).unwrap_or(0) as i64,
                    _ => 0,
                }
            }
            "len" => {
                let operation = self.prepare_unary("#", x)?;
                let value = self.host_finish_operator(s, operation)?;
                s.values.push(value);
            }
            "next" => {
                let Table(id) = x else {
                    return Err("table expected".into());
                };
                let pair = self.raw_next(id, s.get(-1))?;
                s.pop()?;
                if let Some((key, value)) = pair {
                    n = 1;
                    s.values.extend([key.value(), value]);
                }
            }
            "ref" | "unref" => {
                let v = if op == "ref" { s.pop()? } else { Int(b) };
                let r = self.test_ref(if op == "ref" { "T.ref" } else { "T.unref" }, vec![v, x])?;
                if let Some(Int(id)) = r.first() {
                    n = *id
                }
            }
            "equal" => {
                n = i64::from(
                    s.valid(a) && s.valid(b) && super::binary("==", x, s.get(b))? == Bool(true),
                )
            }
            "eq" | "lt" | "le" => {
                if s.valid(a) && s.valid(b) {
                    let operation = self.prepare_binary(
                        match op {
                            "eq" => "==",
                            "lt" => "<",
                            _ => "<=",
                        },
                        x,
                        s.get(b),
                    )?;
                    n = i64::from(truth(&self.host_finish_operator(s, operation)?));
                }
            }
            "arith" => {
                let op = *[
                    "+", "-", "*", "%", "^", "/", "//", "&", "|", "~", "<<", ">>", "-", "~",
                ]
                .get(a as usize)
                .ok_or("invalid operator")?;
                if a >= 12 {
                    // lua_arith duplicates the unary operand before dispatch.
                    s.values.push(s.get(-1));
                }
                let base = s.values.len().checked_sub(2).ok_or("stack underflow")?;
                let operation = if a >= 12 {
                    self.prepare_unary(op, s.get(-1))?
                } else {
                    self.prepare_binary(op, s.get(-2), s.get(-1))?
                };
                let v = self.host_finish_operator(s, operation)?;
                s.values.truncate(base);
                s.values.push(v);
            }
            "concat" => {
                let count = count(a)?;
                #[cfg(target_os = "linux")]
                let previous = self
                    .peer
                    .as_mut()
                    .unwrap()
                    .api_concat_depth
                    .replace(self.depth);
                let result = self.host_concat(s, count);
                #[cfg(target_os = "linux")]
                {
                    self.peer.as_mut().unwrap().api_concat_depth = previous;
                }
                result?;
                #[cfg(target_os = "linux")]
                if count > 0 && self.host_allocation_due(0) {
                    self.host_allocation_step(s)?;
                }
            }
            "gc" => {
                let peer = self.peer.as_mut().unwrap();
                let prefix = thread_prefix(&peer.call_bases, self.threads.current);
                let previous = peer.gc_top.replace((prefix + 1 + s.values.len(), true));
                if a == 5 {
                    self.plan_host_step(&s.values);
                }
                let result = if matches!(a, 2 | 5) && !self.finalizing() {
                    self.with_host_caller_slots(s, |vm| vm.host_control(op, a, b, data))
                } else {
                    self.host_control(op, a, b, data)
                };
                self.peer.as_mut().unwrap().gc_top = previous;
                n = result?;
            }
            "gcparam" | "setwarn" => n = self.host_control(op, a, b, data)?,
            "dump" if b != 0 => match self.dump_blocks(s.get(-1), a != 0) {
                Ok(blocks) => payload = blocks,
                Err(_) => n = 1,
            },
            "dump" => match self.dump_function(s.get(-1), a != 0) {
                Ok(Bytes(v)) => payload = (*v).clone(),
                _ => n = 1,
            },
            _ => return host_debug::step(self, self.threads.current, s, op, a, b, data),
        }
        Ok((n, payload))
    }
}

#[cfg(all(test, target_os = "linux"))]
#[test]
fn allocation_reply_round_trip() {
    for id in [1i64, 5, 1 << 32, i64::MAX] {
        let mut ack = [0u8; 40];
        ack[..11].copy_from_slice(b"objectready");
        for code in [0, id, -id, i64::MIN] {
            ack[16..24].copy_from_slice(&code.to_le_bytes());
            let (op, accepted, _, data) = read_request(&ack[..]).unwrap();
            let result = object_reply(id, accepted, op == "objectready", data.is_empty());
            assert_eq!(result, (code >= 0).then_some(code == id));
        }
        assert_eq!(object_reply(id, id, false, true), None);
        assert_eq!(object_reply(id, id, true, false), None);
        for committed in [true, false] {
            let token = resize_token(id, committed);
            let mut frame = Vec::new();
            write_reply(&mut frame, Reply::EndResize as i64, token, &[]).unwrap();
            let signed = if committed { id } else { -id };
            assert_eq!(frame.len(), 24);
            assert_eq!(frame[..8], 120i64.to_le_bytes());
            assert_eq!(frame[8..16], signed.to_le_bytes());
            assert_eq!(frame[16..], [0; 8]);
        }
    }
}
