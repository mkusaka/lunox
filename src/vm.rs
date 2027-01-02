//! Interpreter state, native libraries and Lua's adjustment of result lists.
use crate::cells::Selector;
use crate::collectable::Arena;
use crate::compiler::Block;
use crate::kernels::accounting::{enter_dispatch_depth, leave_dispatch_depth};
use crate::kernels::at::at;
use crate::kernels::bootstrap::stream_binding;
use crate::kernels::border::sparse_border;
use crate::kernels::closing::close_each;
use crate::kernels::extreme_scan::ExtremeScan;
use crate::kernels::finalization::close_arguments;
pub(super) use crate::kernels::handler_frames::native_call_full as protected_native_error;
use crate::kernels::handler_frames::{enter_library_heap, leave_library_heap, native_call_full};
use crate::kernels::hook_count::charge_step;
#[cfg(all(feature = "c-host", target_os = "linux"))]
use crate::kernels::host_stack::library_worker_limit;
use crate::kernels::iterator_return::{iterator_prefix, iterator_results};
pub(crate) use crate::kernels::ordinary::{CloseDecision, CloseHandler};
use crate::kernels::ordinary::{
    begin_close_error, defer_error_closers, finish_close_error, record_close_success,
};
use crate::kernels::reachability::allocate_slot;
pub(super) use crate::kernels::retry::reject_protected_overflow;
use crate::kernels::scoped::scoped;
use crate::kernels::selection::{pick_tail, selector_prefix, vararg_count};
use crate::kernels::stack_limit::stack_fits;
use crate::kernels::transitions::{exchange, pairs_results};
use crate::ops::{binary, render, truth, unary};
use crate::scope_slot::ScopeSlot;
use std::cell::{OnceCell, RefCell};
use std::collections::HashMap;
use std::hash::{BuildHasher, RandomState};
use std::ops::ControlFlow;
use std::rc::Rc;

// Empty VM metadata maps need no entropy until they actually hash a key.
#[derive(Clone, Default)]
struct DeferredSeed(OnceCell<RandomState>);

impl BuildHasher for DeferredSeed {
    type Hasher = <RandomState as BuildHasher>::Hasher;

    #[inline]
    fn build_hasher(&self) -> Self::Hasher {
        self.0.get_or_init(RandomState::new).build_hasher()
    }
}

type DeferredMap<K, V> = HashMap<K, V, DeferredSeed>;

#[cfg(all(feature = "c-host", target_os = "linux"))]
#[path = "host_windows.rs"]
mod host_windows;

enum ExtremeStep {
    Compare(Value, Values),
    Winner(Value),
}

// A reader's next piece, empty at the end of input, or load's results.
type LoadPiece = ControlFlow<Values, Rc<Vec<u8>>>;
type LoadRefill<'a> =
    &'a mut dyn FnMut(&mut Lua, usize, crate::lexer::ParseEvent) -> Result<LoadPiece>;
type ParserAnchor = (usize, u64);
type ReserveLoadClosure<'a> = &'a mut dyn FnMut(
    &mut Lua,
    usize,
    Option<&Rc<Vec<u8>>>,
) -> Result<(usize, Option<ParserAnchor>)>;

struct LoadClosure<'a> {
    reserve: Option<ReserveLoadClosure<'a>>,
    id: Option<usize>,
    parser_anchor: Option<ParserAnchor>,
}

impl LoadClosure<'_> {
    fn prepare(
        &mut self,
        vm: &mut Lua,
        upvalues: usize,
        source: Option<&Rc<Vec<u8>>>,
    ) -> Result<ControlFlow<Values>> {
        if let Some(reserve) = self.reserve.take() {
            let saved = vm.debug_state.failed.as_ref().map_or(0, Vec::len);
            match reserve(vm, upvalues, source) {
                Ok((id, anchor)) => {
                    self.id = Some(id);
                    self.parser_anchor = anchor;
                }
                Err(error) => return vm.reader_error(error, saved).map(ControlFlow::Break),
            }
        }
        Ok(ControlFlow::Continue(()))
    }

    fn binary(&mut self, vm: &mut Lua, data: &[u8]) -> Result<ControlFlow<Values>> {
        if self.reserve.is_some()
            && let Some(upvalues) = crate::chunk::binary_upvalue_count(data)
        {
            return self.prepare(vm, upvalues, None);
        }
        Ok(ControlFlow::Continue(()))
    }

    fn finish(self, vm: &mut Lua) -> Result<usize> {
        match self.id {
            Some(id) => Ok(id),
            None => vm.guest_function(),
        }
    }
}

// Lua 5.5 LUAI_MAXCCALLS. Protected calls and handler retries consume
// native frames even when the register VM stores them on the heap.
pub(crate) const NATIVE_LIMIT: usize = 200;
const BASE_NATIVE_DEPTH: usize = 2;
// Keep the numeric C selectors and Lua's option names in the same order.
const GC_PARAMETERS: [&str; 6] = [
    "minormul",
    "majorminor",
    "minormajor",
    "pause",
    "stepmul",
    "stepsize",
];

#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Nil,
    Bool(bool),
    Int(i64),
    Float(f64),
    Bytes(Rc<Vec<u8>>),
    Table(usize),
    Userdata(usize),
    Function(usize),
    Thread(usize),
    Native(&'static str),
    UpvalueId(u64),
}

#[path = "byte_key.rs"]
mod byte_key;
// Stored keys own their bytes or refer to static names. A read-only
// lookup can reborrow the key type for the lifetime of an AST identifier.
type ByteKey = byte_key::ByteKey<'static>;
pub(crate) type Key = KeyRef<'static>;

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(crate) enum KeyRef<'a> {
    Bool(bool),
    Int(i64),
    Float(u64),
    Bytes(byte_key::ByteKey<'a>),
    Table(usize),
    Userdata(usize),
    Function(usize),
    Thread(usize),
    Native(&'static str),
    UpvalueId(u64),
}

#[cfg(kani)]
#[path = "key_proofs.rs"]
mod key_proofs;

impl Value {
    /// Construct an immutable Lua byte string. Clones share its storage.
    pub fn bytes(data: Vec<u8>) -> Self {
        Self::Bytes(Rc::new(data))
    }
}

impl Key {
    fn shared(data: Rc<Vec<u8>>) -> Self {
        Self::Bytes(ByteKey::Shared(data))
    }

    fn literal(data: &'static [u8]) -> Self {
        Self::Bytes(ByteKey::Borrowed(data))
    }

    fn bytes(data: Vec<u8>) -> Self {
        Self::Bytes(ByteKey::Shared(Rc::new(data)))
    }

    fn new(v: Value) -> Option<Self> {
        Some(match v {
            Value::Nil => return None,
            Value::Float(x) if x.is_nan() => return None,
            Value::Float(x) => match crate::stdlib::exact_int(x) {
                Some(i) => Self::Int(i),
                None => Self::Float(x.to_bits()),
            },
            Value::Bool(x) => Self::Bool(x),
            Value::Int(x) => Self::Int(x),
            Value::Bytes(x) => Self::shared(x),
            Value::Table(x) => Self::Table(x),
            Value::Userdata(x) => Self::Userdata(x),
            Value::Function(x) => Self::Function(x),
            Value::Thread(x) => Self::Thread(x),
            Value::Native(x) => Self::Native(x),
            Value::UpvalueId(x) => Self::UpvalueId(x),
        })
    }

    // next resumes from a stored key, without the float-to-integer
    // coercion performed by ordinary reads and writes (Lua findindex).
    fn cursor(value: Value) -> Option<Self> {
        let float = matches!(value, Value::Float(_));
        Self::new(value).filter(|k| !float || matches!(k, Self::Float(_)))
    }

    fn writable(value: Value) -> std::result::Result<Self, &'static str> {
        let error = if matches!(value, Value::Nil) {
            "table index is nil"
        } else {
            "table index is NaN"
        };
        Self::new(value).ok_or(error)
    }

    fn value(&self) -> Value {
        match self {
            Self::Bool(x) => Value::Bool(*x),
            Self::Int(x) => Value::Int(*x),
            Self::Float(x) => Value::Float(f64::from_bits(*x)),
            Self::Bytes(x) => Value::Bytes(x.shared()),
            Self::Table(x) => Value::Table(*x),
            Self::Userdata(x) => Value::Userdata(*x),
            Self::Function(x) => Value::Function(*x),
            Self::Thread(x) => Value::Thread(*x),
            Self::Native(x) => Value::Native(x),
            Self::UpvalueId(x) => Value::UpvalueId(*x),
        }
    }
}

type Result<T> = std::result::Result<T, String>;
pub(crate) type Values = Vec<Value>;
#[path = "interactive.rs"]
mod interactive;
#[path = "source_labels.rs"]
mod source_labels;
#[path = "storage.rs"]
pub(crate) mod storage;
#[path = "test_memory.rs"]
mod test_memory;
use storage::Table;

type TableSlot = std::cell::LazyCell<Table>;

// Function IDs are arena offsets. Native functions and released entries
// leave holes; sweep still owns ID reuse.
#[derive(Default)]
struct ByteFunctions(Vec<Option<Rc<bytevm::ByteFn>>>);

impl ByteFunctions {
    #[inline]
    fn get(&self, id: &usize) -> Option<&Rc<bytevm::ByteFn>> {
        self.0.get(*id)?.as_ref()
    }

    fn get_mut(&mut self, id: &usize) -> Option<&mut Rc<bytevm::ByteFn>> {
        self.0.get_mut(*id)?.as_mut()
    }

    #[inline]
    fn contains_key(&self, id: &usize) -> bool {
        self.get(id).is_some()
    }

    fn insert(&mut self, id: usize, function: Rc<bytevm::ByteFn>) {
        if id >= self.0.len() {
            self.0.resize_with(id + 1, || None);
        }
        self.0[id] = Some(function);
    }

    fn remove(&mut self, id: &usize) {
        if let Some(slot) = self.0.get_mut(*id) {
            *slot = None;
        }
    }

    fn values(&self) -> impl Iterator<Item = &Rc<bytevm::ByteFn>> {
        self.0.iter().filter_map(Option::as_ref)
    }
}

// The two arenas: the table slots, and the count of function slots.
impl Arena for Vec<TableSlot> {
    #[inline]
    fn grow(&mut self) -> usize {
        let id = self.len();
        self.push(TableSlot::default());
        id
    }
}

impl Arena for usize {
    #[inline]
    fn grow(&mut self) -> usize {
        *self += 1;
        *self - 1
    }
}
type TableFactories = [fn() -> Table; Builtin::Os.id() + 1];

// The initial arena is reserved before the first guest allocation.
// Names for the original allocation order let lazy initializers refer
// to other slots without capturing the VM or allocating a closure.
// After collection a slot is an ordinary reusable table ID.
#[derive(Clone, Copy)]
#[repr(usize)]
pub(crate) enum Builtin {
    Global,
    Math,
    Debug,
    StringLib,
    Coroutine,
    TableLib,
    Utf8,
    StringMeta,
    Io,
    Stdout,
    Stderr,
    FileMeta,
    FileMethods,
    Package,
    Preload,
    Loaded,
    Searchers,
    Registry,
    Os,
}

impl Builtin {
    const fn id(self) -> usize {
        self as usize
    }
}

// One field list drives both initial native reads and the materialized
// table. Numeric constants need no shared identity. String constants
// still come from the initializer so rawget returns the same allocation.
struct Library {
    name: &'static str,
    hint: usize,
    fields: &'static [&'static str],
    directory: [u8; 128],
}

// Installed spellings include a module prefix, lookup keys do not.
// Each bucket only suggests a candidate. A stored key must still match
// in full, including bytes after a NUL, before returning its native.
const fn native_bucket(bytes: &[u8], start: usize) -> usize {
    let n = bytes.len() - start;
    (8 * n + 5 * bytes[start] as usize + bytes[start + n / 2] as usize) % 128
}

const fn native_directory(fields: &[&str], start: usize) -> [u8; 128] {
    let mut slots = [u8::MAX; 128];
    let mut i = 0;
    while i < fields.len() {
        let name = fields[i].as_bytes();
        assert!(name.len() > start && name.len() <= start + 12);
        let slot = native_bucket(name, start);
        assert!(slots[slot] == u8::MAX);
        slots[slot] = i as u8;
        i += 1;
    }
    slots
}

fn math_fields() -> [(&'static [u8], Value); 4] {
    [
        (b"pi", Value::Float(std::f64::consts::PI)),
        (b"huge", Value::Float(f64::INFINITY)),
        (b"maxinteger", Value::Int(i64::MAX)),
        (b"mininteger", Value::Int(i64::MIN)),
    ]
}

impl Library {
    fn lookup(&self, key: &[u8]) -> Option<&'static str> {
        if key.is_empty() || key.len() > 12 {
            return None;
        }
        let i = usize::from(self.directory[native_bucket(key, 0)]);
        let &field = self.fields.get(i)?;
        (field.as_bytes().get(self.name.len() + 1..) == Some(key)).then_some(field)
    }
}

#[cfg(kani)]
#[kani::proof]
fn native_directory_ignores_the_module_prefix() {
    let bytes: [u8; 32] = kani::any();
    let start = usize::from(kani::any::<u8>());
    let len = usize::from(kani::any::<u8>());
    kani::assume((1..=12).contains(&len) && start + len <= bytes.len());
    let full = &bytes[..start + len];
    let slot = native_bucket(full, start);
    assert!(slot < 128);
    assert_eq!(slot, native_bucket(&full[start..], 0));
}

const fn library(id: usize) -> Option<&'static Library> {
    macro_rules! library {
        ($slot:ident, $module:literal, $hint:literal, $($field:literal),+) => {
            if id == Builtin::$slot.id() {
                const FIELDS: &[&str] = &[$(concat!($module, ".", $field)),+];
                const MODULE: Library = Library {
                    name: $module,
                    hint: $hint,
                    fields: FIELDS,
                    directory: native_directory(FIELDS, $module.len() + 1),
                };
                return Some(&MODULE);
            }
        };
    }
    library!(
        Math,
        "math",
        32,
        "random",
        "randomseed",
        "abs",
        "acos",
        "asin",
        "atan",
        "ceil",
        "cos",
        "deg",
        "exp",
        "floor",
        "fmod",
        "frexp",
        "ldexp",
        "log",
        "max",
        "min",
        "modf",
        "rad",
        "sin",
        "sqrt",
        "tan",
        "tointeger",
        "type",
        "ult"
    );
    library!(
        Debug,
        "debug",
        16,
        "debug",
        "getlocal",
        "setlocal",
        "getmetatable",
        "setmetatable",
        "getinfo",
        "traceback",
        "getregistry",
        "gethook",
        "sethook",
        "getupvalue",
        "setupvalue",
        "upvalueid",
        "getuservalue",
        "setuservalue",
        "upvaluejoin"
    );
    library!(
        StringLib, "string", 17, "gmatch", "dump", "byte", "char", "pack", "unpack", "packsize",
        "format", "find", "match", "gsub", "len", "lower", "rep", "reverse", "sub", "upper"
    );
    library!(
        Coroutine,
        "coroutine",
        8,
        "create",
        "wrap",
        "running",
        "isyieldable",
        "resume",
        "yield",
        "close",
        "status"
    );
    library!(
        TableLib, "table", 8, "insert", "remove", "concat", "unpack", "pack", "move", "sort",
        "create"
    );
    library!(
        Utf8,
        "utf8",
        8,
        "char",
        "codes",
        "codepoint",
        "len",
        "offset"
    );
    library!(Io, "io", 6, "write", "output", "flush", "type");
    library!(
        Os,
        "os",
        6,
        "clock",
        "exit",
        "date",
        "time",
        "difftime",
        "setlocale"
    );
    None
}

// Initially only the standard output streams have individual metatables.
// All writes and whole-map traversals see an ordinary mutable hash map.
const STREAMS: [(usize, usize); 2] = [
    (Builtin::Stdout.id(), Builtin::FileMeta.id()),
    (Builtin::Stderr.id(), Builtin::FileMeta.id()),
];

// A closure captures bindings at declaration, sharing the cells of those
// bindings. Objects only contain numeric references into the owning VM.
pub(crate) type Slot = Rc<RefCell<Value>>;
type ScalarCallback = Box<dyn Fn(&[Value]) -> Result<Values>>;
enum Callback {
    Rust(ScalarCallback),
    Gmatch(ScalarCallback),
    #[cfg(feature = "c-host")]
    Peer(i64),
}
#[cfg(feature = "c-host")]
#[path = "host_api.rs"]
pub(crate) mod host_api;
#[cfg(any(feature = "c-host", kani, test))]
#[path = "host_lifetime.rs"]
mod host_lifetime;
#[cfg(any(feature = "c-host", kani, test))]
#[path = "host_number.rs"]
mod host_number;

// The native API can hand off a concrete value. Lua locals remain
// mutable through the debugger until each individual close is invoked.
trait CloseTarget: Sized {
    fn root_all(roots: &mut gc::Roots, targets: &[Self]);
    fn current(self) -> Value;
    fn into_slot(self) -> Slot;
    fn detach(_targets: &mut [Self]) {}
}

/// The effects of one unwind. verification/closing.rs proves the order of
/// their calls and assumes the contracts of this implementation.
pub(crate) trait Closing<C> {
    /// A reset of this thread will close the rest.
    fn keeps_rest(&mut self) -> bool;
    /// An exit request ends the unwind before the next target.
    fn exits(&mut self) -> bool;
    /// Run the message handler on the error the next target receives.
    fn prepare(&mut self);
    /// Leave the rest to the coroutine recovery loop or a reset.
    fn leaves_rest(&mut self) -> bool;
    fn failed(&self) -> bool;
    /// Hand targets to the thread, above its older registrations.
    fn retain(&mut self, rest: Vec<C>);
    fn detach(&mut self, rest: &mut Vec<C>);
    /// Run the close method of one target.
    fn call(&mut self, target: C);
}

struct Unwinding<'a, T> {
    vm: &'a mut Lua,
    outcome: Result<T>,
    shutdown: Option<ExitRequest>,
    clean_exit: bool,
    transformed: bool,
    deferred: bool,
    // Check each call against the level limit, as a reset does.
    reset: bool,
}

impl<T, C: CloseTarget> Closing<C> for Unwinding<'_, T> {
    fn keeps_rest(&mut self) -> bool {
        (self.outcome.is_err() && self.vm.unrecoverable()) || self.vm.leaves_closers()
    }

    fn exits(&mut self) -> bool {
        // Closing the state unwinds the main thread as a normal return.
        // Suspend the exit guard only while running the cleanup methods.
        if let Some(request) = self.vm.exit_request {
            if !request.close || self.vm.threads.current != 0 {
                return true;
            }
            self.shutdown = self.vm.exit_request.take();
            self.clean_exit = self.vm.pending_error.is_none();
        }
        false
    }

    fn prepare(&mut self) {
        self.transformed = self.shutdown.is_none()
            && self
                .outcome
                .as_ref()
                .is_err_and(|message| self.vm.prepare_close_error(message));
    }

    fn leaves_rest(&mut self) -> bool {
        self.deferred = defer_error_closers(&mut self.vm.close_handler, self.transformed);
        self.deferred || self.vm.leaves_closers()
    }

    fn failed(&self) -> bool {
        self.outcome.is_err()
    }

    fn retain(&mut self, mut rest: Vec<C>) {
        if self.deferred {
            // The message handler could edit the live cells. The pending
            // registrations now belong to recovery, separately from captures.
            C::detach(&mut rest);
        }
        let slots = rest.into_iter().map(C::into_slot);
        self.vm
            .threads
            .retain_closers(slots.collect(), self.deferred);
    }

    // xpcall can still edit the failing frame. After that handler
    // returns, separate the remaining stack slots from upvalues
    // before the first error closer can change any captures.
    fn detach(&mut self, rest: &mut Vec<C>) {
        let vm = &mut *self.vm;
        vm.roots.detach_parked(vm.threads.current, vm.native_depth);
        C::detach(rest.as_mut_slice());
        C::root_all(&mut vm.roots, rest.as_slice());
    }

    fn call(&mut self, target: C) {
        let vm = &mut *self.vm;
        if self.reset
            && let Some(error) =
                crate::kernels::transitions::close_refusal(vm.native_depth, vm.sync_dispatches)
        {
            vm.pending_error = None;
            self.outcome = Err(error.into());
            return;
        }
        // A close method may itself run pcall. Keep the original error
        // out of the VM's pending slot until this invocation finishes.
        let pending = vm.pending_error.take();
        let value = target.current();
        let result = vm.call_closer(
            value,
            self.clean_exit,
            self.outcome.as_ref().err().map(String::as_str),
            pending.as_ref(),
        );
        match result {
            Ok(_) => {
                vm.pending_error = pending;
                record_close_success(&mut vm.close_handler, self.transformed);
            }
            Err(msg) => {
                if self.outcome.is_ok() && self.shutdown.is_none() {
                    vm.failed_normal_close(&msg);
                }
                // The exit guard replaces the Rust error string at
                // call boundaries. Preserve an implicit error object
                // just as we preserve an explicit one from error().
                if self.shutdown.is_some()
                    && vm.exit_request.is_none()
                    && vm.pending_error.is_none()
                {
                    vm.pending_error = Some(bytes(&msg));
                }
                self.clean_exit = false;
                self.outcome = Err(msg);
            }
        }
    }
}

impl CloseTarget for Value {
    fn root_all(roots: &mut gc::Roots, targets: &[Self]) {
        roots.values(targets);
    }

    fn current(self) -> Value {
        self
    }

    fn into_slot(self) -> Slot {
        Rc::new(RefCell::new(self))
    }
}

impl CloseTarget for Slot {
    fn root_all(roots: &mut gc::Roots, targets: &[Self]) {
        for slot in targets {
            roots.slot(slot);
        }
    }

    fn current(self) -> Value {
        self.borrow().clone()
    }

    fn into_slot(self) -> Slot {
        self
    }

    fn detach(targets: &mut [Self]) {
        for target in targets {
            let value = target.borrow().clone();
            *target = Rc::new(RefCell::new(value));
        }
    }
}

// Only the initial dispatch can reuse roots from the caller.
fn need_dispatch_scan(already_rooted: &mut bool) -> bool {
    !std::mem::take(already_rooted)
}

#[cfg(kani)]
#[kani::proof]
fn dispatch_preserves_root_membership_across_transfers_and_retries() {
    // Membership of any object in the target/arguments before and after
    // a transfer hook. Without exposure the two lists are unchanged.
    let before = kani::any::<bool>();
    let exposed = kani::any::<bool>();
    let after = if exposed { kani::any() } else { before };
    let mut reuse = !exposed;
    let scan = need_dispatch_scan(&mut reuse);
    assert_eq!(before || (scan && after), before || after);
    assert!(!reuse);

    // A redirect retains the original transfer. After a Lua bind,
    // the retry instead starts at the caller's prefix. Either way, the
    // next target and operands have to be scanned from scratch.
    let caller = kani::any::<bool>();
    let bound = kani::any::<bool>();
    let retained = if bound { caller } else { caller || before };
    let retry = kani::any::<bool>();
    let scan = need_dispatch_scan(&mut reuse);
    assert_eq!(
        retained || (scan && retry),
        caller || (!bound && before) || retry
    );
    assert!(!reuse);
}

fn bytes(s: &str) -> Value {
    Value::bytes(s.as_bytes().to_vec())
}

fn table_id(value: Value) -> Result<usize> {
    match value {
        Value::Table(id) => Ok(id),
        _ => Err("table expected".into()),
    }
}

pub struct Lua {
    modules: [usize; 3],
    registry: usize,
    tables: Vec<TableSlot>,
    // A reused builtin ID can refer to a different lazy initializer.
    original_libraries: bool,
    initial_globals: storage::Globals,
    metatables: std::cell::LazyCell<HashMap<usize, usize>>,
    primitive_metatables: [Option<usize>; 7],
    // Allocated function handles, including those on the free list.
    functions: usize,
    callbacks: DeferredMap<usize, Callback>,
    api_ids: Option<Box<test_api::Identities>>,
    api_closures: DeferredMap<usize, bool>,
    test_dispatch: Option<&'static test_api::Dispatch>,
    callback_slots: DeferredMap<usize, Vec<Slot>>,
    // The C host owns distinct exposed streams. The ordinary VM only
    // needs its simulation stream when a random function first runs.
    random: Option<crate::random::Random>,
    byte_functions: ByteFunctions,
    exported: std::collections::BTreeSet<gc::Object>,
    free_tables: Vec<usize>,
    free_functions: Vec<usize>,
    output: Vec<u8>,
    print_sink: Option<Box<dyn std::io::Write>>,
    warnings: warnings::Warnings,
    exit_request: Option<os::ExitRequest>,
    console: Option<console::Console>,
    depth: usize,
    native_depth: usize,
    // Native levels tracked outside the heap's native-depth ledger.
    sync_dispatches: usize,
    // The nearest protection's synchronous levels survive error recovery.
    close_dispatch_floor: usize,
    // Library callbacks keep the ordinary interpreter stack until return.
    library_dispatches: usize,
    protected_library_depth: usize,
    library_heap_active: bool,
    budget: Option<u64>,
    clock_origin: Option<std::time::Instant>,
    stdout_id: usize,
    threads: coroutine::Threads,
    readers: reader::Readers,
    debug_state: debug::DebugState,
    source_labels: source_labels::Labels,
    upvalue_ids: debug::UpvalueIds,
    file_loader: Option<files::FileLoader>,
    output_limit: Option<usize>,
    pattern_work: usize,
    stderr: Option<Box<dyn std::io::Write>>,
    table_budget: Option<usize>,
    function_budget: Option<usize>,
    gc_paused: bool,
    test_heap: Option<Box<test_memory::TestMemory>>,
    collector: gc::Collector,
    roots: gc::Roots,
    finalizers: gc::Finalizers,
    pending_error: Option<Value>,
    #[cfg(feature = "c-host")]
    handler_exhausted: bool,
    #[cfg(feature = "c-host")]
    peer: Option<Box<host_api::Peer>>,
    close_handler: Option<CloseHandler>,
    command_diagnostics: bool,
    final_script: bool,
}

impl Default for Lua {
    fn default() -> Self {
        Self::new()
    }
}

impl ScopeSlot<Option<CloseHandler>> for Lua {
    #[inline(always)]
    fn swap_slot(&mut self, value: Option<CloseHandler>) -> Option<CloseHandler> {
        exchange(&mut self.close_handler, value)
    }
}

impl ScopeSlot<(Option<CloseHandler>, usize)> for Lua {
    #[inline(always)]
    fn swap_slot(
        &mut self,
        (value, floor): (Option<CloseHandler>, usize),
    ) -> (Option<CloseHandler>, usize) {
        (
            exchange(&mut self.close_handler, value),
            exchange(&mut self.close_dispatch_floor, floor),
        )
    }
}

impl Lua {
    #[inline]
    pub fn new() -> Self {
        Self::bootstrap(false)
    }

    // Complete the selected bootstrap in the same frame. The standalone
    // constructor need not receive and then return a second full VM.
    fn bootstrap(command: bool) -> Self {
        let mut primitive_metatables = [None; 7];
        primitive_metatables[meta::STRING_PRIMITIVE] = Some(Builtin::StringMeta.id());
        let mut readers = reader::Readers::default();
        readers.file_metatable = Some(Builtin::FileMeta.id());
        readers.stderr_id = Some(Builtin::Stderr.id());
        let mut lua = Self {
            original_libraries: true,
            initial_globals: if command {
                storage::Globals::Command
            } else {
                storage::Globals::Embedded
            },
            modules: [
                Builtin::Package.id(),
                Builtin::Preload.id(),
                Builtin::Loaded.id(),
            ],
            registry: Builtin::Registry.id(),
            tables: Vec::with_capacity(32),
            metatables: std::cell::LazyCell::new(|| HashMap::from(STREAMS)),
            primitive_metatables,
            functions: 0,
            callbacks: DeferredMap::default(),
            api_ids: None,
            api_closures: DeferredMap::default(),
            test_dispatch: None,
            callback_slots: DeferredMap::default(),
            random: None,
            byte_functions: ByteFunctions::default(),
            exported: Default::default(),
            free_tables: Vec::new(),
            free_functions: Vec::new(),
            output: Vec::new(),
            print_sink: None,
            warnings: Default::default(),
            exit_request: None,
            console: None,
            depth: 0,
            // Account for the interpreter entry and the initial chunk.
            native_depth: BASE_NATIVE_DEPTH,
            sync_dispatches: 0,
            close_dispatch_floor: 0,
            library_dispatches: 0,
            protected_library_depth: 0,
            library_heap_active: false,
            budget: None,
            clock_origin: None,
            stdout_id: Builtin::Stdout.id(),
            threads: Default::default(),
            readers,
            debug_state: Default::default(),
            source_labels: Default::default(),
            upvalue_ids: Default::default(),
            file_loader: None,
            output_limit: None,
            pattern_work: crate::pattern::MAX_WORK,
            stderr: None,
            table_budget: None,
            function_budget: None,
            gc_paused: false,
            test_heap: None,
            collector: Default::default(),
            roots: Default::default(),
            finalizers: gc::Finalizers::standard_streams(),
            pending_error: None,
            #[cfg(feature = "c-host")]
            handler_exhausted: false,
            #[cfg(feature = "c-host")]
            peer: None,
            close_handler: None,
            command_diagnostics: false,
            final_script: false,
        };
        if command {
            lua.clock_origin = Some(std::time::Instant::now());
            lua.enable_command_diagnostics();
        }
        lua.install_boot_slots(command);
        lua
    }

    fn install_boot_slots(&mut self, command: bool) {
        // Constant indices let codegen address the factories directly
        // instead of loading pointers from a relocated static array.
        macro_rules! install {
            ($id:ident $(, $factory:expr)?) => {{
                debug_assert_eq!(self.tables.len(), Builtin::$id.id());
                let factory = Self::BOOT_FACTORIES[Builtin::$id.id()];
                $(let factory = if command { $factory } else { factory };)?
                self.tables.push(TableSlot::new(factory));
            }};
        }
        install!(Global, Self::COMMAND_FACTORIES[0]);
        install!(Math);
        install!(Debug);
        install!(StringLib);
        install!(Coroutine);
        install!(TableLib);
        install!(Utf8);
        install!(StringMeta);
        install!(Io);
        install!(Stdout);
        install!(Stderr);
        install!(FileMeta);
        install!(FileMethods);
        install!(Package);
        install!(Preload);
        install!(Loaded, Self::COMMAND_FACTORIES[1]);
        install!(Searchers);
        install!(Registry);
        if command {
            install!(Os);
        }
    }

    const BOOT_FACTORIES: TableFactories = Self::builtin_factories(false);
    // Only these two entries use a different factory in command mode.
    const COMMAND_FACTORIES: [fn() -> Table; 2] = {
        let command = Self::builtin_factories(true);
        [command[Builtin::Global.id()], command[Builtin::Loaded.id()]]
    };

    const fn builtin_factories(command: bool) -> TableFactories {
        let mut factories: TableFactories = [Table::new; Builtin::Os.id() + 1];
        Self::init(&mut factories, command);
        Self::init_string_metatable(&mut factories);
        Self::open_io(&mut factories);
        Self::open_package(&mut factories, command);
        Self::open_registry(&mut factories);
        Self::install_command_defaults(&mut factories);
        factories
    }

    const fn init(factories: &mut TableFactories, command: bool) {
        let globals = if command {
            storage::Globals::Command
        } else {
            storage::Globals::Embedded
        };
        factories[0] = globals.factory();
        fn utf8_constants(table: &mut Table) {
            let pattern = b"[\0-\x7f\xc2-\xfd][\x80-\xbf]*";
            let key = Key::literal(b"charpattern");
            table.insert(key, Value::bytes(pattern.to_vec()));
        }
        fn math_constants(table: &mut Table) {
            for (field, value) in math_fields() {
                table.insert(Key::literal(field), value);
            }
        }
        // Reserve the IDs immediately, including aliases in package.loaded
        // and the string metatable. Native field reads can use their
        // immutable names until a full table is needed. Initializers
        // have no VM references and cannot run guest code.
        macro_rules! library {
            ($slot:ident $(; $finish:ident)?) => {{
                const LIBRARY: &Library = library(Builtin::$slot.id()).unwrap();
                factories[Builtin::$slot.id()] = || {
                    let mut table = Table::new();
                    table.reserve_fields(LIBRARY.hint);
                    table.install_natives(LIBRARY.name.len() + 1, LIBRARY.fields);
                    $($finish(&mut table);)?
                    table
                }
            }};
        }
        library!(Math; math_constants);
        library!(Debug);
        library!(StringLib);
        library!(Coroutine);
        library!(TableLib);
        library!(Utf8; utf8_constants);
    }

    /// Bind a Rust callback as a global Lua function.
    ///
    /// Arguments are borrowed for the duration of the call. Only scalar values
    /// may be returned, since reference IDs are local to one VM and may expire.
    /// Returning an error raises a Lua error catchable with pcall. Native
    /// callbacks must enforce their own resource limits.
    pub fn set_function<F>(&mut self, name: &str, callback: F)
    where
        F: Fn(&[Value]) -> Result<Values> + 'static,
    {
        let id = self.alloc_function();
        self.callbacks
            .insert(id, Callback::Rust(Box::new(callback)));
        self.set(0, Key::bytes(name.as_bytes().to_vec()), Value::Function(id));
    }

    fn alloc_function(&mut self) -> usize {
        allocate_slot(&mut self.free_functions, &mut self.functions).0
    }

    /// Set the global arg table. The script name occupies index zero.
    pub fn set_args(&mut self, args: &[Vec<u8>], script_index: usize) {
        self.set_arg_bytes(args.iter().map(Vec::as_slice), script_index);
    }

    /// Install borrowed arguments without an intermediate copy of argv.
    #[doc(hidden)]
    pub fn set_arg_bytes<'a>(&mut self, args: impl Iterator<Item = &'a [u8]>, script_index: usize) {
        self.set_arg_strings(args.map(|arg| Rc::new(arg.to_vec())), script_index);
    }

    /// Share immutable CLI arguments with pending startup commands.
    #[doc(hidden)]
    pub fn set_arg_strings(
        &mut self,
        args: impl Iterator<Item = Rc<Vec<u8>>>,
        script_index: usize,
    ) {
        let id = self.alloc();
        for (index, arg) in args.enumerate() {
            let position = (index as i64).wrapping_sub(script_index as i64);
            let value = Value::Bytes(arg);
            self.collector.store(id, &Key::Int(position), &value);
            self.tables[id].install_argument(position, value);
        }
        if self.initial_globals.can_add_arguments(id) && TableSlot::get(&self.tables[0]).is_none() {
            self.collector
                .store(0, &Key::literal(b"arg"), &Value::Table(id));
            self.initial_globals = storage::Globals::Arguments;
            self.tables[0] = self.initial_globals.slot();
        } else {
            self.publish_field(0, b"arg", Value::Table(id));
        }
    }

    pub fn run(&mut self, source: &[u8]) -> Result<Values> {
        self.run_script(source, &[])
    }

    /// Run a chunk with the supplied byte strings as its varargs.
    pub fn run_script(&mut self, source: &[u8], args: &[Vec<u8>]) -> Result<Values> {
        self.run_script_named(source, args, b"=?")
    }

    /// Attach a Lua chunk label to the main frame and its nested closures.
    /// The caller supplies a label including its '@' or '=' prefix.
    pub fn run_script_named(
        &mut self,
        source: &[u8],
        args: &[Vec<u8>],
        name: &[u8],
    ) -> Result<Values> {
        self.run_source_values(
            source,
            args.iter().cloned().map(Value::bytes).collect(),
            name,
        )
    }

    // Preserve byte labels for guest load errors. Command-line failures
    // use the same source projection through the dispatcher's String API.
    #[cold]
    fn parse_diagnostic(label: &[u8], message: &str) -> Vec<u8> {
        let mut source = debug::error_source(label);
        let location = message
            .strip_prefix("chunk:")
            .or_else(|| message.strip_prefix("line "))
            .unwrap_or(message);
        source.push(b':');
        source.extend_from_slice(location.as_bytes());
        source
    }

    fn lower_source(
        body: &Block,
        lines: &crate::compiler::FunctionLines,
        identifiers: &crate::compiler::Identifiers,
        label: &[u8],
        env: Value,
    ) -> Result<bytevm::ByteFn> {
        let lowered = crate::codegen::lower_main(body, Some(lines), Some(label.to_vec()))?;
        crate::validate::validate(&lowered.proto)?;
        let (proto, origin) = lowered.into_source(lines, identifiers);
        Ok(bytevm::ByteFn::with_origin(proto, env, origin))
    }

    fn run_source_values(&mut self, source: &[u8], args: Values, name: &[u8]) -> Result<Values> {
        let label = Rc::new(name.to_vec());
        let (body, (lines, identifiers), _) = crate::compiler::parse_bounded(
            source,
            Some(label.clone()),
            false,
            self.test_heap.is_some(),
        )
        .map_err(|message| {
            if self.command_diagnostics && name != b"=?" {
                String::from_utf8_lossy(&Self::parse_diagnostic(name, &message)).into_owned()
            } else {
                message
            }
        })?;
        let main = Self::lower_source(&body, &lines, &identifiers, &label, Value::Table(0))
            .map_err(|message| {
                if self.command_diagnostics && name != b"=?" && message.starts_with("chunk:") {
                    String::from_utf8_lossy(&Self::parse_diagnostic(name, &message)).into_owned()
                } else {
                    message
                }
            })?;
        self.run_register_main(main, args)
    }

    pub fn take_output(&mut self) -> Vec<u8> {
        std::mem::take(&mut self.output)
    }

    /// Bound buffered output in bytes, including tabs and newlines. A lower
    /// limit preserves already buffered bytes. Drain those with take_output().
    pub fn set_output_limit(&mut self, bytes: Option<usize>) {
        self.output_limit = bytes;
    }

    fn append_output(&mut self, data: &[u8]) -> Result<()> {
        if !io::output_fits(self.output_limit, self.output.len(), data.len()) {
            return Err("output limit exceeded".into());
        }
        self.output
            .try_reserve(data.len())
            .map_err(|_| "output allocation failed")?;
        self.output.extend_from_slice(data);
        Ok(())
    }

    fn append_marked(&mut self, mark: usize, data: &[u8]) -> Result<()> {
        self.append_output(data)
            .inspect_err(|_| self.output.truncate(mark))
    }

    /// Reset the remaining counts of tables and closures Lua may allocate.
    /// Counts span chunks and include reused slots. Host setup (libraries,
    /// set_args, set_function) is excluded. These counts do not bound bytes
    /// stored in individual objects or the memory used by the host.
    pub fn set_allocation_budget(&mut self, tables: Option<usize>, functions: Option<usize>) {
        self.table_budget = tables;
        self.function_budget = functions;
    }

    fn guest_table(&mut self) -> Result<usize> {
        self.test_table_alloc(test_memory::TABLE_BYTES)?;
        self.allocate_guest_slot()
    }

    // A userdata or an independent-state handle uses one backing slot too.
    // The caller accounts for its payload as a single guest allocation.
    fn allocate_guest_slot(&mut self) -> Result<usize> {
        if self.free_tables.is_empty() {
            self.tables
                .try_reserve(1)
                .map_err(|_| "not enough memory")?;
        }
        if let Some(count) = &mut self.table_budget {
            *count = count
                .checked_sub(1)
                .ok_or("table allocation budget exceeded")?;
        }
        self.collector.charge(64);
        let id = self.alloc();
        #[cfg(feature = "c-host")]
        if self.peer.is_some() {
            self.collector.recent_slots.push(id);
        }
        Ok(id)
    }

    fn guest_function(&mut self) -> Result<usize> {
        self.test_alloc(test_memory::FUNCTION_BYTES)?;
        if let Some(count) = &mut self.function_budget {
            *count = count
                .checked_sub(1)
                .ok_or("function allocation budget exceeded")?;
        }
        self.collector.charge(64);
        // Only consecutive table and userdata allocations can be part
        // of the known dead prefix. A newer closure interrupts that run,
        // including when a load leaves its scanner table unreachable.
        #[cfg(feature = "c-host")]
        if self.peer.is_some() {
            self.collector.recent_slots.clear();
        }
        Ok(self.alloc_function())
    }

    /// Limit remaining evaluation steps. Setting a new budget resets the counter.
    pub fn set_budget(&mut self, budget: Option<u64>) {
        self.budget = budget;
    }

    fn tick(&mut self) -> Result<()> {
        self.check_exit()?;
        #[cfg(feature = "c-host")]
        if self.peer.is_some() && !self.host_poll_hooks()? {
            return Err("not enough memory".into());
        }
        if self.command_diagnostics && crate::interrupt_pending() {
            return Err("interrupted!".into());
        }
        if !charge_step(&mut self.budget) {
            return Err("execution budget exceeded".into());
        }
        Ok(())
    }

    fn alloc(&mut self) -> usize {
        let (id, reused) = allocate_slot(&mut self.free_tables, &mut self.tables);
        if reused && id <= Builtin::Os.id() {
            self.original_libraries = false;
        }
        id
    }

    #[inline]
    fn table_metatable(&self, id: usize) -> Option<usize> {
        match std::cell::LazyCell::get(&self.metatables) {
            Some(map) => map.get(&id).copied(),
            None => stream_binding(id, STREAMS),
        }
    }

    fn get_literal(&self, id: usize, name: &[u8]) -> Value {
        self.tables[id].get_name(name).unwrap_or(Value::Nil)
    }

    fn lookup_field(&self, id: usize, key: &[u8]) -> Option<Value> {
        let slot = &self.tables[id];
        if let Some(table) = TableSlot::get(slot) {
            return table.get_name(key);
        }
        if id == 0 {
            let value = self.initial_globals.lookup(key);
            if value.is_some() || key != b"_VERSION" {
                return value;
            }
        }
        // Embedded states do not reserve the command's OS slot: the
        // first guest allocation can have exactly that ID.
        if self.original_libraries
            && (id != Builtin::Os.id()
                || !matches!(self.initial_globals, storage::Globals::Embedded))
            && let Some(module) = library(id)
        {
            if let Some(field) = module.lookup(key) {
                return Some(Value::Native(field));
            }
            if id == Builtin::Math.id() {
                return math_fields()
                    .into_iter()
                    .find_map(|(name, value)| (name == key).then_some(value));
            }
            if id == Builtin::Io.id() {
                return match key {
                    b"stderr" => Some(Value::Userdata(Builtin::Stderr.id())),
                    b"stdout" => Some(Value::Userdata(Builtin::Stdout.id())),
                    _ => None,
                };
            }
            if id != Builtin::Utf8.id() || key != b"charpattern" {
                return None;
            }
        }
        slot.get_name(key)
    }

    fn lookup_identifier(&self, base: Value, name: &str) -> Result<meta::Operation> {
        // Redirects can keep borrowing the name. Only a guest callback
        // can retain its key or suspend with it on the stack.
        self.lookup_chain(
            base,
            |id| self.lookup_field(id, name.as_bytes()),
            || bytes(name),
        )
    }

    fn get(&self, id: usize, key: Value) -> Value {
        // Raw reads share the same deferred fields as a first __index
        // probe. Never follow a metatable after a miss.
        if let Value::Bytes(text) = &key {
            return self.lookup_field(id, text).unwrap_or(Value::Nil);
        }
        Key::new(key)
            .and_then(|k| self.tables[id].get(&k))
            .unwrap_or(Value::Nil)
    }

    fn set(&mut self, id: usize, key: Key, value: Value) {
        if value == Value::Nil {
            self.tables[id].remove(&key);
        } else {
            // Lua internalizes external short strings when using them
            // as keys. Values and long keys keep the original owner.
            #[cfg(feature = "c-host")]
            let key = if let Key::Bytes(ByteKey::Shared(text)) = &key
                && host_lifetime::internalize_key(text.len())
                && self.peer.as_ref().is_some_and(|p| p.is_external(text))
            {
                Key::bytes(text.as_ref().clone())
            } else {
                key
            };
            self.collector.store(id, &key, &value);
            self.tables[id].insert(key, value);
        }
    }

    fn len(&self, id: usize) -> i64 {
        let table: &Table = &self.tables[id];
        if let Some(n) = table.contiguous_len() {
            table.remember_length(n);
            return n;
        }
        let n = table.array_border();
        table.remember_length(n);
        let n = table.extend_border(n);
        if n >= 0
            && (n == 0 || table.contains_key(&Key::Int(n)))
            && (n == i64::MAX || !table.contains_key(&Key::Int(n + 1)))
        {
            return n;
        }
        sparse_border(table)
    }

    // Lua reserves the base stack slot and each activation has a
    // function slot. Omit unknown source temporaries and native prefixes.
    #[cfg(feature = "c-host")]
    fn vararg_top(&self, live: usize) -> usize {
        let depth = self.debug_state.stack.len();
        let mut used = 1 + depth + live;
        for frame in self.debug_state.locals.iter().take(depth.saturating_sub(1)) {
            used += frame.caller_slots();
        }
        used
    }

    // Named varargs are mutable tables. Expansion uses raw integer lookup
    // and the current n field, independent of shadowing and metamethods.
    pub(crate) fn expand_varargs(
        &mut self,
        value: Value,
        wanted: Option<usize>,
        live: usize,
    ) -> Result<Values> {
        let id = table_id(value)?;
        let count = match self.get_literal(id, b"n") {
            Value::Int(n) => vararg_count(n, wanted),
            _ => None,
        }
        .ok_or("vararg table has no proper 'n'")?;
        // An open result cannot occupy the entire Lua stack. Fixed
        // operands instead inspect only the validated prefix above.
        let top = self.debug_state.stack_func + live;
        if wanted.is_none() && !stack_fits(top, count, self.lua_stack_limit()) {
            return Err(self.stack_limit_error(top));
        }
        Ok((1..=count)
            .map(|i| self.get(id, Value::Int(i as i64)))
            .collect())
    }

    fn guarded<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        self.guarded_to(64, f)
    }

    fn guarded_to<T>(&mut self, limit: usize, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.depth >= limit {
            return Err("C stack overflow".into());
        }
        self.depth += 1;
        let result = f(self);
        self.depth -= 1;
        result
    }

    // The expression owns its operand roots until Lua binds the live
    // parameters. Native calls keep these roots until eval_scoped ends.
    // Do not scan a potentially large open argument list a second time.
    fn invoke_evaluated(
        &mut self,
        f: Value,
        args: Values,
        name: Option<(&[u8], &'static str)>,
        caller: gc::Mark,
    ) -> Result<Values> {
        self.check_exit()?;
        let limit = self.dispatch_limit(&f, &caller);
        let result = self.guarded_to(limit, |vm| {
            vm.debug_call(f, args, name, false, caller, caller)
        });
        self.check_exit()?;
        result
    }

    fn call(&mut self, f: Value, args: Values) -> Result<Values> {
        self.call_named(f, args, None)
    }

    fn native_subcall(&mut self, target: Value, args: Values) -> Result<Values> {
        let values = self.native_subcall_transfer(target, args, false)?;
        self.roots.values(&values);
        Ok(values)
    }

    fn native_subcall_transfer(
        &mut self,
        target: Value,
        args: Values,
        transfer: bool,
    ) -> Result<Values> {
        self.invoke_named_with_transfer(target, args, None, transfer)
    }

    // A C library function enters its callback through lua_call.
    fn with_native_call<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if let Some(error) = native_call_full(self.native_depth, self.sync_dispatches) {
            return Err(error.into());
        }
        self.sync_dispatches += 1;
        let result = f(self);
        self.sync_dispatches -= 1;
        result
    }

    fn native_library_transfer(
        &mut self,
        target: Value,
        args: Values,
        transfer: bool,
    ) -> Result<Values> {
        if let Some(error) = native_call_full(self.native_depth, self.sync_dispatches) {
            return Err(error.into());
        }
        self.library_dispatches += 1;
        self.sync_dispatches += 1;
        let result = if transfer {
            self.native_subcall_transfer(target, args, true)
        } else {
            self.native_subcall(target, args)
        };
        self.sync_dispatches -= 1;
        self.library_dispatches -= 1;
        // Run the handler before the library drops the callback's
        // editable slots. Nested transfers reuse a transformed error.
        if let Err(message) = &result {
            self.failed_normal_close(message);
        }
        result
    }

    fn library_metamethod(
        &mut self,
        target: Value,
        args: Values,
        event: &'static str,
        transfer: bool,
    ) -> Result<Value> {
        // Named dispatch charges the native call. Track the live library
        // frame separately so it can use the mixed worker stack budget.
        self.library_dispatches += 1;
        let result =
            self.invoke_named_with_transfer(target, args, Some((event, "metamethod")), transfer);
        self.library_dispatches -= 1;
        Ok(result?.into_iter().next().unwrap_or(Value::Nil))
    }

    fn call_named(
        &mut self,
        f: Value,
        args: Values,
        name: Option<(&str, &'static str)>,
    ) -> Result<Values> {
        let values = self.invoke_named(f, args, name)?;
        self.roots.values(&values);
        Ok(values)
    }

    // The caller must install the returned values in a rooted location
    // before another guest operation or collection checkpoint.
    fn invoke_named(
        &mut self,
        f: Value,
        args: Values,
        name: Option<(&str, &'static str)>,
    ) -> Result<Values> {
        self.invoke_named_with_transfer(f, args, name, false)
    }

    fn invoke_named_with_transfer(
        &mut self,
        f: Value,
        args: Values,
        name: Option<(&str, &'static str)>,
        transfer: bool,
    ) -> Result<Values> {
        let Some((event, kind @ ("metamethod" | "for iterator"))) = name else {
            return self.invoke_scoped_with_transfer(
                f,
                args,
                name.map(|(n, k)| (n.as_bytes(), k)),
                false,
                transfer,
            );
        };
        if let Some(error) = native_call_full(self.native_depth, self.sync_dispatches) {
            if error == "C stack overflow" {
                let site = self.error_location(0);
                return Err(self.operand_error(site, error.into(), None));
            }
            return Err(error.into());
        }
        self.sync_dispatches += 1;
        // TFORCALL already retired its argument window. Once the Lua
        // iterator binds its parameters, its editable slots own the arguments.
        let transfer = transfer
            || kind == "for iterator"
                && match &f {
                    Value::Function(id) => self.byte_functions.contains_key(id),
                    Value::Native(_) => false,
                    _ => matches!(self.check_call_chain(&f), Ok(Value::Function(id))
                        if self.byte_functions.contains_key(&id)),
                };
        let result = self.invoke_scoped_with_transfer(
            f,
            args,
            Some((event.as_bytes(), kind)),
            false,
            transfer,
        );
        self.sync_dispatches -= 1;
        if event != "close"
            && event != "__gc"
            && let Err(message) = &result
        {
            self.failed_normal_close(message);
        }
        result
    }

    fn invoke_scoped(
        &mut self,
        f: Value,
        args: Values,
        name: Option<(&[u8], &'static str)>,
        retain_failure: bool,
    ) -> Result<Values> {
        self.invoke_scoped_with_transfer(f, args, name, retain_failure, false)
    }

    fn invoke_scoped_with_transfer(
        &mut self,
        f: Value,
        args: Values,
        name: Option<(&[u8], &'static str)>,
        retain_failure: bool,
        transfer: bool,
    ) -> Result<Values> {
        self.check_exit()?;
        let mark = self.roots.mark();
        self.roots.value(&f);
        // A direct C callback takes ownership of its arguments once its
        // editable API stack is installed. Keep the function itself live.
        #[cfg(feature = "c-host")]
        let callback = {
            let peer = |id| matches!(self.callbacks.get(id), Some(Callback::Peer(h)) if *h >= 0);
            match &f {
                Value::Function(id) if peer(id) => Some(self.roots.mark()),
                Value::Native(_) | Value::Function(_) => None,
                // A callable receiver becomes argument one. The resolved
                // callback occupies the function slot.
                _ if self.peer.is_some()
                    && matches!(self.check_call_chain(&f), Ok(Value::Function(id)) if peer(&id)) =>
                {
                    Some(mark)
                }
                _ => None,
            }
        };
        self.roots.values(&args);
        let retained = self.roots.mark();
        #[cfg(feature = "c-host")]
        let retained = callback.unwrap_or(retained);
        // An editable caller row owns its live operands separately.
        let retained = if transfer { mark } else { retained };
        let limit = self.dispatch_limit(&f, &mark);
        let result = self.guarded_to(limit, |vm| {
            vm.debug_call(f, args, name, retain_failure, retained, mark)
        });
        self.roots.restore(mark);
        self.check_exit()?;
        result
    }

    // Both transferred arguments and scoped calls run on the same
    // worker. Use the same stack interval check before deeper reentry.
    #[inline]
    fn dispatch_limit(&self, target: &Value, here: &gc::Mark) -> usize {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.depth >= 64 {
            return self
                .host_worker_call_limit(target, std::ptr::from_ref(here).addr())
                .unwrap_or(64);
        }
        let _ = (target, here);
        64
    }

    #[cfg(all(feature = "c-host", target_os = "linux"))]
    #[cold]
    fn host_worker_call_limit(&self, target: &Value, here: usize) -> Option<usize> {
        self.peer.as_ref()?;
        if !host_api::worker_has_room(here) {
            return None;
        }
        if self.sync_dispatches > 0 || self.library_dispatches > 0 {
            // A Lua callback can hold both a library activation and an
            // extra guest frame while reentering the C host.
            return Some(library_worker_limit(self.library_dispatches));
        }
        // A callable receiver can redirect to the same C callback as a
        // direct call. Classify it without executing hooks or charging a
        // native level for the redirect itself.
        let resolved;
        let id = match target {
            Value::Function(id) => id,
            // Library callbacks such as readers, loaders and __tostring run
            // through lua_call, so mixed reentry consumes native depth too.
            Value::Native(_) if self.host_call_reentered() && self.native_depth < NATIVE_LIMIT => {
                return Some(NATIVE_LIMIT * 2 + 64);
            }
            Value::Native(_) => return None,
            _ => {
                resolved = self.check_call_chain(target).ok()?;
                let Value::Function(id) = &resolved else {
                    return None;
                };
                id
            }
        };
        let lua_closure = |id: &usize| self.byte_functions.contains_key(id);
        let callback = matches!(self.callbacks.get(id), Some(Callback::Peer(h)) if *h > 0);
        // Negative handles are library functions exposed to the C host.
        let library = matches!(self.callbacks.get(id), Some(Callback::Peer(h)) if *h < 0);
        let mixed = self.host_call_reentered()
            && (library
                || lua_closure(id)
                || callback
                    && self.depth >= NATIVE_LIMIT
                    && self
                        .debug_state
                        .stack
                        .iter()
                        .rev()
                        .any(|frame| matches!(frame, Value::Function(id) if lua_closure(id))));
        if mixed && self.native_depth < NATIVE_LIMIT {
            // A C API call is charged once by its protected boundary,
            // even when both a heap Lua frame and a C callback follow.
            // Bound that extra VM nesting separately from native_depth.
            Some(NATIVE_LIMIT * 2 + 64)
        } else if callback {
            Some(NATIVE_LIMIT)
        } else {
            None
        }
    }

    // A native function retains its Lua caller even at TAILCALL.
    #[inline]
    fn native_target(&self, target: &Value) -> bool {
        if let Value::Function(id) = target {
            // An iterator or registered scalar callback has no Lua
            // frame to replace the caller, just like a C peer.
            return self.callbacks.contains_key(id) || self.threads.wrapper(*id).is_some();
        }
        matches!(target, Value::Native(_))
    }

    #[inline]
    pub(crate) fn tail_keeps_caller(&self, target: &Value) -> bool {
        match target {
            Value::Native(_) | Value::Function(_) => self.native_target(target),
            _ => self.forwarded_native(target, false),
        }
    }

    fn forwarded_native(&self, target: &Value, resumable: bool) -> bool {
        let Ok(resolved) = self.check_call_chain(target) else {
            return false;
        };
        // The coroutine loop must retain ownership of protected calls,
        // yields, file execution and iterator continuations.
        if resumable
            && matches!(
                resolved,
                Value::Native("coroutine.yield" | "pcall" | "xpcall" | "pairs" | "dofile" | "load")
            )
        {
            return false;
        }
        self.native_target(&resolved)
    }

    fn dispatch(
        &mut self,
        mut f: Value,
        mut args: Values,
        mut already_rooted: bool,
        mut redirects: u8,
        caller: gc::Mark,
    ) -> Result<Values> {
        let mut tail = false;
        let mut mark = self.roots.mark();
        loop {
            self.roots.restore(mark);
            // Keep input roots through hooks, redirection and binding.
            // A transfer hook can replace them. __call and tail calls must
            // also root their own target and argument list on every retry.
            if need_dispatch_scan(&mut already_rooted) {
                self.roots.value(&f);
                self.roots.values(&args);
            }
            if let Some(locals) = self.debug_state.locals.last_mut() {
                locals.redirects = redirects;
            }
            if redirects > 0
                && let Some(frame) = self.debug_state.stack.last_mut()
            {
                *frame = f.clone();
            }
            let id = match f {
                Value::Native(name) => return self.native_at(name, args, Some(&caller)),
                Value::Function(id) => id,
                _ => {
                    let target = self.call_redirect(&f, &mut redirects)?;
                    args.insert(0, f);
                    f = target;
                    continue;
                }
            };
            if std::mem::take(&mut tail) && self.byte_functions.contains_key(&id) {
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                let hook_caller_base = self
                    .debug_state
                    .locals
                    .last()
                    .and_then(|locals| locals.hook_caller_base);
                self.debug_state.pop();
                self.debug_state.push(f.clone());
                if let Some(locals) = self.debug_state.locals.last_mut() {
                    locals.redirects = redirects;
                    locals.tail_call = true;
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    {
                        locals.hook_caller_base = hook_caller_base;
                    }
                }
                self.transfer_hook("tail call", &mut args)?;
            }
            if let Some(thread) = self.threads.wrapper(id) {
                self.transfer_resume(thread, caller);
                return self.resume_wrapped(thread, args);
            }
            if self.depth >= 20
                && self.byte_functions.contains_key(&id)
                && let Some(outer) = enter_library_heap(
                    &mut self.library_heap_active,
                    self.library_dispatches,
                    self.protected_library_depth,
                )
            {
                let result = self.run_deep_call(f, args);
                return leave_library_heap(&mut self.library_heap_active, outer, result);
            }
            if let Some(proto) = self.byte_functions.get(&id).cloned() {
                // Frame construction binds the arguments before its first
                // checkpoint. A tail retry must also start at this prefix.
                mark = caller;
                self.roots.restore(mark);
                match self.run_proto(proto, args, Some(id))? {
                    bytevm::ByteExit::Return(values) => return Ok(values),
                    bytevm::ByteExit::TailCall(target, values)
                        if self.tail_keeps_caller(&target) =>
                    {
                        return self.call(target, values);
                    }
                    bytevm::ByteExit::TailCall(target, values) => {
                        redirects = 0;
                        tail = true;
                        f = target;
                        args = values;
                        continue;
                    }
                }
            }
            if let Some(invoke) = self.test_dispatch.and_then(|dispatch| dispatch.closure)
                && let Some(&fixed) = self.api_closures.get(&id)
            {
                return invoke(self, id, fixed, args);
            }
            if let Some(callback) = self.callbacks.get(&id) {
                let values = match callback {
                    Callback::Rust(call) => call(&args)?,
                    Callback::Gmatch(call) => call(&args).map_err(|e| self.caller_location(e))?,
                    #[cfg(feature = "c-host")]
                    Callback::Peer(handle) => return self.host_callback(*handle, id, args, caller),
                };
                if values.iter().any(|v| {
                    matches!(
                        v,
                        Value::Userdata(_)
                            | Value::Table(_)
                            | Value::Function(_)
                            | Value::Thread(_)
                            | Value::Native(_)
                            | Value::UpvalueId(_)
                    )
                }) {
                    return Err("host callback returned a non-scalar value".into());
                }
                return Ok(values);
            }
            return Err("invalid closure".into());
        }
    }

    // Registration requires an actual __close field. The field can
    // disappear before dispatch, when even nil may have a __call.
    fn close_metamethod(&self, value: &Value) -> Option<Value> {
        match self.metamethod(value, "__close") {
            Some(method) => Some(method),
            None if self.metamethod(&Value::Nil, "__call").is_some() => Some(Value::Nil),
            None => None,
        }
    }

    fn needs_close(&self, name: &str, value: &Value) -> Result<bool> {
        if !truth(value) {
            return Ok(false);
        }
        if self.metamethod(value, "__close").is_none() {
            return Err(format!("variable '{name}' got a non-closable value"));
        }
        Ok(true)
    }

    fn register_close(&self, closers: &mut Values, name: &str, value: Value) -> Result<()> {
        if self.needs_close(name, &value)? {
            closers.push(value);
        }
        Ok(())
    }

    fn close_scope(&mut self, closers: Values, outcome: Result<Values>) -> Result<Values> {
        if closers.is_empty() {
            return outcome;
        }
        self.roots.values(&closers);
        if let Ok(values) = &outcome {
            self.roots.values(values);
        }
        // A reset that runs the list of a parked C function.
        if std::mem::take(&mut self.threads.reset_list) {
            return self.unwind_list(closers, outcome, true);
        }
        self.unwind(closers, outcome)
    }

    fn active_handler(&self, function: Value, lua: bool) -> CloseHandler {
        CloseHandler {
            function,
            slot: if lua {
                self.debug_state.handler_slot()
            } else {
                None
            },
            thread: self.threads.current,
            depth: self.native_depth,
            finalizing: self.finalizing(),
            transformed: false,
            defer_closers: false,
        }
    }

    fn prepare_close_error(&mut self, message: &str) -> bool {
        self.transform_close_error(message, false)
    }

    // A normal-return closer failed inside a native call. Preserve the
    // transformed result for the next closer or the final xpcall result.
    fn failed_normal_close(&mut self, message: &str) {
        let transformed = self.transform_close_error(message, true);
        record_close_success(&mut self.close_handler, transformed);
    }

    fn transform_close_error(&mut self, message: &str, normal: bool) -> bool {
        let finalizing = self.finalizing();
        match begin_close_error(
            &mut self.close_handler,
            self.threads.current,
            self.native_depth,
            finalizing,
            self.exit_request.is_some(),
            self.threads.closing_self(),
        ) {
            CloseDecision::Bypass => false,
            CloseDecision::Reuse => true,
            CloseDecision::Transform(function) => {
                let slot = self.close_handler.as_ref().and_then(|h| h.slot.clone());
                self.with_dispatch_depth(|vm| {
                    vm.native_depth += usize::from(normal);
                    vm.pending_error = Some(vm.retry_handler(function, slot, message));
                });
                true
            }
        }
    }

    // Share close dispatch across source, register and host unwind paths.
    // Lua 5.5 passes only the receiver on normal completion or clean exit.
    #[inline(never)]
    fn call_closer(
        &mut self,
        value: Value,
        clean_exit: bool,
        error: Option<&str>,
        pending: Option<&Value>,
    ) -> Result<Values> {
        let Some(method) = self.close_metamethod(&value) else {
            return Err(if error.is_some() {
                "attempt to call a nil value"
            } else {
                "attempt to call a nil value (metamethod 'close')"
            }
            .into());
        };
        let object = error.filter(|_| !clean_exit).map(|msg| {
            let object = pending.cloned().unwrap_or_else(|| bytes(msg));
            Self::protected_error(object)
        });
        let args = close_arguments(value, object);
        // Only an ordinary Lua exit has a closing instruction. Error
        // recovery runs above the protected caller, and reset has none.
        let name = if error.is_none()
            && self
                .debug_state
                .stack
                .last()
                .is_some_and(|caller| !self.is_host_callable(caller))
        {
            Some(("close", "metamethod"))
        } else {
            None
        };
        let suspended = error.and_then(|_| self.debug_state.suspend_failed());
        // The failed dispatches are still on the Rust stack. A closer runs
        // at the protected boundary, with its outer dispatches still live.
        let dispatches =
            error.map(|_| exchange(&mut self.sync_dispatches, self.close_dispatch_floor));
        let result = self.call_named(method, args, name);
        if let Some(saved) = dispatches {
            // A replacement error belongs to the closer's dispatch
            // context. The suspended charges still belong to its caller.
            if saved > self.close_dispatch_floor
                && let Err(message) = &result
            {
                let transformed = self.prepare_close_error(message);
                record_close_success(&mut self.close_handler, transformed);
            }
            self.sync_dispatches = saved;
        }
        if let Some(frames) = suspended {
            self.debug_state.restore_failed(frames);
        }
        result
    }

    fn unwind<T, C: CloseTarget>(&mut self, closers: Vec<C>, outcome: Result<T>) -> Result<T> {
        self.unwind_list(closers, outcome, false)
    }

    #[inline]
    fn unwind_list<T, C: CloseTarget>(
        &mut self,
        closers: Vec<C>,
        outcome: Result<T>,
        reset: bool,
    ) -> Result<T> {
        let mark = self.roots.mark();
        C::root_all(&mut self.roots, &closers);
        let mut unwinding = Unwinding {
            vm: self,
            outcome,
            shutdown: None,
            clean_exit: false,
            transformed: false,
            deferred: false,
            reset,
        };
        close_each(&mut unwinding, closers);
        let Unwinding {
            outcome, shutdown, ..
        } = unwinding;
        self.exit_request = self.exit_request.or(shutdown);
        self.roots.restore(mark);
        outcome
    }

    fn raise_base_error(&mut self, mut value: Value, level: i32) -> Result<Values> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let original = (level > 0 && matches!(value, Value::Bytes(_))).then(|| value.clone());
        if let Value::Bytes(message) = &value
            && level > 0
        {
            let location = self.error_location(level as usize);
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            let reserved = if self.peer.as_ref().is_some_and(|peer| peer.custom_allocator) {
                // luaL_where pushes an empty string when no source is available.
                let text = Value::bytes(location.clone().unwrap_or_default());
                self.host_error_part(&text, || vec![value.clone()])?;
                Some(text)
            } else {
                None
            };
            if let Some(mut prefix) = location {
                prefix.extend_from_slice(message);
                let decorated = Value::bytes(prefix);
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if let Some(text) = reserved {
                    self.host_error_part(&decorated, || vec![value.clone(), text, value.clone()])?;
                }
                value = decorated;
            }
        }
        #[cfg(feature = "c-host")]
        if self.peer.is_some() {
            // luaB_error leaves the thrown object above the original on
            // its own stack before lua_resume appends another copy.
            #[cfg(target_os = "linux")]
            self.host_error_frame(|| {
                original
                    .into_iter()
                    .chain([Self::protected_error(value.clone())])
                    .collect()
            })?;
            self.host_thrown_value(&value);
        }
        self.raise(value)
    }

    fn raise(&mut self, value: Value) -> Result<Values> {
        // The standalone message handler sees the original throwing frame.
        // Nested errors belong to the handler, not the enclosing command.
        let value = if self.command_reader()
            // load(reader) owns its own failure trace and formats the
            // caught object exactly once in command_reader_error.
            && self.debug_state.failed.is_none()
            && !matches!(value, Value::Bytes(_) | Value::Int(_) | Value::Float(_))
            && self.metamethod(&value, "__tostring").is_some()
        {
            self.native_depth += 1;
            let result = self.call(Value::Native("command message handler"), vec![value]);
            self.native_depth -= 1;
            at(&result?, 0)
        } else {
            value
        };
        let message = if value == Value::Nil {
            "<no error object>".to_owned()
        } else {
            String::from_utf8_lossy(&render(&value)).into_owned()
        };
        self.pending_error = Some(value);
        Err(message)
    }

    // The standalone interpreter uses a message handler on the main
    // thread. An explicit pcall/xpcall or coroutine has its own boundary.
    fn command_reader(&self) -> bool {
        self.command_diagnostics
            && self.threads.current == 0
            && self.native_depth == BASE_NATIVE_DEPTH
            && !self.finalizing()
    }

    fn command_reader_error(&mut self, message: String) -> Result<Value> {
        let detail = match self.pending_error.take() {
            Some(v @ (Value::Bytes(_) | Value::Int(_) | Value::Float(_))) => v,
            Some(value) => {
                if let Some(method) = self.metamethod(&value, "__tostring") {
                    let values = self.call(method, vec![value.clone()])?;
                    if let Some(text @ Value::Bytes(_)) = values.first() {
                        return Ok(text.clone());
                    }
                }
                bytes(&format!(
                    "(error object is a {} value)",
                    crate::stdlib::type_name(&value)
                ))
            }
            None => {
                let mut label = self.error_location(1).unwrap_or_default();
                label.extend_from_slice(message.as_bytes());
                Value::bytes(label)
            }
        };
        // No Lua handler frame was pushed; level zero is the load call.
        let trace = self.debug_library("debug.traceback", &[detail, Value::Int(0)])?;
        Ok(at(&trace, 0))
    }

    // lua_load catches reader errors after the enclosing message handler
    // has run. Discard the caught frames before a later failure in that scope.
    fn reader_error(&mut self, message: String, trace_len: usize) -> Result<Values> {
        if self.threads.closing_self() || self.exit_request.is_some() {
            return Err(message);
        }
        if self.command_reader() {
            return Ok(vec![Value::Nil, self.command_reader_error(message)?]);
        }
        self.prepare_close_error(&message);
        if self.threads.closing_self() {
            return Err(message);
        }
        let error = self.take_protected_error(&message);
        if let Some(trace) = &mut self.debug_state.failed {
            trace.truncate(trace_len);
        }
        Ok(vec![Value::Nil, error])
    }

    // lua_tolstring publishes the replacement only after allocation
    // succeeds. A suspended failure retains earlier replacements.
    fn argument_string<'a>(
        &mut self,
        parts: &'a mut [Value],
        index: usize,
    ) -> Result<Option<&'a [u8]>> {
        if let Some(number @ (Value::Int(_) | Value::Float(_))) = parts.get(index) {
            let text = Value::bytes(render(number));
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            self.host_error_part(&text, || parts.to_vec())?;
            parts[index] = text;
        }
        Ok(match parts.get(index) {
            Some(Value::Bytes(text)) => Some(text.as_slice()),
            _ => None,
        })
    }

    fn native_load(&mut self, mut args: Values, caller: Option<gc::Mark>) -> Result<Values> {
        // luaB_load tries a numeric source first. Mode and name checks
        // precede reader validation and the protected parser call.
        let _ = self.argument_string(&mut args, 0)?;
        if let Some(mode) = self.argument_string(&mut args, 2)? {
            if crate::stdlib::option_name(mode).contains(&b'B') {
                return self.base_failure("load", args, 3, None, "invalid mode");
            }
        } else if args.get(2).is_some_and(|v| !matches!(v, Value::Nil)) {
            return self.base_argument("load", args, 3, Some("string"));
        }
        if self.argument_string(&mut args, 1)?.is_none()
            && args.get(1).is_some_and(|v| !matches!(v, Value::Nil))
        {
            return self.base_argument("load", args, 2, Some("string"));
        }
        match args.first() {
            Some(Value::Bytes(_)) => self.load_value(&args),
            Some(Value::Function(_) | Value::Native(_)) => {
                let mut slots = meta::NativeCallbackSlots::new(caller);
                slots.expose(self, &args);
                let previous = self
                    .command_reader()
                    .then(|| self.debug_state.failed.replace(Vec::new()));
                let outcome = self.load_input_with_slots(&args, false, Some(&slots));
                if let Some(previous) = previous {
                    self.debug_state.failed = previous;
                }
                slots.finish(self);
                outcome
            }
            _ => self.base_argument("load", args, 1, Some("function")),
        }
    }

    fn load_value(&mut self, args: &[Value]) -> Result<Values> {
        self.load_input(args, false)
    }

    fn load_input(&mut self, args: &[Value], allow_fixed: bool) -> Result<Values> {
        self.load_input_with_slots(args, allow_fixed, None)
    }

    fn load_input_with_slots(
        &mut self,
        args: &[Value],
        allow_fixed: bool,
        slots: Option<&meta::NativeCallbackSlots>,
    ) -> Result<Values> {
        let numeric_mode;
        let mode: &[u8] = match args.get(2) {
            None | Some(Value::Nil) => b"bt",
            Some(Value::Bytes(m)) => crate::stdlib::option_name(m),
            Some(n @ (Value::Int(_) | Value::Float(_))) => {
                numeric_mode = render(n);
                &numeric_mode
            }
            _ => return Err("invalid mode".into()),
        };
        if !allow_fixed && mode.contains(&b'B') {
            return Err("invalid mode".into());
        }
        // C lua_load owns its anchor on the API stack. Guest loaders
        // need a separate root across reader callbacks, including GC.
        // A reader can change the allocator before the first source
        // byte. Keep its load on the protected path even when the
        // allocator is initially the default.
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if !allow_fixed
            && self.peer.as_ref().is_some_and(|peer| match args.first() {
                Some(Value::Function(_) | Value::Native(_)) => true,
                Some(Value::Bytes(_) | Value::Int(_) | Value::Float(_)) => peer.custom_allocator,
                _ => false,
            })
        {
            let saved = self.debug_state.failed.as_ref().map_or(0, Vec::len);
            let anchor = self.guest_table()?;
            if let Err(error) = self.host_new_table(anchor, 0, 0) {
                return self.reader_error(error, saved);
            }
            let mark = self.roots.mark();
            self.roots.value(&Value::Table(anchor));
            let mut lexer = None;
            let mut reserve = |vm: &mut Self, upvalues, source: Option<&Rc<Vec<u8>>>| {
                let id = vm.guest_function()?;
                vm.roots.value(&Value::Function(id));
                vm.host_new_parser_closure(id, upvalues, anchor)?;
                let mut parser_anchor = None;
                if let Some(source) = source {
                    let source = Value::Bytes(source.clone());
                    vm.roots.value(&source);
                    vm.host_string_result(&source)?;
                    if vm.peer.as_ref().is_some_and(|peer| peer.custom_allocator) {
                        vm.host_parser_lexer(Some(id), crate::lexer::INITIAL_LEXER_CAPACITY)?;
                        lexer = Some(id);
                        let mut hash_bytes = storage::capacity_blocks(0, 1)[0];
                        vm.host_add_parser_cache(anchor, &mut hash_bytes)?;
                        parser_anchor = Some((anchor, hash_bytes));
                        // The main function emits VARARGPREP before creating _ENV.
                        vm.host_parser_code(Some(id), false, host_api::ParserCode::Initial)?;
                        vm.host_parser_code(Some(id), true, host_api::ParserCode::Initial)?;
                    }
                    vm.host_parser_upvalues(id, false)?;
                }
                Ok((id, parser_anchor))
            };
            let result = self.parse_input(args, mode, allow_fixed, slots, None, Some(&mut reserve));
            let released = lexer.map_or(Ok(()), |id| self.host_parser_lexer(Some(id), 0));
            self.roots.restore(mark);
            released?;
            let result = result?;
            if let [Value::Function(id)] = result.as_slice()
                && let Err(error) = self.host_loaded_literals(*id)
            {
                return self.reader_error(error, saved);
            }
            return Ok(result);
        }
        // A contiguous guest load with the default allocator has no
        // materialized scanner anchor. Account for its first sweep.
        #[cfg(feature = "c-host")]
        if !allow_fixed && self.peer.is_some() {
            self.collector.parser_tables = self.collector.parser_tables.saturating_add(1);
        }
        self.parse_input(args, mode, allow_fixed, slots, None, None)
    }

    // C lua_load reserves the diagnostic in its own protected
    // frame. Guest load must do so here, without treating a user
    // reader's existing thrown value as a new allocation.
    #[cold]
    fn load_diagnostic(&mut self, _allow_fixed: bool, message: Vec<u8>) -> Result<Values> {
        let value = Value::bytes(message);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if !_allow_fixed && let Err(error) = self.host_string_result(&value) {
            return Ok(vec![Value::Nil, self.take_protected_error(&error)]);
        }
        Ok(vec![Value::Nil, value])
    }

    // Run the reader once below the active parser frames. Lua's
    // generic_reader enters it via lua_call. Charge that call and the
    // parser levels only here, and restore the depth on every exit.
    #[inline(never)]
    fn read_load_piece(
        &mut self,
        reader: &Value,
        slots: Option<&meta::NativeCallbackSlots>,
        parser_levels: usize,
    ) -> Result<LoadPiece> {
        self.tick()?;
        let trace_len = self.debug_state.failed.as_ref().map_or(0, Vec::len);
        // Two suspended parser levels use about as much Rust stack as one
        // evaluator level, so nested readers share the evaluator's limit.
        let evaluator_levels = parser_levels / 2;
        self.depth += evaluator_levels;
        self.sync_dispatches += parser_levels;
        let mut calls = parser_levels;
        let result = if let Some(error) = native_call_full(self.native_depth, self.sync_dispatches)
        {
            Err(error.into())
        } else {
            self.sync_dispatches += 1;
            calls += 1;
            let reader = slots
                .and_then(|slots| slots.get(0))
                .unwrap_or_else(|| reader.clone());
            self.debug_state.add_guards(1);
            let result = self.call(reader, Vec::new());
            self.debug_state.drop_guard();
            result
        };
        // A raised error reaches the message handler inside the call.
        if result.is_ok() {
            self.sync_dispatches -= 1;
            calls -= 1;
        }
        let piece = match result {
            Ok(values) => match values.into_iter().next() {
                None | Some(Value::Nil) => Ok(Rc::default()),
                Some(Value::Bytes(chunk)) => Ok(chunk),
                Some(n @ (Value::Int(_) | Value::Float(_))) => {
                    // generic_reader converts its first return value
                    // inside the parser's protected call. A failed
                    // conversion is load's second result, and the
                    // reader must not be invoked again.
                    let number = Rc::new(render(&n));
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    let number = self
                        .host_string_result(&Value::Bytes(number.clone()))
                        .map(|()| number);
                    #[cfg(not(all(feature = "c-host", target_os = "linux")))]
                    let number = Ok(number);
                    number
                }
                _ => {
                    let mut message = "reader function must return a string".into();
                    // Command diagnostics add the location while
                    // constructing their traceback.
                    if !self.command_reader() {
                        message = self.caller_location(message);
                    }
                    Err(message)
                }
            },
            Err(message) => Err(message),
        };
        let piece = match piece {
            Ok(piece) => Ok(ControlFlow::Continue(piece)),
            Err(message) => self
                .reader_error(message, trace_len)
                .map(ControlFlow::Break),
        };
        self.sync_dispatches -= calls;
        self.depth -= evaluator_levels;
        piece
    }

    fn extend_load_buffer(&self, buffer: &mut Vec<u8>, next: &[u8]) -> Result<Option<Values>> {
        if !self.input_fits(buffer.len().saturating_add(next.len())) {
            return Ok(Some(vec![Value::Nil, bytes("reader data limit exceeded")]));
        }
        buffer
            .try_reserve(next.len())
            .map_err(|_| "reader allocation failed")?;
        buffer.extend_from_slice(next);
        Ok(None)
    }

    // A binary chunk can be complete before the reader reports EOF.
    #[inline(never)]
    fn read_binary_input(
        &mut self,
        reader: &Value,
        slots: Option<&meta::NativeCallbackSlots>,
        mut next: Rc<Vec<u8>>,
        mut decoded: Option<&mut Option<crate::chunk::Decoded>>,
        closure: &mut LoadClosure,
    ) -> Result<ControlFlow<Values, Vec<u8>>> {
        let mut buffer = Vec::new();
        let mut threshold = 1;
        while !next.is_empty() {
            if let Some(error) = self.extend_load_buffer(&mut buffer, &next)? {
                return Ok(ControlFlow::Break(error));
            }
            if let ControlFlow::Break(error) = closure.binary(self, &buffer)? {
                return Ok(ControlFlow::Break(error));
            }
            if buffer.len() >= threshold {
                threshold = match decoded.take() {
                    Some(output) => crate::chunk::probe_binary(&buffer, Some(output)),
                    None => crate::chunk::binary_threshold(&buffer),
                };
                if threshold == 0 {
                    break;
                }
            }
            next = match self.read_load_piece(reader, slots, 0)? {
                ControlFlow::Break(values) => return Ok(ControlFlow::Break(values)),
                ControlFlow::Continue(piece) => piece,
            };
        }
        Ok(ControlFlow::Continue(buffer))
    }

    // Parse while reading. Each refill runs at the depth of the parser
    // frames that requested it. A failed refill ends the input, and its
    // result replaces whatever the parser makes of the truncated text.
    fn parse_text_reader(
        &mut self,
        first: Rc<Vec<u8>>,
        label: Rc<Vec<u8>>,
        refill: LoadRefill,
        _parser_closure: Option<usize>,
        _anchor: Option<ParserAnchor>,
        _c_load: bool,
    ) -> Result<ControlFlow<Values, crate::compiler::Parsed<crate::compiler::ParsedChunk>>> {
        use crate::lexer::ParseEvent::{
            ChildPrototype, ChildVarargFinish, ChildVarargFinishWithGrowth, ChildVarargPrep,
            CloseChild, GrowLexer, Refill,
        };
        let depth = self.native_depth + self.sync_dispatches;
        let allow_deep = self.depth < 10;
        let reserve_global = self.test_heap.is_some();
        let mut source = Vec::new();
        if let Some(error) = self.extend_load_buffer(&mut source, &first)? {
            return Ok(ControlFlow::Break(error));
        }
        let mut failure = None;
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let mut anchor = _anchor;
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let mut children = Vec::new();
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let mut materialized = 0;
        #[cfg(not(all(feature = "c-host", target_os = "linux")))]
        let materialized = 0;
        let mut fill = |source: &mut Vec<u8>, level: usize, event| {
            if failure.is_some() {
                return false;
            }
            if matches!(
                event,
                ChildVarargPrep | ChildVarargFinish | ChildVarargFinishWithGrowth
            ) {
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if anchor.is_some() {
                    let saved = self.debug_state.failed.as_ref().map_or(0, Vec::len);
                    use host_api::ParserCode::{FinishEmpty, FinishTwoIntegers, Grow, Initial};
                    let operations: &[_] = match event {
                        ChildVarargPrep => &[Initial],
                        ChildVarargFinish => &[FinishEmpty],
                        ChildVarargFinishWithGrowth => &[Grow, FinishTwoIntegers],
                        _ => unreachable!(),
                    };
                    let reserve = operations.iter().try_for_each(|&operation| {
                        self.host_parser_code(_parser_closure, false, operation)?;
                        self.host_parser_code(_parser_closure, true, operation)
                    });
                    if let Err(error) = reserve {
                        failure = Some(if _c_load {
                            Err(error)
                        } else {
                            self.reader_error(error, saved)
                        });
                        return false;
                    }
                }
                return true;
            }
            if let GrowLexer(_capacity) = event {
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if anchor.is_some() {
                    let saved = self.debug_state.failed.as_ref().map_or(0, Vec::len);
                    if let Err(error) = self.host_parser_lexer(_parser_closure, _capacity) {
                        failure = Some(if _c_load {
                            Err(error)
                        } else {
                            self.reader_error(error, saved)
                        });
                        return false;
                    }
                }
                return true;
            }
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if anchor.is_some()
                && let Some(id) = _parser_closure
                && matches!(event, ChildPrototype | CloseChild)
            {
                let saved = self.debug_state.failed.as_ref().map_or(0, Vec::len);
                if let Err(error) = self.host_parser_child(id, matches!(event, CloseChild)) {
                    failure = Some(self.reader_error(error, saved));
                    return false;
                }
            }
            if matches!(event, CloseChild) {
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if let Some((id, _)) = anchor {
                    if _c_load {
                        match refill(self, level - depth, event) {
                            Ok(ControlFlow::Continue(_)) => {}
                            Ok(ControlFlow::Break(values)) => {
                                failure = Some(Ok(values));
                                return false;
                            }
                            Err(error) => {
                                failure = Some(Err(error));
                                return false;
                            }
                        }
                    }
                    if let Some(cache) = children.pop() {
                        self.set(id, Key::Table(cache), Value::Nil);
                    }
                }
                return true;
            }
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if _c_load && anchor.is_none() && matches!(event, ChildPrototype) {
                return true;
            }
            let piece = refill(self, level - depth, event).and_then(|piece| match piece {
                ControlFlow::Continue(piece) => {
                    if matches!(event, ChildPrototype) {
                        return Ok(ControlFlow::Continue(piece));
                    }
                    self.test_alloc(piece.len())?;
                    let rejected = self.extend_load_buffer(source, &piece)?;
                    Ok(rejected.map_or(ControlFlow::Continue(piece), ControlFlow::Break))
                }
                stopped => Ok(stopped),
            });
            match piece {
                Ok(ControlFlow::Continue(piece)) => {
                    if matches!(event, Refill) {
                        return !piece.is_empty();
                    }
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    if let Some((id, hash_bytes)) = &mut anchor {
                        let saved = self.debug_state.failed.as_ref().map_or(0, Vec::len);
                        match self.host_add_parser_cache(*id, hash_bytes) {
                            Ok(cache) => {
                                materialized += 1;
                                children.push(cache);
                            }
                            Err(error) => {
                                failure = Some(if _c_load {
                                    Err(error)
                                } else {
                                    self.reader_error(error, saved)
                                });
                                return false;
                            }
                        }
                    }
                    return true;
                }
                Ok(ControlFlow::Break(values)) => failure = Some(Ok(values)),
                Err(error) => failure = Some(Err(error)),
            }
            false
        };
        let mut parsed = crate::compiler::parse_reader(
            source,
            label,
            allow_deep,
            reserve_global,
            depth,
            &mut fill,
        );
        if let Ok((_, _, count)) = &mut parsed {
            *count -= materialized;
        }
        match failure {
            Some(failure) => failure.map(ControlFlow::Break),
            None => Ok(ControlFlow::Continue(parsed)),
        }
    }

    #[inline(never)]
    fn load_binary_input(
        &mut self,
        args: &[Value],
        input: (&[u8], Option<crate::chunk::Decoded>),
        env: Value,
        fixed: bool,
        allow_fixed: bool,
        closure: LoadClosure,
    ) -> Result<Values> {
        let (data, decoded) = input;
        let mut literals = Vec::new();
        let decoded = match decoded {
            Some(decoded) => Ok(decoded),
            None => crate::chunk::executable(data, fixed.then_some(&mut literals)),
        };
        let (proto, names) = match decoded.and_then(|(mut p, names)| {
            crate::validate::validate(&p)?;
            if fixed {
                crate::chunk::mark_fixed(&mut p);
            }
            Ok((p, names))
        }) {
            Ok(p) => p,
            Err(msg) => {
                let number;
                let label: &[u8] = match args.get(1) {
                    Some(Value::Bytes(s)) => crate::stdlib::option_name(s),
                    Some(n @ (Value::Int(_) | Value::Float(_))) => {
                        number = render(n);
                        &number
                    }
                    _ if matches!(args.first(), Some(Value::Bytes(_))) => data,
                    _ => b"=(load)",
                };
                let message = crate::chunk::load_error(label, &msg);
                return self.load_diagnostic(allow_fixed, message);
            }
        };
        if let Some(memory) = &mut self.test_heap {
            // A literal can outlive the prototype that loaded it.
            memory.fixed_strings.retain(|s| s.strong_count() != 0);
            memory
                .fixed_strings
                .extend(literals.iter().map(|(_, text)| Rc::downgrade(text)));
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if fixed {
            self.host_fixed_literals(literals)?;
        }
        let function = bytevm::ByteFn::with_names(proto, env, &names);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        {
            let saved = self.debug_state.failed.as_ref().map_or(0, Vec::len);
            if let Err(error) = self.host_parser_cells(&function.upvalues) {
                if allow_fixed {
                    return Err(error);
                }
                return self.reader_error(error, saved);
            }
        }
        let id = closure.finish(self)?;
        self.byte_functions.insert(id, Rc::new(function));
        Ok(vec![Value::Function(id)])
    }

    fn parse_input(
        &mut self,
        args: &[Value],
        mode: &[u8],
        allow_fixed: bool,
        slots: Option<&meta::NativeCallbackSlots>,
        refill: Option<LoadRefill>,
        reserve_closure: Option<ReserveLoadClosure>,
    ) -> Result<Values> {
        let mut closure = LoadClosure {
            reserve: reserve_closure,
            id: None,
            parser_anchor: None,
        };
        let fixed = allow_fixed && mode.contains(&b'B');
        let permitted = |binary| {
            if binary {
                fixed || mode.contains(&b'b')
            } else {
                mode.contains(&b't')
            }
        };
        let buffer;
        let mut decoded = None;
        let mut read_piece;
        let mut streamed: Option<(Rc<Vec<u8>>, LoadRefill)> = None;
        let data = match args.first() {
            Some(Value::Bytes(data)) => {
                // A C reader has already supplied this first piece.
                if let Some(refill) = refill {
                    streamed = Some((data.clone(), refill));
                }
                data.as_slice()
            }
            Some(n @ (Value::Int(_) | Value::Float(_))) => {
                buffer = render(n);
                &buffer
            }
            Some(reader @ (Value::Function(_) | Value::Native(_))) => {
                let first = match self.read_load_piece(reader, slots, 0)? {
                    ControlFlow::Break(values) => return Ok(values),
                    ControlFlow::Continue(piece) => piece,
                };
                buffer = if first.first() == Some(&0x1b) && permitted(true) {
                    match self.read_binary_input(
                        reader,
                        slots,
                        first,
                        (!fixed).then_some(&mut decoded),
                        &mut closure,
                    )? {
                        ControlFlow::Break(values) => return Ok(values),
                        ControlFlow::Continue(input) => input,
                    }
                } else {
                    // The first byte settles the mode check below.
                    let start = first.iter().copied().take(1).collect();
                    read_piece = |vm: &mut Self, levels: usize, event| match event {
                        crate::lexer::ParseEvent::Refill => {
                            vm.read_load_piece(reader, slots, levels)
                        }
                        crate::lexer::ParseEvent::ChildPrototype
                        | crate::lexer::ParseEvent::ChildVarargPrep
                        | crate::lexer::ParseEvent::ChildVarargFinish
                        | crate::lexer::ParseEvent::ChildVarargFinishWithGrowth
                        | crate::lexer::ParseEvent::CloseChild
                        | crate::lexer::ParseEvent::GrowLexer(_) => {
                            Ok(ControlFlow::Continue(Rc::default()))
                        }
                    };
                    streamed = Some((first, &mut read_piece));
                    start
                };
                &buffer
            }
            _ => return Err("load expects a string or reader function".into()),
        };
        // Readers can replace either the explicit argument or the
        // registry's default environment before loading finishes.
        let env = |vm: &Self| {
            slots
                .and_then(|slots| slots.get(3))
                .or_else(|| args.get(3).cloned())
                .unwrap_or_else(|| vm.get(vm.registry, Value::Int(2)))
        };
        let binary_chunk = data.first() == Some(&0x1b);
        if !permitted(binary_chunk) {
            let kind = if binary_chunk { "binary" } else { "text" };
            let mut message = format!("attempt to load a {kind} chunk (mode is '").into_bytes();
            message.extend_from_slice(mode);
            message.extend_from_slice(b"')");
            return self.load_diagnostic(allow_fixed, message);
        }
        self.test_alloc(
            streamed
                .as_ref()
                .map_or(data.len(), |(first, _)| first.len()),
        )?;
        if binary_chunk {
            if let ControlFlow::Break(error) = closure.binary(self, data)? {
                return Ok(error);
            }
            let env = env(self);
            self.load_binary_input(args, (data, decoded), env, fixed, allow_fixed, closure)
        } else {
            // The first reader block selects text mode. Lua reserves the
            // closure before lexing that block or asking for another.
            #[cfg(feature = "c-host")]
            let prepared_label = allow_fixed
                .then(|| self.peer.as_ref()?.loads.last()?.source.clone())
                .flatten();
            #[cfg(not(feature = "c-host"))]
            let prepared_label: Option<Rc<Vec<u8>>> = Option::default();
            let label = prepared_label.unwrap_or_else(|| match args.get(1) {
                Some(Value::Bytes(s)) => self.source_labels.intern(s),
                _ => match args.first() {
                    Some(Value::Bytes(s)) => self.source_labels.intern(s),
                    _ => Rc::new(b"=(load)".to_vec()),
                },
            });
            if let ControlFlow::Break(error) = closure.prepare(self, 1, Some(&label))? {
                return Ok(error);
            }
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            let c_anchor = allow_fixed
                .then(|| self.peer.as_ref()?.loads.last()?.cache)
                .flatten()
                .map(|(anchor, _, hash_bytes)| (anchor, hash_bytes));
            #[cfg(not(all(feature = "c-host", target_os = "linux")))]
            let c_anchor = None;
            let parser_anchor = closure.parser_anchor.or(c_anchor);
            #[cfg(feature = "c-host")]
            let materialized_cache = parser_anchor.is_some();
            let mut end = |_: &mut Self, _: usize, _| Ok(ControlFlow::Continue(Rc::default()));
            if streamed.is_none() && closure.parser_anchor.is_some() {
                let input = match args.first() {
                    Some(Value::Bytes(input)) => input.clone(),
                    _ => Rc::new(data.to_vec()),
                };
                streamed = Some((input, &mut end));
            }
            // The parser shares the callback's C stack budget. A
            // protected entry has already folded its outer charges
            // into native_depth and cleared sync_dispatches.
            let parsed = if let Some((first, refill)) = streamed {
                match self.parse_text_reader(
                    first,
                    label.clone(),
                    refill,
                    closure.id,
                    parser_anchor,
                    allow_fixed,
                )? {
                    ControlFlow::Break(values) => return Ok(values),
                    ControlFlow::Continue(parsed) => parsed,
                }
            } else {
                crate::compiler::parse_runtime(
                    data,
                    Some(label.clone()),
                    self.depth < 10,
                    self.test_heap.is_some(),
                    Some(self.native_depth + self.sync_dispatches),
                )
            };
            let env = env(self);
            #[cfg(feature = "c-host")]
            if self.peer.is_some()
                && let Ok((_, _, count)) = &parsed
            {
                self.collector.parser_tables = self
                    .collector
                    .parser_tables
                    .saturating_add(count - usize::from(materialized_cache));
            }
            match parsed {
                Ok((body, (lines, identifiers), _)) => {
                    let function =
                        match Self::lower_source(&body, &lines, &identifiers, &label, env) {
                            Ok(function) => function,
                            Err(message) => {
                                let message = if message.starts_with("chunk:") {
                                    Self::parse_diagnostic(&label, &message)
                                } else {
                                    message.into_bytes()
                                };
                                return self.load_diagnostic(allow_fixed, message);
                            }
                        };
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    if materialized_cache {
                        let saved = self.debug_state.failed.as_ref().map_or(0, Vec::len);
                        // The two loads and explicit return fill the initial vectors
                        // after VARARGPREP. The implicit return grows them at EOF.
                        let grows_at_eof = lines.return_line == 1
                            && crate::compiler::returns_two_small_integers(&body);
                        if let Err(error) = self.host_finish_parser(
                            closure.id,
                            function.proto.code.len(),
                            grows_at_eof,
                        ) {
                            if allow_fixed {
                                return Err(error);
                            }
                            return self.reader_error(error, saved);
                        }
                    }
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    {
                        let saved = self.debug_state.failed.as_ref().map_or(0, Vec::len);
                        if let Err(error) = self.host_parser_cells(&function.upvalues) {
                            if allow_fixed {
                                return Err(error);
                            }
                            return self.reader_error(error, saved);
                        }
                    }
                    let id = closure.finish(self)?;
                    self.byte_functions.insert(id, Rc::new(function));
                    Ok(vec![Value::Function(id)])
                }
                // Overflow is raised inside the protected parser. It
                // has no chunk prefix and is not a syntax error.
                Err(msg) if msg == "C stack overflow" => {
                    if allow_fixed {
                        return Err(msg);
                    }
                    let trace_len = self.debug_state.failed.as_ref().map_or(0, Vec::len);
                    self.pending_error = Some(self.generated_diagnostic(&msg));
                    self.reader_error(msg, trace_len)
                }
                Err(msg) if msg == "error in error handling" => {
                    self.load_diagnostic(allow_fixed, msg.into_bytes())
                }
                Err(msg) => self.load_diagnostic(allow_fixed, Self::parse_diagnostic(&label, &msg)),
            }
        }
    }

    // Direct entries, redirected calls and C builtins share one result
    // boundary. A fast entry must not bypass the host allocator.
    #[inline]
    #[cfg(any(feature = "c-host", test))]
    fn native(&mut self, name: &str, args: Values) -> Result<Values> {
        self.native_at(name, args, None)
    }

    #[inline]
    fn native_at(&mut self, name: &str, args: Values, caller: Option<&gc::Mark>) -> Result<Values> {
        self.check_native_stack(args.len()).map_err(|error| {
            if coroutine::is_stack_overflow(&error) {
                self.caller_location(error)
            } else {
                error
            }
        })?;
        // Library functions acquire a call record before any effect.
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.as_ref().is_some_and(|peer| peer.custom_allocator) {
            self.host_enter_frames()?;
        }
        let results = self.native_inner(name, args, caller)?;
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        self.host_native_result(name, &results)?;
        Ok(results)
    }

    // Route by the resolved native identity, never its alias in the
    // caller. Loaders, sinks and module functions can use the original
    // argument vector without the base library's first-operand clone.
    fn native_inner(
        &mut self,
        name: &str,
        args: Values,
        caller: Option<&gc::Mark>,
    ) -> Result<Values> {
        match name {
            "print" => self.print_values(args, caller.copied()),
            "pairs" if !args.is_empty() => self.native_pairs(args, caller.copied()),
            "ipairsaux" => self.native_ipairs_next(args, caller.copied()),
            "tostring" if !args.is_empty() => self.native_tostring(args, caller.copied()),
            "warn" => self.warn(&args),
            name if name.starts_with("io.") => self.io_library(name, &args),
            "load" => self.native_load(args, caller.copied()),
            "loadfile" | "dofile" => self.load_file(name, args),
            "string.dump" => self.string_dump(args),
            "string.gsub" => self.pattern_library(name, args, caller.copied()),
            "string.format" => self.string_format(args, caller.copied()),
            "math.min" | "math.max" => self.math_extreme(name, args, caller.copied()),
            "require" => self.require_module(&args),
            "collectgarbage" => self.native_gc(args),
            "assert" if args.first().is_some_and(truth) => Ok(args),
            name if name.starts_with("__") || name.as_bytes().contains(&b'.') => {
                if name == "coroutine.resume"
                    && let (Some(caller), Some(Value::Thread(id))) = (caller, args.first())
                {
                    self.transfer_resume(*id, *caller);
                }
                self.native_library(name, args, caller.copied())
            }
            "pcall" | "xpcall" => self.native_protected(name, args, caller, None),
            _ => self.native_base(name, args),
        }
    }

    // luaL_typeerror consults __name even for a primitive metatable.
    // A missing parameter has no type and is distinct from explicit nil.
    fn base_type_error(
        &self,
        name: &str,
        index: usize,
        expected: &str,
        value: Option<&Value>,
    ) -> String {
        self.argument_detail(
            name,
            index,
            &self.base_type_detail(expected, value, index == 1),
        )
    }

    fn base_type_detail(&self, expected: &str, value: Option<&Value>, next_slot: bool) -> Vec<u8> {
        let mut detail = format!("{expected} expected, got ").into_bytes();
        // luaL_getmetafield sees nil for an absent slot. A non-string
        // field remains at the top during the subsequent lua_type call,
        // so it can occupy the first missing argument but no later one.
        let field = self.metamethod(value.unwrap_or(&Value::Nil), "__name");
        if let Some(Value::Bytes(label)) = &field {
            detail.extend_from_slice(crate::stdlib::option_name(label));
        } else {
            let actual = value.or(if next_slot { field.as_ref() } else { None });
            let kind = match actual {
                Some(Value::UpvalueId(_)) => "light userdata",
                Some(v) => crate::stdlib::type_name(v),
                None => "no value",
            };
            detail.extend_from_slice(kind.as_bytes());
        }
        detail
    }

    // luaL_checkany reports a missing value directly. A type check also
    // pushes a separate description and may consult an explicit __name.
    #[cold]
    fn base_argument(
        &mut self,
        name: &str,
        args: Values,
        index: usize,
        expected: Option<&str>,
    ) -> Result<Values> {
        self.base_failure(name, args, index, expected, "value expected")
    }

    #[cold]
    fn base_integer_error(
        &mut self,
        name: &str,
        args: Values,
        index: usize,
        reason: &str,
    ) -> Result<Values> {
        let expected = (reason == "integer expected").then_some("number");
        self.base_failure(name, args, index, expected, reason)
    }

    #[cold]
    fn base_failure(
        &mut self,
        name: &str,
        args: Values,
        index: usize,
        expected: Option<&str>,
        reason: &str,
    ) -> Result<Values> {
        let detail = expected
            .map(|kind| self.base_type_detail(kind, args.get(index - 1), index == args.len() + 1));
        let (body, _loaded) =
            self.argument_parts(name, index, detail.as_deref().unwrap_or(reason.as_bytes()));
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            return self.host_argument_frame(args, detail.map(|text| (index, text)), body, _loaded);
        }
        Err(self.caller_location(self.debug_state.argument_text(body)))
    }

    fn scan_extreme(
        &mut self,
        scan: &mut ExtremeScan,
        count: usize,
        read: impl Fn(usize) -> Value,
    ) -> Result<ExtremeStep> {
        while scan.next < count {
            let (left, right) = scan.operands();
            match self.prepare_binary("<", read(left), read(right))? {
                meta::Operation::Ready(value) => scan.accept(truth(&value)),
                meta::Operation::Call(target, operands, _) => {
                    return Ok(ExtremeStep::Compare(target, operands));
                }
            }
        }
        Ok(ExtremeStep::Winner(read(scan.best)))
    }

    fn math_extreme(
        &mut self,
        name: &str,
        args: Values,
        caller: Option<gc::Mark>,
    ) -> Result<Values> {
        if args.is_empty() {
            return self.base_argument(name, args, 1, None);
        }
        let mut live: Option<locals::Bindings> = None;
        let mut scan = ExtremeScan::new(name == "math.max");
        loop {
            let step = self.scan_extreme(&mut scan, args.len(), |i| match &live {
                Some(slots) => slots[i].1.borrow().clone(),
                None => args[i].clone(),
            });
            let (target, operands) = match step {
                Ok(ExtremeStep::Winner(value)) => return Ok(vec![value]),
                Ok(ExtremeStep::Compare(target, operands)) => (target, operands),
                Err(message) => {
                    let values = live.map_or(args, |slots| {
                        slots
                            .iter()
                            .map(|(_, slot)| slot.borrow().clone())
                            .collect()
                    });
                    return self.primitive_failure(values, message);
                }
            };
            if live.is_none() {
                if self
                    .debug_state
                    .locals
                    .last()
                    .is_some_and(|frame| frame.bindings.is_empty())
                {
                    self.debug_state.retain_native(args.iter().cloned());
                }
                if let Some(frame) = self.debug_state.locals.last()
                    && frame.bindings.len() == args.len()
                {
                    if let Some(caller) = caller {
                        self.roots.restore(caller);
                    }
                    frame.root_for_hook(&mut self.roots);
                    live = Some(frame.bindings.clone());
                }
            }
            // A native caller has no LT instruction to name __lt.
            let mark = self.roots.mark();
            let values = if live.is_some()
                && self.standalone_library_callbacks()
                && native_call_full(self.native_depth, self.sync_dispatches).is_none()
            {
                self.run_unnamed_library_callback(target, operands)
            } else {
                self.native_library_transfer(target, operands, live.is_some())
            };
            self.roots.restore(mark);
            scan.accept(values?.first().is_some_and(truth));
        }
    }

    // Format only after the generator has committed its state. A failed
    // random call still consumes a word, even if its diagnostic runs out
    // of memory. A failed explicit seed leaves the stream unchanged.
    #[cold]
    fn random_error(&mut self, name: &str, args: Values, reason: String) -> Result<Values> {
        if name == "math.random" && args.len() > 2 {
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if self.peer.is_some() {
                return self.host_located_error(args, reason.into_bytes());
            }
            return Err(self.caller_location(reason));
        }
        for (i, value) in args.iter().take(2).enumerate() {
            if let Err(detail) = crate::stdlib::integer(value) {
                return self.base_integer_error(name, args, i + 1, &detail);
            }
        }
        self.base_failure(name, args, 1, None, &reason)
    }

    // Keep the successful numeric path stateless. Only a failed operation
    // needs the argument index, the original slots and the diagnostic frame.
    #[cold]
    fn math_error(&mut self, name: &str, args: Values, reason: String) -> Result<Values> {
        match name {
            "math.type" | "math.tointeger" => return self.base_argument(name, args, 1, None),
            "math.fmod" if matches!(args.as_slice(), [Value::Int(_), Value::Int(0), ..]) => {
                return self.base_failure(name, args, 2, None, "zero");
            }
            "math.ult" | "math.ldexp" => {
                if name == "math.ldexp" && crate::stdlib::numeric(&at(&args, 0)).is_none() {
                    return self.base_argument(name, args, 1, Some("number"));
                }
                let start = usize::from(name == "math.ldexp");
                for i in start..2 {
                    if let Err(detail) = crate::stdlib::integer(&at(&args, i)) {
                        return self.base_integer_error(name, args, i + 1, &detail);
                    }
                }
                return Err(reason);
            }
            _ => {}
        }
        let index = if name == "math.fmod" {
            // The reference Linux build evaluates the divisor check first.
            if crate::stdlib::numeric(&at(&args, 1)).is_none() {
                2
            } else {
                1
            }
        } else if crate::stdlib::numeric(&at(&args, 0)).is_none() {
            1
        } else {
            2
        };
        self.base_argument(name, args, index, Some("number"))
    }

    #[cold]
    fn invalid_option(&mut self, name: &str, args: Values, index: usize) -> Result<Values> {
        let Some(Value::Bytes(option)) = args.get(index - 1) else {
            return self.base_argument(name, args, index, Some("string"));
        };
        let detail = [
            b"invalid option '".as_slice(),
            crate::stdlib::option_name(option),
            b"'",
        ]
        .concat();
        let (body, _loaded) = self.argument_parts(name, index, &detail);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            let detail = Value::bytes(detail);
            self.host_error_part(&detail, || args.clone())?;
            let mut slots = args;
            slots.push(detail);
            return self.host_argument_frame(slots, None, body, _loaded);
        }
        Err(self.caller_location(self.debug_state.argument_text(body)))
    }

    fn native_gc(&mut self, mut args: Values) -> Result<Values> {
        const NAME: &str = "collectgarbage";
        // Validate before invoking lua_gc, including inside finalizers.
        let default = args.first().is_none_or(|v| *v == Value::Nil);
        let integer_slot = match self
            .argument_string(&mut args, 0)?
            .map(crate::stdlib::option_name)
        {
            None if default => None,
            Some(
                b"stop" | b"restart" | b"collect" | b"count" | b"isrunning" | b"generational"
                | b"incremental",
            ) => None,
            Some(b"step") => Some(2),
            Some(b"param") => {
                let parameter = self
                    .argument_string(&mut args, 1)?
                    .map(crate::stdlib::option_name);
                if !GC_PARAMETERS
                    .iter()
                    .any(|s| Some(s.as_bytes()) == parameter)
                {
                    return self.invalid_option(NAME, args, 2);
                }
                Some(3)
            }
            _ => return self.invalid_option(NAME, args, 1),
        };
        if let Some(index) = integer_slot
            && let Some(value) = args.get(index - 1)
            && !matches!(value, Value::Nil)
            && let Err(reason) = crate::stdlib::integer(value)
        {
            return self.base_integer_error(NAME, args, index, &reason);
        }
        // The param operation returns the integer result directly,
        // including lua_gc's -1 when collection is unavailable.
        if integer_slot == Some(3) && self.finalizing() {
            return Ok(vec![Value::Int(-1)]);
        }
        #[cfg(feature = "c-host")]
        let result = self.control_guest_gc(&args)?;
        #[cfg(not(feature = "c-host"))]
        let result = self.control_gc(&args)?;
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if matches!(result, Value::Bytes(_)) {
            self.host_error_part(&result, || args)?;
        }
        Ok(vec![result])
    }

    // Only valid protected calls can install a resumable boundary.
    // A missing target differs from a present, non-callable value.
    fn valid_protection(name: &str, args: &[Value]) -> bool {
        if name == "xpcall" {
            matches!(args.get(1), Some(Value::Native(_) | Value::Function(_)))
        } else {
            !args.is_empty()
        }
    }

    // Share the cursor check without introducing a guest call frame
    // around a raw lua_next performed by an existing C callback.
    fn raw_next(&self, id: usize, key: Value) -> Result<Option<(Key, Value)>> {
        let cursor = if key == Value::Nil {
            None
        } else {
            Some(Key::cursor(key).ok_or("invalid key to 'next'")?)
        };
        self.tables[id].next(cursor)
    }

    // Runtime errors raised by a primitive within a base C function
    // leave its live operands and the error itself on the stack.
    // A failed allocation only leaves the operands before unwinding.
    #[cold]
    fn primitive_failure(&mut self, _slots: Values, message: String) -> Result<Values> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            if self.pending_error.is_some() {
                self.host_error_frame(|| _slots)?;
                return Err(message);
            }
            let error = bytes(&message);
            self.host_error_part(&error, || _slots.clone())?;
            self.host_error_frame(|| {
                let mut slots = _slots;
                slots.push(error.clone());
                slots
            })?;
            return self.raise(error);
        }
        Err(message)
    }

    fn native_utf8(&mut self, name: &str, mut args: Values) -> Result<Values> {
        use crate::stdlib::Utf8Error;
        if self.argument_string(&mut args, 0)?.is_none() {
            return self.base_argument(name, args, 1, Some("string"));
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if name == "utf8.codepoint" && self.peer.is_some() && !self.host_slice_space(&args, true)? {
            return self
                .host_located_error(args, b"stack overflow (string slice too long)".to_vec());
        }
        match crate::stdlib::utf8(name, &args) {
            Ok(results) => Ok(results),
            Err(Utf8Error::Integer(index, reason)) => {
                self.base_integer_error(name, args, index, &reason)
            }
            Err(Utf8Error::Argument(index, reason)) => {
                self.base_failure(name, args, index, None, reason)
            }
            Err(Utf8Error::Decode(_partial, reason)) => {
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if self.peer.is_some() {
                    args.extend(_partial);
                    return self.host_located_error(args, reason.as_bytes().to_vec());
                }
                Err(self.caller_location(reason.into()))
            }
        }
    }

    fn byte_slice_space(&mut self, args: &[Value]) -> Result<bool> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            return self.host_slice_space(args, false);
        }
        let Some(Value::Bytes(source)) = args.first() else {
            return Ok(true);
        };
        if self.native_results_fit(args.len(), source.len()) {
            return Ok(true);
        }
        // Near the limit only the requested, clamped slice must fit.
        let len = source.len() as i64;
        let [start, end] = crate::stdlib::slice_positions(args, len, false).map_err(|(_, e)| e)?;
        let count = (end.min(len) - (start.max(1) - 1)).max(0) as usize;
        Ok(count == 0 || self.native_results_fit(args.len(), count))
    }

    fn native_chars(&mut self, name: &str, args: Values) -> Result<Values> {
        let utf8 = name == "utf8.char";
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let buffered = !utf8 || args.len() != 1;
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let mut promoting = None;
        let mut output = Vec::with_capacity(args.len());
        for (i, arg) in args.iter().enumerate() {
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            let start = output.len();
            if let Err(reason) = crate::stdlib::integer(arg)
                .and_then(|code| crate::stdlib::append_char(utf8, code, &mut output))
            {
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                let args = if buffered && self.peer.is_some() {
                    let mut slots = args;
                    slots.push(self.host_buffer_marker()?);
                    slots
                } else {
                    args
                };
                return self.base_integer_error(name, args, i + 1, &reason);
            }
            // utf8.char creates and adds a separate string for each
            // character. A refusal precedes later argument checks.
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if utf8
                && buffered
                && let Some(peer) = &self.peer
            {
                // luaL_addvalue still has this character on the stack if
                // the inline buffer cannot be promoted to userdata.
                let crosses = start <= 1024 && output.len() > 1024;
                if peer.custom_allocator || crosses {
                    let text = Value::bytes(output[start..].to_vec());
                    self.host_buffer_string(&text, &args, None)?;
                    if crosses {
                        promoting = Some(text);
                    }
                }
            }
        }
        let value = Value::bytes(output);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if buffered {
            self.host_result_buffer(&value, &args, promoting)?;
        } else {
            self.host_error_part(&value, || args)?;
        }
        Ok(vec![value])
    }

    // A new protected call or coroutine inherits every currently live
    // dispatch. Restore the caller even when a handler returns an error.
    #[inline]
    fn with_dispatch_depth<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        let saved = enter_dispatch_depth(
            &mut self.native_depth,
            &mut self.sync_dispatches,
            &mut self.close_dispatch_floor,
        );
        let result = run(self);
        leave_dispatch_depth(
            &mut self.native_depth,
            &mut self.sync_dispatches,
            &mut self.close_dispatch_floor,
            saved,
        );
        result
    }

    fn native_protected(
        &mut self,
        name: &str,
        args: Values,
        caller: Option<&gc::Mark>,
        handler_slot: Option<Slot>,
    ) -> Result<Values> {
        self.with_dispatch_depth(|vm| vm.protected_entry(name, args, caller, handler_slot))
    }

    // Protected calls can stay on the worker stack across a C callback.
    // Do not reserve the other base functions' locals for every entry.
    #[inline(never)]
    fn protected_entry(
        &mut self,
        name: &str,
        args: Values,
        caller: Option<&gc::Mark>,
        handler_slot: Option<Slot>,
    ) -> Result<Values> {
        let first = at(&args, 0);
        if !Self::valid_protection(name, &args) {
            return if name == "xpcall" {
                self.base_argument(name, args, 2, Some("function"))
            } else {
                self.base_argument(name, args, 1, None)
            };
        }
        // C API protection uses the actual C caller's stack. Only
        // Lua's xpcall builtin has a separate frame for these slots.
        if name == "xpcall" && caller.is_some() {
            self.debug_state.retain_native(args.iter().take(2).cloned());
        }
        let mut arguments = args.into_iter().skip(1);
        let handler = if name == "xpcall" {
            arguments.next()
        } else {
            None
        };
        let overflow = protected_native_error(self.native_depth, 0);
        if let Some(error) = overflow
            && reject_protected_overflow(self.native_depth, handler.is_some())
        {
            return Ok(vec![Value::Bool(false), bytes(error)]);
        }
        let previous_trace = self.debug_state.failed.take();
        self.debug_state.failed = handler.as_ref().map(|_| Vec::new());
        self.native_depth += 1;
        // lua_call from C has no recovery point of its own.
        let guards = self.debug_state.guards;
        self.debug_state.add_guards(usize::from(name != "call"));
        let active = handler.map(|function| {
            let mut active = self.active_handler(function, caller.is_some());
            if let Some(slot) = handler_slot {
                active.slot = Some(slot);
            }
            active
        });
        // A protected Lua call consumes its arguments. xpcall's
        // retained slots are traced by DebugState::trace.
        // Direct host calls have no such native frame.
        let arguments = arguments.collect();
        let protected_slot = self.debug_state.stack_func;
        if caller.is_some() {
            self.debug_state.stack_func += if name == "xpcall" { 4 } else { 2 };
        }
        // Some(None) masks an outer xpcall for an inner pcall.
        let (outcome, handler) = scoped(self, Some(active), |vm: &mut Self| {
            if let Some(error) = overflow {
                Err(error.into())
            } else if let Some(caller) = caller {
                vm.roots.restore(*caller);
                // A Lua protection boundary can move deeper guest calls onto
                // the heap. A new library callback must still stay synchronous.
                let outer = vm.protected_library_depth;
                vm.protected_library_depth = vm.library_dispatches;
                let result = vm.invoke_transferred(first, arguments);
                vm.protected_library_depth = outer;
                result
            } else {
                vm.call(first, arguments)
            }
        });
        self.debug_state.stack_func = protected_slot;
        let handler = handler.flatten();
        // The protected native frame is live until its message
        // handler finishes, including any recursive attempts.
        let result = match outcome {
            Err(msg) if self.threads.closing_self() || self.exit_request.is_some() => Err(msg),
            Err(msg) => {
                let slot = handler.as_ref().and_then(|h| h.slot.clone());
                let handled = if let Some(f) = finish_close_error(handler) {
                    self.retry_handler(f, slot, &msg)
                } else {
                    self.take_protected_error(&msg)
                };
                if self.threads.closing_self() {
                    Err(msg)
                } else {
                    Ok(vec![Value::Bool(false), handled])
                }
            }
            Ok(mut values) => {
                let success = if caller.is_some() && !self.debug_state.hook_enabled {
                    self.debug_state.pop_success(name)
                } else {
                    Value::Bool(true)
                };
                values.insert(0, success);
                Ok(values)
            }
        };
        self.native_depth -= 1;
        self.debug_state.guards = guards;
        self.debug_state.failed = previous_trace;
        result
    }

    fn native_pairs(&mut self, mut args: Values, caller: Option<gc::Mark>) -> Result<Values> {
        let first = args[0].clone();
        let Some(method) = self.metamethod(&first, "__pairs") else {
            return Ok(vec![Value::Native("next"), first, Value::Nil, Value::Nil]);
        };
        if let Some(error) = native_call_full(self.native_depth, self.sync_dispatches) {
            return Err(error.into());
        }
        let mut slots = meta::NativeCallbackSlots::new(caller);
        self.sync_dispatches += 1;
        self.library_dispatches += 1;
        let results = slots.call(self, method, vec![first], None, &mut args);
        self.library_dispatches -= 1;
        self.sync_dispatches -= 1;
        let keep_args = results.is_ok() && self.debug_state.return_slots();
        slots.finish_with_prefix(self, keep_args.then_some(args.len()));
        let mut results = results?;
        pairs_results(&mut results);
        Ok(results)
    }

    fn standalone_library_callbacks(&self) -> bool {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            return false;
        }
        self.test_dispatch.is_none() && self.test_heap.is_none()
    }

    fn native_ipairs_next(&mut self, mut args: Values, caller: Option<gc::Mark>) -> Result<Values> {
        const NAME: &str = "ipairsaux";
        let index = match crate::stdlib::integer(&at(&args, 1)) {
            Ok(number) => Value::Int(number.wrapping_add(1)),
            Err(reason) => return self.base_integer_error(NAME, args, 2, &reason),
        };
        let (index, value) = match self.lookup_op(at(&args, 0), index.clone()) {
            Ok(meta::Operation::Ready(value)) => (index, value),
            Ok(meta::Operation::Call(method, arguments, event)) => {
                args.push(index);
                let mut slots = meta::NativeCallbackSlots::new(caller);
                let results = if self.standalone_library_callbacks()
                    && native_call_full(self.native_depth, self.sync_dispatches).is_none()
                {
                    slots.expose(self, &args);
                    let result = self.run_unnamed_library_callback(method, arguments);
                    slots.read(&mut args);
                    result
                } else {
                    self.library_dispatches += 1;
                    let result = slots.call(
                        self,
                        method,
                        arguments,
                        Some((event, "metamethod")),
                        &mut args,
                    );
                    self.library_dispatches -= 1;
                    result
                };
                let prefix = iterator_prefix(
                    args.len(),
                    results.is_ok() && self.debug_state.return_slots(),
                );
                slots.finish_with_prefix(self, prefix);
                (args.pop().unwrap(), at(&results?, 0))
            }
            Err(message) => {
                args.push(index);
                return self.primitive_failure(args, message);
            }
        };
        Ok(self.iterator_result(index, value))
    }

    fn iterator_result(&mut self, index: Value, value: Value) -> Values {
        let (results, temporary) = iterator_results(index, value, self.debug_state.return_slots());
        if let Some(index) = temporary {
            self.debug_state.retain_native(std::iter::once(index));
        }
        results
    }

    #[inline(never)]
    fn native_base(&mut self, name: &str, mut args: Values) -> Result<Values> {
        let first = at(&args, 0);
        let v = match name {
            "command message handler" => self.command_message(first)?,
            "type" | "tonumber" | "tostring" | "assert" | "pairs" | "ipairs" | "getmetatable"
                if args.is_empty() =>
            {
                return self.base_argument(name, args, 1, None);
            }
            "tonumber" if args.get(1).is_some_and(|base| !matches!(base, Value::Nil)) => {
                // Lua checks integer conversion first, then the input
                // string, and only then the range of the supplied base.
                let radix = match crate::stdlib::integer(&args[1]) {
                    Ok(value) => value,
                    Err(reason) => return self.base_integer_error(name, args, 2, &reason),
                };
                if !matches!(first, Value::Bytes(_)) {
                    return self.base_argument(name, args, 1, Some("string"));
                }
                if !(2..=36).contains(&radix) {
                    return self.base_failure(name, args, 2, None, "base out of range");
                }
                args[1] = Value::Int(radix);
                return crate::stdlib::call(name, args);
            }
            "rawequal" => {
                if args.len() < 2 {
                    let index = args.len() + 1;
                    return self.base_argument(name, args, index, None);
                }
                binary("==", first, at(&args, 1))?
            }
            "rawlen" => match first {
                Value::Table(id) => Value::Int(self.len(id)),
                Value::Bytes(s) => Value::Int(s.len() as i64),
                _ => return self.base_argument(name, args, 1, Some("table or string")),
            },
            "getmetatable" => self.metatable_of(&first),
            "setmetatable" => {
                let Value::Table(id) = first else {
                    return self.base_argument(name, args, 1, Some("table"));
                };
                let mt = match args.get(1) {
                    Some(Value::Table(mt)) => Some(*mt),
                    Some(Value::Nil) => None,
                    _ => return self.base_argument(name, args, 2, Some("nil or table")),
                };
                if let Some(_protected) = self.metamethod(&first, "__metatable") {
                    let message = "cannot change a protected metatable";
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    if self.peer.is_some() {
                        args.push(_protected);
                        return self.host_located_error(args, message.as_bytes().to_vec());
                    }
                    return Err(self.caller_location(message.into()));
                }
                if let Some(mt) = mt {
                    self.install_metatable(id, mt);
                } else {
                    self.metatables.remove(&id);
                }
                first
            }
            "error" => {
                let level = match args.get(1) {
                    None | Some(Value::Nil) => 1,
                    Some(v) => match crate::stdlib::integer(v) {
                        Ok(level) => level,
                        Err(reason) => return self.base_integer_error(name, args, 2, &reason),
                    },
                };
                return self.raise_base_error(first, level as i32);
            }
            "assert" => {
                // luaB_assert pushes the default even with an explicit
                // second argument, then truncates to the first message.
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if self.peer.as_ref().is_some_and(|peer| peer.custom_allocator) {
                    let default = bytes("assertion failed!");
                    self.host_error_part(&default, || args[1..].to_vec())?;
                    return self.raise_base_error(args.get(1).cloned().unwrap_or(default), 1);
                }
                let message = args
                    .get(1)
                    .cloned()
                    .unwrap_or_else(|| bytes("assertion failed!"));
                return self.raise_base_error(message, 1);
            }
            "select" => {
                let n = args.len() as i64;
                if matches!(&first, Value::Bytes(s) if s.first()==Some(&b'#')) {
                    return Ok(vec![Value::Int(n - 1)]);
                }
                let i = match crate::stdlib::integer(&first) {
                    Ok(index) => index,
                    Err(reason) => return self.base_integer_error(name, args, 1, &reason),
                };
                let Some(start) = selector_prefix(i, args.len()) else {
                    return self.base_failure(name, args, 1, None, "index out of range");
                };
                return Ok(args.split_off(start));
            }
            "ipairs" => return Ok(vec![Value::Native("ipairsaux"), first, Value::Int(0)]),
            "next" => {
                let Value::Table(id) = first else {
                    return self.base_argument(name, args, 1, Some("table"));
                };
                args.truncate(2);
                let pair = match self.raw_next(id, at(&args, 1)) {
                    Ok(pair) => pair,
                    Err(message) => return self.primitive_failure(args, message),
                };
                if let Some((k, v)) = pair {
                    return Ok(vec![k.value(), v]);
                }
                Value::Nil
            }
            "rawget" => {
                let Value::Table(id) = first else {
                    return self.base_argument(name, args, 1, Some("table"));
                };
                if args.len() < 2 {
                    let index = args.len() + 1;
                    return self.base_argument(name, args, index, None);
                }
                self.get(id, at(&args, 1))
            }
            "rawset" => {
                let Value::Table(id) = first else {
                    return self.base_argument(name, args, 1, Some("table"));
                };
                // Validate both arguments before normalizing the key or
                // mutating the table. An omitted value is not deletion.
                if args.len() < 3 {
                    let index = args.len() + 1;
                    return self.base_argument(name, args, index, None);
                }
                args.truncate(3);
                let key = match Key::writable(at(&args, 1)) {
                    Ok(key) => key,
                    Err(message) => return self.primitive_failure(args, message.into()),
                };
                if let Err(message) = self.raw_set(id, key, at(&args, 2), false) {
                    return self.primitive_failure(args, message);
                }
                Value::Table(id)
            }
            _ => return crate::stdlib::call(name, args),
        };
        Ok(vec![v])
    }

    #[inline(never)]
    fn native_library(
        &mut self,
        name: &str,
        mut args: Values,
        caller: Option<gc::Mark>,
    ) -> Result<Values> {
        let v = match name {
            name if name.starts_with("T.") => {
                let dispatch = self.test_dispatch.ok_or("test API disabled")?;
                return (dispatch.native)(self, name, args);
            }
            _ if name.starts_with("table.") => return self.table_lib(name, args, caller),
            "package.loadlib" => return self.load_library(args),
            "package.searchpath" => return self.search_path(args),
            "package.lua_searcher" | "package.native_searcher" | "package.root_searcher" => {
                let module = self.module_name(name, args.first())?;
                return if name == "package.lua_searcher" {
                    self.file_searcher(module)
                } else {
                    self.native_searcher(module, name == "package.root_searcher")
                };
            }
            name if name.starts_with("os.") => return self.os_library(name, args),
            name if name.starts_with("reader.") => return self.read_io(name, &args),
            "debug.debug" => return self.debug_console(),
            name if name.starts_with("debug.") => return self.debug_library(name, &args),
            "package.preloader" => {
                return self.preload_searcher(self.module_name(name, args.first())?);
            }
            "string.sub" | "string.byte" | "string.rep" | "string.len" | "string.lower"
            | "string.upper" | "string.reverse" => {
                if self.argument_string(&mut args, 0)?.is_none() {
                    return self.base_argument(name, args, 1, Some("string"));
                }
                // luaL_checkinteger validates without replacing the
                // input. A later error must still show a string index.
                if matches!(name, "string.sub" | "string.byte")
                    && (name != "string.byte" || !matches!(args.get(1), None | Some(Value::Nil)))
                    && let Err(reason) = crate::stdlib::integer(&at(&args, 1))
                {
                    return self.base_integer_error(name, args, 2, &reason);
                }
                let results = if name == "string.rep" {
                    // Validate the separator even for zero repetitions.
                    let count = match crate::stdlib::integer(&at(&args, 1)) {
                        Ok(n) => n,
                        Err(reason) => return self.base_integer_error(name, args, 2, &reason),
                    };
                    let separator = match self.argument_string(&mut args, 2)?.map(<[u8]>::len) {
                        Some(len) => len,
                        None if matches!(args.get(2), None | Some(Value::Nil)) => 0,
                        None => return self.base_argument(name, args, 3, Some("string")),
                    };
                    let Value::Bytes(text) = &args[0] else {
                        return Err("string expected".into());
                    };
                    if let Some(_buffered) =
                        crate::stdlib::repeat_overflow(text.len(), separator, count)
                    {
                        let message = "resulting string too large";
                        #[cfg(all(feature = "c-host", target_os = "linux"))]
                        if self.peer.is_some() {
                            if _buffered {
                                args.push(self.host_buffer_marker()?);
                            }
                            return self.host_located_error(args, message.as_bytes().to_vec());
                        }
                        return Err(self.caller_location(message.into()));
                    }
                    vec![crate::stdlib::repeat(&args, |n| self.test_alloc(n))?]
                } else {
                    if matches!(name, "string.sub" | "string.byte")
                        && let Some(value) = args.get(2)
                        && !matches!(value, Value::Nil)
                        && let Err(reason) = crate::stdlib::integer(value)
                    {
                        return self.base_integer_error(name, args, 3, &reason);
                    }
                    if name == "string.byte" && !self.byte_slice_space(&args)? {
                        let message = "stack overflow (string slice too long)";
                        #[cfg(all(feature = "c-host", target_os = "linux"))]
                        if self.peer.is_some() {
                            return self.host_located_error(args, message.as_bytes().to_vec());
                        }
                        return Err(self.caller_location(message.into()));
                    }
                    crate::stdlib::string(name, &args, self.pattern_work)?
                };
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if let [value @ Value::Bytes(_)] = results.as_slice() {
                    if name == "string.sub" {
                        self.host_error_part(value, || args)?;
                    } else {
                        self.host_fixed_buffer(value, &args)?;
                    }
                }
                return Ok(results);
            }
            "string.char" | "utf8.char" => return self.native_chars(name, args),
            name if name.starts_with("utf8.") => return self.native_utf8(name, args),
            "string.pack" | "string.packsize" | "string.unpack" => {
                return self.native_pack(name, args);
            }
            "string.gmatch" | "string.find" | "string.match" => {
                return self.pattern_library(name, args, None);
            }
            name if name.starts_with("coroutine.") => return self.coroutine(name, args),
            name if name.starts_with("__") => self.string_arithmetic(name, &args)?,
            "math.random" | "math.randomseed" => {
                let stream = self.random.get_or_insert_default();
                let result = if name == "math.random" {
                    stream.random(&args)
                } else {
                    stream.randomseed(&args)
                };
                return result.or_else(|reason| self.random_error(name, args, reason));
            }
            name if name.starts_with("math.") => {
                return match crate::stdlib::math(name, &args) {
                    Ok(results) => Ok(results),
                    Err(reason) => self.math_error(name, args, reason),
                };
            }
            _ => return crate::stdlib::call(name, args),
        };
        Ok(vec![v])
    }
}

// Select can read directly from an open list. Only a suffix entirely
// available in the borrowed tail is eligible. Invalid indices and
// conversions must run the ordinary native error path.
impl Selector for Lua {
    fn select_tail(&self, index: &Value, len: usize, tail: &[Value]) -> Option<Values> {
        if self.debug_state.hook_enabled
            || self.budget.is_some()
            || self.test_heap.is_some()
            || self.depth >= 16
        {
            return None;
        }
        match index {
            Value::Bytes(s) if s.starts_with(b"#") => Some(vec![Value::Int(len as i64)]),
            Value::Int(i) => pick_tail(*i, len, tail),
            _ => None,
        }
    }
}

#[path = "bytevm.rs"]
pub(crate) mod bytevm;
#[path = "coroutine.rs"]
pub(crate) mod coroutine;
#[path = "dump.rs"]
mod dump;
#[path = "inspection.rs"]
mod inspection;
#[path = "test_api.rs"]
mod test_api;
#[path = "test_hash.rs"]
mod test_hash;
#[path = "test_hooks.rs"]
mod test_hooks;
#[path = "test_stack.rs"]
mod test_stack;
#[path = "test_stats.rs"]
mod test_stats;

#[path = "files.rs"]
pub(crate) mod files;
#[path = "gmatch.rs"]
mod gmatch;
#[path = "os.rs"]
mod os;
#[path = "vm_format.rs"]
mod vm_format;
pub use os::ExitRequest;
#[path = "reader.rs"]
mod reader;
pub use reader::{CommandRequest, CommandStatus, WritePipe};
#[path = "debug.rs"]
mod debug;
#[path = "diagnostics.rs"]
mod diagnostics;
#[path = "io.rs"]
mod io;
#[path = "locals.rs"]
pub(crate) mod locals;
#[path = "meta.rs"]
mod meta;
#[path = "package.rs"]
mod package;
#[path = "symbols.rs"]
mod symbols;

#[path = "gc.rs"]
pub(crate) mod gc;

#[path = "table.rs"]
mod table;

#[path = "console.rs"]
mod console;
#[path = "warnings.rs"]
mod warnings;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn source_entries_use_registers_and_keep_debug_labels() -> Result<()> {
        let mut lua = Lua::new_command();
        lua.set_file_loader(|path| match path {
            Some(b"file.lua" | b"module.lua") => Ok(b"return debug.getinfo(1, 'fS')".to_vec()),
            _ => Err("missing file".into()),
        });
        lua.run_interactive_chunk(b"repl_info = debug.getinfo(1, 'fS')")?;
        let values = lua.run_script_named(
            br#"package.path = '?.lua'
                local main = debug.getinfo(1, 'fS')
                local loaded = assert(load("return debug.getinfo(1, 'fS')", '=loaded'))()
                local file = dofile('file.lua')
                local module = require('module')
                return main.func, main.source, loaded.func, loaded.source,
                    file.func, file.source, module.func, module.source, repl_info.func, repl_info.source"#,
            &[],
            b"=main",
        )?;
        assert_eq!(values.len(), 10);
        for (pair, label) in values.as_chunks::<2>().0.iter().zip([
            "=main",
            "=loaded",
            "@file.lua",
            "@module.lua",
            "=stdin",
        ]) {
            let Value::Function(id) = pair[0] else {
                panic!("missing frame function for {label}");
            };
            assert_eq!(pair[1], bytes(label));
            assert!(lua.byte_functions.contains_key(&id), "{label}");
        }
        Ok(())
    }

    #[test]
    fn native_entry_counts_pending_calls_without_wrapping() {
        for level in 195..=222 {
            let expected = match level {
                200 => Some("C stack overflow"),
                220.. => Some("error in error handling"),
                _ => None,
            };
            for depth in 0..level {
                assert_eq!(native_call_full(depth, level - 1 - depth), expected);
            }
        }
        for (depth, pending) in [(0, usize::MAX), (usize::MAX, 0), (usize::MAX, usize::MAX)] {
            assert_eq!(
                native_call_full(depth, pending),
                Some("error in error handling")
            );
        }
    }

    #[test]
    fn source_closers_edit_detached_local_and_temporary_returns() -> Result<()> {
        let source = br#"local function direct()
 local x=1
 local guard <close> = setmetatable({},{__close=function()
    x=11
    print(debug.getlocal(2,1))
    print(debug.setlocal(2,1,42))
    print('cap',x)
 end})
 return x
end
print(direct())
local function temps()
 local x=1
 local guard <close> = setmetatable({},{__close=function()
    print(debug.getlocal(2,3))
    print(debug.setlocal(2,3,42))
 end})
 return x,2
end
print(temps())
"#;
        let mut vm = Lua::new();
        vm.run(source)?;
        assert_eq!(
            vm.take_output(),
            b"x\t1\nx\ncap\t11\n42\n(temporary)\t1\n(temporary)\n42\t2\n"
        );
        Ok(())
    }

    #[test]
    fn close_methods_read_the_live_local_after_debug_writes() -> Result<()> {
        let source = br#"
            local mt={__close=function(self,...)
                local e=...
                assert(select('#',...)==(e==nil and 0 or 1))
                if self.update then
                    local name=debug.setlocal(2,2,setmetatable({label='third'},getmetatable(self)))
                    assert(name)
                    collectgarbage()
                else
                    log=log..self.label..(e and "!" or ".")
                end
            end}
            local function f(change,fail)
                do
                    local item <close> = setmetatable({label="first"},mt)
                    assert(debug.setlocal(1,3,setmetatable({label="second"},mt)))
                    if fail then error("fail",0) end
                    if change then return true end
                end
                return false
            end
            for _,wrap in ipairs{false,true} do
                log=""
                local function go()
                    assert(f(true,false))
                    assert(not f(false,false))
                    assert(not pcall(f,false,true))
                end
                if wrap then coroutine.wrap(go)() else go() end
                assert(log=="second.second.second!")
            end
            local function g(returning)
                do
                    local outer <close> = setmetatable({label="first"},mt)
                    local inner <close> = setmetatable({update=true},mt)
                    if returning then return end
                end
            end
            for _,wrap in ipairs{false,true} do
                log=""
                local function go()
                    g(true)
                    g(false)
                end
                if wrap then coroutine.wrap(go)() else go() end
                assert(log=="third.third.")
            end
            local function iterate(_,i)
                i = (i or 0)+1
                if i<=2 then return i end
            end
            local function loop()
                for i in iterate,nil,nil,setmetatable({label="first"},mt) do
                    if i==1 then
                        assert(debug.setlocal(1,3,setmetatable({label="second"},mt)))
                    else
                        collectgarbage()
                        local _,item=debug.getlocal(1,3)
                        assert(item.label=="second")
                    end
                end
            end
            log=""
            loop()
            coroutine.wrap(loop)()
            assert(log=="second.second.")
        "#;
        Lua::new().run(source)?;
        let p = crate::codegen::compile_chunk(source, b"=live-close")?;
        crate::validate::validate(&p)?;
        Lua::new().run_bytecode(&crate::chunk::dump(&p, false)?)?;
        Ok(())
    }

    #[test]
    fn rejected_close_unwinds_only_prior_truthy_registrations() -> Result<()> {
        let source = br#"
            local function run()
                local log=""
                local mt={__close=function(v,e)
                    log=log..(type(v)=="boolean" and tostring(v) or v.label)..(e and "!" or ".")
                end}
                debug.setmetatable(nil,mt)
                debug.setmetatable(false,mt)
                local function resource(label) return setmetatable({label=label},mt) end
                local ok,e=pcall(function()
                    local late={__close=false}
                    local p <close> = setmetatable({label="p"},late)
                    late.__close=mt.__close
                    local a <close> = resource("a")
                    local b <close> = false
                    local c <close> = true
                    local d <close> = nil
                    local f <close> = resource("f")
                    local bad <close> = {}
                    local skipped <close> = resource("unreachable")
                end)
                debug.setmetatable(nil,nil)
                debug.setmetatable(false,nil)
                assert(not ok and e:find("non%-closable value"))
                assert(log=="f!true!a!p!",log)
            end
            run()
            coroutine.wrap(run)()
        "#;
        Lua::new().run(source)?;
        let p = crate::codegen::compile_chunk(source, b"=rejected-close")?;
        crate::validate::validate(&p)?;
        Lua::new().run_bytecode(&crate::chunk::dump(&p, false)?)?;
        Ok(())
    }

    #[test]
    fn only_the_owning_context_consumes_the_close_handler_marker() {
        for context in 0..32 {
            let mut handler = Some(CloseHandler {
                function: Value::Function(7),
                slot: None,
                thread: 1,
                depth: 1,
                finalizing: false,
                transformed: true,
                defer_closers: false,
            });
            let decision = begin_close_error(
                &mut handler,
                1 + (context & 1),
                1 + ((context >> 1) & 1),
                context & 4 != 0,
                context & 8 != 0,
                context & 16 != 0,
            );
            if context == 0 {
                assert!(matches!(decision, CloseDecision::Reuse));
                assert!(!handler.as_ref().unwrap().transformed);
                assert!(matches!(
                    begin_close_error(&mut handler, 1, 1, false, false, false),
                    CloseDecision::Transform(Value::Function(7))
                ));
                record_close_success(&mut handler, true);
            } else {
                assert!(matches!(decision, CloseDecision::Bypass));
            }
            assert!(handler.as_ref().unwrap().transformed);
            assert_eq!(finish_close_error(handler), None);
        }
        let mut none = None;
        assert!(matches!(
            begin_close_error(&mut none, 0, 0, false, false, false),
            CloseDecision::Bypass
        ));
        assert_eq!(finish_close_error(none), None);
    }

    #[test]
    fn captured_environment_survives_upvalue_join() -> Result<()> {
        Lua::new().run(
            br#"
            local x = 10
            local function read() return x end
            local function bump() x = x + 1 end
            local function callback(y)
                local f = function() return x + y end
                local x = 900
                collectgarbage()
                return x, f()
            end
            bump()
            local local_x, total = callback(3)
            assert(local_x == 900 and total == 14)
            local alt = assert(load('return name', 'alt', 't', {name = 41}))
            debug.upvaluejoin(alt, 1, read, 1)
            assert(debug.upvalueid(alt, 1) == debug.upvalueid(read, 1))
            debug.setupvalue(read, 1, {name = 42})
            collectgarbage()
            assert(alt() == 42)
            "#,
        )?;
        Ok(())
    }

    #[test]
    fn backward_jumps_restore_names_and_keep_captured_cells_separate() -> Result<()> {
        let code = br#"
            local count, value, read = 0, 7, {}
            ::again::
            count = count + 1
            local value = value + count
            read[count] = function() return value end
            if count < 2 then goto again end
            collectgarbage()
            assert(read[1]() == 8 and read[2]() == 9)
            assert(debug.upvalueid(read[1], 1) ~= debug.upvalueid(read[2], 1))
            debug.upvaluejoin(read[1], 1, read[2], 1)
            assert(debug.setupvalue(read[1], 1, 42) == "value")
            assert(read[2]() == 42 and value == 42)

            local function run()
                local log, saved, n, value = "", {}, 0, 7
                local mt = {__close=function(self)
                    log = log..self.id
                end}
                local function resource(id) return setmetatable({id=id},mt) end
                do
                    local outer <close> = resource("a")
                    ::again::
                    n = n + 1
                    assert(value==7)
                    local value, value, p <close> = 0, value+n, resource(n)
                    assert(value==7+n)
                    local skipped <close> = false
                    saved[n] = function() return value, p.id end
                    local value <close> = resource("x")
                    local absent <close> = nil
                    if n<4 then goto again end
                end
                assert(log=="x1x2x3x4a", log)
                collectgarbage()
                for i=1,4 do
                    local v,id = saved[i]()
                    assert(v==7+i and id==i)
                end
            end
            run()
            coroutine.wrap(run)()
        "#;
        Lua::new().run(code)?;
        let proto = crate::codegen::compile_chunk(code, b"=scopes")?;
        Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
        Ok(())
    }

    #[test]
    fn borrowed_identifiers_respect_overwrites_and_retained_missing_keys() -> Result<()> {
        let code = br#"
            local names, check = {}, assert
            local proxy = setmetatable({present = false}, {__index = function(_, name)
                names[#names + 1] = name
                return function(self) return self.value end
            end})
            proxy.value = 8
            do
                local _ENV = proxy
                check(present == false and remote(proxy) == 8)
            end
            check(proxy:extra() == 8)
            proxy.extra = function() return 9 end
            check(proxy:extra() == 9)
            collectgarbage()
            check(#names == 2 and names[1] == "remote" and names[2] == "extra")
        "#;
        Lua::new().run(code)?;
        let proto = crate::codegen::compile_chunk(code, b"=identifiers")?;
        Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
        Ok(())
    }

    #[test]
    fn borrowed_identifiers_follow_the_final_raw_receiver() -> Result<()> {
        let code = br#"
            local function check()
                local remembered, owner
                local final = setmetatable({flag=false}, {__index=function(t, name)
                    remembered,owner=name,t
                    return function(self) return self end
                end})
                local middle = setmetatable({}, {__index=final})
                local proxy = setmetatable({}, {__index=middle})
                local verify=assert
                do
                    local _ENV=proxy
                    verify(flag==false and remembered==nil)
                    verify(remote(proxy)==proxy and owner==final and remembered=='remote')
                end
                assert(proxy:forward()==proxy)
                collectgarbage()
                assert(remembered=='forward' and owner==final)
                middle.forward=function() return 42 end
                assert(proxy:forward()==42)
            end
            check()
            assert(load(string.dump(check)))()
        "#;
        Lua::new().run(code)?;
        let proto = crate::codegen::compile_chunk(code, b"=redirected")?;
        Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
        Ok(())
    }

    #[test]
    fn command_parser_labels_are_limited_to_source_failures() {
        let mut vm = Lua::new();
        let invalid = b"return (42";
        let label = b"@/private/dir/name.lua";
        assert_eq!(
            vm.run_script_named(invalid, &[], label).unwrap_err(),
            "chunk:1: ')' expected near <eof>"
        );
        vm.enable_command_diagnostics();
        assert_eq!(
            vm.run_script_named(invalid, &[], label).unwrap_err(),
            "name.lua:1: ')' expected near <eof>"
        );
        assert_eq!(
            vm.run_script_named(br#"error("chunk:kept",0)"#, &[], label)
                .unwrap_err(),
            "chunk:kept"
        );
    }

    #[test]
    fn first_command_write_overrides_unmaterialized_fields_in_text_and_bytecode() -> Result<()> {
        let source = br#"
            local before = print
            print = 42
            assert(print == 42 and rawget(_G, "print") == 42)
            rawset(_G, "print", nil)
            setmetatable(_G, {__index = function(_, k) if k == "print" then return before end end})
            assert(print == before and rawget(_G, "print") == nil)
            return arg[1]
        "#;
        let proto = crate::codegen::compile_chunk(source, b"=globals")?;
        let chunk = crate::chunk::dump(&proto, true)?;
        for input in [source.as_slice(), chunk.as_slice()] {
            let mut vm = Lua::new_command();
            vm.set_args(&[b"-".to_vec(), b"yes".to_vec()], 0);
            assert!(TableSlot::get(&vm.tables[0]).is_none());
            vm.mark_final_script();
            assert_eq!(vm.run_command_script(input, b"=globals")?, [bytes("yes")]);
            assert!(TableSlot::get(&vm.tables[0]).is_some());
        }
        Ok(())
    }

    #[test]
    fn bootstrap_factories_populate_only_the_reserved_prefix() {
        for (vm, command) in [(Lua::new(), false), (Lua::new_command(), true)] {
            assert_eq!(vm.tables.len(), Builtin::Os.id() + usize::from(command));
            assert!(vm.tables.iter().all(|slot| TableSlot::get(slot).is_none()));
            for (id, slot) in vm.tables.iter().enumerate() {
                let empty = [Builtin::Stdout, Builtin::Stderr, Builtin::Preload]
                    .iter()
                    .any(|entry| entry.id() == id);
                assert_eq!(TableSlot::force(slot).len() == 0, empty, "slot {id}");
            }
        }
    }

    #[test]
    fn metadata_map_seeds_only_when_it_hashes() {
        let mut metadata = DeferredMap::default();
        assert!(!metadata.contains_key(&10));
        assert!(metadata.hasher().0.get().is_none());
        metadata.insert(10, "entry");
        assert!(metadata.hasher().0.get().is_some());
        assert_eq!(metadata.clone().remove(&10), Some("entry"));
    }

    #[test]
    fn boot_tables_are_lazy_across_ordinary_command_execution() -> Result<()> {
        let mut lua = Lua::new_command();
        let count = |vm: &Lua| {
            vm.tables
                .iter()
                .filter(|slot| TableSlot::get(slot).is_some())
                .count()
        };
        assert_eq!(count(&lua), 0);
        lua.set_args(&[b"-".to_vec()], 0);
        lua.mark_final_script();
        lua.run_command_script(b"print(42)", b"=stdin")?;
        assert_eq!(lua.take_output(), b"42\n");
        assert_eq!(count(&lua), 1); // only arg
        assert!(TableSlot::get(&lua.tables[0]).is_none());
        assert!(std::cell::LazyCell::get(&lua.metatables).is_none());
        assert!(lua.close().is_empty());
        Ok(())
    }

    #[test]
    fn deferred_stream_bindings_match_mutable_metadata() -> Result<()> {
        let mut vm = Lua::new();
        let stdout = vm.stdout_id;
        let stderr = vm.readers.stderr_id.unwrap();
        let expected = HashMap::from(STREAMS);
        for id in 0..vm.tables.len() {
            assert_eq!(vm.table_metatable(id), expected.get(&id).copied());
        }
        assert!(std::cell::LazyCell::get(&vm.metatables).is_none());
        vm.set_raw_metatable(&Value::Userdata(stdout), None);
        assert_eq!(vm.table_metatable(stdout), None);
        assert_eq!(vm.table_metatable(stderr), vm.readers.file_metatable);

        let mut vm = Lua::new();
        let other = vm.alloc();
        vm.set_raw_metatable(&Value::Table(other), Some(0));
        assert_eq!(vm.table_metatable(other), Some(0));
        for (stream, mt) in STREAMS {
            assert_eq!(vm.table_metatable(stream), Some(mt));
        }
        vm.run(b"collectgarbage()")?;
        assert_eq!(vm.table_metatable(other), None);
        Ok(())
    }

    #[test]
    fn first_collection_preserves_hidden_bootstrap_references() -> Result<()> {
        for mut lua in [Lua::new(), Lua::new_command()] {
            let os = lua.command_diagnostics;
            lua.run(
                br#"
                math, io, string, table, utf8, coroutine, os = nil,nil,nil,nil,nil,nil,nil
                collectgarbage()
                assert(package.loaded.math.abs(-3)==3)
                assert(package.loaded.table.concat({'a','b'})=='ab')
                assert(package.loaded.io.type(package.loaded.io.stderr)=='file')
                assert(debug.getmetatable('').__index == package.loaded.string)
                assert(debug.getregistry()._LOADED == package.loaded)
                assert(debug.getregistry()._PRELOAD == package.preload)
                assert(debug.getregistry()._IO_output == package.loaded.io.stdout)
                assert(type(package.searchers[1])=='function')
            "#,
            )?;
            let module = lua.get_literal(lua.modules[2], b"os");
            assert_eq!(matches!(module, Value::Table(_)), os);
        }
        Ok(())
    }

    #[test]
    fn command_bootstrap_matches_public_installers() -> Result<()> {
        let mut embedded = Lua::new();
        embedded.enable_os();
        embedded.enable_command_diagnostics();
        let mut command = Lua::new_command();
        let module = command.get_literal(0, b"os");
        let Value::Table(id) = module else {
            panic!("missing os")
        };
        assert_eq!(embedded.get_literal(0, b"os"), module);
        assert_eq!(command.get_literal(command.modules[2], b"os"), module);
        assert!(TableSlot::get(&command.tables[id]).is_none());
        let code = br#"
            local names = ""
            for k in pairs(_G) do names = names .. "/" .. k end
            for k in pairs(package.loaded) do names = names .. "/" .. k end
            os.date = false
            os.extra = 42
            collectgarbage()
            return names, os == require("os"), package.loaded.os.date, os.extra
        "#;
        assert_eq!(command.run(code)?, embedded.run(code)?);
        command.enable_os();
        command.run(br#"assert(type(os.date) == "function" and os.extra == 42)"#)?;
        Ok(())
    }

    #[test]
    fn sparse_border_handles_holes_and_tombstones() {
        for mask in 0..4096u32 {
            let mut table = Table::new();
            for i in (1..=12).rev() {
                table.insert(Key::Int(i), Value::Int(i));
            }
            for i in 1..=12 {
                if mask & (1 << (i - 1)) == 0 {
                    table.remove(&Key::Int(i));
                }
            }
            for extras in [false, true] {
                if extras {
                    table.insert(Key::Int(-1), Value::Bool(true));
                    table.insert(Key::Int(i64::MAX), Value::Bool(true));
                    table.insert(Key::literal(b"field"), Value::Bool(true));
                }
                let n = sparse_border(&table);
                assert!((0..=12).contains(&n));
                assert!(n == 0 || mask & (1 << (n - 1)) != 0);
                assert_eq!(mask & (1 << n), 0);
                if let Some(fast) = table.contiguous_len() {
                    assert_eq!(n, fast);
                }
            }
        }
    }

    #[test]
    fn native_directory_candidates_require_complete_key_equality() {
        for id in Builtin::Math.id()..=Builtin::Utf8.id() {
            let module = library(id).unwrap();
            let prefix = module.name.len() + 1;
            assert_eq!(module.lookup(b""), None);
            assert_eq!(module.lookup(&[255; 13]), None);
            for &field in module.fields {
                let key = &field.as_bytes()[prefix..];
                assert_eq!(module.lookup(key), Some(field));
                let mut probe = key.to_vec();
                for byte in 0..=u8::MAX {
                    *probe.last_mut().unwrap() = byte;
                    let expected = module.fields.iter().copied().find(|candidate| {
                        candidate.as_bytes().get(prefix..) == Some(probe.as_slice())
                    });
                    assert_eq!(module.lookup(&probe), expected);
                }
            }
        }
    }

    #[test]
    fn command_io_and_os_reads_match_materialized_fields_and_reject_reused_slots() -> Result<()> {
        let mut vm = Lua::new_command();
        for id in [Builtin::Io.id(), Builtin::Os.id()] {
            let module = library(id).unwrap();
            let fields: Vec<_> = module
                .fields
                .iter()
                .map(|name| &name.as_bytes()[module.name.len() + 1..])
                .chain([b"stdout".as_slice(), b"stderr", b"stdout\0", b"clock\0"])
                .map(|name| (name, vm.lookup_field(id, name)))
                .collect();
            assert!(TableSlot::get(&vm.tables[id]).is_none());
            TableSlot::force(&vm.tables[id]);
            for (name, value) in fields {
                assert_eq!(vm.lookup_field(id, name), value);
            }
        }
        vm.run(b"io=nil os=nil package.loaded.io=nil package.loaded.os=nil collectgarbage()")?;
        for id in [Builtin::Io.id(), Builtin::Os.id()] {
            assert!(vm.free_tables.contains(&id));
        }
        for _ in 0..vm.free_tables.len() {
            vm.alloc();
        }
        for (id, field) in [(Builtin::Io.id(), b"write"), (Builtin::Os.id(), b"clock")] {
            vm.tables[id] = TableSlot::default();
            assert_eq!(vm.lookup_field(id, field), None);
        }
        let mut embedded = Lua::new();
        let id = embedded.alloc();
        assert_eq!(id, Builtin::Os.id());
        assert_eq!(embedded.lookup_field(id, b"clock"), None);
        Ok(())
    }

    #[test]
    fn command_module_edits_follow_lazy_reads_in_text_and_bytecode() -> Result<()> {
        let source = br#"
            assert(io.stdout ~= io.stderr)
            assert(type(io.write) == "function" and type(os.clock) == "function")
            assert(io["write\0"] == nil and os["clock\0"] == nil)
            local clock, out = os.clock, io.stdout
            os.clock, io.stdout = 41, false
            assert(os.clock == 41 and io.stdout == false)
            os.clock, io.stdout = clock, out
            assert(os.clock() >= 0 and io.stdout == out)
        "#;
        let p = crate::codegen::compile_chunk(source, b"=streams")?;
        let chunk = crate::chunk::dump(&p, false)?;
        for input in [source.as_slice(), chunk.as_slice()] {
            let mut vm = Lua::new_command();
            vm.set_args(&[b"-".to_vec()], 0);
            vm.run_command_script(input, b"=streams")?;
        }
        Ok(())
    }

    #[test]
    fn raw_reads_keep_deferred_tables_and_never_call_index() -> Result<()> {
        let source = br#"
            assert(rawget(_G, "math") == math)
            assert(rawget(_G, "rawget") == rawget)
            assert(rawget(math, "abs") == math.abs)
            assert(rawget(math, "maxinteger") == math.maxinteger)
            assert(rawget(math, "abs\0") == nil)
        "#;
        let proto = crate::codegen::compile_chunk(source, b"=raw")?;
        let chunk = crate::chunk::dump(&proto, false)?;
        for input in [source.as_slice(), chunk.as_slice()] {
            let mut vm = Lua::new_command();
            vm.set_args(&[b"-".to_vec()], 0);
            vm.mark_final_script();
            vm.run_command_script(input, b"=raw")?;
            for id in [0, Builtin::Math.id()] {
                assert!(TableSlot::get(&vm.tables[id]).is_none());
            }
        }
        Lua::new().run(
            br#"
            local t = setmetatable({}, {__index = function() error("unexpected") end})
            rawset(t, "a\0b", 42)
            assert(rawget(t, "a\0b") == 42 and rawget(t, "a") == nil)
            rawset(t, "a\0b", nil)
            assert(rawget(t, "a\0b") == nil)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn native_module_reads_match_materialization_and_stop_on_reuse() -> Result<()> {
        let mut vm = Lua::new();
        for id in Builtin::Math.id()..=Builtin::Utf8.id() {
            let module = library(id).unwrap();
            let prefix = module.name.len() + 1;
            for &field in module.fields {
                let key = &field.as_bytes()[prefix..];
                let expected = Some(Value::Native(field));
                assert_eq!(vm.lookup_field(id, key), expected);
                assert!(TableSlot::get(&vm.tables[id]).is_none());
            }
            assert_eq!(vm.lookup_field(id, b"abs\0"), None);
            assert!(TableSlot::get(&vm.tables[id]).is_none());
            TableSlot::force(&vm.tables[id]);
            for &field in module.fields {
                let key = &field.as_bytes()[prefix..];
                assert_eq!(vm.lookup_field(id, key), Some(Value::Native(field)));
            }
        }
        let id = Builtin::Math.id();
        vm.run(b"math=nil package.loaded.math=nil collectgarbage()")?;
        assert!(vm.free_tables.contains(&id));
        let n = vm.free_tables.len();
        assert!((0..n).any(|_| vm.alloc() == id));
        vm.tables[id] = TableSlot::default();
        assert_eq!(vm.lookup_field(id, b"abs"), None);
        Ok(())
    }

    #[test]
    fn constant_and_absent_fields_match_forced_tables() {
        for vm in [Lua::new(), Lua::new_command()] {
            for id in 0..=Builtin::Utf8.id() {
                let probes = [
                    b"pi".as_slice(),
                    b"huge",
                    b"maxinteger",
                    b"mininteger",
                    b"prinx",
                    b"os",
                    b"arg",
                    b"charpattern\0",
                    b"_VERSION\0",
                    b"",
                    &[255; 15],
                ];
                let before = probes.map(|key| vm.lookup_field(id, key));
                assert!(TableSlot::get(&vm.tables[id]).is_none());
                let string = if id == 0 {
                    b"_VERSION".as_slice()
                } else {
                    b"charpattern"
                };
                let first = vm.lookup_field(id, string);
                if id == 0 || id == Builtin::Utf8.id() {
                    let Some(Value::Bytes(a)) = first else {
                        panic!("missing string")
                    };
                    let Value::Bytes(b) = vm.get_literal(id, string) else {
                        panic!("missing string")
                    };
                    assert!(Rc::ptr_eq(&a, &b));
                }
                let table = TableSlot::force(&vm.tables[id]);
                assert_eq!(before, probes.map(|key| table.get_name(key)));
            }
        }
    }

    #[test]
    fn native_aliases_preserve_inputs_results_and_errors() -> Result<()> {
        let source = include_bytes!("../tests/lua/native-alias.lua");
        Lua::new().run(source)?;
        let proto = crate::codegen::compile_chunk(source, b"=native-alias")?;
        for strip in [false, true] {
            Lua::new().run_bytecode(&crate::chunk::dump(&proto, strip)?)?;
        }
        Ok(())
    }

    #[test]
    fn module_aliases_do_not_require_all_native_fields() -> Result<()> {
        let script = br#"
            assert(prinx == nil and string.missing == nil and math.pi > 3)
            assert(math.maxinteger > 0 and math.mininteger < 0 and math.huge > math.maxinteger)
            local a,b,c = math.abs,debug.getinfo,string.dump
            local d,e,f = coroutine.yield,table.concat,utf8.len
            assert(a(-3) == 3 and e({"a", "b"}) == "ab" and f("abc") == 3)
            assert(type(b) == "function" and type(c) == "function" and type(d) == "function")
        "#;
        let proto = crate::codegen::compile_chunk(script, b"=aliases")?;
        let dump = crate::chunk::dump(&proto, false)?;
        for chunk in [script.as_slice(), dump.as_slice()] {
            let mut vm = Lua::new_command();
            vm.set_arg_bytes([b"lua".as_slice()].into_iter(), 0);
            vm.mark_final_script();
            vm.run_command_script(chunk, b"=aliases")?;
            let modules = &vm.tables[Builtin::Math.id()..=Builtin::Utf8.id()];
            for (offset, slot) in modules.iter().enumerate() {
                let id = Builtin::Math.id() + offset;
                assert!(TableSlot::get(slot).is_none(), "module {id}");
            }
        }
        Ok(())
    }

    #[test]
    fn native_module_reads_leave_guest_edits_visible() -> Result<()> {
        let mut vm = Lua::new();
        let code = br#"
            local f = string.reverse
            string.reverse = nil
            assert(package.loaded.string.reverse == nil)
            string.reverse = function(s) return f(s) .. "!" end
            assert(("abc"):reverse() == "cba!")
            assert(math.pi > 3 and math.abs(-3)==3)
            assert(utf8.charpattern ~= nil)
        "#;
        vm.run(code)?;
        let proto = crate::codegen::compile_chunk(code, b"=native")?;
        Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
        Ok(())
    }

    #[test]
    fn unused_modules_keep_their_identity_without_building_fields() -> Result<()> {
        let mut vm = Lua::new();
        vm.mark_final_script();
        assert_eq!(vm.run(b"return 2 + 3")?, vec![Value::Int(5)]);
        for name in ["math", "debug", "string", "coroutine", "table", "utf8"] {
            let module = vm.get_literal(0, name.as_bytes());
            let Value::Table(id) = module else {
                panic!("missing library {name}")
            };
            assert_eq!(vm.get_literal(vm.modules[2], name.as_bytes()), module);
            assert!(TableSlot::get(&vm.tables[id]).is_none(), "{name}");
        }
        Ok(())
    }

    #[test]
    fn first_write_through_loaded_survives_collection() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            package.loaded.math.pi = 7
            rawset(package.loaded.utf8, "charpattern", nil)
            package.loaded.string.upper = function() return "custom" end
            collectgarbage()
            assert(math.pi == 7 and math.mininteger < 0 and math.abs(-1) == 1)
            assert(utf8.charpattern == nil and utf8.len("x") == 1)
            assert(("x"):upper() == "custom")
            "#,
        )?;
        Ok(())
    }

    #[test]
    fn command_bytes_are_shared_until_replaced() -> Result<()> {
        let mut vm = Lua::new();
        let name = Rc::new(vec![0xff, b'x']);
        vm.set_arg_strings(std::iter::once(Rc::clone(&name)), 0);
        let values = vm.run(b"local old=arg[0]; arg={}; collectgarbage(); return old")?;
        let [Value::Bytes(original)] = values.as_slice() else {
            panic!("missing script name");
        };
        assert!(Rc::ptr_eq(&name, original));
        Ok(())
    }

    #[test]
    fn first_random_call_initializes_a_replayable_stream() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(b"assert(math.abs(-2) == 2)")?;
        assert!(vm.random.is_none());
        vm.run(
            br#"
            local a,b = math.randomseed()
            local x,y = math.random(0), math.random()
            math.randomseed(a,b)
            assert(x == math.random(0) and y == math.random())
            "#,
        )?;
        assert!(vm.random.is_some());
        let mut seeded = Lua::new();
        seeded.run(b"math.randomseed(42); assert(math.random() == 0.9308121780395682)")?;
        assert!(seeded.random.is_some());
        Ok(())
    }

    #[test]
    fn aliases_survive_bootstrap_and_global_replacement() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            local loaded = package.loaded
            for _, name in ipairs({"_G","math","string","debug","utf8","coroutine","io","table","package"}) do
                assert(loaded[name] == _G[name] and require(name) == _G[name])
            end
            assert(debug.getregistry()._LOADED == loaded)
            assert(debug.getmetatable(io.stdout) == debug.getmetatable(io.stderr))
            local original = string
            string = false
            collectgarbage()
            assert(loaded.string == original and require("string") == original)
            assert(debug.getmetatable("").__index == original)
            string = original
            "#,
        )?;
        Ok(())
    }

    #[test]
    fn bootstrap_preserves_scalar_storage_and_guest_accounting() -> Result<()> {
        let vm = Lua::new();
        for (id, table) in vm.tables.iter().enumerate() {
            let mut scalar = Table::new();
            // Original library reservations before bulk registration.
            let hint = match id {
                0 => 40,
                1 => 32,
                2 | 3 => 16,
                4..=6 => 8,
                _ => 0,
            };
            scalar.reserve(0, hint)?;
            for (key, value) in table.stored_entries() {
                assert_eq!(table.get(&key).as_ref(), Some(value), "table {id}");
                scalar.insert(key, value.clone());
            }
            assert_eq!(table.len(), scalar.len(), "table {id}");
            assert_eq!(
                table.guest_storage_bytes(),
                scalar.guest_storage_bytes(),
                "table {id}"
            );
            assert_eq!(table.storage_bytes(), scalar.storage_bytes(), "table {id}");
            assert!(scalar.stored_entries().eq(table.stored_entries()));
        }
        Ok(())
    }

    #[test]
    fn mixed_library_fields_survive_first_write_and_collection() -> Result<()> {
        let mut lua = Lua::new();
        lua.run(
            br#"
            local streams = debug.getmetatable(io.stdout)
            local strings = debug.getmetatable("")
            local function replace(t, key)
                local old = assert(rawget(t, key))
                t[key] = nil
                next(t, key)
                t[key] = {}
                collectgarbage()
                assert(type(rawget(t, key)) == 'table')
                t[key] = old
                assert(rawget(t, key) == old)
            end
            replace(math, 'pi')
            replace(utf8, 'charpattern')
            replace(io, 'stdout')
            replace(streams, '__name')
            replace(strings, '__index')
            replace(package, 'searchers')
            replace(package.loaded, 'string')
            assert(package.loaded.string == string and strings.__index == string)
            assert(io.type(io.stdout) == 'file' and streams.__name == 'FILE*')
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn startup_names_preserve_iteration_lookup_and_per_state_updates() -> Result<()> {
        let mut lua = Lua::new();
        let groups = [
            (b"math".as_slice(), 29),
            (b"debug", 16),
            (b"string", 17),
            (b"coroutine", 8),
            (b"table", 8),
            (b"utf8", 6),
        ];
        for (module, count) in groups {
            let Value::Table(id) = lua.get_literal(0, module) else {
                panic!("missing library")
            };
            let table = &lua.tables[id];
            assert_eq!(table.len(), count);
            let mut key = None;
            let mut visited = 0;
            while let Some((field, value)) = table.next(key)? {
                let Key::Bytes(name) = &field else {
                    panic!("non-string library key")
                };
                if let Value::Native(full) = value {
                    let (prefix, suffix) = full.split_once('.').unwrap();
                    assert_eq!(prefix.as_bytes(), module);
                    assert_eq!(suffix.as_bytes(), name.as_slice());
                }
                let owned = Key::bytes(name.as_slice().to_vec());
                assert_eq!(table.get(&owned), Some(value));
                key = Some(owned);
                visited += 1;
                assert!(visited <= count);
            }
            assert_eq!(visited, count);
        }
        let result = lua.run(
            br#"
            local after = next(string, "gmatch")
            local upper = string.upper
            string.gmatch = nil
            string.upper = false
            assert(package.loaded.string.upper == false)
            return after, next(string, "gmatch") == after, upper("ok")
        "#,
        )?;
        assert_eq!(result, [bytes("dump"), Value::Bool(true), bytes("OK")]);
        assert_eq!(
            Lua::new().run(br#"return string.upper("ok")"#)?,
            [bytes("OK")]
        );
        Ok(())
    }

    #[test]
    fn return_adjustment_and_shadowing() -> Result<()> {
        let mut lua = Lua::new();
        let v = lua.run(
            b"
            local x = 1
            local function f(...) x = x + 1; return x, ... end
            local x = 9
            local a, b = (f(3))
            return x, a, b, f(4,5)
        ",
        )?;
        assert_eq!(
            v,
            vec![
                Value::Int(9),
                Value::Int(2),
                Value::Nil,
                Value::Int(3),
                Value::Int(4),
                Value::Int(5)
            ]
        );
        Ok(())
    }

    #[test]
    fn closure_and_table_iteration() -> Result<()> {
        let mut lua = Lua::new();
        let v = lua.run(
            b"
            local a = {}
            for i=1,4 do a[i] = function() return i end end
            local n = 0
            for _, f in ipairs(a) do n = n + f() end
            return n
        ",
        )?;
        assert_eq!(v, vec![Value::Int(10)]);
        Ok(())
    }

    #[test]
    fn scalar_lookup_preserves_open_arguments_and_errors() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            local gc, setmt, check, pack = collectgarbage, setmetatable, assert, table.pack
            local count = 0
            local function pair() return 8, nil end
            local object = { method = function(self, ...) return pack(...) end }
            local _ENV = setmt({}, { __index = function(_, name)
                count = count + 1
                if name == "target" then
                    return function(...) return pack(...) end
                end
                gc()
                return name
            end })
            local result = target(a, b, c, pair())
            check(result.n == 5 and result[1] == "a" and result[3] == "c" and result[4] == 8)
            local values = object:method(1, d, pair())
            check(values.n == 4 and values[2] == "d" and values[3] == 8)
            check(object:method().n == 0 and count == 5)
            "#,
        )?;
        vm.run(
            br#"
            local hits, key = 0, {}
            local proxy = setmetatable({direct = false}, {
              __index = function(_, k)
                hits = hits + 1
                collectgarbage()
                if k == "fail" then error(key) end
                if k == "f" then return function(a, b) return a.tag, b end end
                if k == "obj" then return {tag=43} end
                return 13
              end
            })
            local env = setmetatable({}, {__index=proxy})
            local read = assert(load("return f(obj, n), direct", "=lookup", "t", env))
            local k, flag = read()
            assert(k == 43 and flag == false and hits == 3)
            env.f = function(a,b) return b end
            assert(read() == 13 and hits == 5)
            local fail = assert(load("return fail()", "=fail", "t", env))
            local ok, err = pcall(fail)
            assert(not ok and err == key and hits == 6)
            "#,
        )?;
        Ok(())
    }

    #[test]
    fn scalar_results_preserve_open_calls_and_rooted_siblings() -> Result<()> {
        let source = br#"
            local function none() end
            local function many() return 10, nil, 12 end
            local function gc() collectgarbage() return 4 end
            local function check(t, n, ...)
                assert(t[1] == "ab" and t[2] == 7 and n == 4)
                local p = table.pack(...)
                assert(p.n == 6 and p[1] == 10 and p[2] == nil and p[3] == 7)
                assert(p[4] == 10 and p[5] == nil and p[6] == 12)
            end
            local a, b = "a", "b"
            check({a..b, ({7})[1]}, gc(), (many()), (none()), 3+gc(), many())
            local obj = { many = many }
            assert(table.pack(1, (obj:many())).n == 2)
            assert(table.pack(1, obj:many()).n == 4)
            assert(table.pack(1, none()).n == 1)
        "#;
        Lua::new().run(source)?;
        let proto = crate::codegen::compile_chunk(source, b"=scalar")?;
        Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
        Ok(())
    }

    #[test]
    fn table_fields_expand_only_the_final_open_value() -> Result<()> {
        let source = br#"
            local function none() end
            local function triple() collectgarbage() return {x=7}, nil, 9 end
            local t = {triple(), none(), named=triple(), (triple()), triple()}
            assert(t[1].x == 7 and t[2] == nil and t.named.x == 7)
            assert(t[3].x == 7 and t[4].x == 7 and t[5] == nil and t[6] == 9)
            local function pack(...) return { false, ..., key=1, ... } end
            local p = pack(10, nil, 30)
            assert(p.key == 1 and not p[1] and p[2] == 10 and p[3] == 10 and p[4] == nil and p[5] == 30)
            assert(next({none()}) == nil)
            assert(({ false, (none()) })[2] == nil)
        "#;
        Lua::new().run(source)?;
        let proto = crate::codegen::compile_chunk(source, b"=list")?;
        Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
        Ok(())
    }

    #[test]
    fn selected_vararg_survives_debug_replacement_and_collection() -> Result<()> {
        let source = include_bytes!("../tests/lua/vararg-root.lua");
        Lua::new().run(source)?;
        let proto = crate::codegen::compile_chunk(source, b"=vararg-root")?;
        for strip in [false, true] {
            Lua::new().run_bytecode(&crate::chunk::dump(&proto, strip)?)?;
        }
        Ok(())
    }

    #[test]
    fn named_vararg_expansion_follows_debug_writes() -> Result<()> {
        let source = include_bytes!("../tests/lua/vararg-replace.lua");
        Lua::new().run(source)?;
        let proto = crate::codegen::compile_chunk(source, b"=vararg-replace")?;
        for strip in [false, true] {
            Lua::new().run_bytecode(&crate::chunk::dump(&proto, strip)?)?;
        }

        // The reference VM assumes a table here. Reject a broken
        // debugger invariant without dereferencing the previous table.
        Lua::new().run(
            br#"
            local function f(value, ...values)
                local saved = values
                debug.setlocal(1, 2, value)
                return saved, ...
            end
            for _, call in ipairs({f, assert(load(string.dump(f))), assert(load(string.dump(f, true)))}) do
                for _, value in ipairs({false, 42, "no table"}) do
                    local ok, err = pcall(call, value, 1)
                    assert(not ok and err:match("table expected$"))
                end
            end
            "#,
        )?;
        Ok(())
    }

    #[test]
    fn bound_arguments_release_temporary_copies() -> Result<()> {
        let source = include_bytes!("../tests/lua/live-arguments.lua");
        Lua::new().run(source)?;
        let proto = crate::codegen::compile_chunk(source, b"=live-arguments")?;
        for strip in [false, true] {
            Lua::new().run_bytecode(&crate::chunk::dump(&proto, strip)?)?;
        }
        Ok(())
    }

    #[test]
    fn native_tail_operands_leave_lexical_aliases_live() -> Result<()> {
        let code = br#"
            local weak=setmetatable({}, {__mode="v"})
            local function cleared(x)
                weak[1]=x
                x=nil
                collectgarbage()
                return weak[1]==nil
            end
            local function temporary() return pcall(cleared,{}) end
            local function retained()
                do local x={} return pcall(cleared,x) end
            end
            local function hidden(...) return pcall(cleared,...) end
            local function message() return xpcall(cleared,tostring,{}) end
            local function resume() return coroutine.resume(coroutine.create(cleared),{}) end
            local function wrap() return coroutine.wrap(cleared)({}) end
            local function run()
                local ok, gone = temporary()
                assert(ok and gone)
                ok, gone = retained()
                assert(ok and not gone)
                ok, gone = hidden({})
                assert(ok and not gone)
                ok, gone = message()
                assert(ok and gone)
                ok, gone = resume()
                assert(ok and gone)
                assert(wrap())
            end
            run()
            assert(coroutine.resume(coroutine.create(run)))
        "#;
        Lua::new().run(code)?;
        let proto = crate::codegen::compile_chunk(code, b"=tail")?;
        for strip in [false, true] {
            Lua::new().run_bytecode(&crate::chunk::dump(&proto, strip)?)?;
        }
        Ok(())
    }

    #[test]
    fn evaluated_call_roots_cover_receiver_and_open_list() -> Result<()> {
        let source = include_bytes!("../tests/lua/evaluated-call.lua");
        Lua::new().run(source)?;
        let proto = crate::codegen::compile_chunk(source, b"=evaluated-call")?;
        for strip in [false, true] {
            Lua::new().run_bytecode(&crate::chunk::dump(&proto, strip)?)?;
        }
        Ok(())
    }

    #[test]
    fn call_values_survive_collection_in_later_arguments() -> Result<()> {
        Lua::new().run(
            br#"
            local function make(n)
                return { marker = n }, function() return n end
            end
            local function drain()
                collectgarbage()
                return 99
            end
            local function check(t, n)
                assert(t.marker == 42 and n == 99)
            end
            check(make(42), drain())
            local chain = setmetatable({}, { __call = function(_, ...) return make(...) end })
            check(chain(42), drain())
            local t, f = chain(7)
            collectgarbage()
            assert(t.marker == 7 and f() == 7)
            local function forward(...)
                return (function(index, ...) return select(index, ...) end)(1, ...)
            end
            check(forward(chain(42)), drain())
            "#,
        )?;
        Ok(())
    }

    #[test]
    fn nested_statements_transfer_flow_and_close_in_order() -> Result<()> {
        let source = br#"
            local events = ""
            local function guard(name)
                return setmetatable({}, {__close=function() events = events .. name end})
            end
            local function f()
                local a <close> = guard("a")
                do
                    local d <close> = guard("d")
                    local running = true
                    while running do
                        running = false
                        local w <close> = guard("w")
                        repeat
                            local r <close> = guard("r")
                            for i=1,2 do
                                for k,v in ipairs({10}) do
                                    if i == 2 and v == 10 then goto out end
                                    break
                                end
                            end
                        until true
                    end
                end
                ::out::
                if events == "rwd" then return 42, nil, 51 end
                error(events)
            end
            local x,y,z = f()
            assert(x == 42 and y == nil and z == 51 and events == "rwda")
        "#;
        Lua::new().run(source)?;
        let proto = crate::codegen::compile_chunk(source, b"=nested")?;
        Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
        Ok(())
    }

    #[test]
    fn discarded_calls_with_and_without_pending_closers() -> Result<()> {
        Lua::new().run(
            br#"
            local seen = {}
            local function emit(value)
                seen[#seen + 1] = value
                return {}, value
            end
            local mt = {__close = function(_, why) emit(why or "done") end}
            emit("plain")
            do
                local x <close> = setmetatable({}, mt)
                emit("parked")
            end
            local ok, err = pcall(function()
                local x <close> = setmetatable({}, mt)
                emit("before")
                error("failed", 0)
            end)
            assert(not ok and err == "failed")
            assert(table.concat(seen, ",") == "plain,parked,done,before,failed")
            "#,
        )?;
        Ok(())
    }

    #[test]
    fn discarded_calls_preserve_fuel_and_effects() -> Result<()> {
        let mut vm = Lua::new();
        vm.set_budget(Some(20));
        vm.run(b"assert(true)")?;
        let remaining = vm.budget;
        vm.set_budget(Some(20));
        vm.run(b"local x = assert(true)")?;
        assert_eq!(vm.budget, remaining);
        vm.set_budget(None);
        vm.run(
            br#"
            local t = {calls = 0}
            function t:add(x)
                self.calls = self.calls + x
                return self, {}, function() end
            end
            local function f(...)
                select(1, ...)
                t:add(...)
                t.add(t, ...)
            end
            f(3)
            collectgarbage()
            assert(t.calls == 6)
            local ok, err = pcall(function() error(t, 0) end)
            assert(not ok and err == t)
            "#,
        )?;
        Ok(())
    }

    #[cfg(all(unix, feature = "signals"))]
    #[test]
    fn tick_observes_exit_then_interrupt_then_budget() {
        use std::sync::atomic::Ordering;

        let mut vm = Lua::new();
        vm.command_diagnostics = true;
        vm.set_budget(Some(0));
        vm.exit_request = Some(ExitRequest {
            status: 1,
            close: false,
        });
        crate::INTERRUPTED.store(true, Ordering::Relaxed);
        let exit_result = vm.tick();
        let exit = vm.take_exit_request();
        let interrupt_result = vm.tick();
        let budget_result = vm.tick();
        crate::INTERRUPTED.store(false, Ordering::Relaxed);

        assert!(exit.is_some());
        assert_eq!(exit_result.unwrap_err(), "guest requested exit");
        assert_eq!(interrupt_result.unwrap_err(), "interrupted!");
        assert_eq!(budget_result.unwrap_err(), "execution budget exceeded");
    }

    #[test]
    fn library_callback_reentry_spends_the_active_budget() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            entered = false
            finished = false
            function compare(a, b)
                entered = true
                local n = 0
                for i = 1, 256 do n = n + i end
                finished = n == 32896
                return a < b
            end
        "#,
        )?;
        vm.set_budget(Some(64));
        assert_eq!(
            vm.run(b"table.sort({2, 1}, compare)").unwrap_err(),
            "execution budget exceeded"
        );
        assert_eq!(vm.budget, Some(0));

        vm.set_budget(None);
        assert_eq!(
            vm.run(b"return entered, finished")?,
            [Value::Bool(true), Value::Bool(false)]
        );
        assert_eq!(vm.run(b"return compare(1, 2)")?, [Value::Bool(true)]);
        assert_eq!(vm.run(b"return finished")?, [Value::Bool(true)]);
        Ok(())
    }

    #[test]
    fn budget_and_error_recovery() -> Result<()> {
        let mut lua = Lua::new();
        lua.set_budget(Some(100));
        assert!(lua.run(b"while true do end").is_err());
        lua.set_budget(None);
        assert_eq!(
            lua.run(b"return pcall(error, 'bad')")?,
            vec![Value::Bool(false), bytes("bad")]
        );
        Ok(())
    }
}

#[test]
fn contiguous_and_callback_loads_share_decoding_and_mode_checks() -> Result<()> {
    let source = br#"local f = function() return 73 end
for _,strip in ipairs{false,true} do
  local data = string.dump(f,strip)
  assert(assert(load(data, "x", "b"))() == 73)
  local n = 0
  local function nextbyte()
    n = n + 1
    assert(n <= #data)
    return data:sub(n,n)
  end
  assert(assert(load(nextbyte, "x", "b"))() == 73)
  assert(n == #data)
  n = 0
  local g, why = load(nextbyte, "x", "t")
  assert(not g and why:find("binary chunk") and n == 1)
end
local k = 0
local function read()
  k = k + 1
  if k == 1 then return "return " end
  if k == 2 then return 43 end
  return ""
end
assert(assert(load(read))() == 43 and k == 3)
local tag = {}
local ok,g,why = pcall(load, function() error(tag,0) end)
assert(ok and g == nil and why == tag)"#;
    Lua::new().run(source)?;
    let proto = crate::codegen::compile_chunk(source, b"=load-reader")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}

// Readers run below live parser frames. Both executions must reach Lua's
// limit before the smallest supported Rust stack is exhausted.
#[test]
fn nested_readers_overflow_inside_active_parser_frames() -> Result<()> {
    let source = br#"
for _, prefix in ipairs{"return ", "return (", "return ((((", ("("):rep(40),
        "return " .. ("{"):rep(45), ("do "):rep(45), ("return function() "):rep(20),
        "return 1" .. (" .. 1"):rep(60) .. " .. "} do
  local function descend()
    local first = true
    local chunk, message = load(function()
      if first then first = false return prefix end
      error(select(2, descend()) or "end", 0)
    end, "=nested")
    assert(not chunk)
    return chunk, message
  end
  local _, message = descend()
  assert(message:find("C stack overflow", 1, true), message)
  _, message = coroutine.wrap(descend)()
  assert(message:find("C stack overflow", 1, true), message)
end"#;
    Lua::new().run(source)?;
    let proto = crate::codegen::compile_chunk(source, b"=nested-readers")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}

#[test]
fn load_preserves_reader_errors() -> Result<()> {
    let source = include_bytes!("../tests/lua/load-errors.lua");
    Lua::new().run(source)?;
    let proto = crate::codegen::compile_chunk(source, b"=load-errors")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&proto, false)?)?;
    Ok(())
}

#[test]
fn reader_errors_use_only_the_active_message_handler() -> Result<()> {
    let mut lua = Lua::new();
    lua.run(
        br#"
        local calls=0
        local function text()
            calls=calls+1
            assert(calls==1)
            return "return 7"
        end
        assert(not pcall(load,text,"=reader","B") and calls==0)
        local rejected,reason=load(text,"=reader","b")
        assert(not rejected and calls==1 and reason:match("text chunk"))
        assert(load("return 7","=test","t\0B")()==7)
        original={}
        function reader() error(original,0) end
        local f, e = load(reader)
        assert(f == nil and e == original)
    "#,
    )?;
    lua.enable_command_diagnostics();
    lua.run(
        br#"
        local f,e = load(reader)
        assert(f == nil and type(e) == "string")
        assert(e:find("(error object is a table value)",1,true))
        assert(e:find("stack traceback:",1,true) and e:find("'load'",1,true))
        local ok, result, value = pcall(load, reader)
        assert(ok and result == nil and value == original)
        assert(coroutine.wrap(function() return select(2,load(reader)) end)() == original)
        setmetatable(original,{__tostring=function() return "custom" end})
        local _,custom = load(reader)
        assert(custom == "custom")
    "#,
    )?;
    Ok(())
}
