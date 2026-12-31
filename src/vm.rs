//! Tree execution, lexical environments and Lua's adjustment of result lists.
use crate::compiler::{Block, Expr, Stmt};
use crate::ops::{binary, render, truth, unary};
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

// A reader's next piece, empty at the end of input, or load's results.
type LoadPiece = ControlFlow<Values, Rc<Vec<u8>>>;
type LoadRefill<'a> = &'a mut dyn FnMut(&mut Lua, usize) -> Result<LoadPiece>;

// Lua 5.5 LUAI_MAXCCALLS. Protected calls and handler retries consume
// native frames even when the register VM stores them on the heap.
const NATIVE_LIMIT: usize = 200;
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
type Key = KeyRef<'static>;

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum KeyRef<'a> {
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
type Values = Vec<Value>;
#[path = "integer_body.rs"]
mod integer_body;
#[path = "interactive.rs"]
mod interactive;
#[path = "scope.rs"]
mod scope;
#[path = "source_labels.rs"]
mod source_labels;
#[path = "storage.rs"]
mod storage;
#[path = "string_call.rs"]
mod string_call;
#[path = "test_memory.rs"]
mod test_memory;
use storage::Table;

type TableSlot = std::cell::LazyCell<Table>;
type TableFactories = [fn() -> Table; Builtin::Os.id() + 1];

// The initial arena is reserved before the first guest allocation.
// Names for the original allocation order let lazy initializers refer
// to other slots without capturing the VM or allocating a closure.
// After collection a slot is an ordinary reusable table ID.
#[derive(Clone, Copy)]
#[repr(usize)]
enum Builtin {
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

fn stream_binding(id: usize, pair: [(usize, usize); 2]) -> Option<usize> {
    if id == pair[0].0 {
        Some(pair[0].1)
    } else if id == pair[1].0 {
        Some(pair[1].1)
    } else {
        None
    }
}

// A closure captures bindings at declaration, sharing the cells of those
// bindings. Objects only contain numeric references into the owning VM.
type Slot = Rc<RefCell<Value>>;
type ScalarCallback = Box<dyn Fn(&[Value]) -> Result<Values>>;
enum Callback {
    Rust(ScalarCallback),
    Gmatch(ScalarCallback),
    #[cfg(feature = "c-host")]
    Peer(i64),
}
#[cfg(feature = "c-host")]
#[path = "host_api.rs"]
mod host_api;
#[cfg(any(feature = "c-host", kani, test))]
#[path = "host_lifetime.rs"]
mod host_lifetime;
#[cfg(any(feature = "c-host", kani, test))]
#[path = "host_number.rs"]
mod host_number;
#[derive(Clone, Default)]
enum Varargs {
    #[default]
    None,
    Hidden(Option<locals::Extra>),
    Named(Slot),
}

#[derive(Clone, Default)]
struct Env {
    // Only compare statement identities. Resolve line numbers lazily on errors.
    statement: usize,
    closing: bool,
    bindings: locals::Bindings,
    // Compare slot identity with the declaring closure to distinguish
    // captures from same-named locals introduced in the current frame.
    captured: Option<Rc<Closure>>,
    owner: Option<usize>,
    locals: scope::Scope,
    varargs: Varargs,
}

impl Env {
    fn active_owner(&self, vm: &Lua) -> Option<usize> {
        if let Some(id) = self.owner {
            return Some(id);
        }
        // debug.getinfo materializes the main chunk handle lazily.
        let Value::Function(id) = vm.debug_state.stack.first()? else {
            return None;
        };
        Rc::ptr_eq(self.captured.as_ref()?, vm.debug_state.root_chunk.as_ref()?).then_some(*id)
    }

    fn rebound<'a>(&self, vm: &'a Lua) -> Option<&'a Closure> {
        if vm.upvalue_ids.joined.is_empty() {
            return None;
        }
        let current = vm.functions.get(self.active_owner(vm)?)?.as_ref()?;
        (!Rc::ptr_eq(current, self.captured.as_ref()?)).then_some(current)
    }

    fn captured_slot(&self, name: &str, slot: &Slot) -> bool {
        self.captured
            .as_ref()
            .and_then(|closure| closure.locals.get(name))
            .is_some_and(|outer| Rc::ptr_eq(outer, slot))
    }

    fn resolve<'a>(&self, vm: &'a Lua, name: &str, slot: &'a Slot) -> &'a Slot {
        // Local shadows and closures created before the join retain their
        // original cell. Only the joining closure follows its new binding.
        if let Some(current) = self.rebound(vm)
            && self.captured_slot(name, slot)
            && let Some(replacement) = current.locals.get(name)
        {
            return replacement;
        }
        slot
    }

    fn hidden_argument(&self, name: &str) -> bool {
        let Some(f) = &self.captured else {
            return false;
        };
        f.indexed_only
            && f.variadic.as_deref() == Some(name)
            && (!self.locals.contains_key(name)
                || !self
                    .bindings
                    .iter()
                    .skip(f.params.len() + 1)
                    .any(|(local, _)| local.as_ref() == name))
    }

    fn save_field(&self, captured: bool, key: &[u8]) -> bool {
        let wide = captured
            && key.len() <= crate::chunk::MAX_SHORT_STRING
            && self
                .captured
                .as_ref()
                .is_some_and(|frame| frame.wide_field(key));
        save_environment(captured, key.len(), wide)
    }

    fn globals(&self, vm: &Lua) -> Value {
        self.resolve(vm, "_ENV", &self.locals["_ENV"])
            .borrow()
            .clone()
    }

    fn bind(&mut self, name: &str, value: Value) {
        let slot = Rc::new(RefCell::new(value));
        // Share the spelling across debug bindings, lexical scopes and
        // captured maps. Shadowing still creates an independent cell.
        let name: Rc<str> = Rc::from(name);
        Rc::make_mut(&mut self.bindings).push((name.clone(), slot.clone()));
        self.locals.insert(name, slot);
    }
}

#[derive(Clone)]
struct Closure {
    identifiers: crate::compiler::Identifiers,
    lines: crate::compiler::FunctionLines,
    indexed_only: bool,
    params: Vec<String>,
    variadic: Option<String>,
    body: Block,
    locals: scope::Scope,
}

// The native API can hand off a concrete value. Lua locals remain
// mutable through the debugger until each individual close is invoked.
trait CloseTarget: Sized {
    fn root_all(roots: &mut gc::Roots, targets: &[Self]);
    fn current(self) -> Value;
    fn detach(_targets: &mut [Self]) {}
}

impl CloseTarget for Value {
    fn root_all(roots: &mut gc::Roots, targets: &[Self]) {
        roots.values(targets);
    }

    fn current(self) -> Value {
        self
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

    fn detach(targets: &mut [Self]) {
        for target in targets {
            let value = target.borrow().clone();
            *target = Rc::new(RefCell::new(value));
        }
    }
}

enum Operand {
    Live(Slot),
    Captured(Rc<str>, Slot),
    Saved(Value),
    // Absolute index in the current assignment's operand suffix.
    Staged(usize),
}

// Lua protects an earlier indexed operand only for the same lexical
// location. Joined captures can share a cell without sharing an index.
fn assignment_conflict(operand: &Operand, written: &Slot, upvalue: Option<&str>) -> bool {
    match (operand, upvalue) {
        (Operand::Live(slot), None) => Rc::ptr_eq(slot, written),
        (Operand::Captured(label, _), Some(name)) => label.as_ref() == name,
        _ => false,
    }
}

// Pending operands are addressed by position, not a reference into the
// vector. Nested calls may grow it, but remove only their own suffix.
fn push_pending(slots: &mut Vec<(usize, Value)>, depth: usize, value: Value) -> usize {
    let index = slots.len();
    slots.push((depth, value));
    index
}

impl Operand {
    fn protect(&mut self, written: &Slot, upvalue: Option<&str>, index: usize) -> bool {
        if assignment_conflict(self, written, upvalue) {
            *self = Self::Staged(index);
            true
        } else {
            false
        }
    }

    fn read(self, vm: &Lua, env: &Env) -> Value {
        match self {
            Self::Captured(name, slot) => env.resolve(vm, &name, &slot).borrow().clone(),
            Self::Live(slot) => slot.borrow().clone(),
            Self::Saved(value) => value,
            Self::Staged(index) => vm.debug_state.operands[index].1.clone(),
        }
    }
}

// SETTABUP needs a short name at an encodable constant index. Otherwise
// Lua loads a captured receiver into a register before evaluating the
// RHS. A local receiver already occupies a register and stays live.
fn save_environment(captured: bool, length: usize, wide: bool) -> bool {
    captured && (length > crate::chunk::MAX_SHORT_STRING || wide)
}

// The key can be implicit or occupy one register. A captured receiver
// needs its own preceding register only for the latter case.
fn global_start(end: usize, captured: bool, wide: bool) -> Option<usize> {
    if wide {
        end.checked_sub(if captured { 2 } else { 1 })
    } else {
        Some(end)
    }
}

enum Target {
    Local(Slot),
    Field(Operand, Operand),
}

enum Flow {
    Goto(String),
    Continue,
    Break,
    Return(Values),
    Returning(Box<locals::Returning>),
    TailCall(Value, Values),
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

fn sparse_border(table: &Table) -> i64 {
    let mut lo = 0;
    let mut hi = table.len() as i64 + 1;
    // A sparse table can have a value at live_count + 1. Walk down
    // to a guaranteed hole before searching for a border.
    while table.contains_key(&Key::Int(hi)) {
        hi -= 1;
    }
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if table.contains_key(&Key::Int(mid)) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

fn at(values: &[Value], i: usize) -> Value {
    values.get(i).cloned().unwrap_or(Value::Nil)
}

fn bytes(s: &str) -> Value {
    Value::bytes(s.as_bytes().to_vec())
}

// Lua validates the raw n field before limiting the number of reads.
fn vararg_count(n: i64, wanted: Option<usize>) -> Option<usize> {
    let count = usize::try_from(n).ok()?;
    if count > i32::MAX as usize / 2 {
        return None;
    }
    match wanted {
        Some(limit) if limit < count => Some(limit),
        _ => Some(count),
    }
}

fn vararg_width(total: usize, prefix: usize) -> usize {
    total.saturating_sub(prefix)
}

fn vararg_space(used: usize, count: usize) -> bool {
    used <= 1_000_000 && count <= 1_000_000 - used
}

fn table_id(value: Value) -> Result<usize> {
    match value {
        Value::Table(id) => Ok(id),
        _ => Err("table expected".into()),
    }
}

// Offset into the available tail of a logical argument list. An index
// before that tail needs the full call, even when it is otherwise valid.
fn select_offset(index: i64, len: usize, available: usize) -> Option<usize> {
    let count = match index {
        ..=-1 => usize::try_from(index.abs_diff(0)).ok()?,
        0 => return None,
        1.. => len.saturating_sub(usize::try_from(index - 1).unwrap_or(usize::MAX)),
    };
    available.checked_sub(count)
}

// select returns a suffix of all slots following the selector. The
// selector itself remains visible as the first native temporary.
fn selector_prefix(index: i64, argc: usize) -> Option<usize> {
    let len = argc.checked_sub(1)?;
    let start = select_offset(index, len, len)?;
    Some(start + 1)
}

// The innermost ordinary xpcall owns its handler until every protected
// scope has closed. Resumable frames use their own activation stack.
struct CloseHandler {
    function: Value,
    slot: Option<Slot>,
    thread: usize,
    depth: usize,
    finalizing: bool,
    transformed: bool,
}

enum CloseDecision {
    Bypass,
    Reuse,
    Transform(Value),
}

// Lua 5.5 omits the second argument on ordinary scope exit. Closing
// with an explicit nil error object is a different call.
fn close_arguments(value: Value, error: Option<Value>) -> Values {
    match error {
        Some(error) => vec![value, error],
        None => vec![value],
    }
}

fn begin_close_error(
    active: &mut Option<CloseHandler>,
    thread: usize,
    depth: usize,
    finalizing: bool,
    exiting: bool,
    closing: bool,
) -> CloseDecision {
    let Some(handler) = active else {
        return CloseDecision::Bypass;
    };
    if handler.thread != thread
        || handler.depth != depth
        || handler.finalizing != finalizing
        || exiting
        || closing
    {
        return CloseDecision::Bypass;
    }
    if handler.transformed {
        handler.transformed = false;
        CloseDecision::Reuse
    } else {
        CloseDecision::Transform(handler.function.clone())
    }
}

fn record_close_success(active: &mut Option<CloseHandler>, transformed: bool) {
    if let (true, Some(handler)) = (transformed, active) {
        handler.transformed = true;
    }
}

fn finish_close_error(active: Option<CloseHandler>) -> Option<Value> {
    match active {
        Some(handler) if !handler.transformed => Some(handler.function),
        _ => None,
    }
}

// Admit one direct library runner. Nested synchronous callbacks need
// their own protected boundary while the first runner is still live.
#[inline]
fn enter_library_heap(active: &mut bool, library: usize, protected: usize) -> Option<bool> {
    let outer = *active;
    if library == protected || !outer {
        *active = outer || library != 0;
        Some(outer)
    } else {
        None
    }
}

#[inline]
fn leave_library_heap<T>(active: &mut bool, saved: bool, outcome: T) -> T {
    *active = saved;
    outcome
}

// Keep the admission check total even if an outer error handler has
// already exhausted the ordinary native budget.
#[inline]
fn native_call_full(depth: usize, pending: usize) -> bool {
    depth >= NATIVE_LIMIT - 1 || pending >= NATIVE_LIMIT - 1 - depth
}

// A message handler entered after an overflow can still make protected
// calls until the error-handling reserve is exhausted.
#[inline]
pub(super) fn protected_native_error(depth: usize, pending: usize) -> Option<&'static str> {
    match depth.saturating_add(pending).saturating_add(1) {
        NATIVE_LIMIT => Some("C stack overflow"),
        depth if depth >= NATIVE_LIMIT / 10 * 11 => Some("error in error handling"),
        _ => None,
    }
}

pub(super) fn reject_protected_overflow(depth: usize, handler: bool) -> bool {
    !handler || depth >= NATIVE_LIMIT
}

#[cfg(all(feature = "c-host", target_os = "linux"))]
fn library_worker_limit(libraries: usize) -> usize {
    let live = libraries.min(NATIVE_LIMIT);
    NATIVE_LIMIT * 2 + 64 + live * 2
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
    functions: Vec<Option<Rc<Closure>>>,
    callbacks: DeferredMap<usize, Callback>,
    api_ids: Option<Box<test_api::Identities>>,
    api_closures: DeferredMap<usize, bool>,
    test_dispatch: Option<&'static test_api::Dispatch>,
    callback_slots: DeferredMap<usize, Vec<Slot>>,
    // The C host owns distinct exposed streams. The ordinary VM only
    // needs its simulation stream when a random function first runs.
    random: Option<crate::random::Random>,
    byte_functions: DeferredMap<usize, Rc<bytevm::ByteFn>>,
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
    // Native levels added by direct interpreter dispatch since the
    // current protection boundary. An unwind leaves these calls before
    // entering the error closers, while the handler sees them all.
    sync_dispatches: usize,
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
            functions: Vec::new(),
            callbacks: DeferredMap::default(),
            api_ids: None,
            api_closures: DeferredMap::default(),
            test_dispatch: None,
            callback_slots: DeferredMap::default(),
            random: None,
            byte_functions: DeferredMap::default(),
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
        let id = self.alloc_function(None);
        self.callbacks
            .insert(id, Callback::Rust(Box::new(callback)));
        self.set(0, Key::bytes(name.as_bytes().to_vec()), Value::Function(id));
    }

    fn alloc_function(&mut self, closure: Option<Rc<Closure>>) -> usize {
        if let Some(id) = self.free_functions.pop() {
            self.functions[id] = closure;
            id
        } else {
            self.functions.push(closure);
            self.functions.len() - 1
        }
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

    fn run_source_values(&mut self, source: &[u8], args: Values, name: &[u8]) -> Result<Values> {
        let label = Rc::new(name.to_vec());
        let (body, (lines, identifiers), _, _) = crate::compiler::parse_bounded(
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
        let mut env = Env {
            statement: 0,
            closing: false,
            bindings: self.debug_state.initial_bindings(0),
            captured: None,
            owner: None,
            locals: scope::Scope::environment(Value::Table(0)),
            varargs: Varargs::Hidden(locals::shared_extra(args)),
        };
        let previous = self.debug_state.root_source.replace(label);
        let chunk = Rc::new(Closure {
            identifiers,
            lines,
            body,
            params: Vec::new(),
            indexed_only: false,
            variadic: Some(String::new()),
            locals: env.locals.clone(),
        });
        env.captured = Some(chunk.clone());
        self.debug_state.root_chunk = Some(chunk.clone());
        self.debug_state.push(Value::Nil);
        let result = self
            .execute(&mut env, &chunk.body)
            .map_err(|err| self.command_error(err));
        self.debug_state.pop();
        self.debug_state.root_chunk = None;
        self.debug_state.root_source = previous;
        self.collect_after_chunk(result.as_deref().unwrap_or_default());
        self.check_exit()?;
        result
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
        self.test_table_alloc(size_of::<TableSlot>())?;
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

    fn guest_function(&mut self, closure: Option<Rc<Closure>>) -> Result<usize> {
        self.test_alloc(size_of::<Closure>())?;
        if self.free_functions.is_empty() {
            self.functions
                .try_reserve(1)
                .map_err(|_| "not enough memory")?;
        }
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
        Ok(self.alloc_function(closure))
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
        if let Some(n) = &mut self.budget {
            *n = n.checked_sub(1).ok_or("execution budget exceeded")?;
        }
        Ok(())
    }

    fn alloc(&mut self) -> usize {
        if let Some(id) = self.free_tables.pop() {
            if id <= Builtin::Os.id() {
                self.original_libraries = false;
            }
            return id;
        }
        let id = self.tables.len();
        self.tables.push(TableSlot::default());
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

    // Locals stay in a register until the operation reads them. A direct
    // table upvalue can also stay live until its key is evaluated. Parentheses
    // force an upvalue into a temporary, but do not copy a local.
    fn operand(&mut self, env: &Env, expr: &Expr, upfield: bool) -> Result<Operand> {
        let mut inner = expr;
        let mut parens = 0;
        while let Expr::Paren(value) = inner {
            inner = value;
            parens += 1;
        }
        if let Expr::Var(name) = inner
            && let Some((label, slot)) = env.locals.get_key_value(name.as_str())
        {
            let captured = env.captured_slot(name, slot);
            if (upfield && parens == 0) || !captured {
                for _ in 0..=parens {
                    self.tick()?;
                }
                if self.depth + parens >= self.expression_depth_limit() {
                    return Err("C stack overflow".into());
                }
                return Ok(if captured {
                    Operand::Captured(label.clone(), slot.clone())
                } else {
                    Operand::Live(slot.clone())
                });
            }
        }
        if matches!(inner, Expr::Binary("and" | "or", ..) | Expr::Chain(..))
            && let Expr::Var(name) = inner.fallthrough_operand()
            && let Some(slot) = env.locals.get(name)
            && !env.captured_slot(name, slot)
        {
            // Evaluate the original syntax for fuel, hooks and stack checks.
            // Only the register is live, not a copy of its previous value.
            let mark = self.roots.mark();
            let result = self.one(env, expr);
            self.roots.restore(mark);
            result?;
            return Ok(Operand::Live(slot.clone()));
        }
        Ok(Operand::Saved(self.one(env, expr)?))
    }

    // Even a bare global can enter guest code via _ENV.__index. Skip
    // the editable prefix only for expressions with no implicit callback.
    fn assignment_call(env: &Env, expr: &Expr) -> bool {
        match expr.unparen() {
            Expr::Nil
            | Expr::Bool(_)
            | Expr::Int(_)
            | Expr::Float(_)
            | Expr::Bytes(_)
            | Expr::Vararg => false,
            Expr::Var(name) => !env.locals.contains_key(name.as_str()),
            _ => true,
        }
    }

    fn target(&mut self, env: &Env, expr: &Expr) -> Result<Target> {
        match expr {
            Expr::Var(name) => {
                if let Some(slot) = env.locals.get(name.as_str()) {
                    return Ok(Target::Local(slot.clone()));
                }
                Ok(Target::Field(
                    {
                        let (label, slot) = env
                            .locals
                            .get_key_value("_ENV")
                            .ok_or("missing environment")?;
                        let captured = env.captured_slot("_ENV", slot);
                        if env.save_field(captured, name.as_bytes()) {
                            let receiver = env.globals(self);
                            self.roots.value(&receiver);
                            Operand::Saved(receiver)
                        } else if captured {
                            Operand::Captured(label.clone(), slot.clone())
                        } else {
                            Operand::Live(slot.clone())
                        }
                    },
                    Operand::Saved(bytes(name)),
                ))
            }
            Expr::Index(base, key) => {
                let mark = self.roots.mark();
                let mut table = self.operand(env, base, true)?;
                let index = if let Operand::Saved(value) = &mut table
                    && Self::assignment_call(env, key)
                {
                    let start = self.stage_operands(Some(value), &mut [], mark);
                    let result = self.operand(env, key, false);
                    if result.is_err() {
                        self.capture_operands();
                    }
                    self.restore_operands(start, Some(value), &mut []);
                    result?
                } else {
                    self.operand(env, key, false)?
                };
                // Without SETTABUP, a captured table is loaded after the key
                // and before the RHS. A local table remains live for the store.
                if matches!(base.as_ref(), Expr::Var(_))
                    && matches!(table, Operand::Captured(..))
                    && !matches!(key.fallthrough_operand(), Expr::Bytes(s) if !env.save_field(true, s))
                {
                    let value = table.read(self, env);
                    self.roots.value(&value);
                    table = Operand::Saved(value);
                }
                Ok(Target::Field(table, index))
            }
            _ => Err("assignment target expected".into()),
        }
    }

    fn destination<'a>(&'a self, env: &Env, expr: &Expr, slot: &'a Slot) -> &'a Slot {
        if let Expr::Var(name) = expr {
            env.resolve(self, name, slot)
        } else {
            slot
        }
    }

    // Only saved registers belong to the temporary prefix. Locals are
    // already visible and inline integer and field keys have no slot.
    fn field_prefix<T>(
        env: &Env,
        target: &Expr,
        receiver: Option<T>,
        index: Option<T>,
    ) -> (Option<T>, Option<T>) {
        let (stored, key_first) = match target {
            Expr::Index(base, index) => {
                let index = index.fallthrough_operand();
                let stored = match index {
                    Expr::Bytes(s) => env.save_field(true, s),
                    _ => index.immediate_key().is_none(),
                };
                let captured =
                    matches!(base.as_ref(), Expr::Var(n) if env.locals.contains_key(n.as_str()));
                (stored, captured && !index.deferred_key())
            }
            Expr::Var(name) => (env.save_field(true, name.as_bytes()), false),
            _ => return (None, None),
        };
        let index = if stored { index } else { None };
        if key_first {
            (index, receiver)
        } else {
            (receiver, index)
        }
    }

    fn field_value(
        &mut self,
        env: &Env,
        target: &Expr,
        rhs: &Expr,
        table: &mut Operand,
        key: &mut Operand,
        mark: gc::Mark,
    ) -> Result<Value> {
        if !Self::assignment_call(env, rhs) {
            return self.one(env, rhs);
        }
        let receiver = match table {
            Operand::Saved(v) => Some(v),
            _ => None,
        };
        let index = match key {
            Operand::Saved(v) => Some(v),
            _ => None,
        };
        let (first, last) = Self::field_prefix(env, target, receiver, index);
        let tail = match last {
            Some(v) => std::slice::from_mut(v),
            None => &mut [],
        };
        if first.is_none() && tail.is_empty() {
            return self.one(env, rhs);
        }
        let values = self.nested_argument(env, rhs, first, tail, mark)?;
        Ok(values.into_iter().next().unwrap_or(Value::Nil))
    }

    // A redirected setter receives the final table, but the caller's
    // copied receiver is still the originally evaluated table.
    #[cold]
    fn setter_slots(
        env: &Env,
        target: &Expr,
        rhs: &Expr,
        receiver: Option<Value>,
        saved_key: bool,
        args: &[Value],
    ) -> Values {
        let index = saved_key.then(|| at(args, 1));
        let (first, last) = Self::field_prefix(env, target, receiver, index);
        let mut slots = Vec::with_capacity(3);
        slots.extend(first);
        slots.extend(last);
        if Self::source_temporary(env, rhs) {
            slots.push(at(args, 2));
        }
        slots
    }

    fn assignment(&mut self, env: &Env, targets: &[Expr], exprs: &[Expr]) -> Result<()> {
        // One store has no later assignment that could invalidate its
        // target. Evaluate the target first and adjust the RHS to one value.
        if let ([target], [rhs]) = (targets, exprs) {
            let mark = self.roots.mark();
            match self.target(env, target)? {
                Target::Local(slot) => {
                    // The live binding is rooted by this frame or its
                    // owner. A join in the RHS can release the old cell.
                    let value = self.one(env, rhs)?;
                    self.destination(env, target, &slot).replace(value);
                }
                Target::Field(mut base, mut key) => {
                    let value = self.field_value(env, target, rhs, &mut base, &mut key, mark)?;
                    let receiver = match &base {
                        Operand::Saved(v) => Some(v.clone()),
                        _ => None,
                    };
                    let saved_key = matches!(key, Operand::Saved(_));
                    let operation = self
                        .assign_op(base.read(self, env), key.read(self, env), value)
                        .map_err(|err| match target {
                            Expr::Index(base, _) => self.context(err, env, base),
                            _ => err,
                        })?;
                    if let meta::Operation::Call(_, args, _) = &operation {
                        let mut slots =
                            Self::setter_slots(env, target, rhs, receiver, saved_key, args);
                        let start = self.stage_operands(None, &mut slots, mark);
                        let result = operation.finish(self);
                        if result.is_err() {
                            self.capture_operands();
                        }
                        self.restore_operands(start, None, &mut slots);
                        result?;
                    }
                }
            }
            return Ok(());
        }
        // The places and their absolute slot indices are scoped to
        // assign_many. Nested evaluations drain only their own suffix.
        let start = self.debug_state.operands.len();
        let result = self.assign_many(env, targets, exprs);
        if result.is_err() {
            self.capture_operands();
        }
        self.debug_state.operands.truncate(start);
        result
    }

    fn assign_many(&mut self, env: &Env, targets: &[Expr], exprs: &[Expr]) -> Result<()> {
        let mut places = Vec::with_capacity(targets.len());
        let depth = self.debug_state.stack.len();
        let mark = self.roots.mark();
        for expr in targets {
            let mut place = self.target(env, expr)?;
            if let Target::Field(base, key) = &mut place {
                let (first, last) = Self::field_prefix(env, expr, Some(base), Some(key));
                let slots = &mut self.debug_state.operands;
                for operand in first.into_iter().chain(last) {
                    if let Operand::Saved(value) = operand {
                        let index =
                            push_pending(slots, depth, std::mem::replace(value, Value::Nil));
                        *operand = Operand::Staged(index);
                    }
                }
                self.roots.restore(mark);
            }
            // Stores run right to left. For t[i], i = f(), g(), capture
            // the original i before evaluating either right-hand expression.
            if let (Target::Local(written), Expr::Var(name)) = (&place, expr)
                && !places.is_empty()
            {
                let upvalue = env.captured_slot(name, written).then_some(name.as_str());
                let written = env.resolve(self, name, written).clone();
                let index = self.debug_state.operands.len();
                let mut saved = false;
                for earlier in &mut places {
                    if let Target::Field(base, key) = earlier {
                        saved |= base.protect(&written, upvalue, index);
                        saved |= key.protect(&written, upvalue, index);
                    }
                }
                if saved {
                    // One MOVE or GETUPVAL protects every alias.
                    let position = push_pending(
                        &mut self.debug_state.operands,
                        depth,
                        written.borrow().clone(),
                    );
                    debug_assert_eq!(position, index);
                }
            }
            places.push(place);
        }
        let rhs = self.roots.mark();
        let mut values = self.fixed_list(env, exprs, targets.len())?;
        for (i, place) in places.into_iter().enumerate().rev() {
            let value = at(&values, i);
            match place {
                Target::Local(slot) => {
                    self.destination(env, &targets[i], &slot).replace(value);
                }
                Target::Field(base, key) => {
                    let operation = self
                        .assign_op(base.read(self, env), key.read(self, env), value)
                        .map_err(|err| match &targets[i] {
                            Expr::Index(base, _) => self.context(err, env, base),
                            _ => err,
                        })?;
                    if matches!(operation, meta::Operation::Call(..)) {
                        // The setter receives a copy of this value, but it can
                        // still edit earlier register slots before their turn.
                        values.resize(targets.len(), Value::Nil);
                        let start = self.stage_operands(None, &mut values, rhs);
                        let result = operation.finish(self);
                        if result.is_err() {
                            self.capture_operands();
                        }
                        self.restore_operands(start, None, &mut values);
                        result?;
                    }
                }
            }
        }
        Ok(())
    }

    fn declare_globals(&mut self, env: &Env, names: &[String], exprs: &[Expr]) -> Result<()> {
        let captured = env.captured_slot("_ENV", &env.locals["_ENV"]);
        let depth = self.debug_state.stack.len();
        let mut wide = false;
        // Prepare independent destinations before evaluating the RHS.
        // Callbacks can edit each saved receiver and key separately.
        for name in names {
            wide = env.save_field(true, name.as_bytes());
            if wide {
                if captured {
                    let receiver = env.globals(self);
                    push_pending(&mut self.debug_state.operands, depth, receiver);
                }
                push_pending(&mut self.debug_state.operands, depth, bytes(name));
            }
        }
        let mark = self.roots.mark();
        let mut values = self.fixed_list(env, exprs, names.len())?;
        values.truncate(names.len());
        let first = self.stage_operands(None, &mut values, mark);
        // Each lookup starts immediately after its pending value. Only
        // the rightmost wide check can need an extra slot above the list.
        let limit = first + names.len() + 1 + usize::from(captured && wide);
        self.debug_state.operands.resize(limit, (depth, Value::Nil));
        let mut end = first;
        for (i, name) in names.iter().enumerate().rev() {
            let wide = env.save_field(true, name.as_bytes());
            end = global_start(end, captured, wide).ok_or("invalid global destination")?;
            let temp = first + i + 1;
            let check = env.globals(self);
            let key = bytes(name);
            if wide {
                if captured {
                    self.debug_state.operands[temp].1 = check.clone();
                }
                self.debug_state.operands[temp + usize::from(captured)].1 = key.clone();
            }
            let found = self
                .lookup_op(check, key.clone())
                .map_err(|err| self.context(err, env, &Expr::Nil))?
                .finish(self)?;
            self.debug_state.operands[temp].1 = found;
            if self.debug_state.operands[temp].1 != Value::Nil {
                return Err(format!("global '{name}' already defined"));
            }
            let slots = &self.debug_state.operands;
            let receiver = if captured && wide {
                slots[end].1.clone()
            } else {
                env.globals(self)
            };
            let key = if wide {
                slots[end + usize::from(captured)].1.clone()
            } else {
                key
            };
            let value = slots[first + i].1.clone();
            self.assign_op(receiver, key, value)?.finish(self)?;
        }
        Ok(())
    }

    // Select can read directly from an open list. Only a suffix entirely
    // available in the borrowed tail is eligible. Invalid indices and
    // conversions must run the ordinary native error path.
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
            Value::Int(i) => Some(tail[select_offset(*i, len, tail.len())?..].to_vec()),
            _ => None,
        }
    }

    fn list(&mut self, env: &Env, exprs: &[Expr]) -> Result<Values> {
        self.argument_list(env, exprs, None, None, self.roots.mark())
    }

    // Like a fixed-width VARARG instruction, only probe as many raw
    // entries as there are remaining destinations. Even zero validates n.
    fn fixed_list(&mut self, env: &Env, exprs: &[Expr], count: usize) -> Result<Values> {
        let Some((last @ Expr::Vararg, prefix)) = exprs.split_last() else {
            return self.list(env, exprs);
        };
        let wanted = Some(vararg_width(count, prefix.len()));
        if prefix.is_empty() {
            return self.eval_width(env, last, wanted);
        }
        let mut out = Vec::with_capacity(count.max(prefix.len()));
        let base = self.roots.mark();
        for expr in prefix {
            let value = self.scalar_argument(env, expr, None, &mut out, base)?;
            out.push(value);
        }
        out.extend(self.eval_width(env, last, wanted)?);
        Ok(out)
    }

    // A nested call can inspect or replace the target, receiver and any
    // earlier arguments. Store them once, in register order, in the
    // thread's reusable operand stack. Only the editable copies stay live.
    fn stage_operands(
        &mut self,
        target: Option<&mut Value>,
        values: &mut [Value],
        base: gc::Mark,
    ) -> usize {
        let depth = self.debug_state.stack.len();
        let slots = &mut self.debug_state.operands;
        let start = slots.len();
        for value in target.into_iter().chain(values) {
            slots.push((depth, std::mem::replace(value, Value::Nil)));
        }
        self.roots.restore(base);
        start
    }

    fn restore_operands(&mut self, start: usize, target: Option<&mut Value>, values: &mut [Value]) {
        let saved = self.debug_state.operands.drain(start..);
        for (slot, (_, value)) in target.into_iter().chain(values).zip(saved) {
            self.roots.value(&value);
            *slot = value;
        }
    }

    #[cold]
    fn capture_operands(&mut self) {
        if self.debug_state.failed.is_some() && self.captures_failures() {
            let state = &mut self.debug_state;
            if let Some(frame) = state.locals.last_mut() {
                frame.preserve_operands(&state.operands, state.stack.len());
            }
        }
    }

    fn nested_argument(
        &mut self,
        env: &Env,
        expr: &Expr,
        mut target: Option<&mut Value>,
        earlier: &mut [Value],
        base: gc::Mark,
    ) -> Result<Values> {
        let start = self.stage_operands(target.as_deref_mut(), earlier, base);
        let event = if self.debug_state.hook_enabled
            && let Expr::Call(_, _, line) | Expr::Method(_, _, _, line) = expr
        {
            self.expression_hook(*line)
        } else {
            Ok(())
        };
        let result = event.and_then(|()| self.eval(env, expr));
        if result.is_err() {
            self.capture_operands();
        }
        self.restore_operands(start, target, earlier);
        result
    }

    // A line hook can read or rewrite every operand already evaluated.
    // Restore the prefix even when the hook throws.
    fn operand_line(
        &mut self,
        line: u32,
        mut target: Option<&mut Value>,
        values: &mut [Value],
        base: gc::Mark,
    ) -> Result<()> {
        if !self.debug_state.operand_event(line) {
            return Ok(());
        }
        let start = self.stage_operands(target.as_deref_mut(), values, base);
        let result = self.expression_hook(line);
        if result.is_err() {
            self.capture_operands();
        }
        self.restore_operands(start, target, values);
        result
    }

    fn argument_call(expr: &Expr) -> bool {
        Self::may_call(expr, 4)
    }

    fn constructor_call(fields: &[(Option<Expr>, Expr)]) -> bool {
        Self::fields_call(fields, 4)
    }

    fn fields_call(fields: &[(Option<Expr>, Expr)], depth: u8) -> bool {
        fields.iter().any(|(key, value)| {
            key.as_ref().is_some_and(|k| Self::may_call(k, depth)) || Self::may_call(value, depth)
        })
    }

    // Bound repeated inspection of a deeply nested expression. Beyond
    // the lookahead we keep the prefix visible unconditionally.
    fn may_call(mut expr: &Expr, depth: u8) -> bool {
        while let Expr::Paren(inner) | Expr::Unary("not", inner) = expr {
            expr = inner;
        }
        let Some(next) = depth.checked_sub(1) else {
            return true;
        };
        match expr {
            Expr::Table(fields) => Self::fields_call(fields, next),
            Expr::Binary("and" | "or", a, b, _) => {
                Self::may_call(a, next) || Self::may_call(b, next)
            }
            // These operations can dispatch a metamethod even when
            // every operand is a simple local.
            Expr::Call(..)
            | Expr::Method(..)
            | Expr::Concat(..)
            | Expr::Unary(..)
            | Expr::Index(..)
            | Expr::Binary(..)
            | Expr::Chain(..) => true,
            _ => false,
        }
    }

    fn scalar_argument(
        &mut self,
        env: &Env,
        expr: &Expr,
        target: Option<&mut Value>,
        earlier: &mut [Value],
        base: gc::Mark,
    ) -> Result<Value> {
        if (target.is_some() || !earlier.is_empty()) && Self::argument_call(expr) {
            let values = self.nested_argument(env, expr, target, earlier, base)?;
            Ok(values.into_iter().next().unwrap_or(Value::Nil))
        } else {
            self.one(env, expr)
        }
    }

    fn argument_list(
        &mut self,
        env: &Env,
        exprs: &[Expr],
        receiver: Option<Value>,
        mut target: Option<&mut Value>,
        base: gc::Mark,
    ) -> Result<Values> {
        // Only calls and varargs expand. Other expressions can write a
        // single value into the argument list without a temporary Vec.
        let open = matches!(
            exprs.last(),
            Some(Expr::Call(..) | Expr::Method(..) | Expr::Vararg)
        );
        if let (true, None, [only]) = (open, &receiver, exprs) {
            if target.is_some() && !matches!(only, Expr::Vararg) {
                return self.nested_argument(env, only, target, &mut [], base);
            }
            return self.eval(env, only);
        }
        let mut out = Vec::with_capacity(exprs.len() + usize::from(receiver.is_some()));
        if let Some(value) = receiver {
            out.push(value);
        }
        if let Some((last, rest)) = exprs.split_last() {
            for expr in rest {
                let value =
                    self.scalar_argument(env, expr, target.as_deref_mut(), &mut out, base)?;
                out.push(value);
            }
            if open && !matches!(last, Expr::Vararg) {
                let values = self.nested_argument(env, last, target, &mut out, base)?;
                out.extend(values);
            } else if open {
                out.extend(self.eval(env, last)?);
            } else {
                let value = self.scalar_argument(env, last, target, &mut out, base)?;
                out.push(value);
            }
        }
        Ok(out)
    }

    // Lua reserves the base stack slot and each activation has a
    // function slot. Omit unknown source temporaries and native prefixes.
    fn vararg_top(&self, live: usize) -> usize {
        let depth = self.debug_state.stack.len();
        let mut used = 1 + depth + live;
        for (function, frame) in self
            .debug_state
            .stack
            .iter()
            .zip(&self.debug_state.locals)
            .take(depth.saturating_sub(1))
        {
            let source = match function {
                Value::Nil => true,
                Value::Function(id) => self.functions.get(*id).is_some_and(Option::is_some),
                _ => false,
            };
            used += frame.caller_slots(source);
        }
        used
    }

    // Named varargs are mutable tables. Expansion uses raw integer lookup
    // and the current n field, independent of shadowing and metamethods.
    fn expand_varargs(&self, value: Value, wanted: Option<usize>, live: usize) -> Result<Values> {
        let id = table_id(value)?;
        let count = match self.get_literal(id, b"n") {
            Value::Int(n) => vararg_count(n, wanted),
            _ => None,
        }
        .ok_or("vararg table has no proper 'n'")?;
        // An open result cannot occupy the entire Lua stack. Fixed
        // operands instead inspect only the validated prefix above.
        if wanted.is_none() && !vararg_space(self.vararg_top(live), count) {
            return Err("stack overflow".into());
        }
        Ok((1..=count)
            .map(|i| self.get(id, Value::Int(i as i64)))
            .collect())
    }

    fn one(&mut self, env: &Env, expr: &Expr) -> Result<Value> {
        // Literal and local reads cannot call guest code. Preserve fuel,
        // stack checks and temporary roots without allocating a result list.
        let simple = match expr {
            Expr::Nil => Some(Value::Nil),
            Expr::Bool(v) => Some(Value::Bool(*v)),
            Expr::Int(v) => Some(Value::Int(*v)),
            Expr::Float(v) => Some(Value::Float(*v)),
            Expr::Bytes(v) => Some(Value::Bytes(v.clone())),
            Expr::Var(name) => {
                self.tick()?;
                if self.depth >= self.expression_depth_limit() {
                    return Err("C stack overflow".into());
                }
                let value = if let Some(slot) = env.locals.get(name) {
                    env.resolve(self, name, slot).borrow().clone()
                } else {
                    // The raw probes and redirects only read the VM. Only
                    // a guest __index call needs its own depth and roots.
                    match self.lookup_identifier(env.globals(self), name)? {
                        meta::Operation::Ready(value) => value,
                        call @ meta::Operation::Call(..) => {
                            let mark = self.roots.mark();
                            let result = self.guarded(|vm| call.finish(vm));
                            self.roots.restore(mark);
                            result?
                        }
                    }
                };
                self.roots.value(&value);
                return Ok(value);
            }
            _ => None,
        };
        if let Some(value) = simple {
            self.tick()?;
            if self.depth >= self.expression_depth_limit() {
                return Err("C stack overflow".into());
            }
            self.roots.value(&value);
            return Ok(value);
        }
        if matches!(expr, Expr::Vararg) {
            self.tick()?;
            // The debugger can replace a hidden vararg while a later
            // operand is evaluated. Keep the selected object alive even
            // if the original list no longer references it.
            let value = match &env.varargs {
                Varargs::None => return Err("unexpected '...'".into()),
                Varargs::Hidden(v) => locals::with_extra(v.as_ref(), |args| at(args, 0)),
                Varargs::Named(slot) => at(
                    &self
                        .expand_varargs(slot.borrow().clone(), Some(1), env.bindings.len())
                        .map_err(|err| self.context(err, env, expr))?,
                    0,
                ),
            };
            self.roots.value(&value);
            return Ok(value);
        }
        if matches!(expr, Expr::Call(..) | Expr::Method(..)) {
            // Every result remains rooted until the enclosing expression
            // completes, even if this use selects only the first.
            return Ok(self
                .eval(env, expr)?
                .into_iter()
                .next()
                .unwrap_or(Value::Nil));
        }
        let [value] = self.eval_scoped(expr, |vm, _| vm.eval_scalar(env, expr).map(|v| [v]))?;
        self.roots.value(&value);
        Ok(value)
    }

    fn eval(&mut self, env: &Env, expr: &Expr) -> Result<Values> {
        self.eval_width(env, expr, None)
    }

    fn eval_width(&mut self, env: &Env, expr: &Expr, wanted: Option<usize>) -> Result<Values> {
        let values = self.eval_scoped(expr, |vm, caller| match expr {
            Expr::Call(..) | Expr::Method(..) => vm.eval_call(env, expr, caller),
            Expr::Vararg => match &env.varargs {
                Varargs::None => Err("unexpected '...'".into()),
                Varargs::Hidden(v) => Ok(locals::with_extra(v.as_ref(), |args| {
                    let count = args.len().min(wanted.unwrap_or(args.len()));
                    args[..count].to_vec()
                })),
                Varargs::Named(slot) => vm
                    .expand_varargs(slot.borrow().clone(), wanted, env.bindings.len())
                    .map_err(|err| vm.context(err, env, expr)),
            },
            _ => vm.eval_scalar(env, expr).map(|v| vec![v]),
        })?;
        self.roots.values(&values);
        Ok(values)
    }

    // The caller either roots the results immediately or discards them.
    // Both uses must pay the same fuel, depth and allocation charges.
    #[inline]
    fn eval_scoped<T: AsRef<[Value]>>(
        &mut self,
        expr: &Expr,
        evaluate: impl FnOnce(&mut Self, gc::Mark) -> Result<T>,
    ) -> Result<T> {
        self.tick()?;
        let mark = self.roots.mark();
        let limit = self.eval_dispatch_limit(&mark);
        let result = self.guarded_to(limit, |vm| evaluate(vm, mark));
        if let Ok(values) = &result
            && matches!(
                expr,
                Expr::Concat(_) | Expr::Binary("..", ..) | Expr::Call(..) | Expr::Method(..)
            )
            && let Some(Value::Bytes(data)) = values.as_ref().first()
        {
            self.collector.charge(data.len().saturating_add(24));
        }
        self.roots.restore(mark);
        result
    }

    fn guarded<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        self.guarded_to(64, f)
    }

    #[inline]
    fn eval_dispatch_limit(&self, here: &gc::Mark) -> usize {
        let limit = self.expression_depth_limit();
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.depth >= 64
            && limit > 64
            && !host_api::worker_has_room(std::ptr::from_ref(here).addr())
        {
            return 64;
        }
        let _ = here;
        limit
    }

    #[inline]
    fn expression_depth_limit(&self) -> usize {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if (self.sync_dispatches > 0 || self.library_dispatches > 0) && self.peer.is_some() {
            return library_worker_limit(self.library_dispatches);
        }
        64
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

    fn source_temporary(env: &Env, expr: &Expr) -> bool {
        match expr.fallthrough_operand() {
            Expr::Var(name) => env
                .locals
                .get(name)
                .is_none_or(|cell| env.captured_slot(name, cell)),
            expr => !expr.deferred_key(),
        }
    }

    // The callback arguments are copies. Its caller can still edit
    // an enclosing call's prefix or an earlier concatenation operand.
    #[cold]
    fn source_metamethod(
        &mut self,
        env: &Env,
        op: &str,
        operation: meta::Operation,
        slots: &mut [Value],
        mark: gc::Mark,
    ) -> Result<Value> {
        if let Some(frame) = self.debug_state.locals.last_mut() {
            frame.source(env);
        }
        let start = self.stage_operands(None, slots, mark);
        let result = self.finish_binary(op, operation);
        if result.is_err() {
            self.capture_operands();
        }
        self.restore_operands(start, None, slots);
        result
    }

    fn eval_scalar(&mut self, env: &Env, expr: &Expr) -> Result<Value> {
        let v = match expr {
            Expr::Nil => Value::Nil,
            Expr::Bool(x) => Value::Bool(*x),
            Expr::Int(x) => Value::Int(*x),
            Expr::Float(x) => Value::Float(*x),
            Expr::Bytes(s) => Value::Bytes(s.clone()),
            Expr::Var(name) => match env.locals.get(name.as_str()) {
                Some(cell) => env.resolve(self, name, cell).borrow().clone(),
                None => {
                    let globals = env.globals(self);
                    self.lookup_identifier(globals, name)?.finish(self)?
                }
            },
            Expr::Vararg | Expr::Call(..) | Expr::Method(..) => unreachable!("open result"),
            Expr::Paren(e) => self.one(env, e)?,
            Expr::Unary(op, e) => {
                let mark = self.roots.mark();
                let value = self.one(env, e)?;
                let operation = self
                    .prepare_unary(op, value)
                    .map_err(|err| self.context(err, env, e))?;
                if let meta::Operation::Call(_, args, _) = &operation {
                    let mut slots = Self::source_temporary(env, e).then(|| at(args, 0));
                    self.source_metamethod(env, op, operation, slots.as_mut_slice(), mark)?
                } else {
                    operation.finish(self)?
                }
            }
            Expr::Chain(first, steps) => {
                let mut value = self.one(env, first)?;
                for (op, rhs) in steps {
                    match *op {
                        "and" if !truth(&value) => continue,
                        "or" if truth(&value) => continue,
                        "and" | "or" => value = self.one(env, rhs)?,
                        _ => {
                            self.roots.value(&value);
                            let right = self.one(env, rhs)?;
                            value = self.binary_op(op, value, right)?;
                        }
                    }
                }
                value
            }
            Expr::Concat(parts) => {
                // Evaluate left to right before invoking any __concat
                // handlers, then combine the values right to left.
                let base = self.roots.mark();
                let mut values = Vec::with_capacity(parts.len());
                for part in parts {
                    let value = self.scalar_argument(env, part, None, &mut values, base)?;
                    values.push(value);
                }
                while values.len() > 1 {
                    if let Some((start, value)) =
                        self.concat_run(0, values.len(), |i| Ok(values[i].clone()))?
                    {
                        values.truncate(start);
                        values.push(value);
                    } else {
                        let right = values.pop().ok_or("empty concat")?;
                        let left = values.pop().ok_or("empty concat")?;
                        let operation = self.prepare_binary("..", left, right)?;
                        let result = if let meta::Operation::Call(_, args, _) = &operation {
                            let earlier = values.len();
                            values.extend_from_slice(args);
                            let result =
                                self.source_metamethod(env, "..", operation, &mut values, base)?;
                            values.truncate(earlier);
                            result
                        } else {
                            operation.finish(self)?
                        };
                        values.push(result);
                    }
                }
                values.pop().ok_or("empty concat")?
            }
            Expr::Binary(op, a, b, lines) => {
                if let Some((op, _)) = lines {
                    self.expression_hook(*op)?;
                }
                match *op {
                    "and" | "or" => {
                        let left = self.one(env, a)?;
                        if truth(&left) == (*op == "or") {
                            left
                        } else {
                            self.one(env, b)?
                        }
                    }
                    _ => {
                        // CONCAT first copies both operands into adjacent slots.
                        // Arithmetic and comparisons can read a local in place.
                        let base = self.roots.mark();
                        let mut left = if *op == ".."
                            || matches!(
                                b.as_ref(),
                                Expr::Nil
                                    | Expr::Bool(_)
                                    | Expr::Int(_)
                                    | Expr::Float(_)
                                    | Expr::Bytes(_)
                            ) && !self.debug_state.hook_enabled
                        {
                            Operand::Saved(self.one(env, a)?)
                        } else {
                            self.operand(env, a, false)?
                        };
                        if let Some((_, end)) = lines {
                            if *op == ".."
                                && self.debug_state.hook_enabled
                                && let Operand::Saved(value) = &mut left
                            {
                                self.operand_line(*end, Some(value), &mut [], base)?;
                            } else {
                                self.expression_hook(*end)?;
                            }
                        }
                        // CONCAT always copies its left operand. Arithmetic
                        // temporaries also precede the right-hand call.
                        let (mut left, mut right) = if matches!(left, Operand::Saved(_))
                            && Self::argument_call(b)
                            && (*op == ".."
                                || matches!(
                                    a.as_ref(),
                                    Expr::Binary(..)
                                        | Expr::Unary(..)
                                        | Expr::Call(..)
                                        | Expr::Method(..)
                                        | Expr::Index(..)
                                        | Expr::Paren(..)
                                )) {
                            let mut first = [left.read(self, env)];
                            let right = self.scalar_argument(env, b, None, &mut first, base)?;
                            let [value] = first;
                            (Operand::Saved(value), right)
                        } else {
                            (left, self.one(env, b)?)
                        };
                        if let Some((line, _)) = lines {
                            if *op == ".."
                                && self.debug_state.hook_enabled
                                && let Operand::Saved(value) = &mut left
                            {
                                self.operand_line(
                                    *line,
                                    Some(value),
                                    std::slice::from_mut(&mut right),
                                    base,
                                )?;
                            } else {
                                self.expression_hook(*line)?;
                            }
                        }
                        let left = left.read(self, env);
                        let operand = match &left {
                            Value::Int(_) => b,
                            Value::Float(x)
                                if matches!(*op, "&" | "|" | "~" | "<<" | ">>")
                                    && matches!(right, Value::Int(_) | Value::Float(_))
                                    && crate::stdlib::exact_int(*x).is_none() =>
                            {
                                a
                            }
                            Value::Float(_) => b,
                            Value::Bytes(_) if *op == ".." => b,
                            _ => a,
                        };
                        let operation = self.prepare_binary(op, left, right).map_err(|err| {
                            self.context_at(err, env, operand, lines.map(|pair| pair.0))
                        })?;
                        let mut result = if let meta::Operation::Call(_, args, _) = &operation {
                            let mut slots = Vec::with_capacity(2);
                            let reverse = matches!(*op, ">" | ">=");
                            if *op == ".." || Self::source_temporary(env, a) {
                                slots.push(at(args, usize::from(reverse)));
                            }
                            if *op == ".." || Self::source_temporary(env, b) {
                                slots.push(at(args, usize::from(!reverse)));
                            }
                            self.source_metamethod(env, op, operation, &mut slots, base)?
                        } else {
                            self.finish_binary(op, operation)?
                        };
                        if let Some((_, end)) = lines {
                            if *op == ".." && self.debug_state.hook_enabled {
                                self.operand_line(*end, Some(&mut result), &mut [], base)?;
                            } else {
                                self.roots.value(&result);
                                self.expression_hook(*end)?;
                            }
                        }
                        result
                    }
                }
            }
            Expr::Table(fields) => self.table_expression(env, fields)?,
            Expr::Index(base, key)
                if let Expr::Var(name) = base.as_ref()
                    && env.hidden_argument(name)
                    && let Varargs::Hidden(values) = &env.varargs =>
            {
                let key = Key::new(self.one(env, key)?);
                locals::extra_field(values.as_ref(), key)
            }
            Expr::Index(base, key) => {
                let mark = self.roots.mark();
                let mut table = self.operand(env, base, true)?;
                let k = match &mut table {
                    Operand::Saved(value) => {
                        self.scalar_argument(env, key, Some(value), &mut [], mark)?
                    }
                    _ => self.one(env, key)?,
                };
                let receiver = table.read(self, env);
                let operation = self
                    .lookup_op(receiver.clone(), k)
                    .map_err(|err| self.context(err, env, base))?;
                if let meta::Operation::Call(_, args, _) = &operation {
                    let upfield = matches!(base.as_ref(), Expr::Var(n) if env.locals.contains_key(n.as_str()))
                        && matches!(key.fallthrough_operand(), Expr::Bytes(s) if !env.save_field(true, s));
                    let saved = (!upfield && Self::source_temporary(env, base)).then_some(receiver);
                    let local = matches!(key.fallthrough_operand(), Expr::Var(n)
                        if env.locals.get(n).is_some_and(|cell| !env.captured_slot(n, cell)));
                    let index = (!local).then(|| at(args, 1));
                    let (first, last) = Self::field_prefix(env, expr, saved, index);
                    let mut slots: Values = first.into_iter().chain(last).collect();
                    self.source_metamethod(env, "index", operation, &mut slots, mark)?
                } else {
                    operation.finish(self)?
                }
            }
            Expr::Function(params, variadic, body, lines) => {
                let closure = Some(Rc::new(Closure {
                    identifiers: env.captured.as_ref().and_then(|c| c.identifiers.clone()),
                    lines: lines.clone(),
                    indexed_only: variadic
                        .as_deref()
                        .is_some_and(|n| crate::vararg::indexed_only(n, body)),
                    params: params.clone(),
                    variadic: variadic.clone(),
                    body: body.clone(),
                    locals: lines
                        .captures
                        .iter()
                        .map(|name| {
                            let (name, slot) = env
                                .locals
                                .get_key_value(name.as_str())
                                .ok_or("missing captured binding")?;
                            Ok((name.clone(), env.resolve(self, name, slot).clone()))
                        })
                        .collect::<Result<_>>()?,
                }));
                let id = self.guest_function(closure)?;
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if self.peer.is_some() {
                    let slots = self.functions[id]
                        .as_ref()
                        .and_then(|f| f.compile_frame().ok())
                        .map_or(0, |frame| frame.upvalues.len());
                    self.host_new_closure(id, slots)?;
                }
                Value::Function(id)
            }
        };
        Ok(v)
    }

    // Record fields store immediately, even across pending list fields.
    // A nested call sees the table, pending list registers and any computed
    // key. An inline SETI or SETFIELD key has no separate register.
    fn constructor_fields(
        &mut self,
        env: &Env,
        fields: &[(Option<Expr>, Expr)],
        mut table: Value,
        base: gc::Mark,
        open: bool,
    ) -> Result<Value> {
        let depth = self.debug_state.stack.len();
        let earlier = self
            .debug_state
            .operands
            .iter()
            .filter(|(d, _)| *d == depth)
            .count();
        let live = env.bindings.len() + earlier;
        let batch = crate::compiler::constructor_batch(254usize.saturating_sub(live));
        let mut pending = Vec::new();
        let mut stored = 0usize;
        for (i, (field, expr)) in fields.iter().enumerate() {
            let last = i + 1 == fields.len();
            if let Some(k) = field {
                let key = if Self::argument_call(k) {
                    Operand::Saved(self.scalar_argument(
                        env,
                        k,
                        Some(&mut table),
                        &mut pending,
                        base,
                    )?)
                } else {
                    self.operand(env, k, false)?
                };
                let selected = k.fallthrough_operand();
                let key = match key {
                    Operand::Saved(value)
                        if selected.immediate_key().is_none()
                            && !matches!(selected, Expr::Bytes(s) if !env.save_field(true, s)) =>
                    {
                        pending.push(value);
                        None
                    }
                    other => Some(other),
                };
                let value =
                    self.scalar_argument(env, expr, Some(&mut table), &mut pending, base)?;
                let index = match key {
                    Some(key) => key.read(self, env),
                    None => pending.pop().ok_or("missing constructor key")?,
                };
                let index = Key::writable(index).map_err(|err| self.context(err.into(), env, k))?;
                self.checked_set(table_id(table.clone())?, index, value)?;
            } else if last && open {
                let values = if matches!(expr, Expr::Vararg) {
                    self.eval(env, expr)?
                } else {
                    self.nested_argument(env, expr, Some(&mut table), &mut pending, base)?
                };
                pending.extend(values);
            } else {
                let value =
                    self.scalar_argument(env, expr, Some(&mut table), &mut pending, base)?;
                pending.push(value);
            }
            if !pending.is_empty() && (last || pending.len() == batch) {
                let id = table_id(table.clone())?;
                self.reserve_list(id, stored + pending.len())?;
                for value in pending.drain(..) {
                    stored += 1;
                    self.checked_set(id, Key::Int(stored as i64), value)?;
                }
                self.roots.restore(base);
                self.roots.value(&table);
            }
        }
        Ok(table)
    }

    // List fields contribute one value each, except a final unparenthesized
    // call or vararg. Keep growth approval after evaluation and before stores.
    fn table_expression(&mut self, env: &Env, fields: &[(Option<Expr>, Expr)]) -> Result<Value> {
        let base = self.roots.mark();
        let id = self.guest_table()?;
        self.roots.value(&Value::Table(id));
        let open = matches!(
            fields.last(),
            Some((None, Expr::Call(..) | Expr::Method(..) | Expr::Vararg))
        );
        if !fields.is_empty() {
            let array = fields.iter().filter(|(key, _)| key.is_none()).count();
            let hash = fields.len() - array;
            let array = array - usize::from(open);
            self.test_alloc(array * size_of::<Value>())?;
            self.test_alloc(hash * size_of::<(Key, Value)>())?;
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if self.peer.is_some() {
                self.host_new_table(id, array, hash)?;
            }
            self.tables[id].reserve(array, hash)?;
            if (hash != 0 && (array != 0 || open)) || Self::constructor_call(fields) {
                return self.constructor_fields(env, fields, Value::Table(id), base, open);
            }
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if fields.is_empty() && self.peer.is_some() {
            self.host_new_table(id, 0, 0)?;
        }
        let mut seq = 1;
        for (i, (key, e)) in fields.iter().enumerate() {
            if let Some(k) = key {
                let key = self.operand(env, k, false)?;
                let v = self.one(env, e)?;
                let k = Key::writable(key.read(self, env))
                    .map_err(|err| self.context(err.into(), env, k))?;
                self.checked_set(id, k, v)?;
            } else if open && i + 1 == fields.len() {
                let values = self.eval(env, e)?;
                if !values.is_empty() {
                    self.reserve_list(id, seq as usize - 1 + values.len())?;
                }
                for value in values {
                    self.checked_set(id, Key::Int(seq), value)?;
                    seq += 1;
                }
            } else {
                let value = self.one(env, e)?;
                if i + 1 == fields.len() {
                    self.reserve_list(id, seq as usize)?;
                }
                self.checked_set(id, Key::Int(seq), value)?;
                seq += 1;
            }
        }
        Ok(Value::Table(id))
    }

    // eval_scoped restores the temporary roots before eval roots the
    // returned values. Between those steps only byte debt is updated;
    // neither guest code nor a collection checkpoint can run.
    fn eval_call(&mut self, env: &Env, expr: &Expr, caller: gc::Mark) -> Result<Values> {
        if let Expr::Call(target, args, line) = expr
            && !self.debug_state.hook_enabled
            && self.budget.is_none()
            && self.depth < 16
            && env.rebound(self).is_none()
            && let Some(values) = self.simple_string_call(env, target, args)
        {
            self.debug_state.source_line(*line);
            return Ok(values);
        }
        if let Expr::Call(target, args, line) = expr
            && let [index, Expr::Vararg] = args.as_slice()
            && !Self::argument_call(index)
            && let Varargs::Hidden(extra) = &env.varargs
        {
            // Evaluate both expressions once, before borrowing the
            // varargs. Either expression may change the debug hooks.
            let f = self.one(env, target)?;
            let index = self.one(env, index)?;
            if matches!(f, Value::Native("select"))
                && let Some(values) =
                    locals::with_extra(extra.as_ref(), |v| self.select_tail(&index, v.len(), v))
            {
                self.tick()?; // the vararg expression
                if let Some(l) = self.debug_state.locals.last_mut() {
                    l.source(env)
                }
                self.debug_state.source_line(*line);
                return Ok(values);
            }
            let mut argv = vec![index];
            argv.extend(self.eval(env, &Expr::Vararg)?);
            if let Some(l) = self.debug_state.locals.last_mut() {
                l.source(env)
            }
            self.debug_state.source_line(*line);
            self.check_callable(&f)
                .map_err(|err| self.context_at(err, env, target, Some(*line)))?;
            return self.invoke_evaluated(f, argv, call_symbol(env, expr), caller);
        }
        let (f, args) = self.prepare_call(env, expr)?;
        self.invoke_evaluated(f, args, call_symbol(env, expr), caller)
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
        let result = self.guarded_to(limit, |vm| vm.debug_call(f, args, name, false, caller));
        self.check_exit()?;
        result
    }

    // Evaluate the receiver and arguments in the caller's lexical scope
    // before discarding the frame. Only the last argument expands results.
    fn prepare_call(&mut self, env: &Env, expr: &Expr) -> Result<(Value, Values)> {
        match expr {
            Expr::Call(f, args, line) => {
                let mark = self.roots.mark();
                let mut target = self.one(env, f)?;
                let mut argv = self.argument_list(env, args, None, Some(&mut target), mark)?;
                if self.debug_state.hook_enabled {
                    self.operand_line(*line, Some(&mut target), &mut argv, mark)?;
                }
                let call = (target, argv);
                if let Some(l) = self.debug_state.locals.last_mut() {
                    l.source(env);
                }
                self.debug_state.source_line(*line);
                self.check_callable(&call.0)
                    .map_err(|err| self.context_at(err, env, f, Some(*line)))?;
                Ok(call)
            }
            Expr::Method(base, name, args, line) => {
                let mark = self.roots.mark();
                let recv = self.one(env, base)?;
                let mut f = self
                    .lookup_identifier(recv.clone(), name)
                    .map_err(|err| self.context(err, env, base))?
                    .finish(self)?;
                self.roots.value(&f);
                let mut argv = self.argument_list(env, args, Some(recv), Some(&mut f), mark)?;
                if self.debug_state.hook_enabled {
                    self.operand_line(*line, Some(&mut f), &mut argv, mark)?;
                }
                if let Some(l) = self.debug_state.locals.last_mut() {
                    l.source(env);
                }
                self.debug_state.source_line(*line);
                self.check_callable(&f)
                    .map_err(|err| self.context_at(err, env, expr, Some(*line)))?;
                Ok((f, argv))
            }
            _ => Err("call expression expected".into()),
        }
    }

    fn call(&mut self, f: Value, args: Values) -> Result<Values> {
        self.call_named(f, args, None)
    }

    fn native_subcall(&mut self, target: Value, args: Values) -> Result<Values> {
        let values = self.native_subcall_transfer(target, args, false)?;
        self.roots.values(&values);
        Ok(values)
    }

    #[cfg(not(feature = "c-host"))]
    fn native_subcall_transfer(
        &mut self,
        target: Value,
        args: Values,
        transfer: bool,
    ) -> Result<Values> {
        self.invoke_named_with_transfer(target, args, None, transfer)
    }

    #[cfg(feature = "c-host")]
    fn native_subcall_transfer(
        &mut self,
        target: Value,
        args: Values,
        transfer: bool,
    ) -> Result<Values> {
        // Both require and the ordering primitives call guest code without
        // a protection boundary. Only a directly failing C callback can
        // expose its stack above the original unprotected native.
        let outer = if let Value::Function(id) = &target
            && matches!(self.callbacks.get(id), Some(Callback::Peer(h)) if *h > 0)
            && let Some(base) = self.debug_state.require_base
            && self.debug_state.stack.len().checked_sub(1) == Some(base)
            && self.debug_state.retry_depth == Some(self.native_depth)
            && self.debug_state.failed.as_ref().is_some_and(Vec::is_empty)
            && let Some(failure) = &mut self.threads.peer_failure
            && failure.id == self.threads.current
            && failure.deferred.is_empty()
        {
            Some(std::mem::replace(
                &mut failure.unprotected,
                self.debug_state.stack.len(),
            ))
        } else {
            None
        };
        let result = self.invoke_named_with_transfer(target, args, None, transfer);
        if let Some(depth) = outer
            && let Some(failure) = &mut self.threads.peer_failure
        {
            failure.unprotected = depth;
            if result.is_err()
                && !failure.failed_calls.is_empty()
                && !failure.deferred.is_empty()
                && let Some(trace) = &mut self.debug_state.failed
            {
                // resume_target restores those C frames from failed_calls.
                // Keep only the caller itself in the handler's capture.
                if self.debug_state.require_bridge.is_none() {
                    trace.clear();
                }
                failure.require_peer = true;
            }
        }
        result
    }

    // A C library function enters its callback through lua_call.
    fn with_native_call<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if native_call_full(self.native_depth, self.sync_dispatches) {
            return Err("C stack overflow".into());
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
        if native_call_full(self.native_depth, self.sync_dispatches) {
            return Err("C stack overflow".into());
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
        if native_call_full(self.native_depth, self.sync_dispatches) {
            let site = self.error_location(0);
            return Err(self.operand_error(site, "C stack overflow".into(), None));
        }
        self.sync_dispatches += 1;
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
            vm.debug_call(f, args, name, retain_failure, retained)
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
        let lua_closure = |id: &usize| {
            self.byte_functions.contains_key(id)
                || self.functions.get(*id).is_some_and(Option::is_some)
        };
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
    fn tail_keeps_caller(&self, target: &Value) -> bool {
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
            if std::mem::take(&mut tail)
                && (self.byte_functions.contains_key(&id)
                    || self.functions.get(id).is_some_and(Option::is_some))
            {
                self.debug_state.pop();
                self.debug_state.push(f.clone());
                if let Some(locals) = self.debug_state.locals.last_mut() {
                    locals.redirects = redirects;
                    locals.tail_call = true;
                }
                self.transfer_hook("tail call", &mut args)?;
            }
            if let Some(thread) = self.threads.wrapper(id) {
                self.transfer_resume(thread, caller);
                return self.resume_wrapped(thread, args);
            }
            if self.depth >= 20
                && (self.byte_functions.contains_key(&id)
                    || self.functions.get(id).is_some_and(Option::is_some))
                && let Some(outer) = enter_library_heap(
                    &mut self.library_heap_active,
                    self.library_dispatches,
                    self.protected_library_depth,
                )
            {
                let result = self.run_deep_call(f, args);
                return leave_library_heap(&mut self.library_heap_active, outer, result);
            }
            // Count hooks also charge the handler's own VM instructions.
            // A source statement can stand for several such instructions.
            let mut executable = self.byte_functions.get(&id).cloned();
            if executable.is_none()
                && self.debug_state.counting_callback()
                && let Some(Some(closure)) = self.functions.get(id)
            {
                executable = Some(Rc::new(closure.compile_frame()?));
            }
            // A resumed require can expose the loader's registers even
            // when the source closure did not start as bytecode. Select
            // the representation before entry so effects occur only once.
            #[cfg(feature = "c-host")]
            if executable.is_none()
                && (self.direct_loader_frame() || self.bridge_entry())
                && let Some(Some(closure)) = self.functions.get(id)
            {
                executable = closure.compile_frame().ok().map(Rc::new);
            }
            if let Some(proto) = executable {
                // Frame construction binds the arguments before its first
                // checkpoint. A tail retry must also start at this prefix.
                mark = caller;
                self.roots.restore(mark);
                let stripped =
                    proto.proto.source.is_none() && proto.proto.debug.line_deltas.is_empty();
                match self.run_proto(proto, args, Some(id)).map_err(|err| {
                    if stripped && err.starts_with("attempt to ") && self.pending_error.is_none() {
                        format!("?:?: {err}")
                    } else {
                        err
                    }
                })? {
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
            let closure = self.functions[id].clone().ok_or("invalid closure")?;
            if self.budget.is_none()
                && !self.debug_state.hook_enabled
                && !self.collector.due()
                && let Some(value) = integer_body::leaf(&closure, &args)
            {
                return Ok(vec![value]);
            }
            let mut env = Env {
                statement: 0,
                closing: false,
                bindings: self.debug_state.initial_bindings(closure.params.len()),
                captured: Some(closure.clone()),
                owner: Some(id),
                locals: closure.locals.clone(),
                varargs: Varargs::None,
            };
            let extra = bytevm::bind_arguments(
                args,
                closure.params.len(),
                closure.variadic.is_some(),
                |i, v| env.bind(&closure.params[i], v),
            );
            if let Some(name) = &closure.variadic {
                if name.is_empty() || closure.indexed_only {
                    let label = if name.is_empty() {
                        "(vararg table)"
                    } else {
                        name
                    };
                    if closure.lines.first != 0 {
                        Rc::make_mut(&mut env.bindings)
                            .push((Rc::from(label), Rc::new(RefCell::new(Value::Nil))));
                    }
                    env.varargs = Varargs::Hidden(locals::shared_extra(extra));
                } else {
                    let value = match self.debug_state.take_hook_vararg() {
                        Some(value) => value,
                        None => at(&self.table_lib("table.pack", extra)?, 0),
                    };
                    // Expansion follows this parameter cell even after a
                    // debugger write or a same-name lexical shadow.
                    env.bind(name, value);
                    let slot = env.locals.get(name).ok_or("missing vararg binding")?;
                    env.varargs = Varargs::Named(slot.clone());
                }
            }
            // The body traces the live parameter cells and hidden list.
            // Retaining the expression's original copies as well would
            // keep replaced parameters alive through a guest collection.
            mark = caller;
            self.roots.restore(mark);
            match self.block_from(&mut env, &closure.body, 0)? {
                Flow::Continue => {
                    self.implicit_return_hook(&env, closure.lines.return_line)?;
                    return Ok(Vec::new());
                }
                Flow::Break => return Err("break outside loop".into()),
                Flow::Goto(label) => return Err(format!("no visible label '{label}'")),
                Flow::Return(values) => return Ok(values),
                Flow::Returning(view) => return Ok(view.values()),
                Flow::TailCall(target, values) if self.tail_keeps_caller(&target) => {
                    return self.source_native_tail(target, values);
                }
                Flow::TailCall(target, values) => {
                    // Re-enter dispatch without growing the Rust call stack.
                    // Captured bindings outlive this frame through their slots.
                    redirects = 0;
                    tail = true;
                    f = target;
                    args = values;
                }
            }
        }
    }

    // A native tail call keeps the suspended Lua frame. prepare_call
    // published its lexical bindings, including nested scopes and hidden
    // varargs, before statements released their temporary roots.
    fn source_native_tail(&mut self, target: Value, args: Values) -> Result<Values> {
        let mark = self.roots.mark();
        if let Some(locals) = self.debug_state.locals.last() {
            locals.root_for_hook(&mut self.roots);
        }
        let outcome = self.invoke_transferred(target, args);
        self.roots.restore(mark);
        let values = outcome?;
        self.roots.values(&values);
        Ok(values)
    }

    fn execute(&mut self, env: &mut Env, block: &Block) -> Result<Values> {
        match self.block_from(env, block, 0)? {
            Flow::Continue => {
                if self.debug_state.hook_enabled
                    && let Some(chunk) = &env.captured
                {
                    self.implicit_return_hook(env, chunk.lines.return_line)?;
                }
                Ok(vec![])
            }
            Flow::Return(values) => Ok(values),
            Flow::Returning(view) => Ok(view.values()),
            Flow::TailCall(target, args) if self.tail_keeps_caller(&target) => {
                self.source_native_tail(target, args)
            }
            Flow::TailCall(target, args) => self.call(target, args),
            Flow::Break => Err("break outside loop".into()),
            Flow::Goto(label) => Err(format!("no visible label '{label}'")),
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

    fn close_scope(&mut self, closers: Values, outcome: Result<Flow>) -> Result<Flow> {
        self.finish_targets(closers, outcome)
    }

    // A loader may call another loader before returning to require.
    // The native call stack disappears now, but the failed coroutine
    // still owns each closeable cell until reset. Preserve cell identity
    // for debug.setlocal and append in actual close order.
    #[cfg(all(feature = "c-host", target_os = "linux"))]
    fn retain_loader_closers(&mut self, slots: &mut Vec<Slot>) {
        if !slots.is_empty()
            && self.debug_state.require_base.is_some()
            && self.debug_state.retry_depth == Some(self.native_depth)
            && self.debug_state.failed.is_some()
            && (self.pending_error.is_none()
                || self.debug_state.sole_base_throw()
                || self.debug_state.nested_base_throw()
                || self
                    .threads
                    .peer_failure
                    .as_ref()
                    .is_some_and(|f| f.require_peer))
            && !self.threads.closing_self()
            && self.threads.peer_failure.as_ref().is_some_and(|failure| {
                failure.id == self.threads.current
                    && (failure.deferred.is_empty() || failure.require_peer)
            })
        {
            self.debug_state
                .require_closers
                .extend(slots.drain(..).rev());
        }
    }

    fn close_targets(&mut self, mut closers: Vec<Slot>, outcome: Result<Flow>) -> Result<Flow> {
        if !closers.is_empty()
            && let Ok(Flow::Returning(view)) = &outcome
        {
            view.publish(self, &mut closers);
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if outcome.is_err() {
            self.retain_loader_closers(&mut closers);
        }
        self.finish_targets(closers, outcome)
    }

    fn finish_targets<C: CloseTarget>(
        &mut self,
        closers: Vec<C>,
        mut outcome: Result<Flow>,
    ) -> Result<Flow> {
        if closers.is_empty() {
            return outcome;
        }
        C::root_all(&mut self.roots, &closers);
        // A call in a return expression must finish before any surrounding
        // variables are closed. Preserve all results while unwinding.
        if let Ok(Flow::TailCall(f, args)) = outcome {
            outcome = self.call(f, args).map(Flow::Return);
        }
        if let Ok(Flow::Return(values)) = &outcome {
            self.roots.values(values);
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
        let dispatches = error.map(|_| std::mem::take(&mut self.sync_dispatches));
        let result = self.call_named(method, args, name);
        if let Some(saved) = dispatches {
            self.sync_dispatches = saved;
        }
        if let Some(frames) = suspended {
            self.debug_state.restore_failed(frames);
        }
        result
    }

    fn unwind<T, C: CloseTarget>(&mut self, closers: Vec<C>, mut outcome: Result<T>) -> Result<T> {
        #[cfg(feature = "c-host")]
        if !closers.is_empty()
            && self.threads.closing_self()
            && let Some(failure) = &mut self.threads.peer_failure
            && failure.id == self.threads.current
        {
            // A Lua frame nested inside a C call can leave the native
            // stack before reset reaches the outer callback. Preserve its
            // close order alongside the deferred C frames.
            let slots =
                test_stack::ApiStack::new(&[], closers.into_iter().map(C::current).collect())?;
            let closing = (1..=slots.values.len()).collect();
            failure
                .deferred
                .push(test_api::ApiContinuation::peer(slots, closing, None));
            return outcome;
        }
        let mark = self.roots.mark();
        C::root_all(&mut self.roots, &closers);
        let mut shutdown = None;
        let mut clean_exit = false;
        let mut remaining = closers.into_iter();
        let mut detached = false;
        while let Some(target) = remaining.next_back() {
            // Closing the state unwinds the main thread as a normal return.
            // Suspend the exit guard only while running the cleanup methods.
            if let Some(request) = self.exit_request {
                if !request.close || self.threads.current != 0 {
                    break;
                }
                shutdown = self.exit_request.take();
                clean_exit = self.pending_error.is_none();
            }
            let transformed = shutdown.is_none()
                && outcome
                    .as_ref()
                    .is_err_and(|message| self.prepare_close_error(message));
            // xpcall can still edit the failing frame. After that handler
            // returns, separate the remaining stack slots from upvalues
            // before the first error closer can change any captures.
            if !detached && outcome.is_err() {
                self.roots
                    .detach_parked(self.threads.current, self.native_depth);
                C::detach(remaining.as_mut_slice());
                C::root_all(&mut self.roots, remaining.as_slice());
                detached = true;
            }
            // A close method may itself run pcall. Keep the original error
            // out of the VM's pending slot until this invocation finishes.
            let pending = self.pending_error.take();
            let value = target.current();
            let result = self.call_closer(
                value,
                clean_exit,
                outcome.as_ref().err().map(String::as_str),
                pending.as_ref(),
            );
            match result {
                Ok(_) => {
                    self.pending_error = pending;
                    record_close_success(&mut self.close_handler, transformed);
                }
                Err(msg) => {
                    if outcome.is_ok() && shutdown.is_none() {
                        self.failed_normal_close(&msg);
                    }
                    // The exit guard replaces the Rust error string at
                    // call boundaries. Preserve an implicit error object
                    // just as we preserve an explicit one from error().
                    if shutdown.is_some()
                        && self.exit_request.is_none()
                        && self.pending_error.is_none()
                    {
                        self.pending_error = Some(bytes(&msg));
                    }
                    clean_exit = false;
                    outcome = Err(msg);
                }
            }
        }
        self.exit_request = self.exit_request.or(shutdown);
        self.roots.restore(mark);
        outcome
    }

    fn block(&mut self, env: &mut Env, block: &Block) -> Result<Flow> {
        let base = env.bindings.len();
        self.block_from(env, block, base)
    }

    fn block_from(&mut self, env: &mut Env, block: &Block, base: usize) -> Result<Flow> {
        let mut closers = Vec::new();
        let result = self.statements(env, block, &mut closers);
        self.leave_block(env, base, closers, result)
    }

    #[inline]
    fn leave_block(
        &mut self,
        env: &mut Env,
        base: usize,
        closers: Vec<Slot>,
        result: Result<Flow>,
    ) -> Result<Flow> {
        if closers.is_empty() {
            return result;
        }
        self.close_block(env, base, closers, result)
    }

    // The returning view can own a full lexical frame. Reserve it
    // only when this block actually has a close operation.
    #[inline(never)]
    fn close_block(
        &mut self,
        env: &mut Env,
        base: usize,
        mut closers: Vec<Slot>,
        result: Result<Flow>,
    ) -> Result<Flow> {
        if matches!(result, Ok(Flow::Continue | Flow::Break | Flow::Goto(_))) {
            locals::detach_scope(env, base, &mut closers);
        }
        let returning = match &result {
            Ok(Flow::Returning(view)) => Some(view.frame(env)),
            _ => None,
        };
        let env = returning.as_ref().unwrap_or(env);
        let owner = env.active_owner(self);
        self.roots.env(env, owner);
        if let Some(locals) = self.debug_state.locals.last_mut() {
            locals.source(env);
        }
        self.close_targets(closers, result)
    }

    fn for_in(
        &mut self,
        env: &Env,
        stmt: &Stmt,
        names: &[String],
        iter: &[Value],
        body: &Block,
        close_slot: Option<&Slot>,
    ) -> Result<Flow> {
        // TFORCALL uses the iterator expression site even when hooks are off.
        // Resolve it once, then restore it after each pass through the body.
        let iterator_line = debug::current_statement_line(env);
        let mut control = at(iter, 2);
        let mark = self.roots.mark();
        loop {
            self.roots.restore(mark);
            self.tick()?;
            if let Some(line) = iterator_line {
                self.debug_state.source_line(line);
            }
            let vals = self.call_named(
                at(iter, 0),
                vec![at(iter, 1), control],
                Some(("for iterator", "for iterator")),
            )?;
            control = at(&vals, 0);
            if control == Value::Nil {
                return Ok(Flow::Continue);
            }
            let mut scope = env.clone();
            scope.closing |= close_slot.is_some();
            for i in [0, 1, 3] {
                let cell = match (i, close_slot) {
                    (3, Some(slot)) => slot.clone(),
                    _ => Rc::new(RefCell::new(at(iter, i))),
                };
                Rc::make_mut(&mut scope.bindings).push((Rc::from("(for state)"), cell));
            }
            for (i, name) in names.iter().enumerate() {
                scope.bind(name, at(&vals, i));
            }
            match self.block(&mut scope, body)? {
                Flow::Continue => self.statement_hook(env, stmt, true)?,
                Flow::Break => return Ok(Flow::Continue),
                flow => return Ok(flow),
            }
        }
    }

    fn statements(
        &mut self,
        env: &mut Env,
        block: &Block,
        closers: &mut Vec<Slot>,
    ) -> Result<Flow> {
        let mark = self.roots.mark();
        let result = self.statement_loop(env, block, closers);
        self.roots.restore(mark);
        result
    }

    fn statement_loop(
        &mut self,
        env: &mut Env,
        block: &Block,
        closers: &mut Vec<Slot>,
    ) -> Result<Flow> {
        // Save slot identities, not the values in the slots. A backward jump
        // forgets locals declared after the label but retains earlier writes.
        let mut bindings = Vec::new();
        let mut seen_label = false;
        let inherited_close = env.closing;
        let mut pc = 0;
        let mark = self.roots.mark();
        while let Some(stmt) = block.get(pc) {
            self.roots.restore(mark);
            let owner = env.active_owner(self);
            self.roots.env(env, owner);
            Slot::root_all(&mut self.roots, closers);
            self.tick()?;
            match stmt {
                Stmt::Label(_) => seen_label = true,
                _ if seen_label => {
                    let names = match stmt {
                        Stmt::Local(names, _) | Stmt::CloseLocal(names, _, _) => names.as_slice(),
                        Stmt::LocalFunction(name, _) => std::slice::from_ref(name),
                        _ => &[],
                    };
                    for name in names {
                        let old = env.locals.get(name.as_str()).cloned();
                        bindings.push((pc, closers.len(), name, old));
                    }
                }
                _ => {}
            }
            // The owner's current captures and all lexical bindings are
            // already traced. A saved capture may point at a detached cell.
            if owner.is_none() {
                for (_, _, _, previous) in &bindings {
                    if let Some(slot) = previous {
                        self.roots.slot(slot);
                    }
                }
            }
            self.gc_checkpoint();
            if self.debug_state.hook_enabled
                && !matches!(stmt, Stmt::Label(_) | Stmt::Do(_) | Stmt::Repeat(..))
            {
                self.statement_hook(env, stmt, false)?;
            }
            env.statement = std::ptr::from_ref(stmt).addr();
            let flow = if closers.is_empty() {
                // A standalone call needs none of the declaration,
                // assignment or return temporaries of a full statement.
                if let Stmt::Call(expr) = stmt {
                    self.discard_call(env, expr)?
                } else {
                    self.statement(env, stmt, closers)?
                }
            } else {
                self.roots
                    .park(closers, self.threads.current, self.native_depth);
                let result = self.statement(env, stmt, closers);
                self.roots.unpark(closers, result.is_err());
                result?
            };
            match flow {
                Flow::Continue => pc += 1,
                Flow::Goto(label) => {
                    let Some(target) = block
                        .iter()
                        .position(|s| matches!(s, Stmt::Label(name) if name == &label))
                    else {
                        return Ok(Flow::Goto(label));
                    };
                    if target < pc {
                        let index = bindings.partition_point(|entry| entry.0 < target);
                        if let Some(&(_, depth, _, _)) = bindings.get(index) {
                            if depth < closers.len() {
                                let base = env
                                    .bindings
                                    .len()
                                    .checked_sub(bindings.len() - index)
                                    .ok_or("invalid goto binding depth")?;
                                self.leave_block(
                                    env,
                                    base,
                                    closers.split_off(depth),
                                    Ok(Flow::Continue),
                                )?;
                            }
                            for (_, _, name, old) in bindings.drain(index..).rev() {
                                Rc::make_mut(&mut env.bindings).pop();
                                if let Some(slot) = old {
                                    env.locals.insert(Rc::from(name.as_str()), slot);
                                } else {
                                    env.locals.remove(name.as_str());
                                }
                            }
                            env.closing = inherited_close || !closers.is_empty();
                        }
                    }
                    pc = target;
                }
                flow => return Ok(flow),
            }
        }
        Ok(Flow::Continue)
    }

    // Keep identical evaluation charges and hooks on both sides of
    // the close-slot parking boundary, without rooting discarded results.
    fn discard_call(&mut self, env: &Env, expr: &Expr) -> Result<Flow> {
        self.eval_scoped(expr, |vm, caller| vm.eval_call(env, expr, caller))?;
        Ok(Flow::Continue)
    }

    fn statement(&mut self, env: &mut Env, stmt: &Stmt, closers: &mut Vec<Slot>) -> Result<Flow> {
        match stmt {
            Stmt::Label(_) => {}
            Stmt::Goto(label) => return Ok(Flow::Goto(label.clone())),
            Stmt::Break => return Ok(Flow::Break),
            Stmt::Return(exprs) => {
                if env.closing {
                    let values = self.list(env, exprs)?;
                    if let Some(locals) = self.debug_state.locals.last_mut() {
                        locals.source(env);
                    }
                    return Ok(Flow::Returning(Box::new(locals::Returning::new(
                        env, exprs, values,
                    ))));
                }
                if let [call @ (Expr::Call(..) | Expr::Method(..))] = exprs.as_slice() {
                    self.tick()?;
                    let (target, args) = self.prepare_call(env, call)?;
                    if (!matches!(target, Value::Function(_)) || self.tail_keeps_caller(&target))
                        && let Some((label, kind)) = call_symbol(env, call)
                    {
                        self.debug_state.native_tail_site(&target, label, kind);
                    }
                    return Ok(Flow::TailCall(target, args));
                }
                return Ok(Flow::Return(self.list(env, exprs)?));
            }
            Stmt::Call(expr) => return self.discard_call(env, expr),
            Stmt::Global(names, exprs) => {
                let start = self.debug_state.operands.len();
                let result = self.declare_globals(env, names, exprs);
                if result.is_err() {
                    self.capture_operands();
                }
                self.debug_state.operands.truncate(start);
                result?;
            }
            Stmt::Local(names, exprs) | Stmt::CloseLocal(names, exprs, _) => {
                let values = self.fixed_list(env, exprs, names.len())?;
                let closing = if let Stmt::CloseLocal(_, _, index) = stmt {
                    let name = names.get(*index).ok_or("invalid close variable index")?;
                    self.needs_close(name, &at(&values, *index))?
                        .then_some(*index)
                } else {
                    None
                };
                for (i, name) in names.iter().enumerate() {
                    env.bind(name, at(&values, i));
                    if closing == Some(i) {
                        env.closing = true;
                        closers.push(env.locals[name.as_str()].clone());
                    }
                }
            }
            Stmt::LocalFunction(name, expr) => {
                env.bind(name, Value::Nil);
                let value = self.one(env, expr)?;
                env.locals[name.as_str()].replace(value);
            }
            Stmt::Assign(targets, exprs) => self.assignment(env, targets, exprs)?,
            Stmt::Do(_)
            | Stmt::If(..)
            | Stmt::While(..)
            | Stmt::Repeat(..)
            | Stmt::For(..)
            | Stmt::ForIn(..) => return self.nested_statement(env, stmt),
        }
        Ok(Flow::Continue)
    }

    // Nested blocks own their lexical scope. Keep loop state, close
    // targets and cloned bindings out of the straight-line dispatch frame.
    #[inline(never)]
    fn nested_statement(&mut self, env: &Env, stmt: &Stmt) -> Result<Flow> {
        match stmt {
            Stmt::Do(body) => return self.block(&mut env.clone(), body),
            Stmt::If(branches, fallback) => {
                let mut selected = fallback;
                for (condition, body) in branches {
                    if truth(&self.one(env, condition)?) {
                        selected = body;
                        break;
                    }
                }
                return self.block(&mut env.clone(), selected);
            }
            Stmt::While(condition, body) => {
                let mark = self.roots.mark();
                while truth(&self.one(env, condition)?) {
                    self.roots.restore(mark);
                    match self.block(&mut env.clone(), body)? {
                        Flow::Continue => self.statement_hook(env, stmt, true)?,
                        Flow::Break => break,
                        flow => return Ok(flow),
                    }
                }
            }
            Stmt::Repeat(body, condition) => loop {
                let mark = self.roots.mark();
                let mut scope = env.clone();
                // The condition belongs to the iteration's lexical scope.
                let mut pending = Vec::new();
                let result = self
                    .statements(&mut scope, body, &mut pending)
                    .and_then(|flow| {
                        let owner = scope.active_owner(self);
                        self.roots.env(&scope, owner);
                        Slot::root_all(&mut self.roots, &pending);
                        if matches!(flow, Flow::Continue) {
                            self.statement_hook(env, stmt, false)?;
                        }
                        if matches!(flow, Flow::Continue) && truth(&self.one(&scope, condition)?) {
                            Ok(Flow::Break)
                        } else {
                            Ok(flow)
                        }
                    });
                let flow = self.leave_block(&mut scope, env.bindings.len(), pending, result)?;
                self.roots.restore(mark);
                match flow {
                    Flow::Continue => {}
                    Flow::Break => break,
                    flow => return Ok(flow),
                }
            },
            Stmt::For(name, init, limit, step, body) => {
                let control = crate::numeric_loop::Control::prepare(
                    self.one(env, init)?,
                    self.one(env, limit)?,
                    self.one(env, step)?,
                )
                .map_err(|err| {
                    let prefix =
                        debug::statement_location(env, None).or_else(|| self.error_location(0));
                    self.for_error(prefix, err)
                })?;
                self.count_hook()?;
                self.count_hook()?;
                let Some(mut control) = control else {
                    return Ok(Flow::Continue);
                };
                if self.budget.is_none()
                    && !self.debug_state.hook_enabled
                    && !self.collector.due()
                    && self.depth < 16
                    && !self.test_limits_active()
                    && env.rebound(self).is_none()
                    && integer_body::execute(self, env, name, body, &mut control)?
                {
                    return Ok(Flow::Continue);
                }
                let mut scope = env.clone();
                let base = env.bindings.len();
                for _ in 0..2 {
                    Rc::make_mut(&mut scope.bindings)
                        .push((Rc::from("(for state)"), Rc::new(RefCell::new(Value::Nil))));
                }
                scope.bind(name, Value::Nil);
                let transform = string_call::Transform::parse(name, body);
                let mark = self.roots.mark();
                loop {
                    self.roots.restore(mark);
                    if let Some(transform) = &transform
                        && env.rebound(self).is_none()
                        && transform.run(self, env, &mut control)?
                    {
                        break;
                    }
                    self.tick()?;
                    scope.bindings[base].1.replace(control.counter.clone());
                    scope.bindings[base + 1].1.replace(control.step.clone());
                    scope.bindings[base + 2].1.replace(control.index.clone());
                    match self.block(&mut scope, body)? {
                        Flow::Continue => {}
                        Flow::Break => break,
                        flow => return Ok(flow),
                    }
                    self.roots.restore(mark);
                    control = crate::numeric_loop::Control::from_slots([
                        scope.bindings[base].1.borrow().clone(),
                        scope.bindings[base + 1].1.borrow().clone(),
                        scope.bindings[base + 2].1.borrow().clone(),
                    ]);
                    let active = control.advance()?;
                    self.statement_hook(env, stmt, active)?;
                    if !active {
                        break;
                    }
                    // The index has two owners in the common case (lookup
                    // map and debug slot). Keep escaped captures distinct.
                    if scope.bindings.len() != base + 3
                        || Rc::strong_count(&scope.bindings[base + 2].1) > 2
                    {
                        let mut fresh = env.clone();
                        Rc::make_mut(&mut fresh.bindings)
                            .extend_from_slice(&scope.bindings[base..base + 2]);
                        fresh.bind(name, Value::Nil);
                        scope = fresh;
                    }
                }
            }
            Stmt::ForIn(names, exprs, body) => {
                let iter = self.fixed_list(env, exprs, 4)?;
                self.check_callable(&at(&iter, 0))
                    .map_err(|err| self.context(err, env, &Expr::Nil))?;
                let mut pending = Vec::new();
                let close = at(&iter, 3);
                if self.needs_close("(for state)", &close)? {
                    let slot = Rc::new(RefCell::new(close));
                    self.roots.slot(&slot);
                    pending.push(slot);
                }
                let result = self.for_in(env, stmt, names, &iter, body, pending.first());
                return self.close_targets(pending, result);
            }
            _ => unreachable!("nested statement"),
        }
        Ok(Flow::Continue)
    }

    fn raise_base_error(&mut self, mut value: Value, level: i32) -> Result<Values> {
        #[cfg(feature = "c-host")]
        if self.debug_state.require_base.is_some()
            && self.debug_state.retry_depth == Some(self.native_depth)
            && self.debug_state.failed.is_some()
        {
            self.debug_state.require_prefix =
                (level > 0 && matches!(value, Value::Bytes(_))).then(|| value.clone());
        }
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
            let result = self.parse_input(args, mode, allow_fixed, slots, None);
            self.roots.restore(mark);
            let result = result?;
            if let [Value::Function(id)] = result.as_slice() {
                // A text chunk has one _ENV upvalue. A dumped function
                // can have any number, including none.
                let slots = self.byte_functions.get(id).map_or(1, |f| f.upvalues.len());
                if let Err(error) = self
                    .host_new_closure(*id, slots)
                    .and_then(|()| self.host_loaded_literals(*id))
                {
                    return self.reader_error(error, saved);
                }
            }
            return Ok(result);
        }
        // A contiguous guest load with the default allocator has no
        // materialized scanner anchor. Account for its first sweep.
        #[cfg(feature = "c-host")]
        if !allow_fixed && self.peer.is_some() {
            self.collector.parser_tables = self.collector.parser_tables.saturating_add(1);
        }
        self.parse_input(args, mode, allow_fixed, slots, None)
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
        let result = if native_call_full(self.native_depth, self.sync_dispatches) {
            Err("C stack overflow".into())
        } else {
            self.sync_dispatches += 1;
            calls += 1;
            let reader = slots
                .and_then(|slots| slots.get(0))
                .unwrap_or_else(|| reader.clone());
            self.call(reader, Vec::new())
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
    ) -> Result<ControlFlow<Values, Vec<u8>>> {
        let mut buffer = Vec::new();
        let mut threshold = 1;
        while !next.is_empty() {
            if let Some(error) = self.extend_load_buffer(&mut buffer, &next)? {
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
    ) -> Result<ControlFlow<Values, crate::compiler::Parsed<crate::compiler::ParsedChunk>>> {
        let depth = self.native_depth + self.sync_dispatches;
        let allow_deep = self.depth < 10;
        let reserve_global = self.test_heap.is_some();
        let mut source = Vec::new();
        if let Some(error) = self.extend_load_buffer(&mut source, &first)? {
            return Ok(ControlFlow::Break(error));
        }
        let mut failure = None;
        let mut fill = |source: &mut Vec<u8>, level: usize| {
            let piece = refill(self, level - depth).and_then(|piece| match piece {
                ControlFlow::Continue(piece) => {
                    self.test_alloc(piece.len())?;
                    let rejected = self.extend_load_buffer(source, &piece)?;
                    Ok(rejected.map_or(ControlFlow::Continue(piece), ControlFlow::Break))
                }
                stopped => Ok(stopped),
            });
            match piece {
                Ok(ControlFlow::Continue(piece)) => return !piece.is_empty(),
                Ok(ControlFlow::Break(values)) => failure = Some(Ok(values)),
                Err(error) => failure = Some(Err(error)),
            }
            false
        };
        let parsed = crate::compiler::parse_reader(
            source,
            label,
            allow_deep,
            reserve_global,
            depth,
            &mut fill,
        );
        match failure {
            Some(failure) => failure.map(ControlFlow::Break),
            None => Ok(ControlFlow::Continue(parsed)),
        }
    }

    #[inline(never)]
    fn load_binary_input(
        &mut self,
        args: &[Value],
        data: &[u8],
        env: Value,
        fixed: bool,
        allow_fixed: bool,
        decoded: Option<crate::chunk::Decoded>,
    ) -> Result<Values> {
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
        let id = self.guest_function(None)?;
        self.byte_functions
            .insert(id, Rc::new(bytevm::ByteFn::with_names(proto, env, &names)));
        Ok(vec![Value::Function(id)])
    }

    fn parse_input(
        &mut self,
        args: &[Value],
        mode: &[u8],
        allow_fixed: bool,
        slots: Option<&meta::NativeCallbackSlots>,
        refill: Option<LoadRefill>,
    ) -> Result<Values> {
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
                    )? {
                        ControlFlow::Break(values) => return Ok(values),
                        ControlFlow::Continue(input) => input,
                    }
                } else {
                    // The first byte settles the mode check below.
                    let start = first.iter().copied().take(1).collect();
                    read_piece =
                        |vm: &mut Self, levels: usize| vm.read_load_piece(reader, slots, levels);
                    streamed = Some((first, &mut read_piece));
                    start
                };
                &buffer
            }
            _ => return Err("load expects a string or reader function".into()),
        };
        // load installs the environment after parsing, so any reader
        // call can still replace the argument.
        let env = || {
            slots
                .and_then(|slots| slots.get(3))
                .or_else(|| args.get(3).cloned())
                .unwrap_or(Value::Table(0))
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
            self.load_binary_input(args, data, env(), fixed, allow_fixed, decoded)
        } else {
            let label = match args.get(1) {
                Some(Value::Bytes(s)) => self.source_labels.intern(s),
                _ => match args.first() {
                    Some(Value::Bytes(s)) => self.source_labels.intern(s),
                    _ => Rc::new(b"=(load)".to_vec()),
                },
            };
            // The parser shares the callback's C stack budget. A
            // protected entry has already folded its outer charges
            // into native_depth and cleared sync_dispatches.
            let parsed = if let Some((first, refill)) = streamed {
                match self.parse_text_reader(first, label.clone(), refill)? {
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
            let env = env();
            #[cfg(feature = "c-host")]
            if self.peer.is_some()
                && let Ok((_, _, _, count)) = &parsed
            {
                self.collector.parser_tables = self.collector.parser_tables.saturating_add(*count);
            }
            let (body, (lines, identifiers)) = match parsed {
                Ok((body, info, false, _)) => (body, info),
                Ok((body, (lines, identifiers), true, _)) => {
                    let lowered = crate::codegen::lower_main(
                        &body,
                        Some(&lines.statements),
                        Some((*label).clone()),
                    )
                    .and_then(|p| {
                        crate::validate::validate(&p.proto)?;
                        Ok(p)
                    });
                    let lowered = match lowered {
                        Ok(lowered) => lowered,
                        Err(message) => {
                            return self.load_diagnostic(allow_fixed, message.into_bytes());
                        }
                    };
                    let id = self.guest_function(None)?;
                    let (proto, origin) = lowered.into_source(&lines, &identifiers);
                    let function = bytevm::ByteFn::with_origin(proto, env, origin);
                    self.byte_functions.insert(id, Rc::new(function));
                    return Ok(vec![Value::Function(id)]);
                }
                // Overflow is raised inside the protected parser. It
                // has no chunk prefix and is not a syntax error.
                Err(msg) if msg == "C stack overflow" => {
                    if allow_fixed {
                        return Err(msg);
                    }
                    let trace_len = self.debug_state.failed.as_ref().map_or(0, Vec::len);
                    self.pending_error = Some(self.generated_diagnostic(&msg));
                    return self.reader_error(msg, trace_len);
                }
                Err(msg) if msg == "error in error handling" => {
                    return self.load_diagnostic(allow_fixed, msg.into_bytes());
                }
                Err(msg) => {
                    return self.load_diagnostic(allow_fixed, Self::parse_diagnostic(&label, &msg));
                }
            };
            let id = self.guest_function(Some(Rc::new(Closure {
                identifiers,
                lines,
                indexed_only: false,
                params: Vec::new(),
                variadic: Some(String::new()),
                body,
                locals: scope::Scope::environment(env),
            })))?;
            Ok(vec![Value::Function(id)])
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
                self.native_library(name, args)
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

    // lua_compare checks each candidate against the current winner, not
    // against the immediately preceding argument. Keep the first tie.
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
        let mut best = 0;
        for i in 1..args.len() {
            let (left, right) = if name == "math.max" {
                (best, i)
            } else {
                (i, best)
            };
            let (a, b) = if let Some(slots) = &live {
                (
                    slots[left].1.borrow().clone(),
                    slots[right].1.borrow().clone(),
                )
            } else {
                (args[left].clone(), args[right].clone())
            };
            let operation = match self.prepare_binary("<", a, b) {
                Ok(operation) => operation,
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
            // Only __lt can run a debugger while the winner is undecided.
            // Reuse any return hook prefix and keep replacement cells live
            // through nested collections, comparisons and the final copy.
            if live.is_none() && matches!(operation, meta::Operation::Call(..)) {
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
            let better = match operation {
                meta::Operation::Ready(value) => truth(&value),
                meta::Operation::Call(target, operands, _) => {
                    // Only the first result is tested. Drop the temporary
                    // roots before comparing the next pair.
                    let mark = self.roots.mark();
                    // A native caller has no LT instruction to name __lt.
                    let values = self.native_library_transfer(target, operands, live.is_some());
                    self.roots.restore(mark);
                    values?.first().is_some_and(truth)
                }
            };
            if better {
                best = i;
            }
        }
        let winner = live.map_or_else(
            || args[best].clone(),
            |slots| slots[best].1.borrow().clone(),
        );
        Ok(vec![winner])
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
        let dispatches = std::mem::take(&mut self.sync_dispatches);
        let outer = self.native_depth;
        self.native_depth += dispatches;
        let result = run(self);
        self.native_depth = outer;
        self.sync_dispatches = dispatches;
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
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let previous_bridge = self.debug_state.bridge_entry;
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if name == "call" {
            self.debug_state.failed = Some(Vec::new());
            self.debug_state.retry_depth = Some(self.native_depth);
            self.debug_state.bridge_entry = Some(self.debug_state.stack.len());
        }
        let active = handler.map(|function| {
            let mut active = self.active_handler(function, caller.is_some());
            if let Some(slot) = handler_slot {
                active.slot = Some(slot);
            }
            active
        });
        // An inner pcall must mask an outer xpcall as well.
        let previous = std::mem::replace(&mut self.close_handler, active);
        // A protected Lua call consumes its arguments. xpcall's
        // retained slots are traced independently by trace_protected.
        // Direct host calls have no such native frame.
        let arguments = arguments.collect();
        let outcome = if let Some(error) = overflow {
            Err(error.into())
        } else if let Some(caller) = caller {
            self.roots.restore(*caller);
            // No guest code runs on success until the return hook
            // installs editable result cells.
            // A Lua protection boundary can move deeper guest calls onto
            // the heap. A new library callback must still stay synchronous.
            let outer = self.protected_library_depth;
            self.protected_library_depth = self.library_dispatches;
            let result = self.invoke_transferred(first, arguments);
            self.protected_library_depth = outer;
            result
        } else {
            self.call(first, arguments)
        };
        let handler = std::mem::replace(&mut self.close_handler, previous);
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
                Ok(vec![Value::Bool(false), handled])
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
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if name == "call" {
            self.debug_state.retry_depth = Some(self.native_depth);
            self.debug_state.bridge_entry = previous_bridge;
            if self.debug_state.require_bridge.is_some()
                && matches!(&result, Ok(values) if matches!(values.first(), Some(Value::Bool(false))))
            {
                return result;
            }
            if let Some(failure) = &self.threads.peer_failure
                && !failure.bridge_frames.is_empty()
            {
                // The saved register frames own their guards and locals.
                self.debug_state.require_bridge = Some((failure.bridge_frames.len(), 0));
                return result;
            }
            if let Ok(values) = &result
                && let [Value::Bool(false), error] = values.as_slice()
                && self.debug_state.nested_base_throw()
                && let Some(trace) = &self.debug_state.failed
                && let Some(failure) = &mut self.threads.peer_failure
                && failure.deferred.is_empty()
            {
                let mut slots: Values =
                    self.debug_state.require_prefix.take().into_iter().collect();
                slots.push(error.clone());
                let api = test_stack::ApiStack::new(&[], slots)?;
                failure
                    .deferred
                    .push(test_api::ApiContinuation::peer(api, vec![], None));
                self.debug_state.require_bridge =
                    Some((trace.len(), self.debug_state.require_closers.len()));
                return result;
            }
        }
        self.debug_state.failed = previous_trace;
        result
    }

    fn native_pairs(&mut self, mut args: Values, caller: Option<gc::Mark>) -> Result<Values> {
        let first = args[0].clone();
        let Some(method) = self.metamethod(&first, "__pairs") else {
            return Ok(vec![Value::Native("next"), first, Value::Nil, Value::Nil]);
        };
        if native_call_full(self.native_depth, self.sync_dispatches) {
            return Err("C stack overflow".into());
        }
        let mut slots = meta::NativeCallbackSlots::new(caller);
        self.sync_dispatches += 1;
        self.library_dispatches += 1;
        let results = slots.call(self, method, vec![first], None, &mut args);
        self.library_dispatches -= 1;
        self.sync_dispatches -= 1;
        slots.finish(self);
        let mut results = results?;
        results.resize(4, Value::Nil);
        Ok(results)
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
                self.library_dispatches += 1;
                let results = slots.call(
                    self,
                    method,
                    arguments,
                    Some((event, "metamethod")),
                    &mut args,
                );
                self.library_dispatches -= 1;
                slots.finish(self);
                (args.pop().unwrap(), at(&results?, 0))
            }
            Err(message) => {
                args.push(index);
                return self.primitive_failure(args, message);
            }
        };
        if value != Value::Nil {
            return Ok(vec![index, value]);
        }
        // A nil return leaves the (possibly edited) index before it.
        if self.debug_state.return_slots() {
            self.debug_state.retain_native(std::iter::once(index));
        }
        Ok(vec![Value::Nil])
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
    fn native_library(&mut self, name: &str, mut args: Values) -> Result<Values> {
        let v = match name {
            name if name.starts_with("T.") => {
                let dispatch = self.test_dispatch.ok_or("test API disabled")?;
                return (dispatch.native)(self, name, args);
            }
            _ if name.starts_with("table.") => return self.table_lib(name, args),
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
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    if name == "string.byte"
                        && self.peer.is_some()
                        && !self.host_slice_space(&args, false)?
                    {
                        return self.host_located_error(
                            args,
                            b"stack overflow (string slice too long)".to_vec(),
                        );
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

#[path = "bytevm.rs"]
mod bytevm;
#[path = "coroutine.rs"]
mod coroutine;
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
mod files;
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
mod locals;
#[path = "meta.rs"]
mod meta;
#[path = "package.rs"]
mod package;
#[path = "symbols.rs"]
mod symbols;
use diagnostics::call_symbol;

#[path = "gc.rs"]
mod gc;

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
    fn native_entry_counts_pending_calls_without_wrapping() {
        for depth in 0..NATIVE_LIMIT {
            let rejected = NATIVE_LIMIT - 1 - depth;
            if rejected > 0 {
                assert!(!native_call_full(depth, rejected - 1));
            }
            assert!(native_call_full(depth, rejected));
            assert!(native_call_full(depth, usize::MAX));
        }
        assert!(native_call_full(usize::MAX, 0));
        assert!(native_call_full(usize::MAX, usize::MAX));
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
    fn empty_source_bindings_split_on_the_first_write() {
        let mut state = debug::DebugState::default();
        state.push(Value::Nil);
        let empty = state.initial_bindings(0);
        assert!(Rc::ptr_eq(&empty, &state.locals[0].bindings));
        let mut env = Env {
            bindings: state.initial_bindings(0),
            ..Env::default()
        };
        assert!(Rc::ptr_eq(&env.bindings, &empty));
        env.bind("v", Value::Int(1));
        assert_eq!(env.bindings.len(), 1);
        assert!(empty.is_empty());
        let fixed = state.initial_bindings(7);
        assert!(fixed.capacity() >= 7);
        assert!(!Rc::ptr_eq(&fixed, &empty));
        assert!(state.locals[0].bindings.is_empty());
    }

    #[test]
    fn scopes_share_identifier_text_but_shadow_independent_slots() {
        let mut env = Env::default();
        env.bind("captured", Value::Int(7));
        let mut child = env.clone();
        let (name, slot) = &env.bindings[0];
        let (copied, cell) = child.locals.get_key_value("captured").unwrap();
        assert!(Rc::ptr_eq(name, copied));
        assert!(Rc::ptr_eq(slot, cell));
        child.bind("captured", Value::Int(8));
        assert!(!Rc::ptr_eq(slot, &child.locals["captured"]));
        assert_eq!(*slot.borrow(), Value::Int(7));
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
    fn first_command_write_overrides_unmaterialized_fields_in_both_engines() -> Result<()> {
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
    fn command_module_edits_follow_lazy_reads_in_both_engines() -> Result<()> {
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
    fn scalar_lookup_matches_evaluator_limits_and_open_arguments() -> Result<()> {
        let mut vm = Lua::new();
        let mut env = Env {
            locals: scope::Scope::environment(Value::Table(0)),
            ..Env::default()
        };
        env.bind("local_name", Value::Int(42));
        for name in ["print", "missing", "local_name"] {
            let expr = Expr::Var(name.into());
            for depth in [0, 63, 64] {
                for fuel in [0, 1] {
                    vm.depth = depth;
                    vm.set_budget(Some(fuel));
                    let expected = vm.eval(&env, &expr).map(|v| at(&v, 0));
                    let left = vm.budget;
                    vm.set_budget(Some(fuel));
                    assert_eq!(vm.one(&env, &expr), expected);
                    assert_eq!(vm.budget, left);
                    assert_eq!(vm.depth, depth);
                }
            }
        }
        vm.depth = 0;
        vm.set_budget(None);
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
