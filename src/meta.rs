//! Table metatables. Metamethod lookup itself must always use raw access.
use super::{
    Key, Lua, Result, Value, Values, at, binary, gc, locals::Bindings, render, truth, unary,
};

// The native call starts with ordinary argument roots. On the first
// guest callback, editable debug cells take over the live values.
pub(super) struct NativeCallbackSlots {
    caller: Option<gc::Mark>,
    // The native's debug slot, its prior cells and the live row.
    live: Option<(usize, usize, Bindings)>,
}

impl NativeCallbackSlots {
    pub(super) fn new(caller: Option<gc::Mark>) -> Self {
        Self { caller, live: None }
    }

    pub(super) fn get(&self, index: usize) -> Option<Value> {
        let (_, _, cells) = self.live.as_ref()?;
        cells.get(index).map(|(_, cell)| cell.borrow().clone())
    }

    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) fn replace(&self, index: usize, value: &Value) {
        if let Some((_, _, cells)) = &self.live {
            cells[index].1.borrow_mut().clone_from(value);
        }
    }

    pub(super) fn convert(
        &mut self,
        vm: &mut Lua,
        value: Value,
        args: &mut [Value],
    ) -> Result<Value> {
        if let Some(method) = vm.metamethod(&value, "__tostring") {
            return self.invoke(vm, method, value, args);
        }
        vm.tostring_default_result(value, Some(args))
    }

    pub(super) fn invoke(
        &mut self,
        vm: &mut Lua,
        method: Value,
        value: Value,
        args: &mut [Value],
    ) -> Result<Value> {
        // luaL_callmeta crosses a non-yieldable native call boundary.
        let charged = vm.debug_state.locals.last().is_some();
        if charged && let Some(error) = super::native_call_full(vm.native_depth, vm.sync_dispatches)
        {
            return Err(error.into());
        }
        vm.native_depth += usize::from(charged);
        let outcome = self.call(vm, method, vec![value], None, args);
        vm.native_depth -= usize::from(charged);
        if let Err(message) = &outcome {
            // Run the handler while the conversion still owns its edited slots.
            vm.failed_normal_close(message);
        }
        vm.tostring_metamethod_result(outcome?.into_iter().next(), Some(args))
    }

    pub(super) fn call(
        &mut self,
        vm: &mut Lua,
        method: Value,
        arguments: Values,
        name: Option<(&str, &'static str)>,
        args: &mut [Value],
    ) -> Result<Values> {
        self.expose(vm, args);
        if self.live.is_none() {
            return vm.invoke_named_with_transfer(method, arguments, name, false);
        }
        let outcome = vm.invoke_named_with_transfer(method, arguments, name, true);
        self.read(args);
        outcome
    }

    pub(super) fn read(&self, args: &mut [Value]) {
        if let Some((_, _, cells)) = &self.live {
            for (value, (_, cell)) in args.iter_mut().zip(cells.iter()) {
                *value = cell.borrow().clone();
            }
        }
    }

    pub(super) fn expose(&mut self, vm: &mut Lua, args: &[Value]) {
        if self.live.is_none() {
            let Some(frame) = vm.debug_state.locals.last() else {
                return;
            };
            let base = frame.bindings.len();
            if let Some(caller) = self.caller {
                vm.roots.restore(caller);
            }
            // Return hooks may already own the argument prefix.
            vm.debug_state
                .retain_native(args.iter().skip(base).cloned());
            let frame = vm.debug_state.locals.last().unwrap();
            frame.root_for_hook(&mut vm.roots);
            let owner = vm.debug_state.locals.len() - 1;
            self.live = Some((owner, base, frame.bindings.clone()));
        }
    }

    pub(super) fn finish(self, vm: &mut Lua) {
        if let Some((owner, base, cells)) = self.live {
            drop(cells);
            // A failed callee still sits above a native that ended its
            // thread. Its caller's row then stays visible as well.
            if vm.debug_state.locals.len() == owner + 1
                && let Some(frame) = vm.debug_state.locals.last_mut()
            {
                std::rc::Rc::make_mut(&mut frame.bindings).truncate(base);
            }
        }
    }
}

type Slot = std::result::Result<Key, &'static str>;

fn assignment_key(key: Value) -> (Slot, Option<f64>) {
    let number = match key {
        Value::Float(x) => Some(x),
        _ => None,
    };
    (Key::writable(key), number)
}

fn callback_key(slot: &Slot, number: Option<f64>) -> Value {
    match number {
        Some(x) => Value::Float(x),
        None => slot.as_ref().map_or(Value::Nil, Key::value),
    }
}

/// The register VM can suspend at a metamethod and continue the original
/// instruction with its results. Library callers resolve it immediately.
pub(crate) enum Operation {
    Ready(Value),
    Call(Value, Vec<Value>, &'static str),
}

impl Operation {
    pub(super) fn finish(self, vm: &mut Lua) -> Result<Value> {
        match self {
            Self::Ready(v) => Ok(v),
            Self::Call(f, args, event) => {
                Ok(at(&vm.call_named(f, args, Some((event, "metamethod")))?, 0))
            }
        }
    }
}

// A numeric metatable can handle a failed bitwise conversion, but it
// must never intercept a successful primitive numeric instruction.
fn integer_operand(v: &Value) -> bool {
    match v {
        Value::Int(_) => true,
        Value::Float(n) => crate::stdlib::exact_int(*n).is_some(),
        _ => false,
    }
}

pub(crate) fn numeric_primitive(op: &str, a: &Value, b: &Value) -> bool {
    if matches!(op, "&" | "|" | "~" | "<<" | ">>") {
        integer_operand(a) && integer_operand(b)
    } else {
        matches!(a, Value::Int(_) | Value::Float(_)) && matches!(b, Value::Int(_) | Value::Float(_))
    }
}

pub(super) const INDEX_ERROR_PREFIX: &str = "attempt to index a ";

fn index_error(v: &Value) -> String {
    let kind = match v {
        Value::Nil => "nil",
        Value::Bool(_) => "boolean",
        Value::Int(_) | Value::Float(_) => "number",
        Value::Function(_) | Value::Native(_) => "function",
        Value::Bytes(_) => "string",
        Value::Thread(_) => "thread",
        Value::Table(_) => "table",
        Value::Userdata(_) | Value::UpvalueId(_) => "userdata",
    };
    format!("{INDEX_ERROR_PREFIX}{kind} value")
}

pub(super) const STRING_PRIMITIVE: usize = 3;

// A Lua state has one metatable per primitive type. Numbers and
// functions each share one slot across both internal representations.
fn primitive(v: &Value) -> usize {
    match v {
        Value::Nil => 0,
        Value::Bool(_) => 1,
        Value::Int(_) | Value::Float(_) => 2,
        Value::Bytes(_) => STRING_PRIMITIVE,
        Value::Native(_) | Value::Function(_) => 4,
        Value::Thread(_) => 5,
        Value::UpvalueId(_) => 6,
        Value::Table(_) | Value::Userdata(_) => unreachable!("tables have individual metatables"),
    }
}

const STRING_ARITHMETIC: [(&str, &str); 8] = [
    ("__add", "+"),
    ("__sub", "-"),
    ("__mul", "*"),
    ("__mod", "%"),
    ("__pow", "^"),
    ("__div", "/"),
    ("__idiv", "//"),
    ("__unm", "-"),
];

impl Lua {
    #[inline]
    pub(super) const fn init_string_metatable(factories: &mut super::TableFactories) {
        use super::Builtin;
        let mt = Builtin::StringMeta.id();
        factories[mt] = || {
            let mut table = super::Table::new();
            table.reserve_fields(9);
            table.install_field(b"__index", Value::Table(Builtin::StringLib.id()));
            for (event, _) in STRING_ARITHMETIC {
                table.install_field(event.as_bytes(), Value::Native(event));
            }
            table
        };
    }

    // Numeric coercion belongs to the string library. Replacing the
    // metatable must replace this behavior, even for a numeric string.
    pub(super) fn string_arithmetic(&mut self, event: &str, args: &[Value]) -> Result<Value> {
        use crate::stdlib::{numeric, type_name};
        let &(event, op) = STRING_ARITHMETIC
            .iter()
            .find(|(name, _)| *name == event)
            .ok_or("unknown string operation")?;
        let a = at(args, 0);
        let b = at(args, 1);
        if let Some(x) = numeric(&a) {
            // lstrlib pushes the first conversion before reading stack
            // position two, which matters when the function is called directly.
            let y = args.get(1).unwrap_or(&x);
            if let Some(y) = numeric(y) {
                return if event == "__unm" {
                    unary(op, y)
                } else {
                    binary(op, x, y)
                };
            }
        }
        if !matches!(b, Value::Bytes(_))
            && let Some(method) = self.metamethod(&b, event)
        {
            return Ok(at(&self.call(method, vec![a, b])?, 0));
        }
        let action = &event[2..];
        let mut message = self.error_location(1).unwrap_or_default();
        message.extend_from_slice(
            format!(
                "attempt to {action} a '{}' with a '{}'",
                type_name(&a),
                type_name(&b)
            )
            .as_bytes(),
        );
        Err(String::from_utf8_lossy(&message).into_owned())
    }

    pub(super) fn raw_metatable(&self, v: &Value) -> Option<usize> {
        match v {
            Value::Table(id) | Value::Userdata(id) => self.table_metatable(*id),
            _ => self.primitive_metatables[primitive(v)],
        }
    }

    pub(super) fn set_raw_metatable(&mut self, v: &Value, mt: Option<usize>) {
        match v {
            Value::Table(id) | Value::Userdata(id) => match mt {
                Some(mt) => self.install_metatable(*id, mt),
                None => {
                    self.metatables.remove(id);
                }
            },
            _ => {
                // A collected bootstrap slot may have been reused for an
                // unrelated lazy table. Make any explicit reattachment to
                // this slot distinguishable from the initial binding.
                if matches!(v, Value::Bytes(_)) && mt == Some(super::Builtin::StringMeta.id()) {
                    super::TableSlot::force(&self.tables[super::Builtin::StringMeta.id()]);
                }
                self.primitive_metatables[primitive(v)] = mt;
            }
        }
    }

    pub(super) fn metamethod(&self, v: &Value, field: &'static str) -> Option<Value> {
        let mt = self.raw_metatable(v)?;
        // Printing plain strings and looking up methods need not build
        // the entire default metatable. Any field edit forces the slot.
        if mt == super::Builtin::StringMeta.id()
            && matches!(v, Value::Bytes(_))
            && super::TableSlot::get(&self.tables[mt]).is_none()
        {
            return match field {
                "__index" => Some(Value::Table(super::Builtin::StringLib.id())),
                "__tostring" => None,
                _ => STRING_ARITHMETIC
                    .iter()
                    .find(|(name, _)| *name == field)
                    .map(|&(name, _)| Value::Native(name)),
            };
        }
        self.tables[mt].get_name(field.as_bytes())
    }

    pub(super) fn metatable_of(&self, value: &Value) -> Value {
        match self.raw_metatable(value) {
            Some(mt) => self.tables[mt]
                .get_name(b"__metatable")
                .unwrap_or(Value::Table(mt)),
            None => Value::Nil,
        }
    }

    pub(super) fn stringify(&mut self, v: &Value) -> Result<Vec<u8>> {
        match self.tostring_result(v.clone(), None)? {
            Value::Bytes(s) => Ok(std::rc::Rc::unwrap_or_clone(s)),
            _ => unreachable!("tostring produces a string"),
        }
    }

    fn default_text(&mut self, v: &Value) -> Result<Vec<u8>> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some()
            && let Some(text) = self.host_display(v)?
        {
            return Ok(text);
        }
        if matches!(
            v,
            Value::Nil | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Bytes(_)
        ) {
            return Ok(render(v));
        }
        let suffix = crate::stdlib::format::opaque_pointer(v);
        Ok(self.object_text(v, &suffix))
    }

    // luaL_tolstring uses a C string for the type and the same identity
    // as %p. Outside a C session that identity is an opaque hash.
    pub(super) fn object_text(&self, value: &Value, suffix: &[u8]) -> Vec<u8> {
        let mut bytes = match self.metamethod(value, "__name") {
            Some(Value::Bytes(name)) => name.split(|&b| b == 0).next().unwrap_or_default().to_vec(),
            _ => crate::stdlib::type_name(value).as_bytes().to_vec(),
        };
        bytes.extend_from_slice(b": ");
        bytes.extend_from_slice(suffix);
        bytes
    }

    pub(super) fn native_tostring(
        &mut self,
        mut args: Values,
        caller: Option<gc::Mark>,
    ) -> Result<Values> {
        let mut slots = NativeCallbackSlots::new(caller);
        let outcome = slots.convert(self, args[0].clone(), &mut args);
        slots.finish(self);
        outcome.map(|value| vec![value])
    }

    // tostring returns the actual string, including a string supplied
    // by __tostring. Rendering an owned byte vector would lose its owner.
    pub(super) fn tostring_result(&mut self, v: Value, args: Option<&[Value]>) -> Result<Value> {
        if let Some(method) = self.metamethod(&v, "__tostring") {
            let converted = self.call(method, vec![v])?.into_iter().next();
            return self.tostring_metamethod_result(converted, args);
        }
        self.tostring_default_result(v, args)
    }

    pub(super) fn tostring_default_result(
        &mut self,
        v: Value,
        _args: Option<&[Value]>,
    ) -> Result<Value> {
        // luaL_callmeta pushes the metatable before looking up its key.
        // A present field already anchors the interned key. A miss may
        // have to allocate it before even returning a borrowed string.
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.as_ref().is_some_and(|peer| peer.custom_allocator)
            && let Some(args) = _args
            && let Some(mt) = self.raw_metatable(&v)
        {
            let key = Value::bytes(b"__tostring".to_vec());
            self.host_error_part(&key, || {
                args.iter().cloned().chain([Value::Table(mt)]).collect()
            })?;
        }
        if matches!(v, Value::Bytes(_)) {
            return Ok(v);
        }
        // luaL_tolstring retains the __name field until the formatted
        // object string has been created, even for a non-string field.
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let temporary = if self.peer.as_ref().is_some_and(|p| p.custom_allocator)
            && _args.is_some()
            && !matches!(
                v,
                Value::Nil | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            ) {
            self.metamethod(&v, "__name")
        } else {
            None
        };
        #[cfg(not(all(feature = "c-host", target_os = "linux")))]
        let temporary = None;
        let bytes = self.default_text(&v)?;
        self.tostring_text_result(bytes, temporary, _args)
    }

    pub(super) fn tostring_metamethod_result(
        &mut self,
        converted: Option<Value>,
        args: Option<&[Value]>,
    ) -> Result<Value> {
        match converted {
            Some(text @ Value::Bytes(_)) => Ok(text),
            Some(n @ (Value::Int(_) | Value::Float(_))) => {
                let bytes = self.default_text(&n)?;
                self.tostring_text_result(bytes, Some(n), args)
            }
            _invalid => {
                let message = "'__tostring' must return a string";
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if self.peer.is_some()
                    && let Some(args) = args
                {
                    let mut slots = args.to_vec();
                    slots.push(_invalid.unwrap_or(Value::Nil));
                    self.host_located_error(slots, message.as_bytes().to_vec())?;
                }
                Err(if args.is_some() {
                    self.caller_location(message.into())
                } else {
                    message.into()
                })
            }
        }
    }

    fn tostring_text_result(
        &mut self,
        bytes: Vec<u8>,
        _temporary: Option<Value>,
        _args: Option<&[Value]>,
    ) -> Result<Value> {
        let result = Value::bytes(bytes);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if let Some(args) = _args {
            self.host_error_part(&result, || args.iter().cloned().chain(_temporary).collect())?;
        } else {
            self.host_string_result(&result)?;
        }
        Ok(result)
    }

    pub(super) fn lookup(&mut self, base: Value, key: Value) -> Result<Value> {
        self.lookup_op(base, key)?.finish(self)
    }

    pub(crate) fn lookup_op(&self, base: Value, key: Value) -> Result<Operation> {
        if let Value::Bytes(text) = &key {
            return self.lookup_text(base, text);
        }
        // Normalize once for all raw probes. The handler still receives
        // the original value, including nil, NaN and negative zero.
        let slot = Key::new(key.clone());
        self.lookup_chain(
            base,
            |id| slot.as_ref().and_then(|k| self.tables[id].get(k)),
            || key,
        )
    }

    // Keep the original string owner for host-provided bytes. A callback
    // can retain it after a yield, while a raw hit needs only a slice.
    pub(super) fn lookup_text(&self, base: Value, text: &super::Rc<Vec<u8>>) -> Result<Operation> {
        self.lookup_chain(
            base,
            |id| self.lookup_field(id, text),
            || Value::Bytes(text.clone()),
        )
    }

    pub(super) fn lookup_chain(
        &self,
        mut base: Value,
        probe: impl Fn(usize) -> Option<Value>,
        key: impl FnOnce() -> Value,
    ) -> Result<Operation> {
        for _ in 0..2000 {
            if let Value::Table(id) = base
                && let Some(raw) = probe(id)
            {
                return Ok(Operation::Ready(raw));
            }
            match self.metamethod(&base, "__index") {
                None if matches!(base, Value::Table(_)) => return Ok(Operation::Ready(Value::Nil)),
                None => return Err(index_error(&base)),
                Some(f @ (Value::Function(_) | Value::Native(_))) => {
                    return Ok(Operation::Call(f, vec![base, key()], "index"));
                }
                Some(other) => base = other,
            }
        }
        // Each redirect ends with a raw lookup. The final one can
        // still hit, but cannot start another metamethod dispatch.
        if let Value::Table(id) = base
            && let Some(raw) = probe(id)
        {
            return Ok(Operation::Ready(raw));
        }
        Err("'__index' chain too long; possible loop".into())
    }

    // Generic rawset invalidates the negative handler cache even on
    // replacement. Raw integer APIs preserve it, including after resize.
    pub(super) fn raw_set(
        &mut self,
        id: usize,
        key: Key,
        value: Value,
        integer_api: bool,
    ) -> Result<()> {
        let old = self.tables[id].newindex_unknown;
        self.checked_set(id, key, value)?;
        self.tables[id].newindex_unknown = !integer_api || old;
        Ok(())
    }

    #[cfg(feature = "c-host")]
    pub(super) fn assign(&mut self, id: usize, key: Key, value: Value) -> Result<()> {
        self.assign_value(Value::Table(id), key, value)
    }

    pub(super) fn assign_value(&mut self, base: Value, key: Key, value: Value) -> Result<()> {
        self.assign_slot(base, Ok(key), None, value)?
            .finish(self)
            .map(|_| ())
    }

    // Lua normalizes integral numbers only for storage. A missing key
    // reaches __newindex unchanged, even for nil, NaN and signed zero.
    pub(crate) fn assign_op(&mut self, base: Value, key: Value, value: Value) -> Result<Operation> {
        let (slot, number) = assignment_key(key);
        self.assign_slot(base, slot, number, value)
    }

    fn assign_slot(
        &mut self,
        mut base: Value,
        slot: Slot,
        number: Option<f64>,
        value: Value,
    ) -> Result<Operation> {
        for _ in 0..2000 {
            if let Value::Table(id) = base
                && slot
                    .as_ref()
                    .is_ok_and(|key| self.tables[id].contains_key(key))
            {
                self.set(id, slot?, value);
                return Ok(Operation::Ready(Value::Nil));
            }
            // An absent handler stays absent until a mutation invalidates
            // the cache. Keep the same raw metatable for the cache update.
            let metatable = self.raw_metatable(&base);
            let handler = metatable.and_then(|mt| {
                let table = &self.tables[mt];
                if table.newindex_unknown {
                    table.get_name(b"__newindex")
                } else {
                    None
                }
            });
            match handler {
                None => {
                    let Value::Table(id) = base else {
                        return Err(index_error(&base));
                    };
                    let mut cached = true;
                    if let Some(mt) = metatable {
                        cached = !self.tables[mt].newindex_unknown;
                        self.tables[mt].newindex_unknown = false;
                    }
                    let key = slot?;
                    // A slow assignment invalidates the target's own
                    // cache. New sparse fields also invalidate in insert.
                    let invalidate = !cached
                        || (matches!(key, Key::Bytes(_)) && value != Value::Nil)
                        || !self.tables[id].fast_vacancy(&key, value == Value::Nil);
                    self.checked_set(id, key, value)?;
                    self.tables[id].newindex_unknown |= invalidate;
                    return Ok(Operation::Ready(Value::Nil));
                }
                Some(f @ (Value::Function(_) | Value::Native(_))) => {
                    let key = callback_key(&slot, number);
                    return Ok(Operation::Call(f, vec![base, key, value], "newindex"));
                }
                Some(other) => base = other,
            }
        }
        // The last redirect may complete a fast write, but it must
        // neither invoke another handler nor grow the guest table.
        if let (Value::Table(id), Ok(key)) = (base, slot) {
            if self.tables[id].contains_key(&key) {
                self.set(id, key, value);
                return Ok(Operation::Ready(Value::Nil));
            }
            if self
                .metatables
                .get(&id)
                .is_none_or(|&mt| !self.tables[mt].newindex_unknown)
                && self.tables[id].fast_vacancy(&key, value == Value::Nil)
            {
                self.checked_set(id, key, value)?;
                return Ok(Operation::Ready(Value::Nil));
            }
        }
        Err("'__newindex' chain too long; possible loop".into())
    }

    pub(super) fn unary_op(&mut self, op: &str, value: Value) -> Result<Value> {
        self.prepare_unary(op, value)?.finish(self)
    }

    pub(crate) fn prepare_unary(&self, op: &str, value: Value) -> Result<Operation> {
        if matches!(
            (op, &value),
            ("#", Value::Bytes(_)) | ("-", Value::Int(_) | Value::Float(_))
        ) || (op == "~" && integer_operand(&value))
        {
            return unary(op, value).map(Operation::Ready);
        }
        let event = match op {
            "#" => "__len",
            "-" => "__unm",
            "~" => "__bnot",
            _ => return unary(op, value).map(Operation::Ready),
        };
        if let Some(method) = self.metamethod(&value, event) {
            return Ok(Operation::Call(
                method,
                vec![value.clone(), value],
                &event[2..],
            ));
        }
        match (op, value) {
            ("#", Value::Table(id)) => Ok(Value::Int(self.len(id))),
            ("-", Value::Bytes(_)) => Err("attempt to perform arithmetic on a string value".into()),
            ("~", Value::Bytes(_)) => {
                Err("attempt to perform bitwise operation on a string value".into())
            }
            (_, v @ (Value::Table(_) | Value::Userdata(_) | Value::UpvalueId(_))) => {
                unary(op, v.clone()).map_err(|err| self.operand_message(err, &v))
            }
            (_, v) => unary(op, v),
        }
        .map(Operation::Ready)
    }

    pub(super) fn binary_op(&mut self, op: &str, a: Value, b: Value) -> Result<Value> {
        let operation = self.prepare_binary(op, a, b)?;
        self.finish_binary(op, operation)
    }

    pub(super) fn finish_binary(&mut self, op: &str, operation: Operation) -> Result<Value> {
        if let Operation::Ready(value) = operation {
            return Ok(value);
        }
        let result = operation.finish(self)?;
        Ok(match op {
            "==" | "<" | ">" | "<=" | ">=" => Value::Bool(truth(&result)),
            "~=" => Value::Bool(!truth(&result)),
            _ => result,
        })
    }

    // Only the rightmost pair gets empty-string shortcuts. Buffer
    // numeric conversions in right-to-left order and publish them only
    // after selecting a run. A metamethod must see its original operands.
    pub(super) fn concat_run(
        &mut self,
        base: usize,
        end: usize,
        read: impl Fn(usize) -> Result<Value>,
    ) -> Result<Option<(usize, Value)>> {
        if end - base < 3 {
            return Ok(None);
        }
        let mut start = end;
        let mut len = 0usize;
        let mut numbers = Vec::new();
        while start > base {
            let text = match read(start - 1)? {
                Value::Bytes(text) => text,
                n @ (Value::Int(_) | Value::Float(_)) => {
                    let text = std::rc::Rc::new(render(&n));
                    numbers.push((start - 1, text.clone()));
                    text
                }
                _ => break,
            };
            if start >= end - 1 && text.is_empty() {
                #[cfg(feature = "c-host")]
                let external = self.peer.as_ref().is_some_and(|p| p.is_external(&text));
                #[cfg(not(feature = "c-host"))]
                let external = false;
                if !external {
                    return Ok(None);
                }
            }
            len = len
                .checked_add(text.len())
                .ok_or("string length overflow")?;
            start -= 1;
        }
        if end - start < 3 {
            return Ok(None);
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        for (_, text) in &numbers {
            self.host_concat_operand(&Value::Bytes(text.clone()))?;
        }
        let mut out = crate::stdlib::string_buffer(len, |n| self.test_alloc(n))?;
        for i in start..end {
            let text = if let Some((_, text)) = numbers.pop_if(|(at, _)| *at == i) {
                text
            } else if let Value::Bytes(text) = read(i)? {
                text
            } else {
                return Err("invalid concat operand".into());
            };
            out.extend_from_slice(&text);
        }
        let value = Value::bytes(out);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        self.host_concat_result(&value)?;
        Ok(Some((start, value)))
    }

    pub(crate) fn prepare_binary(&mut self, op: &str, a: Value, b: Value) -> Result<Operation> {
        let number = |v: &Value| matches!(v, Value::Int(_) | Value::Float(_));
        let stringlike = |v: &Value| number(v) || matches!(v, Value::Bytes(_));
        if op == ".." && stringlike(&a) && stringlike(&b) {
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            let (b, a) = if self.peer.is_some() {
                let mut convert = |v: Value| -> Result<Value> {
                    if !number(&v) {
                        return Ok(v);
                    }
                    let text = Value::bytes(render(&v));
                    self.host_concat_operand(&text)?;
                    Ok(text)
                };
                (convert(b)?, convert(a)?)
            } else {
                (b, a)
            };
            // A short empty string preserves the other operand, including
            // an external string's owner. External empties are long strings.
            #[cfg(feature = "c-host")]
            if let (Value::Bytes(x), Value::Bytes(y), Some(peer)) = (&a, &b, &self.peer) {
                if y.is_empty() && !peer.is_external(y) {
                    return Ok(Operation::Ready(a));
                }
                if x.is_empty() && !peer.is_external(x) {
                    return Ok(Operation::Ready(b));
                }
            }
            let left = super::table::as_string(&a)?;
            let right = super::table::as_string(&b)?;
            let len = left
                .len()
                .checked_add(right.len())
                .ok_or("string length overflow")?;
            let mut out = crate::stdlib::string_buffer(len, |n| self.test_alloc(n))?;
            out.extend_from_slice(&left);
            out.extend_from_slice(&right);
            let value = Value::bytes(out);
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            self.host_concat_result(&value)?;
            return Ok(Operation::Ready(value));
        }
        if numeric_primitive(op, &a, &b)
            || (matches!(op, "<" | "<=" | ">" | ">=")
                && matches!((&a, &b), (Value::Bytes(_), Value::Bytes(_))))
            || (!matches!((&a, &b), (Value::Bytes(_), _) | (_, Value::Bytes(_)))
                && self.raw_metatable(&a).is_none()
                && self.raw_metatable(&b).is_none())
        {
            return binary(op, a, b).map(Operation::Ready);
        }
        self.prepare_binary_fallback(op, a, b)
    }

    // A count hook can mutate either operand between an arithmetic
    // instruction and its helper. Lua retries only metamethod lookup.
    pub(super) fn prepare_binary_fallback(
        &self,
        op: &str,
        mut a: Value,
        mut b: Value,
    ) -> Result<Operation> {
        let number = |v: &Value| matches!(v, Value::Int(_) | Value::Float(_));
        let stringlike = |v: &Value| number(v) || matches!(v, Value::Bytes(_));
        if matches!(op, ">" | ">=") {
            std::mem::swap(&mut a, &mut b);
        }
        let event = match op {
            "==" | "~="
                if a == b
                    || !matches!(
                        (&a, &b),
                        (Value::Table(_), Value::Table(_))
                            | (Value::Userdata(_), Value::Userdata(_))
                    ) =>
            {
                return binary(op, a, b).map(Operation::Ready);
            }
            "==" | "~=" => "__eq",
            "<" | ">" => "__lt",
            "<=" | ">=" => "__le",
            "+" => "__add",
            "-" => "__sub",
            "*" => "__mul",
            "/" => "__div",
            "//" => "__idiv",
            "^" => "__pow",
            "%" => "__mod",
            "&" => "__band",
            "|" => "__bor",
            "~" => "__bxor",
            "<<" => "__shl",
            ">>" => "__shr",
            ".." => "__concat",
            _ => return binary(op, a, b).map(Operation::Ready),
        };
        let Some(f) = self
            .metamethod(&a, event)
            .or_else(|| self.metamethod(&b, event))
        else {
            if numeric_primitive(op, &a, &b) {
                let message = if matches!(op, "&" | "|" | "~" | "<<" | ">>") {
                    "number has no integer representation"
                } else {
                    "attempt to perform arithmetic on a number value"
                };
                return Err(self.operand_message(message.into(), &b));
            }
            if matches!(op, ">" | ">=") {
                std::mem::swap(&mut a, &mut b);
            }
            if matches!(op, "<" | ">" | "<=" | ">=") {
                let (left, right) = (self.type_bytes(&a), self.type_bytes(&b));
                let raw = if left == right {
                    [b"attempt to compare two ".as_slice(), &left, b" values"].concat()
                } else {
                    [b"attempt to compare ".as_slice(), &left, b" with ", &right].concat()
                };
                return Err(self.debug_state.argument_text(raw));
            }
            if op != ".." && matches!((&a, &b), (Value::Bytes(_), _) | (_, Value::Bytes(_))) {
                let operand = if number(&a) { &b } else { &a };
                let kind = if matches!(op, "&" | "|" | "~" | "<<" | ">>") {
                    "bitwise operation"
                } else {
                    "arithmetic"
                };
                return Err(self.typed_message(
                    format!("attempt to perform {kind} on a ").as_bytes(),
                    operand,
                    b" value",
                ));
            }
            let operand = if stringlike(&a) { &b } else { &a };
            if matches!(
                operand,
                Value::Table(_) | Value::Userdata(_) | Value::UpvalueId(_)
            ) {
                let value = operand.clone();
                return binary(op, a, b)
                    .map(Operation::Ready)
                    .map_err(|err| self.operand_message(err, &value));
            }
            return binary(op, a, b).map(Operation::Ready);
        };
        self.check_callable(&f)
            .map_err(|err| format!("{err} (metamethod '{}')", &event[2..]))?;
        Ok(Operation::Call(f, vec![a, b], &event[2..]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn untouched_string_events_match_materialized_fields() -> Result<()> {
        use super::super::{Builtin, Table, TableSlot};
        let mt = Builtin::StringMeta.id();
        let mut lua = Lua::new_command();
        lua.mark_final_script();
        lua.run(br#"print("hello", tostring("ok"), ("abc"):len(), "4"+2)"#)?;
        assert_eq!(lua.take_output(), b"hello\tok\t3\t6\n");
        let text = crate::vm::bytes("");
        let fields = ["__index", "__name", "__tostring", "__len", "__unknown"];
        let events: Vec<_> = fields
            .into_iter()
            .chain(STRING_ARITHMETIC.map(|(name, _)| name))
            .map(|name| (name, lua.metamethod(&text, name)))
            .collect();
        assert!(TableSlot::get(&lua.tables[mt]).is_none());
        for (name, value) in events {
            assert_eq!(value, lua.tables[mt].get_name(name.as_bytes()));
        }
        lua.tables[mt].insert(Key::literal(b"__tostring"), Value::Bool(false));
        assert_eq!(
            lua.metamethod(&text, "__tostring"),
            Some(Value::Bool(false))
        );

        // Simulate a collected slot reused for another lazy table.
        lua.set_raw_metatable(&text, None);
        lua.tables[mt] = TableSlot::new(|| {
            let mut table = Table::new();
            table.install_field(b"__index", Value::Int(27));
            table
        });
        lua.set_raw_metatable(&text, Some(mt));
        assert_eq!(lua.metamethod(&text, "__index"), Some(Value::Int(27)));
        assert_eq!(lua.metamethod(&text, "__add"), None);
        Ok(())
    }

    #[test]
    fn raw_access_and_metamethods() -> Result<()> {
        let mut lua = Lua::new();
        lua.run(
            br#"
            local methods = {}
            function methods:sum(n) return self.x+n end
            obj = setmetatable({x=7}, {
                __index=methods,
                __newindex=function(t,k,v) rawset(t,k,v*2) end,
                __len=function(t) return t.x end,
                __add=function(t,n) return t.x+n end,
                __call=function(t,n) return t:sum(n) end,
                __tostring=function(t) return 'test' end
            })
        "#,
        )?;
        lua.run(
            br#"
            obj.y=3
            assert(obj.y==6 and obj(4)==11 and #obj==7 and obj+2==9)
            assert(rawlen(obj)==0 and rawget(obj,'sum')==nil)
            assert(tostring(obj)=='test')
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn redirected_reads_preserve_the_handler_key() -> Result<()> {
        Lua::new().run(
            br#"
            local function check()
                local target = {[0]='zero', [1]='one'}
                local mt = {__index=target}
                local proxy = setmetatable({}, mt)
                local outer = setmetatable({}, {__index=proxy})
                assert(outer[-0.0]=='zero' and outer[1.0]=='one')
                local saved
                local function fallback(t,k)
                    assert(t==target)
                    saved=k
                    return true
                end
                setmetatable(target, {__index=fallback})
                target[0],target[1]=nil,nil
                assert(outer[-0.0] and math.type(saved)=='float' and 1/saved==-math.huge)
                assert(outer[1.0] and math.type(saved)=='float')
                assert(outer[nil] and saved==nil)
                assert(outer[0/0] and saved~=saved)
                local key='x\0'..string.rep('x',50)
                assert(outer[key] and saved==key)
                mt.__index=nil
                assert(outer[key]==nil)
                mt.__index={[key]=false}
                assert(outer[key]==false)
            end
            check()
            assert(load(string.dump(check)))()
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn negative_cache_tracks_shared_handler_revival() -> Result<()> {
        Lua::new().run(
            br#"
            local function check()
                local mt={}
                local a,b=setmetatable({},mt),setmetatable({},mt)
                a.first=1
                b.second=2
                assert(a.first==1 and b.second==2)
                local sink={}
                mt.__newindex=sink
                a.changed=3
                b.changed=4
                assert(rawget(a,'changed')==nil and rawget(b,'changed')==nil)
                assert(sink.changed==4)
                mt.__newindex=nil
                a.third=5
                for i=1,50 do mt[i]=i end
                rawset(mt,'__newindex',function(t,k,v) sink[t]=v end)
                b.third=6
                assert(a.third==5 and b.third==nil and sink[b]==6)
                rawset(mt,'__newindex',nil)
                b.third=7
                mt.__newindex=false
                assert(not pcall(function() a.other=8 end) and b.third==7)
                mt.__newindex=mt
                mt.missing=9
                a.other=10
                assert(mt.other==10 and a.other==nil)
            end
            check()
            assert(load(string.dump(check)))()
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn raw_redirects_do_not_materialize_callback_keys() -> Result<()> {
        let mut vm = Lua::new();
        let source = vm.alloc();
        let meta = vm.alloc();
        let target = vm.alloc();
        vm.install_metatable(source, meta);
        vm.set(meta, Key::literal(b"__index"), Value::Table(target));
        vm.set(target, Key::literal(b"flag"), Value::Bool(false));
        for (name, expected) in [("flag", Value::Bool(false)), ("missing", Value::Nil)] {
            let result = vm.lookup_chain(
                Value::Table(source),
                |id| vm.tables[id].get_name(name.as_bytes()),
                || panic!("raw lookup does not call guest code"),
            )?;
            assert_eq!(result.finish(&mut vm)?, expected);
        }
        Ok(())
    }

    #[test]
    fn forwarded_text_keeps_the_same_string_owner() -> Result<()> {
        let mut vm = Lua::new();
        let source = vm.alloc();
        let meta = vm.alloc();
        vm.install_metatable(source, meta);
        vm.set(meta, Key::literal(b"__index"), Value::Native("print"));
        let key = std::rc::Rc::new(vec![0xff, 0, 1]);
        let op = vm.lookup_text(Value::Table(source), &key)?;
        let Operation::Call(_, args, "index") = op else {
            panic!("expected a callback");
        };
        assert!(matches!(&args[1], Value::Bytes(s) if std::rc::Rc::ptr_eq(s, &key)));
        Ok(())
    }

    #[test]
    fn field_keys_survive_yielding_index_handlers() -> Result<()> {
        let code = br#"
            local function check()
                local function probe(t,k)
                    coroutine.yield(k)
                    if k=='method' then return function(self) return self end end
                    return k
                end
                local leaf=setmetatable({}, {__index=probe})
                local proxy=setmetatable({}, {__index=leaf})
                local co=coroutine.create(function()
                    local _ENV=proxy
                    local global=globalName
                    local field=proxy['a\0b']
                    local method=proxy:method()
                    local dynamic=proxy[global..field]
                    return global,field,method,dynamic
                end)
                for _,name in ipairs({'globalName','a\0b','method','globalNamea\0b'}) do
                    local ok,key=coroutine.resume(co)
                    assert(ok and key==name)
                    collectgarbage()
                end
                local ok,g,f,m,d=coroutine.resume(co)
                assert(ok and g=='globalName' and f=='a\0b' and m==proxy and d=='globalNamea\0b')
            end
            check()
            assert(load(string.dump(check)))()
        "#;
        Lua::new().run(code)?;
        let proto = crate::codegen::compile_chunk(code, b"=keys")?;
        Lua::new().run_bytecode(&crate::chunk::dump(&proto, true)?)?;
        Ok(())
    }

    #[test]
    fn metatable_protection_and_index_cycle() -> Result<()> {
        Lua::new().run(
            br#"
            local t={}
            setmetatable(t,{__index=t,__metatable=false})
            assert(getmetatable(t)==false)
            assert(not pcall(setmetatable,t,{}))
            assert(not pcall(function() return t.x end))
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn shared_primitive_metatables_survive_collection() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(
            br#"
            debug.setmetatable(1, {__index=function(n,k) return n+k end})
            debug.setmetatable(false, {__newindex={}})
            debug.setmetatable(nil, {__add=function(a,b) return (a or 0)+(b or 0) end})
            collectgarbage()
        "#,
        )?;
        vm.run(
            br#"
            assert((1.5)[2]==3.5 and getmetatable(1)==getmetatable(1.5))
            local v=true
            v.k=42
            assert(getmetatable(false).__newindex.k==42)
            assert(nil+1==1 and 1+nil==1)
            debug.setmetatable(1.5,nil)
            assert(getmetatable(1)==nil)
            getmetatable("").__band=function() return 77 end
            assert(("x" & 9)==77)
        "#,
        )?;
        Ok(())
    }
}

#[test]
fn string_arithmetic_is_installed_and_replaceable() -> Result<()> {
    let source = br#"
        local mt=getmetatable("")
        assert(mt.__add("2","3")==5 and mt.__sub("0x10",3)==13)
        assert(mt.__mul("6",7)==42 and mt.__mod("13",5)==3)
        assert(mt.__pow("2","3")==8 and mt.__div("7",2)==3.5)
        assert(mt.__idiv("-7","2")==-4 and mt.__unm("2")==-2)
        assert(mt.__unm("2","5")==-5 and mt.__add("3")==6)
        assert(-"3"==-3 and math.type(-"3")=="integer")
        assert(" 4 " - "3"==1 and "1.25"*4==5)
        local ok,msg=pcall(function() return "bad"+1 end)
        assert(not ok and msg:find("attempt to add a 'string' with a 'number'",1,true))
        local right=setmetatable({}, {__sub=function(a,b)
            assert(a=="2" and type(b)=="table")
            return "right",false
        end})
        assert("2" - right=="right")
        assert(not pcall(function() return "2" & 2 end))
        assert(not pcall(function() return ~"2" end))
        local old=mt.__add
        mt.__add=nil
        assert(not pcall(function() return 1+"2" end))
        mt.__add=function(a,b) return a..b end
        assert("2"+3=="23")
        mt.__add=old
        debug.setmetatable("",nil)
        assert(not pcall(function() return "3"+1 end))
        assert(not pcall(function() return -"3" end))
        debug.setmetatable("",mt)
        assert(1+"2"==3)
    "#;
    Lua::new().run(source)?;
    let p = crate::codegen::compile_chunk(source, b"=string-arithmetic")?;
    Lua::new().run_bytecode(&crate::chunk::dump(&p, false)?)?;
    Ok(())
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(8)]
fn assignment_preserves_callback_keys() {
    let raw = kani::any::<u64>();
    let (slot, n) = assignment_key(Value::Float(f64::from_bits(raw)));
    let nan = (raw & 0x7fff_ffff_ffff_ffff) > 0x7ff0_0000_0000_0000;
    assert!(slot.is_err() == nan);
    assert!(matches!(callback_key(&slot, n), Value::Float(x) if x.to_bits() == raw));

    let (slot, n) = assignment_key(Value::Nil);
    assert!(slot.is_err());
    assert!(matches!(callback_key(&slot, n), Value::Nil));

    let i = kani::any::<i64>();
    let (slot, n) = assignment_key(Value::Int(i));
    assert!(matches!(slot, Ok(Key::Int(x)) if i == x));
    assert!(matches!(callback_key(&slot, n), Value::Int(x) if x == i));
}
