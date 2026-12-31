//! Lower supported syntax to stripped, register-based Lua 5.5 instructions.
//! Each expression owns its destination register and all higher temporaries.
use crate::chunk::{Constant, MAX_SHORT_STRING, Proto, Upvalue};
use crate::compiler::{Block, Expr, FunctionLines, Stmt};
use crate::opcode::{Instruction, Opcode as Op};
use std::collections::HashSet;

#[path = "lowering.rs"]
mod lowering;

// The two mutually exclusive vararg storage kinds in Lua 5.5's lobject.h.
const PF_VAHID: u8 = 1;
const PF_VATAB: u8 = 2;

type Result<T> = std::result::Result<T, String>;

fn byte(n: usize) -> Result<u8> {
    n.try_into().map_err(|_| "bytecode operand overflow".into())
}

// Name membership is separate from lexical register order. In particular,
// _ENV is always resolvable and needs no entry in the outer set.
fn add_name(names: &mut HashSet<String>, name: &str) {
    if name == "_ENV" {
        return;
    }
    let key = name.to_owned();
    names.insert(key);
}

fn copy_outer(names: &HashSet<String>) -> HashSet<String> {
    let mut out = HashSet::new();
    let mut it = names.iter();
    loop {
        let Some(name) = it.next() else {
            return out;
        };
        add_name(&mut out, name.as_str());
    }
}

fn child_environment(
    outer: &HashSet<String>,
    captures: &[String],
    locals: &[(String, usize)],
) -> HashSet<String> {
    let mut out = copy_outer(outer);
    let mut i = 0usize;
    while i < captures.len() {
        add_name(&mut out, captures[i].as_str());
        i += 1;
    }
    let mut j = 0usize;
    while j < locals.len() {
        add_name(&mut out, locals[j].0.as_str());
        j += 1;
    }
    out
}

// Preserve first-use order, including transitive captures from children.
fn upvalue_slot(captured: &mut Vec<String>, outer: &HashSet<String>, name: &str) -> Option<usize> {
    let mut i = 0;
    while i < captured.len() {
        if captured[i].as_str() == name {
            return Some(i);
        }
        i += 1;
    }
    if name != "_ENV" && !outer.contains(name) {
        return None;
    }
    captured.push(name.to_owned());
    Some(i)
}

fn resolve_parent(
    locals: &[(String, usize)],
    captured: &mut Vec<String>,
    outer: &HashSet<String>,
    name: &str,
) -> Option<(bool, usize)> {
    if let Some(reg) = lowering::local_slot(locals, name) {
        return Some((true, reg));
    }
    Some((false, upvalue_slot(captured, outer, name)?))
}

fn child_upvalue(in_stack: bool, index: usize) -> Option<Upvalue> {
    Some(Upvalue {
        in_stack,
        index: u8::try_from(index).ok()?,
        kind: 0,
    })
}

fn captures_stack(slots: &[Upvalue]) -> bool {
    let mut i = 0;
    while i < slots.len() {
        if slots[i].in_stack {
            return true;
        }
        i += 1;
    }
    false
}

fn return_rewrite_allowed(flags: u8, children: &[Proto], code: &[u32]) -> bool {
    if flags > 2 {
        return false;
    }
    let mut i = 0;
    while i < children.len() {
        if captures_stack(&children[i].upvalues) {
            return false;
        }
        i += 1;
    }
    !has_closer(code)
}

fn specialize_code(flags: u8, children: &[Proto], code: &mut [u32]) -> bool {
    if !return_rewrite_allowed(flags, children, code) {
        return true;
    }
    let mut i = 0;
    while i < code.len() {
        let Some(word) = specialize_return(code[i]) else {
            return false;
        };
        code[i] = word;
        i += 1;
    }
    true
}

fn has_closer(code: &[u32]) -> bool {
    use crate::opcode::Opcode;
    let mut i = 0;
    while i < code.len() {
        let op = code[i] & 127;
        if op == Opcode::Tbc as u32 || op == Opcode::Tforprep as u32 {
            return true;
        }
        i += 1;
    }
    false
}

// An uncaptured frame with no pending close needs no K bit. A nonzero
// C still adjusts hidden varargs and prevents a short return. Tail calls
// retain their argument count and adjustment regardless of arity.
fn specialize_return(word: u32) -> Option<u32> {
    use crate::opcode::Opcode;
    let op = word & 127;
    if op > Opcode::Extraarg as u32 {
        return None;
    }
    if op != Opcode::Return as u32 && op != Opcode::Tailcall as u32 {
        return Some(word);
    }
    let long = word & 0xffff_7fff;
    if op == Opcode::Tailcall as u32 || word >> 24 != 0 {
        return Some(long);
    }
    let short = match (word >> 16) & 255 {
        1 => Opcode::Return0,
        2 => Opcode::Return1,
        _ => return Some(long),
    };
    Some((word & 0x00ff_7f80) | short as u32)
}

fn constructor_hints(hash: usize, array: usize, open: bool) -> Option<(usize, usize)> {
    let bits = if hash == 0 {
        0
    } else {
        (usize::BITS - (hash - 1).leading_zeros()) as usize + 1
    };
    if bits > 32 {
        return None;
    }
    Some((bits, array.checked_sub(usize::from(open))?))
}

#[cfg(kani)]
#[kani::proof]
fn constructor_hints_round_trip_to_vm() {
    let hash = kani::any::<u32>();
    let array = kani::any::<u32>();
    let open = kani::any::<bool>();
    let dest = kani::any::<u8>();
    let hints = constructor_hints(hash as usize, array as usize, open);
    assert_eq!(hints.is_some(), hash <= 1 << 31 && (!open || array > 0));
    if let Some((bits, fixed)) = hints {
        let (word, suffix) =
            Instruction::table_words(true, dest, bits as u8, fixed as u32).unwrap();
        let suffix = suffix.unwrap();
        assert_eq!(word.0 & 127, 19);
        assert_eq!(suffix.0 & 127, 84);
        assert_eq!(word.a(), dest as usize);
        assert_eq!(word.k(), fixed >= 1024);
        assert_eq!(
            word.table_offset(suffix.ax()).unwrap() + usize::from(open),
            array as usize
        );
        let slots = word.hash_slots().unwrap();
        if hash == 0 {
            assert_eq!(slots, 0);
        } else {
            assert!(slots.is_power_of_two());
            assert!(slots / 2 < hash as usize && hash as usize <= slots);
        }
    }
}

#[cfg(kani)]
#[kani::proof]
fn setlist_words_preserve_batch_and_offset() {
    let count = kani::any::<u8>();
    let dest = kani::any::<u8>();
    let offset = kani::any::<u32>();
    let words = Instruction::table_words(false, dest, count, offset);
    assert_eq!(words.is_some(), count < 64);
    if let Some((word, suffix)) = words {
        assert_eq!(word.0 & 127, 78);
        assert_eq!(word.a(), dest as usize);
        assert_eq!(word.vb(), count as usize);
        assert_eq!(word.k(), offset >= 1024);
        assert_eq!(suffix.is_some(), word.k());
        if let Some(extra) = suffix {
            assert_eq!(extra.0 & 127, 84);
        }
        assert_eq!(
            word.table_offset(suffix.map_or(0, Instruction::ax)),
            Some(offset as usize)
        );
    }
}

// A register index has eight bits but 255 is reserved. The high-water
// mark counts slots, so a frame may have size 255 and use register 254.
fn frame_size(current: u8, dest: usize) -> Option<u8> {
    let end = u8::try_from(dest).ok()?.checked_add(1)?;
    Some(current.max(end))
}

// Fixed CALL and VARARG counts are one-based. Even a discarded tail
// must execute, with C=1 rather than the open-results sentinel C=0.
fn adjusted_arity(total: usize, prefix: usize) -> Option<usize> {
    total.saturating_sub(prefix).checked_add(1)
}

// Unlike registers, constant operands can use every eight-bit value.
fn short_constant(index: usize) -> bool {
    u8::try_from(index).is_ok()
}

pub(crate) fn can_emit_self(index: usize, len: usize) -> bool {
    len <= MAX_SHORT_STRING && short_constant(index)
}

// Check both operands before emitting either word. LOADK has a 17-bit Bx.
// In the extended form only the following EXTRAARG carries the index.
fn constant_words(dest: usize, index: usize) -> Option<(Instruction, Option<Instruction>)> {
    use crate::opcode::Opcode;
    if dest >= 255 || index >= (1 << 25) {
        return None;
    }
    let a = (dest as u32) << 7;
    let k = index as u32;
    if index < (1 << 17) {
        Some((Instruction(Opcode::Loadk as u32 | a | (k << 15)), None))
    } else {
        let load = Instruction(Opcode::Loadkx as u32 | a);
        let extra = Instruction(Opcode::Extraarg as u32 | (k << 7));
        Some((load, Some(extra)))
    }
}

// The arithmetic opcode may negate an immediate (SUB via ADDI, SHL via
// SHRI), but MMBINI must still carry the original signed operand.
fn immediate_pair(value: i64, negate: bool) -> Option<(usize, usize)> {
    let original = u8::try_from(value.checked_add(127)?).ok()?;
    let fast = if negate {
        254u8.checked_sub(original)?
    } else {
        original
    };
    Some((fast.into(), original.into()))
}

fn bx(op: crate::opcode::Opcode, dest: usize, index: usize) -> Result<u32> {
    if index > 131_071 {
        return Err("bytecode index out of range".into());
    }
    lowering::bx_word(op as u32, byte(dest)?, index)
        .ok_or_else(|| "bytecode index out of range".into())
}

fn jump(from: usize, to: usize) -> Result<u32> {
    lowering::jump_word(from, to).ok_or_else(|| "jump out of range".into())
}

#[derive(Clone, Copy)]
enum Place {
    Local(usize),
    Upvalue(usize),
    Index(usize, usize),
    Integer(usize, usize),
    Field(usize, usize),
    Upfield(usize, usize),
}

// Rewrite both sides of an indexed target before the right-hand side
// runs. All conflicts with one later assignment share its temporary.
fn rewrite_conflict(earlier: &mut Place, target: Place, next: usize) -> bool {
    match (target, *earlier) {
        (Place::Local(r), Place::Index(table, key)) if r == table || r == key => {
            *earlier = Place::Index(
                if r == table { next } else { table },
                if r == key { next } else { key },
            );
        }
        (Place::Local(r), Place::Integer(table, key)) if r == table => {
            *earlier = Place::Integer(next, key);
        }
        (Place::Local(r), Place::Field(table, key)) if r == table => {
            *earlier = Place::Field(next, key);
        }
        (Place::Upvalue(i), Place::Upfield(table, key)) if i == table => {
            *earlier = Place::Field(next, key);
        }
        _ => return false,
    }
    true
}

enum TableSource {
    Register(usize),
    Upvalue(usize),
}

struct Label {
    level: usize,
    pc: usize,
    jumps: Vec<usize>,
}

// Keep integer, float and string literals distinct. Float bit patterns
// preserve the sign of zero, which arithmetic can observe.
#[derive(PartialEq, Eq, Hash)]
enum Literal {
    Nil,
    Bool(bool),
    Int(i64),
    Float(u64),
    Bytes(std::rc::Rc<Vec<u8>>),
}

impl From<&Constant> for Literal {
    fn from(value: &Constant) -> Self {
        match value {
            Constant::Nil => Self::Nil,
            Constant::Bool(v) => Self::Bool(*v),
            Constant::Int(v) => Self::Int(*v),
            Constant::Float(v) => Self::Float(v.to_bits()),
            Constant::Bytes(v) => Self::Bytes(v.clone()),
        }
    }
}

// The small-pool scan needs no owned key. In particular it need not
// clone a shared byte string while comparing an unrelated literal.
fn same_literal(left: &Constant, right: &Constant) -> bool {
    match (left, right) {
        (Constant::Float(a), Constant::Float(b)) => a.to_bits() == b.to_bits(),
        _ => left == right,
    }
}

// The public Proto is a serializable value. Keep the collector's
// per-load identities outside it, in exactly the same child index order.
// Source clones retain the lexical statement vector, even for empty bodies.
#[derive(Clone)]
pub(crate) struct Origin {
    pub key: std::rc::Rc<Vec<u32>>,
    pub names: Vec<std::rc::Rc<Vec<u8>>>,
    pub children: Option<std::rc::Rc<Vec<Origin>>>,
}

impl Origin {
    // Leaves have no descendant identities to share. Keep their own
    // key distinct even when the body contains no instructions.
    pub(crate) fn share(children: Vec<Self>) -> Option<std::rc::Rc<Vec<Self>>> {
        (!children.is_empty()).then(|| std::rc::Rc::new(children))
    }

    pub(crate) fn children(&self) -> &[Self] {
        self.children.as_deref().map_or(&[], Vec::as_slice)
    }

    pub(crate) fn names(proto: &Proto) -> impl Iterator<Item = &Vec<u8>> {
        proto
            .source
            .iter()
            .chain(proto.debug.upvalue_names.iter().flatten())
            .chain(proto.debug.locals.iter().filter_map(|v| v.name.as_ref()))
    }

    pub(crate) fn decoded(proto: &Proto, owners: &crate::chunk::NameOwners) -> Self {
        Self {
            key: Default::default(),
            names: if owners.is_empty() {
                Vec::new()
            } else {
                Self::names(proto)
                    .filter_map(|name| owners.get(&name.as_ptr()).cloned())
                    .collect()
            },
            children: Self::share(
                proto
                    .protos
                    .iter()
                    .map(|child| Self::decoded(child, owners))
                    .collect(),
            ),
        }
    }
}

pub(crate) struct Lowered {
    pub proto: Proto,
    pub children: Vec<Origin>,
}

impl Lowered {
    pub(crate) fn into_source(
        mut self,
        info: &FunctionLines,
        identifiers: &crate::compiler::Identifiers,
    ) -> (Proto, Origin) {
        let mut origin = Origin::source(info, self.children);
        if let Some(ids) = identifiers
            && !ids.names.is_empty()
        {
            origin.bind_identifiers(&mut self.proto, &ids.names);
        }
        (self.proto, origin)
    }
}

impl Origin {
    fn source(info: &FunctionLines, children: Vec<Self>) -> Self {
        Self {
            key: info.statements.clone(),
            names: info
                .source
                .iter()
                .filter(|s| s.len() > crate::chunk::MAX_SHORT_STRING)
                .cloned()
                .collect(),
            children: Self::share(children),
        }
    }

    // The label, if long, already occupies the first slot. Only the
    // scanner's identifiers and literals share an ownership domain.
    fn bind_identifiers(&mut self, proto: &mut Proto, ids: &HashSet<std::rc::Rc<Vec<u8>>>) {
        for item in &mut proto.constants {
            if let Constant::Bytes(bytes) = item
                && bytes.len() > MAX_SHORT_STRING
                && let Some(owner) = ids.get(bytes.as_ref())
            {
                *bytes = owner.clone();
            }
        }
        for name in Self::names(proto).skip(usize::from(proto.source.is_some())) {
            if name.len() > MAX_SHORT_STRING {
                self.names.push(
                    ids.get(name)
                        .cloned()
                        .unwrap_or_else(|| std::rc::Rc::new(name.clone())),
                );
            }
        }
        if let Some(children) = &mut self.children {
            for (child, body) in std::rc::Rc::make_mut(children)
                .iter_mut()
                .zip(&mut proto.protos)
            {
                child.bind_identifiers(body, ids);
            }
        }
    }
}

struct Generator<'a> {
    children: Vec<Origin>,
    literals: Option<std::collections::HashMap<Literal, usize>>,
    debug_slots: Vec<usize>,
    indexed_vararg: Option<String>,
    lines: Option<&'a [u32]>,
    line: u32,
    previous_line: u32,
    last_line: u32,
    labels: Vec<std::collections::HashMap<String, Label>>,
    proto: Proto,
    top: usize,
    locals: Vec<(String, usize)>,
    exits: Vec<usize>,
    inside_closing_scope: bool,
    captured: Vec<String>,
    outer: HashSet<String>,
}

impl Generator<'_> {
    // Statement lines exclude nested bodies. Estimate five instructions
    // per statement plus the implicit return, with a bounded reservation
    // even for a caller-supplied line table. Both vectors can still grow.
    fn reserve_body(&mut self) {
        if let Some(lines) = self.lines {
            let hint = lines
                .len()
                .saturating_mul(5)
                .saturating_add(1)
                .clamp(2, 256);
            self.proto.code.reserve_exact(hint);
            self.proto.debug.line_deltas.reserve_exact(hint);
        }
    }

    // Record instruction ranges lazily, including opcodes written directly
    // into the code vector. Lua reserves -128 for an absolute line record.
    fn flush_lines(&mut self) {
        if self.lines.is_none() {
            return;
        }
        let debug = &mut self.proto.debug;
        let end = self.proto.code.len();
        let mut pc = debug.line_deltas.len();
        if pc == end {
            return;
        }
        // savelineinfo restarts its 128-instruction counter after *any*
        // absolute record, including one forced by a large line jump.
        let mut anchor = debug
            .absolute_lines
            .last()
            .map_or(0, |&(at, _)| at as usize);
        let mut delta = i64::from(self.line) - i64::from(self.previous_line);
        while pc < end {
            if !(-127..=127).contains(&delta) || pc - anchor >= 128 {
                debug.absolute_lines.push((pc as u32, self.line));
                debug.line_deltas.push(i8::MIN);
                anchor = pc;
            } else if delta != 0 {
                debug.line_deltas.push(delta as i8);
            }
            // All remaining instructions in this flush share the line.
            pc = end.min(anchor + 128);
            debug.line_deltas.resize(pc, 0);
            delta = 0;
        }
        self.previous_line = self.line;
    }

    fn begin_locals(&mut self) {
        if self.lines.is_none() {
            return;
        }
        let end = self.locals.last().map_or(0, |(_, i)| *i + 1);
        while self.debug_slots.len() < end {
            // Reserve the location now. The name still belongs to the
            // active binding until its scope ends.
            self.debug_slots.push(self.proto.debug.locals.len());
            self.proto.debug.locals.push(crate::chunk::Local {
                name: None,
                start_pc: self.proto.code.len() as u32,
                end_pc: 0,
            });
        }
    }

    fn end_locals(&mut self, top: usize) {
        // Each caller discards the ending bindings immediately afterwards.
        // Both stacks are register-ordered. Hidden loop state has a debug
        // slot but no lexical binding, so leave the next name for its slot.
        let mut remaining = self.locals.len();
        while self.debug_slots.len() > top {
            if let Some(i) = self.debug_slots.pop() {
                let reg = self.debug_slots.len();
                let next = lowering::ending_binding(&self.locals, remaining, reg);
                let name = if next == remaining {
                    b"(for state)".to_vec()
                } else {
                    remaining = next;
                    std::mem::take(&mut self.locals[next].0).into_bytes()
                };
                let local = &mut self.proto.debug.locals[i];
                local.name = Some(name);
                local.end_pc = self.proto.code.len() as u32;
            }
        }
    }

    // All child descriptors have resolved their captures before this
    // point. Transfer each UTF-8 allocation directly to the debug record.
    fn finish(mut self) -> Lowered {
        self.end_locals(0);
        self.flush_lines();
        self.proto.debug.upvalue_names = self
            .captured
            .into_iter()
            .map(|name| Some(name.into_bytes()))
            .collect();
        Lowered {
            proto: self.proto,
            children: self.children,
        }
    }

    fn emit(&mut self, op: Op, a: usize, b: usize, c: usize) -> Result<()> {
        self.emit_k(op, a, b, c, false)
    }

    fn emit_k(&mut self, op: Op, a: usize, b: usize, c: usize, k: bool) -> Result<()> {
        self.proto
            .code
            .push(Instruction::abc_op(op, byte(a)?, byte(b)?, byte(c)?, k).0);
        Ok(())
    }

    fn reserve_jump(&mut self) -> Result<usize> {
        let pc = self.proto.code.len();
        self.emit(Op::Jmp, 0, 0, 0)?;
        Ok(pc)
    }

    fn patch(&mut self, pc: usize) -> Result<()> {
        self.proto.code[pc] = jump(pc, self.proto.code.len())?;
        Ok(())
    }

    fn local(&self, name: &str) -> Option<usize> {
        lowering::local_slot(&self.locals, name)
    }

    fn hidden_argument(&self, name: &str) -> bool {
        self.indexed_vararg.as_deref() == Some(name)
            && self.local(name) == Some(usize::from(self.proto.num_params))
    }

    fn upvalue(&mut self, name: &str) -> Option<usize> {
        upvalue_slot(&mut self.captured, &self.outer, name)
    }

    fn return_adjustment(&self) -> usize {
        crate::validate::vararg_adjustment(self.proto.flags, self.proto.num_params)
    }

    fn return_values(&mut self, base: usize, count: usize) -> Result<()> {
        self.emit_k(Op::Return, base, count, self.return_adjustment(), true)
    }

    // Specialize after lowering the whole body. Even a later closure can
    // capture a local before a backwards jump reaches an earlier return.
    fn specialize_returns(&mut self) -> Result<()> {
        if specialize_code(self.proto.flags, &self.proto.protos, &mut self.proto.code) {
            Ok(())
        } else {
            Err("invalid opcode".into())
        }
    }

    // Follow at most 100 jumps, as luaK_finish does. The bound also stops
    // at a cycle such as an empty endless loop.
    fn thread_jumps(&mut self) -> Result<()> {
        let code = &mut self.proto.code;
        for pc in 0..code.len() {
            let mut target = pc;
            for _ in 0..100 {
                let word = Instruction(code[target]);
                if word.opcode()? != Op::Jmp {
                    break;
                }
                target = crate::validate::branch_target(target + 1, word.sj(), code.len())
                    .ok_or("jump out of range")?;
            }
            if target != pc {
                code[pc] = jump(pc, target)?;
            }
        }
        Ok(())
    }

    fn closure(
        &mut self,
        params: &[String],
        variadic: Option<&str>,
        body: &Block,
        info: &FunctionLines,
        dest: usize,
    ) -> Result<()> {
        let outer = child_environment(&self.outer, &self.captured, &self.locals);
        let lowered = Self::child_proto(
            params,
            variadic,
            body,
            info,
            self.proto.source.clone(),
            outer,
            |name| {
                resolve_parent(&self.locals, &mut self.captured, &self.outer, name)
                    .ok_or_else(|| "unresolved parent upvalue".into())
            },
        )?;
        let index = self.proto.protos.len();
        self.children.push(Origin::source(info, lowered.children));
        self.proto.protos.push(lowered.proto);
        self.proto
            .code
            .push(bx(crate::opcode::Opcode::Closure, dest, index)?);
        Ok(())
    }

    fn child_proto(
        params: &[String],
        variadic: Option<&str>,
        body: &Block,
        info: &FunctionLines,
        source: Option<Vec<u8>>,
        outer: HashSet<String>,
        mut resolve: impl FnMut(&str) -> Result<(bool, usize)>,
    ) -> Result<Lowered> {
        let indexed = variadic.filter(|n| crate::vararg::indexed_only(n, body));
        let mut child = Generator {
            children: Vec::new(),
            literals: Default::default(),
            debug_slots: Vec::new(),
            indexed_vararg: indexed.map(str::to_owned),
            lines: Some(&info.statements),
            line: info.first,
            previous_line: info.first,
            last_line: info.first,
            labels: Vec::new(),
            proto: Proto {
                source: source.or_else(|| info.source.as_deref().cloned()),
                line_defined: info.first,
                last_line_defined: info.last,
                num_params: byte(params.len())?,
                flags: match variadic {
                    None => 0,
                    Some("") => PF_VAHID,
                    Some(_) if indexed.is_some() => PF_VAHID,
                    Some(_) => PF_VATAB,
                },
                max_stack: byte(params.len().max(2))?,
                ..Proto::default()
            },
            top: params.len(),
            locals: params
                .iter()
                .cloned()
                .enumerate()
                .map(|(i, n)| (n, i))
                .collect(),
            exits: Vec::new(),
            inside_closing_scope: false,
            // First-use order is still determined by upvalue_slot. Only
            // use the lexical count as a hint, bounded by the wire limit.
            captured: Vec::with_capacity(info.captures.len().min(u8::MAX as usize)),
            outer,
        };
        child.reserve_body();
        // Fixed parameters are visible at PC zero to debug.getlocal(f,n).
        // The vararg table is bound only once VARARGPREP has executed.
        child.begin_locals();
        if let Some(name) = variadic {
            child.register(params.len())?;
            child.emit(Op::Varargprep, 0, 0, 0)?;
            let label = if name.is_empty() {
                "(vararg table)"
            } else {
                name
            };
            child.locals.push((label.to_owned(), child.top));
            child.top += 1;
        }
        child.begin_locals();
        // The terminal RETURN belongs to the function scope. Leave
        // local debug ranges open through that instruction. A pending
        // to-be-closed slot prevents shortening this return.
        child.statements(body, false)?;
        child.line = info.return_line;
        // A also bounds the visible temporary registers in a stripped
        // return hook, even though B=1 transfers no values.
        child.return_values(child.top, 1)?;
        child.specialize_returns()?;
        child.thread_jumps()?;
        byte(child.captured.len())?;
        child.proto.upvalues.reserve_exact(child.captured.len());
        for name in &child.captured {
            let (in_stack, index) = resolve(name)?;
            child
                .proto
                .upvalues
                .push(child_upvalue(in_stack, index).ok_or("bytecode operand overflow")?);
        }
        Ok(child.finish())
    }

    fn comparison(
        &mut self,
        op: &str,
        left: &Expr,
        right: &Expr,
        jump_on_true: bool,
        scratch: usize,
    ) -> Result<bool> {
        if !matches!(op, "==" | "~=" | "<" | ">" | "<=" | ">=") {
            return Ok(false);
        }
        let (name, literal, swap) = match (left, right) {
            (Expr::Var(x), lit) if self.local(x).is_some() => (x, lit, false),
            (lit, Expr::Var(y)) if self.local(y).is_some() => (y, lit, true),
            (Expr::Var(x), lit) => (x, lit, false),
            (lit, Expr::Var(y)) => (y, lit, true),
            _ => return Ok(false),
        };
        let local = self.local(name);
        let op = lowering::comparison_order(op, swap);
        let constant = match literal {
            Expr::Bytes(s) => Constant::Bytes(s.clone()),
            Expr::Nil => Constant::Nil,
            Expr::Bool(b) => Constant::Bool(*b),
            _ => match Self::folded_number(literal) {
                Some(k) => k,
                None => return Ok(false),
            },
        };
        let immediate = match constant {
            Constant::Int(i) if (-127..=128).contains(&i) => Some((i, false)),
            Constant::Float(n) if (-127.0..=128.0).contains(&n) && n.fract() == 0.0 => {
                Some((n as i64, true))
            }
            _ => None,
        };
        let captured = if local.is_none() {
            let Some(index) = self.upvalue(name) else {
                return Ok(false);
            };
            Some(index)
        } else {
            None
        };
        let a = local.unwrap_or(scratch);
        let word = if let Some((n, float)) = immediate {
            lowering::compare_small(op, byte(a)?, n, float, jump_on_true)
                .ok_or("invalid immediate comparison")?
        } else if matches!(op, "==" | "~=")
            && let index = self.constant(constant)
            && short_constant(index)
        {
            lowering::compare_pool(op, byte(a)?, byte(index)?, jump_on_true)
                .ok_or("invalid constant comparison")?
        } else if local.is_some() {
            self.expr(literal, scratch)?;
            lowering::relation(op, byte(a)?, byte(scratch)?, jump_on_true)
                .ok_or("unknown comparison operator")?
        } else {
            return Ok(false);
        };
        if let Some(index) = captured {
            self.register(scratch)?;
            self.emit(Op::Getupval, scratch, index, 0)?;
        }
        self.proto.code.push(word);
        Ok(true)
    }

    fn condition(&mut self, expr: &Expr) -> Result<usize> {
        if let Expr::Binary(op, lhs, rhs, None) = expr
            && self.comparison(op, lhs, rhs, false, self.top)?
        {
            return self.reserve_jump();
        }
        let mut next = self.top;
        let reg = self.operand(expr, &mut next)?;
        self.emit(Op::Test, reg, 0, 0)?;
        self.reserve_jump()
    }

    #[cold]
    fn open_labels(&mut self, body: &Block, repeat: bool) -> Result<()> {
        // Labels at the end of a block are outside its locals, except
        // before 'until', where the condition can still use those locals.
        let mut labels = std::collections::HashMap::new();
        let mut level = self.top;
        let last = if repeat {
            Some(body.len())
        } else {
            body.iter().rposition(|s| !matches!(s, Stmt::Label(_)))
        };
        for (index, stmt) in body.iter().enumerate() {
            match stmt {
                Stmt::Local(names, _) | Stmt::CloseLocal(names, _, _) => level += names.len(),
                Stmt::LocalFunction(_, _) => level += 1,
                Stmt::Label(name) => {
                    let level = if last.is_some_and(|end| index < end) {
                        level
                    } else {
                        self.top
                    };
                    let label = Label {
                        level,
                        pc: 0,
                        jumps: Vec::new(),
                    };
                    if labels.insert(name.clone(), label).is_some() {
                        return Err("duplicate label".into());
                    }
                }
                _ => {}
            }
        }
        self.labels.push(labels);
        Ok(())
    }

    // Fuse only adjacent, straight-line nil declarations and assignments.
    // Labels, conditionals and block boundaries always start a fresh run.
    // Never remove an already flushed instruction or change a branch target.
    fn merge_nil(&mut self, pc: usize) -> Result<()> {
        let prev = Instruction(self.proto.code[pc - 1]);
        let curr = Instruction(self.proto.code[pc]);
        if prev.a() + prev.b() + 1 < curr.a() || curr.a() + curr.b() + 1 < prev.a() {
            return Ok(());
        }
        let first = prev.a().min(curr.a());
        let last = (prev.a() + prev.b()).max(curr.a() + curr.b());
        self.proto.code[pc - 1] =
            Instruction::abc_op(Op::Loadnil, byte(first)?, byte(last - first)?, 0, false).0;
        self.proto.code.pop();
        for local in self.proto.debug.locals.iter_mut().rev() {
            if local.start_pc as usize <= pc {
                break;
            }
            local.start_pc = pc as u32;
        }
        Ok(())
    }

    fn statements(&mut self, body: &Block, repeat: bool) -> Result<()> {
        // Empty label scopes never shadow an outer target. Keep the
        // label stack unallocated in functions without declarations.
        let declared = body.iter().any(|s| matches!(s, Stmt::Label(_)));
        if declared {
            self.open_labels(body, repeat)?;
        }
        let outer_line = self.line;
        let mut previous_nil = false;
        for stmt in body {
            if let Some(lines) = self.lines {
                self.flush_lines();
                let (&line, remaining) = lines.split_first().ok_or("missing statement line")?;
                self.lines = Some(remaining);
                self.line = line;
                if self.proto.line_defined != 0 {
                    self.proto.last_line_defined = self.proto.last_line_defined.max(self.line);
                }
            }
            let pc = self.proto.code.len();
            self.statement(stmt)?;
            let current_nil = matches!(stmt, Stmt::Assign(..) | Stmt::Local(..))
                && self.proto.code.len() == pc + 1
                && Instruction(self.proto.code[pc]).opcode()? == Op::Loadnil;
            if previous_nil && current_nil {
                self.merge_nil(pc)?;
            }
            previous_nil = current_nil;
        }
        self.flush_lines();
        // A trailing label emits nothing but still advances the line.
        self.last_line = self.previous_line.max(self.line);
        self.line = outer_line;
        if declared {
            self.close_labels()?;
        }
        Ok(())
    }

    #[cold]
    fn close_labels(&mut self) -> Result<()> {
        for label in self
            .labels
            .pop()
            .ok_or("missing label scope")?
            .into_values()
        {
            for pc in label.jumps {
                self.proto.code[pc] = jump(pc, label.pc)?;
            }
        }
        Ok(())
    }

    // An earlier child cannot capture a later lexical slot. Children
    // with only inherited upvalues need no stack detachment either.
    fn captures_since(&self, first: usize) -> bool {
        self.proto.protos[first..]
            .iter()
            .any(|child| captures_stack(&child.upvalues))
    }

    fn scope(&mut self, body: &Block) -> Result<()> {
        self.begin_locals();
        let first_child = self.proto.protos.len();
        let start = (self.locals.len(), self.top);
        let previous = self.inside_closing_scope;
        self.statements(body, false)?;
        if self.top > start.1 && (self.inside_closing_scope || self.captures_since(first_child)) {
            self.on_last_line(|g| g.emit(Op::Close, start.1, 0, 0))?;
        }
        self.inside_closing_scope = previous;
        self.end_locals(start.1);
        self.locals.truncate(start.0);
        self.top = start.1;
        Ok(())
    }

    // Lua closes a block and jumps out of it before consuming 'end' or
    // 'else', so these instructions stay on the line of the body.
    // ponytail: the last emitted line, not the last token of the body.
    // They differ only when the final statement spans several lines.
    fn on_last_line<T>(&mut self, emit: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        self.flush_lines();
        let line = std::mem::replace(&mut self.line, self.last_line);
        let result = emit(self);
        self.flush_lines();
        self.line = line;
        result
    }

    fn finish_loop(&mut self, outer: usize) -> Result<()> {
        for i in outer..self.exits.len() {
            self.patch(self.exits[i])?;
        }
        self.exits.truncate(outer);
        Ok(())
    }

    // A bare local stays in its own register until a later assignment
    // conflicts with it. Other operands are evaluated once, left to right.
    fn operand(&mut self, expr: &Expr, next: &mut usize) -> Result<usize> {
        if let Expr::Var(name) = expr.fallthrough_operand()
            && let Some(reg) = self.local(name)
        {
            return Ok(reg);
        }
        let reg = *next;
        self.expr(expr, reg)?;
        *next += 1;
        Ok(reg)
    }

    fn place(&mut self, expr: &Expr, next: &mut usize) -> Result<Place> {
        match expr {
            Expr::Var(name) => {
                if let Some(reg) = self.local(name) {
                    Ok(Place::Local(reg))
                } else if let Some(id) = self.upvalue(name) {
                    Ok(Place::Upvalue(id))
                } else {
                    Ok(self.global(name, next)?.0)
                }
            }
            Expr::Index(table, key) => {
                let key = key.fallthrough_operand();
                if let Expr::Bytes(bytes) = key {
                    // Lower the receiver before interning the key. At the
                    // 255/256 boundary this determines which access fits.
                    let source = if let Expr::Var(name) = table.as_ref()
                        && self.local(name).is_none()
                        && let Some(id) = self.upvalue(name)
                    {
                        TableSource::Upvalue(id)
                    } else {
                        TableSource::Register(self.operand(table, next)?)
                    };
                    let k = self.constant(Constant::Bytes(bytes.clone()));
                    return self.string_field(source, k, bytes.len(), next);
                }
                if let Some(index) = key.immediate_key() {
                    return Ok(Place::Integer(self.operand(table, next)?, index.into()));
                }
                if let Expr::Var(name) = table.as_ref()
                    && self.local(name).is_none()
                    && let Some(id) = self.upvalue(name)
                {
                    if key.deferred_key() {
                        let reg = *next;
                        self.register(reg)?;
                        *next += 1;
                        // Discharge variables before loading the table, but
                        // place a relocatable result in the following slot.
                        if matches!(key, Expr::Var(_)) {
                            let key = self.operand(key, next)?;
                            self.emit(Op::Getupval, reg, id, 0)?;
                            return Ok(Place::Index(reg, key));
                        }
                        self.emit(Op::Getupval, reg, id, 0)?;
                        return Ok(Place::Index(reg, self.operand(key, next)?));
                    }
                    let first = *next;
                    let value = self.operand(key, next)?;
                    let second = *next;
                    self.register(second)?;
                    *next += 1;
                    // luaK_indexed places the table before a pending result.
                    // Keep the operands and move only the destination.
                    if Self::relocatable(key) {
                        self.retarget(first, second)?;
                        self.emit(Op::Getupval, first, id, 0)?;
                        return Ok(Place::Index(first, second));
                    }
                    self.emit(Op::Getupval, second, id, 0)?;
                    return Ok(Place::Index(second, value));
                }
                let reg = self.operand(table, next)?;
                Ok(Place::Index(reg, self.operand(key, next)?))
            }
            _ => Err("expected an assignment target".into()),
        }
    }

    // Expressions that lcode.c leaves in VRELOC: the last instruction has
    // no fixed destination yet and no jump lands after it.
    fn relocatable(expr: &Expr) -> bool {
        match expr.fallthrough_operand() {
            Expr::Index(..) | Expr::Vararg => true,
            Expr::Unary("not", value) => !Self::jumps(value),
            Expr::Unary(..) => true,
            Expr::Binary(op, ..) => Self::arithmetic(op).is_some(),
            Expr::Chain(_, steps) => steps
                .last()
                .is_some_and(|(op, _)| Self::arithmetic(op).is_some()),
            _ => false,
        }
    }

    fn jumps(expr: &Expr) -> bool {
        let op = match expr.fallthrough_operand() {
            Expr::Unary("not", value) => return Self::jumps(value),
            Expr::Binary(op, ..) => op,
            Expr::Chain(_, steps) => match steps.last() {
                Some((op, _)) => op,
                None => return false,
            },
            _ => return false,
        };
        *op != ".." && Self::arithmetic(op).is_none()
    }

    // An arithmetic instruction is followed by its metamethod fallback,
    // which finds the destination in the instruction before it.
    fn retarget(&mut self, from: usize, to: usize) -> Result<()> {
        let word = self
            .proto
            .code
            .iter_mut()
            .rev()
            .find(|word| {
                !matches!(
                    Instruction(**word).opcode(),
                    Ok(Op::Mmbin | Op::Mmbini | Op::Mmbink)
                )
            })
            .filter(|word| Instruction(**word).a() == from)
            .ok_or("missing pending result")?;
        *word = Instruction(*word).with_a(byte(to)?).0;
        Ok(())
    }

    // Match lparser.c's check_conflict. Stores happen in reverse order, so
    // t[i], i = x, y must save i before evaluating the right-hand side.
    fn protect(&mut self, places: &mut [Place], target: Place, next: &mut usize) -> Result<()> {
        let (opcode, src) = match target {
            Place::Local(reg) => (Op::Move, reg),
            Place::Upvalue(id) => (Op::Getupval, id),
            _ => return Ok(()),
        };
        let mut save = false;
        for earlier in places {
            save |= rewrite_conflict(earlier, target, *next);
        }
        if save {
            self.register(*next)?;
            self.emit(opcode, *next, src, 0)?;
            *next += 1;
        }
        Ok(())
    }

    // Keep target resolution and conflict handling outside the dispatch
    // loop shared by all statements, including call-only function bodies.
    #[inline(never)]
    fn assign(&mut self, targets: &[Expr], values: &[Expr]) -> Result<()> {
        let mut next = self.top;
        if let ([Expr::Var(name)], [expr]) = (targets, values)
            && let Some(dest) = self.local(name)
        {
            // A literal cannot observe the old destination or invoke a
            // metamethod. Load it directly so count hooks see one instruction.
            if matches!(
                expr,
                Expr::Nil | Expr::Bool(_) | Expr::Int(_) | Expr::Float(_) | Expr::Bytes(_)
            ) {
                return self.expr(expr, dest);
            }
            // Unary and lookup instructions consume all inputs before
            // publishing the result. Keep any key/base temporaries above
            // the locals, so a callback can still see the old target.
            if let Expr::Unary(_, value) = expr
                && let Expr::Var(name) = value.unparen()
                && self.local(name).is_some()
            {
                return self.expr(expr, dest);
            }
            let vararg_lookup = matches!(expr, Expr::Index(table, _)
                if matches!(table.as_ref(), Expr::Var(v) if self.hidden_argument(v)));
            if matches!(expr, Expr::Var(_) | Expr::Index(..)) && !vararg_lookup {
                let source = self.place(expr, &mut next)?;
                if matches!(source, Place::Local(reg) if reg == dest) {
                    return Ok(());
                }
                return self.read(dest, source);
            }
            if let Some(n) = Self::folded_number(expr) {
                return self.load(dest, n);
            }
            if self.local_math(expr, dest)? {
                return Ok(());
            }
        }
        // With one destination no earlier operand needs protection.
        // Use the same RHS adjustment and store order for both paths.
        if let [expr] = targets {
            let place = self.place(expr, &mut next)?;
            return self.assign_places(&[place], values, next);
        }
        let mut places = Vec::with_capacity(targets.len());
        for expr in targets {
            let place = self.place(expr, &mut next)?;
            self.protect(&mut places, place, &mut next)?;
            places.push(place);
        }
        self.assign_places(&places, values, next)
    }

    fn assign_places(&mut self, places: &[Place], values: &[Expr], next: usize) -> Result<()> {
        // The final local RHS is read before the first store, even when
        // another LHS aliases that register. Earlier values need snapshots.
        if values.len() == places.len()
            && let Some((Expr::Var(name), earlier)) = values.split_last()
            && let Some(reg) = self.local(name)
        {
            let (&place, places) = places.split_last().ok_or("missing assignment target")?;
            self.adjust(earlier, next, earlier.len())?;
            self.store(place, reg)?;
            for (i, &place) in places.iter().enumerate().rev() {
                self.store(place, next + i)?;
            }
            return Ok(());
        }
        if let ([place], [expr]) = (places, values) {
            let table = match *place {
                Place::Index(t, key) => Some((Op::Settable, t, key)),
                Place::Integer(t, key) => Some((Op::Seti, t, key)),
                Place::Field(t, key) => Some((Op::Setfield, t, key)),
                Place::Upfield(t, key) => Some((Op::Settabup, t, key)),
                _ => None,
            };
            if let Some((op, t, key)) = table {
                return self.store_field(op, t, key, expr, next);
            }
        }
        // Keep every table/key temporary below the entire RHS result list.
        self.adjust(values, next, places.len())?;
        for (i, &place) in places.iter().enumerate().rev() {
            let value = next + i;
            self.store(place, value)?;
        }
        Ok(())
    }

    fn store(&mut self, place: Place, value: usize) -> Result<()> {
        match place {
            Place::Local(reg) if reg == value => Ok(()),
            Place::Local(reg) => self.emit(Op::Move, reg, value, 0),
            Place::Integer(t, k) => self.emit(Op::Seti, t, k, value),
            Place::Upvalue(id) => self.emit(Op::Setupval, value, id, 0),
            Place::Index(t, k) => self.emit(Op::Settable, t, k, value),
            Place::Field(t, k) => self.emit(Op::Setfield, t, k, value),
            Place::Upfield(t, k) => self.emit(Op::Settabup, t, k, value),
        }
    }

    fn read(&mut self, dest: usize, place: Place) -> Result<()> {
        match place {
            Place::Local(reg) => self.emit(Op::Move, dest, reg, 0),
            Place::Upvalue(id) => self.emit(Op::Getupval, dest, id, 0),
            Place::Integer(t, k) => self.emit(Op::Geti, dest, t, k),
            Place::Index(t, k) => self.emit(Op::Gettable, dest, t, k),
            Place::Field(t, k) => self.emit(Op::Getfield, dest, t, k),
            Place::Upfield(t, k) => self.emit(Op::Gettabup, dest, t, k),
        }
    }

    // Resolve the lexical _ENV for each global access. Direct field opcodes
    // require a short string constant whose index fits in the C or B operand.
    fn global(&mut self, name: &str, next: &mut usize) -> Result<(Place, usize)> {
        let source = if let Some(reg) = self.local("_ENV") {
            TableSource::Register(reg)
        } else {
            TableSource::Upvalue(self.upvalue("_ENV").ok_or("missing environment")?)
        };
        let k = self.name_constant(name);
        Ok((self.string_field(source, k, name.len(), next)?, k))
    }

    fn string_field(
        &mut self,
        source: TableSource,
        k: usize,
        len: usize,
        next: &mut usize,
    ) -> Result<Place> {
        if len <= crate::chunk::MAX_SHORT_STRING && short_constant(k) {
            let place = match source {
                TableSource::Register(reg) => Place::Field(reg, k),
                TableSource::Upvalue(id) => Place::Upfield(id, k),
            };
            return Ok(place);
        }
        let table = match source {
            TableSource::Register(reg) => reg,
            TableSource::Upvalue(id) => {
                let reg = *next;
                self.register(reg)?;
                self.emit(Op::Getupval, reg, id, 0)?;
                *next += 1;
                reg
            }
        };
        let key = *next;
        self.register(key)?;
        self.load_index(key, k)?;
        *next += 1;
        Ok(Place::Index(table, key))
    }

    fn statement(&mut self, stmt: &Stmt) -> Result<()> {
        match stmt {
            Stmt::Global(names, exprs) => self.global_declaration(names, exprs),
            Stmt::Local(names, exprs) => self.local_declaration(names, exprs, None),
            Stmt::CloseLocal(names, exprs, index) => {
                self.local_declaration(names, exprs, Some(*index))
            }
            Stmt::LocalFunction(name, expr) => self.local_function(name, expr),
            Stmt::Assign(targets, values) => self.assign(targets, values),
            Stmt::Return(exprs) => self.return_statement(exprs),
            Stmt::Call(expr) => self.call(expr, self.top, 1),
            Stmt::Do(body) => self.scope(body),
            Stmt::If(branches, fallback) => self.conditional(branches, fallback),
            Stmt::Label(name) => self.mark_label(name),
            Stmt::Goto(name) => self.jump_to(name),
            Stmt::Break => {
                let pc = self.reserve_jump()?;
                // lparser.c reserves an unreachable CLOSE after each jump.
                // A forward edge can later require closing captured locals.
                self.emit(Op::Close, 0, 1, 0)?;
                self.exits.push(pc);
                Ok(())
            }
            Stmt::While(condition, body) => self.while_loop(condition, body),
            Stmt::Repeat(body, condition) => self.repeat_loop(body, condition),
            Stmt::For(name, first, last, step, body) => {
                self.numeric_loop(name, first, last, step, body)
            }
            Stmt::ForIn(names, values, body) => self.generic_loop(names, values, body),
        }
    }

    #[inline(never)]
    fn global_declaration(&mut self, names: &[String], exprs: &[Expr]) -> Result<()> {
        let base = self.top;
        let mut next = base;
        let mut globals = Vec::with_capacity(names.len());
        for name in names {
            globals.push(self.global(name, &mut next)?);
        }
        self.adjust(exprs, next, names.len())?;
        for (i, (place, key)) in globals.into_iter().enumerate().rev() {
            // checkglobal builds a fresh access after the RHS. A long
            // captured key has separate GETUPVALs for its check and store.
            let temp = next + i + 1;
            self.register(temp)?;
            let check = if matches!(place, Place::Index(..)) {
                let mut scratch = temp;
                self.global(&names[i], &mut scratch)?.0
            } else {
                place
            };
            self.read(temp, check)?;
            // Zero means the name does not fit the Bx operand.
            let name_index = if key < 131_071 { key + 1 } else { 0 };
            self.proto
                .code
                .push(bx(crate::opcode::Opcode::Errnnil, temp, name_index)?);
            self.store(place, next + i)?;
        }
        Ok(())
    }

    fn local_declaration(
        &mut self,
        names: &[String],
        exprs: &[Expr],
        close: Option<usize>,
    ) -> Result<()> {
        let base = self.top;
        self.adjust(exprs, base, names.len())?;
        for name in names {
            self.locals.push((name.clone(), self.top));
            self.top += 1;
        }
        self.begin_locals();
        if let Some(index) = close {
            if index >= names.len() {
                return Err("invalid to-be-closed local index".into());
            }
            self.inside_closing_scope = true;
            self.emit(Op::Tbc, base + index, 0, 0)?;
        }
        Ok(())
    }

    fn local_function(&mut self, name: &str, expr: &Expr) -> Result<()> {
        let base = self.top;
        self.locals.push((name.to_owned(), base));
        self.top += 1;
        self.expr(expr, base)?;
        self.begin_locals();
        Ok(())
    }

    fn return_statement(&mut self, exprs: &[Expr]) -> Result<()> {
        if let [expr] = exprs
            && let Expr::Var(name) = expr.unparen()
            && let Some(reg) = self.local(name)
        {
            return self.return_values(reg, 2);
        }
        let base = self.top;
        self.register(base)?;
        // Only a bare, single call can transfer its frame. An iterator
        // may still have a pending close operation, even in nested blocks.
        if !self.inside_closing_scope
            && let [call @ (Expr::Call(..) | Expr::Method(..))] = exprs
        {
            let argc = self.call_operands(call, base)?;
            self.emit_call(call, base, argc, self.return_adjustment(), true)?;
            self.return_values(base, 0)?;
        } else {
            let b = self.list(exprs, base)?;
            self.return_values(base, b)?;
        }
        Ok(())
    }

    #[inline(never)]
    fn conditional(&mut self, branches: &[(Expr, Block)], fallback: &Block) -> Result<()> {
        let mut ends = Vec::new();
        for (index, (condition, body)) in branches.iter().enumerate() {
            let skip = self.condition(condition)?;
            self.scope(body)?;
            if index + 1 < branches.len() || !fallback.is_empty() {
                ends.push(self.on_last_line(Self::reserve_jump)?);
            }
            self.patch(skip)?;
        }
        self.scope(fallback)?;
        for end in ends {
            self.patch(end)?;
        }
        Ok(())
    }

    #[cold]
    fn mark_label(&mut self, name: &str) -> Result<()> {
        let label = self
            .labels
            .last_mut()
            .and_then(|m| m.get_mut(name))
            .ok_or("missing label")?;
        label.pc = self.proto.code.len();
        Ok(())
    }

    #[cold]
    fn jump_to(&mut self, name: &str) -> Result<()> {
        let scope = self
            .labels
            .iter()
            .rposition(|m| m.contains_key(name))
            .ok_or("unresolved goto")?;
        let level = self.labels[scope][name].level;
        if level > self.top {
            return Err("goto enters a local scope".into());
        }
        if level < self.top {
            self.emit(Op::Close, level, 0, 0)?;
        }
        let pc = self.reserve_jump()?;
        if level == self.top {
            self.emit(Op::Close, 0, 1, 0)?;
        }
        self.labels[scope]
            .get_mut(name)
            .ok_or("missing label")?
            .jumps
            .push(pc);
        Ok(())
    }

    fn literal_truth(expr: &Expr) -> Option<bool> {
        match expr {
            Expr::Nil => Some(false),
            Expr::Bool(b) => Some(*b),
            Expr::Int(_) | Expr::Float(_) | Expr::Bytes(_) => Some(true),
            Expr::Paren(inner) => Self::literal_truth(inner),
            Expr::Unary("not", inner) => Some(!Self::literal_truth(inner)?),
            _ => None,
        }
    }

    #[inline(never)]
    fn while_loop(&mut self, condition: &Expr, body: &Block) -> Result<()> {
        let base = self.top;
        let outer = self.exits.len();
        let start = self.proto.code.len();
        let skip = if Self::literal_truth(condition) == Some(true) {
            None
        } else {
            Some(self.condition(condition)?)
        };
        let first_child = self.proto.protos.len();
        let body_start = self.proto.code.len();
        self.scope(body)?;
        self.on_last_line(|g| {
            g.proto.code.push(jump(g.proto.code.len(), start)?);
            Ok(())
        })?;
        if let Some(skip) = skip {
            self.patch(skip)?;
        }
        if self.exits.len() > outer {
            self.finish_loop(outer)?;
            if self.captures_since(first_child) || has_closer(&self.proto.code[body_start..]) {
                self.emit(Op::Close, base, 0, 0)?;
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn repeat_loop(&mut self, body: &Block, condition: &Expr) -> Result<()> {
        let base = self.top;
        let outer = self.exits.len();
        let start = self.proto.code.len();
        let locals = self.locals.len();
        let previous = self.inside_closing_scope;
        let first_child = self.proto.protos.len();
        self.statements(body, true)?;
        let test = Self::literal_truth(condition) != Some(true);
        if test {
            self.expr(condition, self.top)?;
        }
        // The condition is inside the iteration's lexical scope and can
        // itself create the first closure over a loop-local register.
        let cleanup = self.inside_closing_scope || self.captures_since(first_child);
        if test {
            // Test while the locals are live. A close handler may call
            // back into Lua or mutate an upvalue used in the condition.
            self.emit_k(Op::Test, self.top, 0, 0, true)?;
            let done = self.reserve_jump()?;
            if cleanup {
                self.emit(Op::Close, base, 0, 0)?;
            }
            self.proto.code.push(jump(self.proto.code.len(), start)?);
            self.patch(done)?;
        }
        if cleanup || self.exits.len() > outer {
            self.finish_loop(outer)?;
            self.emit(Op::Close, base, 0, 0)?;
        }
        self.end_locals(base);
        self.locals.truncate(locals);
        self.top = base;
        self.inside_closing_scope = previous;
        Ok(())
    }

    #[inline(never)]
    fn numeric_loop(
        &mut self,
        name: &str,
        first: &Expr,
        last: &Expr,
        step: &Expr,
        body: &Block,
    ) -> Result<()> {
        let base = self.top;
        let outer = self.exits.len();
        self.expr(first, base)?;
        self.expr(last, base + 1)?;
        self.expr(step, base + 2)?;
        self.top += 3;
        self.locals.push((name.to_owned(), base + 2));
        let pc = self.reserve_jump()?;
        let first_child = self.proto.protos.len();
        self.scope(body)?;
        if self.proto.protos[first_child..].iter().any(|child| {
            child
                .upvalues
                .iter()
                .any(|u| u.in_stack && usize::from(u.index) == base + 2)
        }) {
            self.emit(Op::Close, base + 2, 0, 0)?;
        }
        let (header, back) = lowering::loop_words(byte(base)?, pc, self.proto.code.len(), false)
            .ok_or("bytecode index out of range")?;
        self.proto.code[pc] = header;
        self.proto.code.push(back);
        self.top = base;
        self.end_locals(base);
        self.locals.pop();
        if self.exits.len() > outer {
            self.finish_loop(outer)?;
            self.emit(Op::Close, base, 0, 0)?;
        }
        Ok(())
    }

    #[inline(never)]
    fn generic_loop(&mut self, names: &[String], values: &[Expr], body: &Block) -> Result<()> {
        let base = self.top;
        let outer = self.exits.len();
        let nlocals = self.locals.len();
        self.adjust(values, base, 4)?;
        self.register(base + 2 + names.len().max(3))?;
        self.top = base + 3 + names.len();
        for (i, name) in names.iter().enumerate() {
            self.locals.push((name.clone(), base + 3 + i));
        }
        let prep = self.reserve_jump()?;
        let previous = self.inside_closing_scope;
        self.inside_closing_scope = true;
        let first_child = self.proto.protos.len();
        self.scope(body)?;
        self.inside_closing_scope = previous;
        if self.captures_since(first_child) {
            self.emit(Op::Close, base + 3, 0, 0)?;
        }
        let (header, back) = lowering::loop_words(byte(base)?, prep, self.proto.code.len(), true)
            .ok_or("bytecode index out of range")?;
        self.proto.code[prep] = header;
        self.emit(Op::Tforcall, base, 0, names.len())?;
        self.proto.code.push(back);
        self.finish_loop(outer)?;
        self.emit(Op::Close, base, 0, 0)?;
        self.end_locals(base);
        self.locals.truncate(nlocals);
        self.top = base;
        Ok(())
    }

    // Lua's open lists encode B=0. Otherwise the operand is the count plus one.
    fn list(&mut self, exprs: &[Expr], base: usize) -> Result<usize> {
        for (i, expr) in exprs.iter().enumerate() {
            if i + 1 == exprs.len() && self.multiple(expr, base + i, 0)? {
                return Ok(0);
            }
            self.expr(expr, base + i)?;
        }
        Ok(exprs.len() + 1)
    }

    fn adjust(&mut self, exprs: &[Expr], base: usize, count: usize) -> Result<()> {
        if count != 0 {
            self.register(base + count - 1)?;
        }
        for (i, expr) in exprs.iter().enumerate() {
            if i + 1 == exprs.len() {
                let arity = adjusted_arity(count, i).ok_or("bytecode operand overflow")?;
                if self.multiple(expr, base + i, arity)? {
                    return Ok(());
                }
            }
            self.expr(expr, base + i)?;
        }
        if exprs.len() < count {
            self.emit(Op::Loadnil, base + exprs.len(), count - exprs.len() - 1, 0)?;
        }
        Ok(())
    }

    fn varargs(&mut self, dest: usize, count: usize) -> Result<()> {
        let table = self.proto.flags == PF_VATAB;
        let reg = usize::from(self.proto.num_params);
        self.emit_k(Op::Vararg, dest, reg, count, table)
    }

    fn multiple(&mut self, expr: &Expr, base: usize, count: usize) -> Result<bool> {
        match expr {
            Expr::Call(..) | Expr::Method(..) => self.call(expr, base, count)?,
            Expr::Vararg => {
                self.register(base)?;
                self.varargs(base, count)?;
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    fn call(&mut self, expr: &Expr, base: usize, count: usize) -> Result<()> {
        let b = self.call_operands(expr, base)?;
        self.emit_call(expr, base, b, count, false)
    }

    fn emit_call(
        &mut self,
        expr: &Expr,
        base: usize,
        argc: usize,
        count: usize,
        tail: bool,
    ) -> Result<()> {
        let line = match expr {
            Expr::Call(_, _, line) | Expr::Method(_, _, _, line) => *line,
            _ => return Err("function call expected".into()),
        };
        let previous = self.line;
        self.flush_lines();
        self.line = line;
        self.emit_k(
            if tail { Op::Tailcall } else { Op::Call },
            base,
            argc,
            count,
            tail,
        )?;
        self.flush_lines();
        self.line = previous;
        Ok(())
    }

    fn call_operands(&mut self, expr: &Expr, base: usize) -> Result<usize> {
        let (args, offset) = match expr {
            Expr::Call(func, args, _) => {
                self.expr(func, base)?;
                (args, 1)
            }
            Expr::Method(obj, key, args, _) => {
                let mut next = base;
                let receiver = self.operand(obj, &mut next)?;
                self.register(base + 1)?;
                let k = self.name_constant(key);
                if can_emit_self(k, key.len()) {
                    self.emit(Op::SelfOp, base, receiver, k)?;
                } else {
                    // Keep the receiver intact if evaluating it used the call base.
                    self.register(base + 2)?;
                    self.load_index(base + 2, k)?;
                    self.emit(Op::Move, base + 1, receiver, 0)?;
                    self.emit(Op::Gettable, base, receiver, base + 2)?;
                }
                (args, 2)
            }
            _ => return Err("function call expected".into()),
        };
        let n = self.list(args, base + offset)?;
        Ok(if n == 0 { 0 } else { n + offset - 1 })
    }

    fn register(&mut self, dest: usize) -> Result<()> {
        self.proto.max_stack =
            frame_size(self.proto.max_stack, dest).ok_or("bytecode operand overflow")?;
        Ok(())
    }

    fn name_constant(&mut self, name: &str) -> usize {
        if self.literals.is_none()
            && let Some(index) = self.proto.constants.iter().position(
                |v| matches!(v, Constant::Bytes(bytes) if bytes.as_slice() == name.as_bytes()),
            )
        {
            return index;
        }
        self.intern(Constant::Bytes(name.as_bytes().to_vec().into()))
    }

    fn constant(&mut self, value: Constant) -> usize {
        if self.literals.is_none()
            && let Some(index) = self
                .proto
                .constants
                .iter()
                .position(|v| same_literal(v, &value))
        {
            return index;
        }
        self.intern(value)
    }

    // Both callers have checked for duplicates before a small-pool
    // insertion. The indexed pool checks for duplicates at entry().
    fn intern(&mut self, value: Constant) -> usize {
        const SMALL: usize = 8;
        let pool = &mut self.proto.constants;
        let index = pool.len();
        if index < SMALL {
            pool.push(value);
            return index;
        }
        self.intern_indexed(value)
    }

    // The constant pool never shrinks. Build a hash index once, when
    // a distinct constant first exceeds the small linear search.
    #[inline(never)]
    fn intern_indexed(&mut self, value: Constant) -> usize {
        let pool = &mut self.proto.constants;
        let literals = self.literals.get_or_insert_with(|| {
            let mut index = std::collections::HashMap::with_capacity(pool.len() + 1);
            for (i, v) in pool.iter().enumerate() {
                index.insert(Literal::from(v), i);
            }
            index
        });
        let key = Literal::from(&value);
        *literals.entry(key).or_insert_with(|| {
            let index = pool.len();
            pool.push(value);
            index
        })
    }

    fn load(&mut self, dest: usize, value: Constant) -> Result<()> {
        // Lua's signed Bx operand is biased by 65535. Avoid inserting
        // small numeric literals into the function's constant table.
        let immediate = match &value {
            Constant::Int(n) if (-65_535..=65_536).contains(n) => {
                Some((crate::opcode::Opcode::Loadi, *n))
            }
            Constant::Float(n)
                if (-65_535.0..=65_536.0).contains(n)
                    && n.fract() == 0.0
                    && n.to_bits() != (-0.0f64).to_bits() =>
            {
                Some((crate::opcode::Opcode::Loadf, *n as i64))
            }
            _ => None,
        };
        if let Some((name, n)) = immediate {
            self.proto.code.push(bx(name, dest, (n + 65_535) as usize)?);
            return Ok(());
        }
        let index = self.constant(value);
        self.load_index(dest, index)
    }

    fn load_index(&mut self, dest: usize, index: usize) -> Result<()> {
        let (load, extra) = constant_words(dest, index).ok_or(if dest >= 255 {
            "bytecode operand overflow"
        } else {
            "too many constants"
        })?;
        self.proto.code.push(load.0);
        if let Some(extra) = extra {
            self.proto.code.push(extra.0);
        }
        Ok(())
    }

    // Lua 5.5 uses a 6-bit vB and a 10-bit vC for table sizes and
    // SETLIST offsets. NEWTABLE always consumes the following EXTRAARG.
    fn table_instruction(
        &mut self,
        new: bool,
        dest: usize,
        count: usize,
        offset: usize,
    ) -> Result<()> {
        let offset = u32::try_from(offset).map_err(|_| "table too large")?;
        let (word, suffix) = Instruction::table_words(new, byte(dest)?, byte(count)?, offset)
            .ok_or("table count overflow")?;
        self.proto.code.push(word.0);
        if let Some(extra) = suffix {
            self.proto.code.push(extra.0);
        }
        Ok(())
    }

    // A literal key can travel in the opcode itself. All other keys must
    // still be evaluated once before the value expression.
    fn key_operand(&mut self, key: &Expr) -> Option<(Op, usize)> {
        let key = key.fallthrough_operand();
        if let Expr::Bytes(s) = key
            && s.len() <= crate::chunk::MAX_SHORT_STRING
        {
            let index = self.constant(Constant::Bytes(s.clone()));
            return short_constant(index).then_some((Op::Setfield, index));
        }
        key.immediate_key().map(|i| (Op::Seti, usize::from(i)))
    }

    fn folded_number(expr: &Expr) -> Option<Constant> {
        match expr.numeric_constant()? {
            crate::Value::Int(i) => Some(Constant::Int(i)),
            crate::Value::Float(f) => Some(Constant::Float(f)),
            _ => None,
        }
    }

    // SET* can embed an 8-bit constant index. The key has already been
    // evaluated, so no key temporary is overwritten when C needs a register.
    fn store_field(
        &mut self,
        op: Op,
        table: usize,
        key: usize,
        value: &Expr,
        next: usize,
    ) -> Result<()> {
        let literal = match value {
            Expr::Bytes(s) => Some(Constant::Bytes(s.clone())),
            Expr::Bool(b) => Some(Constant::Bool(*b)),
            Expr::Nil => Some(Constant::Nil),
            _ => Self::folded_number(value),
        };
        if let Some(literal) = literal {
            let k = self.constant(literal);
            if short_constant(k) {
                return self.emit_k(op, table, key, k, true);
            }
        }
        let mut next = next;
        let reg = self.operand(value, &mut next)?;
        self.emit(op, table, key, reg)
    }

    fn constructor(&mut self, fields: &[(Option<Expr>, Expr)], dest: usize) -> Result<()> {
        let array = fields.iter().filter(|(key, _)| key.is_none()).count();
        let hash = fields.len() - array;
        let open = matches!(
            fields.last(),
            Some((None, Expr::Call(..) | Expr::Method(..) | Expr::Vararg))
        );
        let (bits, fixed) = constructor_hints(hash, array, open).ok_or("table too large")?;
        self.table_instruction(true, dest, bits, fixed)?;
        // Match maxtostore in Lua's lparser.c. Keep list values in
        // order across record fields and release registers per batch.
        let batch = crate::compiler::constructor_batch(255 - (dest + 1));
        let mut stored = 0;
        let mut pending = 0;
        for (i, (key, value)) in fields.iter().enumerate() {
            let next = dest + 1 + pending;
            if let Some(key) = key {
                if let Some((store, index)) = self.key_operand(key) {
                    self.store_field(store, dest, index, value, next)?;
                } else {
                    let mut next = next;
                    let index = self.operand(key, &mut next)?;
                    self.store_field(Op::Settable, dest, index, value, next)?;
                }
            } else if i + 1 == fields.len() && self.multiple(value, next, 0)? {
                // Publishing open results continues on the final call
                // line when the closing brace shares that line.
                let previous = self.line;
                if let Expr::Call(_, _, line) | Expr::Method(_, _, _, line) = value {
                    self.line = *line;
                }
                self.table_instruction(false, dest, 0, stored)?;
                if self.line != previous {
                    self.flush_lines();
                    self.line = previous;
                }
                pending = 0;
            } else {
                self.expr(value, next)?;
                pending += 1;
                if pending == batch {
                    self.table_instruction(false, dest, pending, stored)?;
                    stored += pending;
                    pending = 0;
                }
            }
        }
        if pending != 0 {
            self.table_instruction(false, dest, pending, stored)?;
        }
        Ok(())
    }

    fn chain(&mut self, first: &Expr, steps: &[(&'static str, Expr)], dest: usize) -> Result<()> {
        self.expr(first, dest)?;
        for (op, rhs) in steps {
            if matches!(*op, "and" | "or") {
                self.emit_k(Op::Test, dest, 0, 0, *op == "or")?;
                let skip = self.reserve_jump()?;
                self.expr(rhs, dest)?;
                self.patch(skip)?;
            } else {
                self.expr(rhs, dest + 1)?;
                self.binary(op, dest, dest, dest + 1)?;
            }
        }
        Ok(())
    }

    // Both operands produce booleans under NOT, so De Morgan preserves
    // the selected value as well as short-circuiting and evaluation order.
    fn logical_not(&mut self, expr: &Expr, dest: usize) -> Result<()> {
        if let Some(b) = Self::literal_truth(expr) {
            return self.emit(if b { Op::Loadfalse } else { Op::Loadtrue }, dest, 0, 0);
        }
        match expr.unparen() {
            Expr::Binary(op @ ("and" | "or"), left, right, None) => {
                self.logical_not(left, dest)?;
                self.emit_k(Op::Test, dest, 0, 0, *op == "and")?;
                let skip = self.reserve_jump()?;
                self.logical_not(right, dest)?;
                self.patch(skip)
            }
            Expr::Unary("not", inner)
                if matches!(
                    inner.unparen(),
                    Expr::Binary("==" | "~=" | "<" | "<=" | ">" | ">=", ..)
                ) =>
            {
                self.expr(inner, dest)
            }
            _ => {
                let mut next = dest;
                let source = self.operand(expr, &mut next)?;
                self.emit(Op::Not, dest, source, 0)
            }
        }
    }

    fn expr(&mut self, expr: &Expr, dest: usize) -> Result<()> {
        self.register(dest)?;
        if matches!(expr, Expr::Unary(..) | Expr::Binary(..) | Expr::Chain(..))
            && let Some(n) = Self::folded_number(expr)
        {
            return self.load(dest, n);
        }
        match expr {
            Expr::Nil => self.emit(Op::Loadnil, dest, 0, 0),
            Expr::Bool(b) => self.emit(if *b { Op::Loadtrue } else { Op::Loadfalse }, dest, 0, 0),
            Expr::Int(i) => self.load(dest, Constant::Int(*i)),
            Expr::Float(f) => self.load(dest, Constant::Float(*f)),
            Expr::Bytes(s) => self.load(dest, Constant::Bytes(s.clone())),
            Expr::Var(_) => {
                let mut next = dest;
                let place = self.place(expr, &mut next)?;
                self.read(dest, place)
            }
            Expr::Vararg => self.varargs(dest, 2),
            Expr::Paren(inner) => self.expr(inner, dest),
            Expr::Table(fields) => self.constructor(fields, dest),
            Expr::Index(table, key) if matches!(table.as_ref(), Expr::Var(v) if self.hidden_argument(v)) =>
            {
                self.expr(key, dest)?;
                self.emit(Op::Getvarg, dest, usize::from(self.proto.num_params), dest)
            }
            Expr::Index(..) => {
                let mut next = dest;
                let place = self.place(expr, &mut next)?;
                self.read(dest, place)
            }
            Expr::Unary("not", value) => self.logical_not(value, dest),
            Expr::Unary(op, value) => {
                // Unary instructions read B before writing A. A bare
                // local already occupies a valid source register.
                let mut next = dest;
                let source = self.operand(value, &mut next)?;
                let name = match *op {
                    "-" => Op::Unm,
                    "~" => Op::Bnot,
                    "#" => Op::Len,
                    _ => return Err("unknown unary operator".into()),
                };
                self.emit(name, dest, source, 0)
            }
            Expr::Chain(first, steps) => self.chain(first, steps, dest),
            Expr::Concat(parts) => {
                if parts.len() < 2 {
                    return Err("invalid concatenation".into());
                }
                for (i, part) in parts.iter().enumerate() {
                    self.expr(part, dest + i)?;
                }
                self.emit(Op::Concat, dest, parts.len(), 0)
            }
            Expr::Binary(op, left, right, span) => {
                if span.is_none() && self.comparison(op, left, right, true, dest)? {
                    self.proto.code.extend(lowering::boolean_words(byte(dest)?));
                    return Ok(());
                }
                if self.local_math(expr, dest)? {
                    return Ok(());
                }
                if span.is_none()
                    && let Some(event) = Self::arithmetic(op)
                {
                    if self.constant_math(op, event, left, right, dest)? {
                        return Ok(());
                    }
                    let mut next = dest;
                    let lhs = self.operand(left, &mut next)?;
                    let rhs = self.operand(right, &mut next)?;
                    return self.register_math(event, dest, lhs, rhs);
                }
                if let Some((line, _)) = span {
                    self.flush_lines();
                    self.line = *line;
                }
                let mut next = dest;
                let lhs = if *op == ".." {
                    self.expr(left, dest)?;
                    next += 1;
                    dest
                } else {
                    self.operand(left, &mut next)?
                };
                if matches!(*op, "and" | "or") {
                    if lhs == dest {
                        self.emit_k(Op::Test, dest, 0, 0, *op == "or")?;
                    } else {
                        self.emit_k(Op::Testset, dest, lhs, 0, *op == "or")?;
                    }
                    let skip = self.reserve_jump()?;
                    self.expr(right, dest)?;
                    return self.patch(skip);
                }
                if let Some((_, line)) = span {
                    self.flush_lines();
                    self.line = *line;
                }
                self.expr(right, next)?;
                if let Some((line, _)) = span {
                    self.flush_lines();
                    self.line = *line;
                }
                self.binary(op, dest, lhs, next)?;
                if let Some((_, line)) = span {
                    self.flush_lines();
                    self.line = *line;
                }
                Ok(())
            }
            Expr::Call(..) | Expr::Method(..) => self.call(expr, dest, 2),
            Expr::Function(params, vararg, body, info) => {
                self.closure(params, vararg.as_deref(), body, info, dest)
            }
        }
    }

    // Use an immediate or short constant index only when the fallback
    // can encode the original event, sign and operand order exactly.
    fn constant_math(
        &mut self,
        op: &str,
        event: usize,
        left: &Expr,
        right: &Expr,
        dest: usize,
    ) -> Result<bool> {
        let (operand, value, flip) = if let Some(n) = Self::folded_number(right) {
            (left, n, false)
        } else if matches!(op, "+" | "*" | "&" | "|" | "~" | "<<")
            && let Some(n) = Self::folded_number(left)
        {
            (right, n, true)
        } else {
            return Ok(false);
        };
        if let Constant::Int(i) = value
            && let Some(encoded) = lowering::immediate(event, flip, i)
        {
            let mut next = dest;
            let reg = self.operand(operand, &mut next)?;
            lowering::emit_immediate(&mut self.proto.code, encoded, byte(dest)?, byte(reg)?);
            return Ok(true);
        }
        let Some(event) = lowering::indexed_event(event, flip, matches!(value, Constant::Int(_)))
        else {
            return Ok(false);
        };
        let index = self.constant(value);
        if !short_constant(index) {
            return Ok(false);
        }
        let mut next = dest;
        let reg = self.operand(operand, &mut next)?;
        let (word, helper) =
            lowering::indexed_pair(event, flip, byte(dest)?, byte(reg)?, byte(index)?);
        self.proto.code.push(word);
        self.proto.code.push(helper);
        Ok(true)
    }

    fn register_math(&mut self, event: usize, dest: usize, lhs: usize, rhs: usize) -> Result<()> {
        if !lowering::emit_register(
            &mut self.proto.code,
            event,
            byte(dest)?,
            byte(lhs)?,
            byte(rhs)?,
        ) {
            return Err("unknown arithmetic event".into());
        }
        Ok(())
    }

    fn arithmetic(op: &str) -> Option<usize> {
        Some(match op {
            "+" => 6,
            "-" => 7,
            "*" => 8,
            "%" => 9,
            "^" => 10,
            "/" => 11,
            "//" => 12,
            "&" => 13,
            "|" => 14,
            "~" => 15,
            "<<" => 16,
            ">>" => 17,
            _ => return None,
        })
    }

    // Read lexical registers directly when neither operand has observable
    // evaluation. A single store may alias either operand. The slow path
    // still receives the original operands and metamethod event.
    fn local_math(&mut self, expr: &Expr, dest: usize) -> Result<bool> {
        let Expr::Binary(op, left, right, None) = expr else {
            return Ok(false);
        };
        let Some(event) = Self::arithmetic(op) else {
            return Ok(false);
        };
        let local = |value: &Expr| match value.unparen() {
            Expr::Var(name) => self.local(name),
            _ => None,
        };
        match (local(left), local(right)) {
            (Some(lhs), Some(rhs)) => {
                self.register_math(event, dest, lhs, rhs)?;
                Ok(true)
            }
            // constant_math emits only when the other operand folds to
            // a number. The remaining input is already a local, so no
            // temporary can overwrite the destination before MMBIN*.
            (Some(_), None) | (None, Some(_)) => self.constant_math(op, event, left, right, dest),
            (None, None) => Ok(false),
        }
    }

    fn binary(&mut self, op: &str, reg: usize, lhs: usize, rhs: usize) -> Result<()> {
        if op == ".." {
            return self.emit(Op::Concat, reg, 2, 0);
        }
        let Some(event) = Self::arithmetic(op) else {
            let word = lowering::relation(op, byte(lhs)?, byte(rhs)?, true)
                .ok_or("unknown binary operator")?;
            self.proto.code.push(word);
            self.proto.code.extend(lowering::boolean_words(byte(reg)?));
            return Ok(());
        };
        self.register_math(event, reg, lhs, rhs)
    }
}

/// Emit the main prototype with an external _ENV upvalue and hidden varargs.
pub fn generate(block: &Block) -> Result<Proto> {
    lower(block, None, None)
}

/// Compile source with statement-level line records and lexical upvalue names.
/// The caller supplies the Lua chunk name, including its '@' or '=' prefix.
pub fn compile_chunk(source: &[u8], name: &[u8]) -> Result<Proto> {
    let (block, lines) = crate::compiler::parse(source)?;
    lower(&block, Some(&lines), Some(name.to_vec()))
}

fn main_generator(lines: Option<&[u32]>, source: Option<Vec<u8>>) -> Generator<'_> {
    Generator {
        children: Vec::new(),
        literals: Default::default(),
        debug_slots: Vec::new(),
        indexed_vararg: None,
        lines,
        line: u32::from(lines.is_some()),
        previous_line: 0,
        last_line: 0,
        labels: Vec::new(),
        proto: Proto {
            source,
            flags: PF_VAHID,
            max_stack: 2,
            upvalues: vec![Upvalue {
                in_stack: true,
                index: 0,
                kind: 0,
            }],
            ..Proto::default()
        },
        top: 0,
        locals: Vec::new(),
        exits: Vec::new(),
        inside_closing_scope: false,
        captured: vec!["_ENV".to_owned()],
        outer: Default::default(),
    }
}

pub(crate) fn lower(
    block: &Block,
    info: Option<&FunctionLines>,
    source: Option<Vec<u8>>,
) -> Result<Proto> {
    Ok(lower_main(block, info, source)?.proto)
}

pub(crate) fn lower_main(
    block: &Block,
    info: Option<&FunctionLines>,
    source: Option<Vec<u8>>,
) -> Result<Lowered> {
    let mut generator = main_generator(info.map(|info| info.statements.as_slice()), source);
    generator.reserve_body();
    generator.emit(Op::Varargprep, 0, 0, 0)?;
    // As for nested functions, the implicit return still sees locals.
    generator.statements(block, false)?;
    if !generator.exits.is_empty() {
        return Err("break outside loop".into());
    }
    generator.line = info.map_or(0, |info| info.return_line);
    generator.return_values(generator.top, 1)?;
    generator.specialize_returns()?;
    generator.thread_jumps()?;
    Ok(generator.finish())
}

#[cfg(kani)]
#[path = "codegen_proofs.rs"]
mod verification;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::compile;

    #[test]
    fn source_identifiers_share_one_scanner_owner() -> Result<()> {
        use std::rc::Rc;
        for n in [40, 41, 257] {
            let name = "z".repeat(n);
            let label = Rc::new(name.as_bytes().to_vec());
            let text =
                format!("local {name} = '{name}' return function() return {name}, '{name}' end");
            let mut prior = None;
            for _ in 0..2 {
                let (body, (lines, ids), _) = crate::compiler::parse_bounded(
                    text.as_bytes(),
                    Some(label.clone()),
                    false,
                    false,
                )?;
                let lowered = lower_main(&body, Some(&lines), Some((*label).clone()))?;
                let (proto, root) = lowered.into_source(&lines, &ids);
                let child = &root.children()[0];
                if n == 40 {
                    assert!(ids.is_none());
                    assert!(root.names.is_empty() && child.names.is_empty());
                    continue;
                }
                assert_eq!(root.names.len(), 2);
                assert_eq!(child.names.len(), 2);
                let owner = &root.names[1];
                assert!(Rc::ptr_eq(&root.names[0], &label));
                assert!(Rc::ptr_eq(&child.names[0], &label));
                assert!(!Rc::ptr_eq(owner, &label));
                assert!(Rc::ptr_eq(owner, &child.names[1]));
                for p in [&proto, &proto.protos[0]] {
                    assert!(
                        p.constants
                            .iter()
                            .any(|c| matches!(c, Constant::Bytes(s) if Rc::ptr_eq(owner, s)))
                    );
                }
                if let Some(previous) = prior.replace(owner.clone()) {
                    assert!(!Rc::ptr_eq(owner, &previous));
                }
            }
        }
        Ok(())
    }

    #[test]
    fn closing_register_suffixes_moves_only_their_names() {
        for gap in [0, 2, 3] {
            let mut generator = main_generator(Some(&[]), None);
            generator.locals.push(("outer".to_owned(), 0));
            generator.begin_locals();
            let outer = generator.locals[0].0.as_ptr();
            generator.proto.code.push(0);
            generator.locals.push(("inner".to_owned(), gap + 1));
            generator.locals.push(("inner".to_owned(), gap + 2));
            let first = generator.locals[1].0.as_ptr();
            let second = generator.locals[2].0.as_ptr();
            generator.begin_locals();
            generator.proto.code.push(0);
            generator.end_locals(1);
            generator.locals.truncate(1);
            assert_eq!(generator.local("outer"), Some(0));
            generator.proto.code.push(0);
            let locals = generator.finish().proto.debug.locals;
            assert_eq!(locals.len(), gap + 3);
            for (index, original) in [(0, outer), (gap + 1, first), (gap + 2, second)] {
                let name = locals[index].name.as_deref().unwrap();
                assert_eq!(name.as_ptr(), original);
            }
            for local in &locals[1..1 + gap] {
                assert_eq!(local.name.as_deref(), Some(b"(for state)".as_slice()));
            }
            assert_eq!((locals[0].start_pc, locals[0].end_pc), (0, 3));
            assert!(locals[1..].iter().all(|l| (l.start_pc, l.end_pc) == (1, 2)));
        }
    }

    #[test]
    fn finishing_a_prototype_moves_capture_bytes_in_order() {
        let mut generator = main_generator(None, None);
        let mut second = String::with_capacity(128);
        second.push_str("other");
        generator.captured.push(second);
        let first = generator.captured[0].as_ptr();
        let second = generator.captured[1].as_ptr();
        let lowered = generator.finish();
        let names = &lowered.proto.debug.upvalue_names;
        assert_eq!(names.len(), 2);
        for (entry, (original, text)) in names.iter().zip([(first, "_ENV"), (second, "other")]) {
            let bytes = entry.as_deref().unwrap();
            assert_eq!(bytes, text.as_bytes());
            assert_eq!(bytes.as_ptr(), original);
        }
    }

    #[test]
    fn line_reservations_allow_dense_code_and_sparse_bodies() -> Result<()> {
        let dense = format!("return {}", ["1"; 60].join(","));
        let sparse = format!("{} return 2", "do end ".repeat(100));
        for source in [dense.as_bytes(), sparse.as_bytes(), b""] {
            let actual = compile_chunk(source, b"=reserve")?;
            let baseline = generate(&compile(source)?)?;
            assert_eq!(actual.code, baseline.code);
            assert_eq!(actual.debug.line_deltas.len(), actual.code.len());
        }
        Ok(())
    }

    #[test]
    fn string_comparisons_against_upvalues_use_pool_operands() -> Result<()> {
        let proto = compile_chunk(
            br#"
                local function make(kind)
                    return function()
                        if kind == 'index' then return true end
                        if 'explicit' ~= kind then return false end
                        return nil
                    end
                end
                return make
            "#,
            b"=upvalue-string-comparison",
        )?;
        let nested = &proto.protos[0].protos[0];
        let mut strings = Vec::new();
        for pair in nested.code.windows(2) {
            let load = Instruction(pair[0]);
            let compare = Instruction(pair[1]);
            if compare.name()? == "EQK" {
                assert_eq!(load.name()?, "GETUPVAL");
                assert_eq!(compare.a(), load.a());
                let Constant::Bytes(text) = &nested.constants[compare.b()] else {
                    panic!("expected a string comparison operand");
                };
                strings.push((text.as_slice(), compare.k()));
            }
        }
        assert_eq!(
            strings,
            vec![(b"index".as_slice(), false), (b"explicit".as_slice(), true)]
        );
        assert!(
            !nested
                .code
                .iter()
                .any(|&word| matches!(Instruction(word).opcode(), Ok(Op::Loadk | Op::Loadkx)))
        );
        Ok(())
    }

    #[test]
    fn captured_scalar_comparisons_share_one_scratch_register() -> Result<()> {
        let proto = compile_chunk(
            br#"
                local function make(kind)
                    return function()
                        if kind == nil then return true end
                        if false ~= kind then return false end
                        if -127 < kind then return true end
                        if kind <= 128 then return false end
                        if kind == -128 then return true end
                    end
                end
                return make
            "#,
            b"=captured-scalar-comparisons",
        )?;
        let nested = &proto.protos[0].protos[0];
        let mut comparisons = vec![];
        for pair in nested.code.windows(2) {
            let load = Instruction(pair[0]);
            let compare = Instruction(pair[1]);
            match compare.opcode()? {
                Op::Eqk | Op::Gti | Op::Lei => {
                    assert_eq!(load.opcode()?, Op::Getupval);
                    assert_eq!(load.a(), compare.a());
                    assert_eq!(load.b(), 0);
                    comparisons.push(compare);
                }
                _ => {}
            }
        }
        let [nil, boolean, minimum, maximum, pooled] = comparisons.as_slice() else {
            panic!("expected five captured comparisons");
        };
        assert_eq!(nested.constants[nil.b()], Constant::Nil);
        assert!(!nil.k());
        assert_eq!(nested.constants[boolean.b()], Constant::Bool(false));
        assert!(boolean.k());
        assert_eq!(
            (minimum.opcode()?, minimum.sb(), minimum.c()),
            (Op::Gti, -127, 0)
        );
        assert_eq!(
            (maximum.opcode()?, maximum.sb(), maximum.c()),
            (Op::Lei, 128, 0)
        );
        assert_eq!(nested.constants[pooled.b()], Constant::Int(-128));
        assert!(!nested.code.iter().any(|&word| matches!(
            Instruction(word).opcode(),
            Ok(Op::Loadk | Op::Loadkx | Op::Loadi)
        )));
        Ok(())
    }

    #[test]
    fn negated_comparison_materializes_one_boolean() -> Result<()> {
        for (op, predicate) in [
            ("==", false),
            ("~=", true),
            ("<", true),
            ("<=", true),
            (">", false),
            (">=", false),
        ] {
            let source = format!(
                "local function single(a,b) return not (a {op} b) end
                 local function double(a,b) return not not (a {op} b) end
                 return single(1,2), double(1,2)"
            );
            let proto = compile_chunk(source.as_bytes(), b"=negated-comparison")?;
            for (child, single) in proto.protos.iter().zip([true, false]) {
                let words: Vec<_> = child.code.iter().copied().map(Instruction).collect();
                let [load, compare, jump, no, yes, next, ..] = words.as_slice() else {
                    panic!("expected a materialized comparison");
                };
                assert_eq!((load.opcode()?, load.a(), load.b()), (Op::Move, 2, 1));
                assert!(matches!(compare.opcode()?, Op::Eq | Op::Lt | Op::Le));
                assert_eq!((jump.opcode()?, jump.sj()), (Op::Jmp, 1));
                assert_eq!((no.opcode()?, no.a()), (Op::Lfalseskip, 2));
                assert_eq!((yes.opcode()?, yes.a()), (Op::Loadtrue, 2));
                if single {
                    assert_eq!((next.opcode()?, next.a(), next.b()), (Op::Not, 2, 2));
                    assert_eq!((words[6].opcode()?, words[6].a()), (Op::Return1, 2));
                } else {
                    assert_eq!((next.opcode()?, next.a()), (Op::Return1, 2));
                }
            }
            let out = crate::Lua::new().run_bytecode(&crate::chunk::dump(&proto, true)?)?;
            assert_eq!(
                out,
                [
                    crate::Value::Bool(!predicate),
                    crate::Value::Bool(predicate)
                ]
            );
        }
        Ok(())
    }

    #[test]
    fn negated_comparison_preserves_observable_order() -> Result<()> {
        let source = br#"
            local trace = ''
            local meta = {__lt = function(a, b)
                trace = trace .. a.name .. b.name
                return ''
            end}
            local function left()
                trace = trace .. 'L'
                return setmetatable({name='a'}, meta)
            end
            local function right()
                trace = trace .. 'R'
                return setmetatable({name='b'}, meta)
            end
            local function fail()
                trace = trace .. 'F'
                error('left failed')
            end
            local single = not (left() > right())
            local double = not not (left() > right())
            local disjunction = not ((left() > right()) or fail())
            local conjunction = not ((right() == left()) and fail())
            local ok = pcall(function() return not not (fail() > right()) end)
            return single, double, disjunction, conjunction, ok, trace
        "#;
        use crate::Value::{self, Bool};
        let proto = compile_chunk(source, b"=negated-comparison-order")?;
        let out = crate::Lua::new().run_bytecode(&crate::chunk::dump(&proto, true)?)?;
        assert_eq!(out, crate::Lua::new().run(source)?);
        assert_eq!(
            out,
            [
                Bool(false),
                Bool(true),
                Bool(false),
                Bool(true),
                Bool(false),
                Value::bytes(b"LRbaLRbaLRbaRLF".to_vec())
            ]
        );
        Ok(())
    }

    #[test]
    fn logical_locals_feed_conditions_and_fixed_returns() -> Result<()> {
        let source = br#"
            local function either(x, y, fallback)
                local value = x or y
                if value then return value end
                return fallback
            end
            return either(0, 'right', 'fallback'),
                   either(false, '', 'fallback'),
                   either(nil, false, 'fallback')
        "#;
        let proto = compile_chunk(source, b"=logical-local-condition")?;
        let nested = &proto.protos[0];
        let words: Vec<_> = nested.code.iter().copied().map(Instruction).collect();
        let [testset, skip_right, copy, test, skip_return, yes, no, ..] = words.as_slice() else {
            panic!("expected short-circuit condition and two returns");
        };
        assert_eq!(
            (testset.opcode()?, testset.a(), testset.b(), testset.k()),
            (Op::Testset, 3, 0, true)
        );
        assert_eq!((skip_right.opcode()?, skip_right.sj()), (Op::Jmp, 1));
        assert_eq!((copy.opcode()?, copy.a(), copy.b()), (Op::Move, 3, 1));
        assert_eq!((test.opcode()?, test.a(), test.k()), (Op::Test, 3, false));
        assert_eq!((skip_return.opcode()?, skip_return.sj()), (Op::Jmp, 1));
        assert_eq!((yes.opcode()?, yes.a(), yes.b()), (Op::Return1, 3, 2));
        assert_eq!((no.opcode()?, no.a(), no.b()), (Op::Return1, 2, 2));
        let out = crate::Lua::new().run_bytecode(&crate::chunk::dump(&proto, true)?)?;
        assert_eq!(out, crate::Lua::new().run(source)?);
        assert_eq!(
            out,
            [
                crate::Value::Int(0),
                crate::Value::bytes(b"".to_vec()),
                crate::Value::bytes(b"fallback".to_vec())
            ]
        );
        Ok(())
    }

    #[test]
    fn logical_return_skips_rhs_and_keeps_each_selected_value() -> Result<()> {
        let source = br#"
            local seen = 0
            local function fail() error('unexpected right operand') end
            local function mark(n)
                seen = seen * 10 + n
                return n, 'extra'
            end
            local function values()
                return false and fail(), nil and fail(), 0 or fail(), '' or fail(),
                       true and mark(1), false or mark(2)
            end
            local a, b, c, d, e, f, g = values()
            if (false or b) and fail() then error('unexpected condition') end
            return a, b, c, d, e, f, g, seen, not (nil and fail()), not (0 or fail())
        "#;
        use crate::Value::{self, Bool, Int, Nil};
        let proto = compile_chunk(source, b"=logical-return-effects")?;
        let out = crate::Lua::new().run_bytecode(&crate::chunk::dump(&proto, true)?)?;
        assert_eq!(out, crate::Lua::new().run(source)?);
        assert_eq!(
            out,
            [
                Bool(false),
                Nil,
                Int(0),
                Value::bytes(b"".to_vec()),
                Int(1),
                Int(2),
                Nil,
                Int(12),
                Bool(true),
                Bool(false)
            ]
        );
        Ok(())
    }

    #[test]
    fn captured_float_comparisons_match_reference_forms() -> Result<()> {
        for (condition, expected, operand, float_bit, values) in [
            ("x == 1.0", Op::Eqi, 1, 1, [1, 0, 0, 0]),
            ("-127.0 < x", Op::Gti, -127, 1, [1, 1, 1, 0]),
            ("x <= 128.0", Op::Lei, 128, 1, [1, 1, 1, 0]),
            ("x == 0.0", Op::Eqi, 0, 1, [0, 1, 0, 0]),
            ("x == 0.5", Op::Eqk, 0, 0, [0, 0, 1, 0]),
            ("x == 129.0", Op::Eqk, 0, 0, [0, 0, 0, 0]),
            ("x == -128.0", Op::Eqk, 0, 0, [0, 0, 0, 0]),
            ("0.5 >= x", Op::Le, 0, 0, [0, 1, 1, 0]),
            ("x ~= -0.0", Op::Eq, 0, 0, [1, 0, 1, 1]),
            ("x == 0.0/0.0", Op::Eq, 0, 0, [0, 0, 0, 0]),
        ] {
            let source = format!(
                "local function make(x)
                    return function()
                        if {condition} then return 1 end
                        return 0
                    end
                end
                return make(1)(), make(0)(), make(0.5)(), make(0.0/0.0)()"
            );
            let p = compile_chunk(source.as_bytes(), b"=captured-float-comparisons")?;
            let nested = &p.protos[0].protos[0];
            let compare_at = nested
                .code
                .iter()
                .position(|&word| {
                    matches!(
                        Instruction(word).opcode(),
                        Ok(Op::Eq
                            | Op::Lt
                            | Op::Le
                            | Op::Eqk
                            | Op::Eqi
                            | Op::Lti
                            | Op::Lei
                            | Op::Gti
                            | Op::Gei)
                    )
                })
                .expect("expected a float comparison");
            let compare = Instruction(nested.code[compare_at]);
            assert_eq!(compare.opcode()?, expected, "{condition}");
            assert_eq!(compare.c(), float_bit, "{condition}");
            if matches!(expected, Op::Eqi | Op::Gti | Op::Lei | Op::Eqk) {
                let capture = Instruction(nested.code[compare_at - 1]);
                assert_eq!(compare_at, 1, "{condition}");
                assert_eq!(capture.opcode()?, Op::Getupval, "{condition}");
                assert_eq!(capture.a(), compare.a(), "{condition}");
                if expected == Op::Eqk {
                    assert!(matches!(nested.constants[compare.b()], Constant::Float(_)));
                } else {
                    assert_eq!(compare.sb(), operand, "{condition}");
                }
                assert_eq!(Instruction(nested.code[compare_at + 1]).opcode()?, Op::Jmp);
            }
            crate::validate::validate(&p)?;
            let out = crate::Lua::new().run_bytecode(&crate::chunk::dump(&p, true)?)?;
            assert_eq!(out, values.map(crate::Value::Int), "{condition}");
        }
        Ok(())
    }

    #[test]
    fn captured_comparison_uses_registers_after_the_short_pool() -> Result<()> {
        let literals = (0..256)
            .map(|i| format!("'pool-{i}'"))
            .collect::<Vec<_>>()
            .join(",");
        for (source_literal, expected_load) in [
            ("nil", Op::Loadnil),
            ("false", Op::Loadfalse),
            ("-128", Op::Loadi),
            ("1234567", Op::Loadk),
            ("0.25", Op::Loadk),
            ("'overflow'", Op::Loadk),
        ] {
            let source = format!(
                "local function make(kind)
                    return function()
                        local t = {{{literals}}}
                        if kind == {source_literal} then return t end
                    end
                end
                return make"
            );
            let proto = compile_chunk(source.as_bytes(), b"=captured-wide-pool")?;
            let nested = &proto.protos[0].protos[0];
            let Some(pair) = nested
                .code
                .windows(3)
                .find(|triple| matches!(Instruction(triple[2]).opcode(), Ok(Op::Eq)))
            else {
                panic!("expected a register comparison for {source_literal}");
            };
            let capture = Instruction(pair[0]);
            let literal = Instruction(pair[1]);
            let compare = Instruction(pair[2]);
            assert_eq!(capture.opcode()?, Op::Getupval);
            assert_eq!(literal.opcode()?, expected_load);
            assert_eq!((compare.a(), compare.b()), (capture.a(), literal.a()));
            assert_ne!(capture.a(), literal.a());
            match source_literal {
                "-128" => assert_eq!(literal.sbx(), -128),
                "1234567" => {
                    assert!(literal.bx() >= 256);
                    assert_eq!(nested.constants[literal.bx()], Constant::Int(1234567));
                }
                "0.25" => {
                    assert!(literal.bx() >= 256);
                    assert_eq!(nested.constants[literal.bx()], Constant::Float(0.25));
                }
                "'overflow'" => {
                    assert!(literal.bx() >= 256);
                    assert!(matches!(&nested.constants[literal.bx()],
                        Constant::Bytes(s) if s.as_slice() == b"overflow"));
                }
                _ => {}
            }
        }
        Ok(())
    }

    #[test]
    fn constant_and_register_boundaries_differ() -> Result<()> {
        assert!(short_constant(255) && !short_constant(256));
        assert_eq!(frame_size(10, 4), Some(10));
        assert_eq!(frame_size(10, 254), Some(255));
        for dest in [255, 256, usize::MAX] {
            assert_eq!(frame_size(255, dest), None);
            assert!(constant_words(dest, 0).is_none());
        }
        for i in [0, 255, 256, 131_071, 131_072, 33_554_431] {
            let (load, extra) = constant_words(254, i).ok_or("missing literal")?;
            assert_eq!(load.a(), 254);
            if i <= 131_071 {
                assert_eq!((load.name()?, load.bx(), extra), ("LOADK", i, None));
            } else {
                let extra = extra.ok_or("missing extension")?;
                assert_eq!((load.name()?, load.bx()), ("LOADKX", 0));
                assert_eq!((extra.name()?, extra.ax()), ("EXTRAARG", i));
            }
        }
        assert!(constant_words(0, 33_554_432).is_none());
        assert!(constant_words(0, usize::MAX).is_none());
        Ok(())
    }

    #[test]
    fn immediate_and_fallback_fields_preserve_sign() {
        for n in (-129..=130).chain([i64::MIN, i64::MAX]) {
            for negate in [true, false] {
                let encoded = immediate_pair(n, negate);
                let fast = if negate {
                    -i128::from(n)
                } else {
                    i128::from(n)
                };
                assert_eq!(
                    encoded.is_some(),
                    (-127..=128).contains(&n) && (-127..=128).contains(&fast)
                );
                if let Some((c, b)) = encoded {
                    assert_eq!(c as i128 - 127, fast);
                    assert_eq!(b as i64 - 127, n);
                }
            }
        }
    }

    #[test]
    fn fixed_arguments_are_visible_before_vararg_prep() -> Result<()> {
        let p = compile_chunk(
            b"local function f(a,b,...) local d,e end; return f",
            b"=debug-params",
        )?;
        let f = &p.protos[0];
        assert_eq!(Instruction(f.code[0]).name()?, "VARARGPREP");
        let visible: Vec<_> = f
            .debug
            .locals
            .iter()
            .filter(|v| v.start_pc == 0 && v.end_pc > 0)
            .filter_map(|v| v.name.as_deref())
            .collect();
        assert_eq!(visible, [b"a".as_slice(), b"b".as_slice()]);
        assert_eq!(f.debug.locals[2].start_pc, 1);
        Ok(())
    }

    #[test]
    fn locals_are_read_at_the_operation_but_upvalues_are_copied() -> Result<()> {
        // A bare local shares the cell changed by the call. Concatenation
        // uses consecutive temporary registers, preserving the old value.
        let src = br#"
            local n=1
            local function change() n=10; return 2 end
            assert(n+change()==12)
            n=1; assert((n)+change()==12)
            n=1; assert(n..
                change()=="12")
            n=1; assert(not (n<change()))
            n=1; assert(n +
                change()==12)
            local function captured()
                n=1; assert(n+change()==3)
                n=1; assert(n<change())
            end
            captured()
            n=1; local t={[n]=change()}
            assert(t[10]==2 and t[1]==nil)
            local a={key=4}
            local function key() a={key=9}; return 'key' end
            assert(a[key()]==9)
            local function indexed()
                a={key=4}; assert(a[key()]==9)
                a={key=4}; assert((a)[key()]==4)
                a={key=4}; a[key()]=7; assert(a.key==7)
            end
            indexed()
        "#;
        crate::Lua::new().run(src)?;
        let p = compile_chunk(src, b"=order")?;
        crate::validate::validate(&p)?;
        for strip in [false, true] {
            crate::Lua::new().run_bytecode(&crate::chunk::dump(&p, strip)?)?;
        }
        Ok(())
    }

    #[test]
    fn optimized_expressions_preserve_live_values_and_side_effects() -> Result<()> {
        for src in [
            // Comparisons that need a temporary register must not overwrite
            // the function or earlier arguments of the enclosing call.
            r#"local function f(a,b,c,d) assert(a=="first" and b and c and not d) end
               local x=17; f("first", x < 23.1, 2000 >= x, x > 300)"#,
            // A goto must not skip a nil store coalesced across its label.
            "local x,y=7,8; goto join; x=nil; ::join:: y=nil; assert(x==7 and y==nil)",
            "local a,b=1,2; a,b=b,a; assert(a==2 and b==1); local t={[1]=9}; t[b],b=a,b+1; assert(t[1]==2 and b==2)",
            r#"local k <const> = "field"
               local function f() local k <const> = k; return function(t) return t[k] end end
               assert(f()({field=4})==4)"#,
            r#"local n=0; local function tick() n=n+1 return n end
               assert(not (nil and tick())); assert(not (false or false))
               assert(not not (tick() < 3)); assert(n==1)"#,
            r#"local n=0; while true do
                 local x <close> = setmetatable({}, {__close=function() n=n+1 end})
                 if n==0 then break end
               end
               assert(n==1)"#,
        ] {
            let p = compile_chunk(src.as_bytes(), b"=optimized")?;
            crate::validate::validate(&p)?;
            crate::Lua::new().run(src.as_bytes())?;
            for strip in [false, true] {
                let mut vm = crate::Lua::new();
                vm.set_budget(Some(2_000));
                vm.run_bytecode(&crate::chunk::dump(&p, strip)?)?;
            }
        }
        Ok(())
    }

    #[test]
    fn arithmetic_assignment_keeps_aliased_local_live_for_fallback() -> Result<()> {
        let source = br#"local t
t=setmetatable({}, {
 __mul=function(a,b) assert(a==512 and b==t) return b end,
 __sub=function(a,b) assert(a==t and b==1) return 12 end
})
t=512*t
t=t-1
print(t)
"#;
        let p = compile_chunk(source, b"=alias")?;
        crate::validate::validate(&p)?;
        for name in ["MULK", "ADDI"] {
            let ins = p
                .code
                .iter()
                .copied()
                .map(Instruction)
                .find(|i| i.name() == Ok(name))
                .ok_or("expected arithmetic instruction")?;
            assert_eq!((ins.a(), ins.b()), (0, 0));
        }
        for strip in [false, true] {
            let mut vm = crate::Lua::new();
            vm.run_bytecode(&crate::chunk::dump(&p, strip)?)?;
            assert_eq!(vm.take_output(), b"12\n");
        }
        Ok(())
    }

    #[test]
    fn optimized_math_retains_exact_metamethod_operands() -> Result<()> {
        let src = br#"
            local t
            local function right(a,b) assert(a==t); return b end
            local function left(a,b) assert(b==t); return a end
            t=setmetatable({}, {__sub=right, __shl=right, __add=left, __mul=left, __band=left})
            assert(t-127==127 and t<<(-127)==-127)
            assert(128+t==128 and -4096*t==-4096 and (15&t)==15)
            assert(math.type(128.0+t)=="float")
        "#;
        let p = compile_chunk(src, b"=fallback")?;
        crate::validate::validate(&p)?;
        for name in ["ADDI", "SHRI", "MULK", "BANDK", "MMBINI", "MMBINK"] {
            assert!(
                p.code
                    .iter()
                    .any(|&word| Instruction(word).name() == Ok(name)),
                "{name}"
            );
        }
        crate::Lua::new().run(src)?;
        for strip in [false, true] {
            crate::Lua::new().run_bytecode(&crate::chunk::dump(&p, strip)?)?;
        }
        Ok(())
    }

    #[test]
    fn captured_write_and_read_match_proof_words() -> Result<()> {
        for (name, index) in [("x", 0), ("y", 1), ("f", 1)] {
            let source = format!(
                "local x,y=11,22
                local function f(v) x=v; return {name} end
                print(f(41)=={name},x)"
            );
            let p = compile_chunk(source.as_bytes(), b"=capture-return")?;
            crate::validate::validate(&p)?;
            let child = &p.protos[0];
            assert_eq!(
                child.code,
                [
                    Instruction::abc("SETUPVAL", 0, 0, 0, false)?.0,
                    Instruction::abc("GETUPVAL", 1, index, 0, false)?.0,
                    Instruction::abc("RETURN1", 1, 2, 0, false)?.0,
                    Instruction::abc("RETURN0", 1, 1, 0, false)?.0,
                ],
                "{source}"
            );
            assert!(p.code.iter().any(|w| {
                let i = Instruction(*w);
                i.name() == Ok("CLOSURE") && i.a() == 2 && i.bx() == 0
            }));
            assert!(p.code.windows(3).any(|words| {
                let copy = Instruction(words[0]);
                let argument = Instruction(words[1]);
                let call = Instruction(words[2]);
                copy.name() == Ok("MOVE")
                    && copy.b() == 2
                    && copy.a() == call.a()
                    && argument.name() == Ok("LOADI")
                    && argument.a() == call.a() + 1
                    && call.name() == Ok("CALL")
                    && call.b() == 2
                    && call.c() == 2
            }));
            let mut vm = crate::Lua::new();
            vm.run_bytecode(&crate::chunk::dump(&p, true)?)?;
            assert_eq!(vm.take_output(), b"true\t41\n", "{source}");
        }
        Ok(())
    }

    #[test]
    fn child_environment_unions_names_except_the_implicit_environment() {
        let outer = HashSet::from(["a".to_owned(), "_ENV".to_owned(), "b".to_owned()]);
        let captures = ["b".to_owned(), "c".to_owned(), "_ENV".to_owned()];
        let locals = [
            ("a".to_owned(), 0),
            ("d".to_owned(), 1),
            ("d".to_owned(), 2),
            ("_ENV".to_owned(), 3),
        ];
        let child = child_environment(&outer, &captures, &locals);
        assert_eq!(
            child,
            HashSet::from([
                "a".to_owned(),
                "b".to_owned(),
                "c".to_owned(),
                "d".to_owned()
            ])
        );
        assert!(outer.contains("_ENV"));
        assert!(child_environment(&HashSet::new(), &[], &[]).is_empty());
    }

    #[test]
    fn child_descriptors_use_first_capture_and_newest_local() -> Result<()> {
        let source = b"local a,b = 11,22
            local function f(x)
                local x = x+1
                return function() return x,b,a,b,tostring end
            end
            print(f(33)())";
        let p = compile_chunk(source, b"=capture-order")?;
        crate::validate::validate(&p)?;
        let parent = &p.protos[0];
        let child = &parent.protos[0];
        let slots = |p: &Proto| {
            p.upvalues
                .iter()
                .map(|u| (u.in_stack, u.index, u.kind))
                .collect::<Vec<_>>()
        };
        assert_eq!(slots(parent), [(true, 1, 0), (true, 0, 0), (false, 0, 0)]);
        assert_eq!(
            slots(child),
            [(true, 1, 0), (false, 0, 0), (false, 1, 0), (false, 2, 0)]
        );
        assert!(
            !parent
                .code
                .iter()
                .any(|w| matches!(Instruction(*w).name(), Ok("RETURN0" | "RETURN1")))
        );
        assert!(
            child
                .code
                .iter()
                .any(|w| Instruction(*w).name() == Ok("RETURN0"))
        );
        let mut vm = crate::Lua::new();
        vm.run_bytecode(&crate::chunk::dump(&p, true)?)?;
        assert!(vm.take_output().starts_with(b"34\t22\t11\t22\t"));
        assert_eq!(child_upvalue(false, 255).unwrap().index, 255);
        assert_eq!(child_upvalue(true, 256), None);
        Ok(())
    }

    #[test]
    fn short_return_fields_match_general_encoder() -> Result<()> {
        for op in 0..128 {
            let w = op | 0xffff_ff80;
            assert_eq!(
                has_closer(&[0, w, 0]),
                matches!(Instruction(w).name(), Ok("TBC" | "TFORPREP"))
            );
            let expected = Instruction(w).name().ok().map(|name| match name {
                "RETURN" | "TAILCALL" => w & !(1 << 15),
                _ => w,
            });
            assert_eq!(specialize_return(w), expected);
        }
        assert!(!has_closer(&[]));
        for a in 0..=u8::MAX {
            for b in 0..=u8::MAX {
                let adjusted = Instruction::abc("RETURN", a, b, 255, true)?.0;
                assert_eq!(
                    specialize_return(adjusted),
                    Some(Instruction::abc("RETURN", a, b, 255, false)?.0)
                );
                let w = Instruction::abc("RETURN", a, b, 0, true)?.0;
                let expected = match b {
                    1 => Instruction::abc("RETURN0", a, b, 0, false)?.0,
                    2 => Instruction::abc("RETURN1", a, b, 0, false)?.0,
                    _ => Instruction::abc("RETURN", a, b, 0, false)?.0,
                };
                assert_eq!(specialize_return(w), Some(expected));
            }
        }
        Ok(())
    }

    #[test]
    fn only_uncaptured_frames_without_adjustment_or_closers_use_short_returns() -> Result<()> {
        let source = b"local function f(a) return a end
             local function g(a) return function() return a end end
             local function h() local x <close> = nil; return 1 end
             local function v(...) return 1 end
             local function t(...v) return v end";
        let p = compile_chunk(source, b"=short-returns")?;
        crate::validate::validate(&p)?;
        for child in &p.protos {
            let ops = child
                .code
                .iter()
                .copied()
                .map(Instruction)
                .map(Instruction::name)
                .collect::<Result<Vec<_>>>()?;
            if matches!(child.line_defined, 1 | 5) {
                assert!(ops.contains(&"RETURN1") && ops.contains(&"RETURN0"));
            } else {
                assert!(ops.contains(&"RETURN"));
                assert!(!ops.contains(&"RETURN1") && !ops.contains(&"RETURN0"));
                for ret in child
                    .code
                    .iter()
                    .copied()
                    .map(Instruction)
                    .filter(|op| op.name() == Ok("RETURN"))
                {
                    assert_eq!(ret.k(), matches!(child.line_defined, 2 | 3));
                }
            }
        }
        Ok(())
    }

    #[test]
    fn unary_and_lookup_stores_can_alias_their_destination() -> Result<()> {
        let source = br#"local t={x='abc'}
local a='x'
a=t[a]
a=#a
a=-a
a=~a
a=not a
return a
"#;
        let p = compile_chunk(source, b"=direct")?;
        crate::validate::validate(&p)?;
        assert_eq!(p.max_stack, 2);
        assert!(!p.code.iter().any(|&w| Instruction(w).name() == Ok("MOVE")));
        let source = br#"local t
t=setmetatable({}, {__index=function(self,key)
 assert(self==t and key=='x')
 return setmetatable({}, {__len=function(v) assert(t==v) return 42 end})
end})
t=t.x
t=#t
print(t)
"#;
        let p = compile_chunk(source, b"=callbacks")?;
        crate::validate::validate(&p)?;
        let mut vm = crate::Lua::new();
        vm.run_bytecode(&crate::chunk::dump(&p, false)?)?;
        assert_eq!(vm.take_output(), b"42\n");
        Ok(())
    }

    #[test]
    fn unary_local_operands_use_their_original_registers() -> Result<()> {
        let proto = compile_chunk(b"local x,y=5,'a';return -x,~x,not(x),#(y)", b"=unary")?;
        let code: Vec<_> = proto.code.iter().copied().map(Instruction).collect();
        assert!(!code.iter().any(|op| op.name() == Ok("MOVE")));
        for (n, name) in ["UNM", "BNOT", "NOT", "LEN"].iter().enumerate() {
            let op = code[n + 3]; // VARARGPREP, LOADI, LOADK
            assert_eq!(op.name()?, *name);
            assert_eq!((op.a(), op.b()), (2 + n, usize::from(n == 3)));
        }
        for source in [
            "local x,y=5,'a';return -x,~x,not(x),#(y)",
            "local t=setmetatable({}, {__len=function(a) return a.n end});t.n=42;return #t",
            "local n=0;local function f() n=n+1;return n end;return -f(),~f(),not f(),n",
            "local x=5;return (function() return -x end)()",
        ] {
            let p = compile_chunk(source.as_bytes(), b"=unary")?;
            let bytes = crate::chunk::dump(&p, false)?;
            assert_eq!(
                crate::Lua::new().run_bytecode(&bytes)?,
                crate::Lua::new().run(source.as_bytes())?,
                "{source}"
            );
        }
        Ok(())
    }

    #[test]
    fn local_literal_assignments_need_no_temporary_move() -> Result<()> {
        let p = compile_chunk(
            b"local a
a=1
a=1
a=1
",
            b"=hooks",
        )?;
        let code: Vec<_> = p.code.iter().copied().map(Instruction).collect();
        assert_eq!(code.iter().filter(|i| i.name() == Ok("LOADI")).count(), 3);
        assert!(!code.iter().any(|i| i.name() == Ok("MOVE")));
        for (pc, op) in code.iter().enumerate() {
            if op.name()? == "LOADI" {
                assert_eq!((op.a(), op.sbx()), (0, 1));
                assert_eq!(p.debug.line_deltas[pc], 1);
            }
        }
        Ok(())
    }

    #[test]
    fn bytecode_matches_text_execution() -> Result<()> {
        for source in [
            "local function f(a,...args) args[1]=a return args.n,... end return f(5,1,2,nil)",
            "local function f(...args) local function g() return args[2] end return g() end return f(4,9)",
            "global x=4; global function add(y) return x+y end; return add(38)",
            "local x=1; do global x=2; x=x+1 end; return x,_ENV.x",
            "local f={} for i=1,3 do f[i]=function() return i end end return f[1](),f[3]()",
            "local s=0; for i,v in ipairs({5,7}) do s=s+i*v end; return s",
            "local n=0; repeat n=n+1 until n>5; return n",
            "local function inc(x) return function() x=x+1 return x end end local f=inc(3) return f(),f()",
        ] {
            let proto = generate(&compile(source.as_bytes())?)?;
            let chunk = crate::chunk::dump(&proto, true)?;
            let actual = crate::Lua::new().run_bytecode(&chunk)?;
            let expected = crate::Lua::new().run(source.as_bytes())?;
            assert_eq!(actual, expected, "{source}");
        }
        Ok(())
    }

    #[test]
    fn record_fields_read_local_values_without_extra_slots() -> Result<()> {
        let source = b"local x=42;local t={a=(x),[4]=x,[x]=x};return t";
        let p = compile_chunk(source, b"=record")?;
        crate::validate::validate(&p)?;
        assert_eq!(p.max_stack, 2);
        assert!(!p.code.iter().any(|&w| Instruction(w).name() == Ok("MOVE")));
        for name in ["SETFIELD", "SETI", "SETTABLE"] {
            let store = p
                .code
                .iter()
                .copied()
                .map(Instruction)
                .find(|i| i.name() == Ok(name))
                .ok_or("missing record assignment")?;
            assert_eq!((store.a(), store.c(), store.k()), (1, 0, false));
        }
        let source = b"local x=42;local t={x,a=x,[4]=x,[x]=x,x+1};return t[1],t[2],t.a,t[4],t[x]";
        let p = compile_chunk(source, b"=mixed")?;
        let result = crate::Lua::new().run_bytecode(&crate::chunk::dump(&p, true)?)?;
        assert_eq!(result, crate::Lua::new().run(source)?);
        Ok(())
    }

    #[test]
    fn wide_table_constructor_uses_extended_offsets() -> Result<()> {
        let fields = (1..=1100)
            .map(|n| n.to_string())
            .collect::<Vec<_>>()
            .join(",");
        let source = format!(
            "local function f() return 9,10 end local t={{{fields},z=3,f()}} print(#t,t[256],t[1025],t[1100],t.z,t[1102])"
        );
        let proto = generate(&compile(source.as_bytes())?)?;
        crate::validate::validate(&proto)?;
        let mut vm = crate::Lua::new();
        vm.run_bytecode(&crate::chunk::dump(&proto, true)?)?;
        assert_eq!(vm.take_output(), b"1102\t256\t1025\t1100\t3\t10\n");
        Ok(())
    }

    #[test]
    fn self_keeps_local_and_temporary_receivers_and_method_names() -> Result<()> {
        let src = br#"local t={}
local ok,msg=pcall(function() return t:missing() end)
print(ok,msg:match("method 'missing'") ~= nil)
ok,msg=pcall(function() return t:abcdefghijklmnopqrstuvwxyz0123456789abcdef() end)
print(ok,msg:match("field 'abcdefghijklmnopqrstuvwxyz0123456789abcdef'") ~= nil)
local count=0
local function get()
 count=count+1
 return setmetatable({value=41},{__index=function(t,k)
   return function(self,n) assert(self==t) return self.value+n end
 end})
end
local obj=get()
print(obj:sum(1),get():sum(2),obj:abcdefghijklmnopqrstuvwxyz0123456789abcdef(3),count)
"#;
        let p = compile_chunk(src, b"=method")?;
        crate::validate::validate(&p)?;
        let calls: Vec<_> = p
            .code
            .iter()
            .copied()
            .map(Instruction)
            .filter(|i| i.name() == Ok("SELF"))
            .collect();
        assert_eq!(calls.len(), 4);
        assert_ne!(calls[2].a(), calls[2].b());
        assert_eq!(calls[3].a(), calls[3].b());
        let mut vm = crate::Lua::new();
        vm.run_bytecode(&crate::chunk::dump(&p, false)?)?;
        assert_eq!(
            vm.take_output(),
            b"false\ttrue\nfalse\ttrue\n42\t43\t44\t2\n"
        );
        Ok(())
    }

    #[test]
    fn literal_keys_use_specialized_ops_only_when_they_fit() -> Result<()> {
        let src = b"local t={x=1, [255]=2, [256]=3} return t.x,t[255],t[256]";
        let p = compile_chunk(src, b"=fields")?;
        crate::validate::validate(&p)?;
        for name in [
            "SETI", "GETI", "GETFIELD", "SETFIELD", "GETTABLE", "SETTABLE",
        ] {
            assert!(
                p.code
                    .iter()
                    .any(|word| Instruction(*word).name() == Ok(name)),
                "{name}"
            );
        }
        let out = crate::Lua::new().run_bytecode(&crate::chunk::dump(&p, true)?)?;
        assert_eq!(out, crate::Lua::new().run(src)?);
        Ok(())
    }

    #[test]
    fn small_numbers_keep_their_type_and_negative_zero() -> Result<()> {
        let values = vec![
            Expr::Int(-65_535),
            Expr::Int(65_536),
            Expr::Float(1.0),
            Expr::Float(-0.0),
            Expr::Int(65_537),
            Expr::Float(0.25),
        ];
        let p = generate(&vec![Stmt::Return(values)])?;
        assert_eq!(p.constants.len(), 3);
        assert_eq!(Instruction(p.code[1]).sbx(), -65_535);
        assert_eq!(Instruction(p.code[2]).sbx(), 65_536);
        assert_eq!(Instruction(p.code[3]).name()?, "LOADF");
        let out = crate::Lua::new().run_bytecode(&crate::chunk::dump(&p, true)?)?;
        assert!(matches!(out[2], crate::Value::Float(1.0)));
        assert!(matches!(out[3], crate::Value::Float(n) if n == 0.0 && n.is_sign_negative()));
        Ok(())
    }

    #[test]
    fn borrowed_names_and_string_literals_share_indices_across_promotion() {
        let mut g = main_generator(None, None);
        for i in 0..12 {
            let name = format!("name{i}");
            let value = Constant::Bytes(name.as_bytes().to_vec().into());
            if i % 2 == 0 {
                assert_eq!(g.constant(value.clone()), i);
            }
            assert_eq!(g.name_constant(&name), i);
            assert_eq!(g.constant(value), i);
            assert_eq!(g.name_constant("name0"), 0);
            assert_eq!(g.proto.constants.len(), i + 1);
            assert_eq!(g.literals.is_none(), i < 8);
        }
    }

    #[test]
    fn literal_pool_preserves_exact_keys_across_promotion() {
        let mut g = main_generator(None, None);
        let items = [
            Constant::Nil,
            Constant::Bool(false),
            Constant::Int(0),
            Constant::Float(0.0),
            Constant::Float(-0.0),
            Constant::Float(f64::from_bits(0x7ff8_0000_0000_0001)),
            Constant::Float(f64::from_bits(0x7ff8_0000_0000_0002)),
            Constant::Bytes(vec![0, 255].into()),
            Constant::Bool(true),
            Constant::Bytes(vec![255, 0].into()),
        ];
        for (i, value) in items.iter().enumerate() {
            assert_eq!(g.constant(value.clone()), i);
            for (j, prior) in items[..=i].iter().enumerate() {
                assert_eq!(g.constant(prior.clone()), j);
            }
        }
        assert_eq!(g.constant(Constant::Bytes(vec![0, 255].into())), 7);
        assert_eq!(g.proto.constants.len(), items.len());
    }

    #[test]
    fn large_line_jumps_reset_the_absolute_record_interval() -> Result<()> {
        let source = format!(
            "return function(x) x=x+1; {}{}end",
            "\n".repeat(150),
            "x=x+1;".repeat(130)
        );
        let p = compile_chunk(source.as_bytes(), b"=lines")?;
        crate::validate::validate(&p)?;
        let debug = &p.protos[0].debug;
        // Decoded from Lua 5.5.1 string.dump for this function.
        assert_eq!(debug.absolute_lines, [(2, 151), (130, 151), (258, 151)]);
        for (i, &delta) in debug.line_deltas.iter().enumerate() {
            assert_eq!(
                delta,
                if matches!(i, 2 | 130 | 258) {
                    i8::MIN
                } else {
                    0
                }
            );
        }
        Ok(())
    }

    #[test]
    fn nested_field_assigns_the_last_short_index_to_its_receiver() -> Result<()> {
        let fields = (0..255)
            .map(|i| format!("'x{i}'"))
            .collect::<Vec<_>>()
            .join(",");
        let src = format!("local t={{{fields}}}; return string.reverse(t[1])");
        let p = compile_chunk(src.as_bytes(), b"=boundary")?;
        crate::validate::validate(&p)?;
        assert_eq!(p.constants[255], Constant::Bytes(b"string".to_vec().into()));
        assert_eq!(
            p.constants[256],
            Constant::Bytes(b"reverse".to_vec().into())
        );
        assert!(
            p.code
                .iter()
                .copied()
                .map(Instruction)
                .any(|i| i.name() == Ok("GETTABUP") && i.c() == 255)
        );
        let chunk = crate::chunk::dump(&p, false)?;
        let actual = crate::Lua::new().run_bytecode(&chunk)?;
        assert_eq!(actual, crate::Lua::new().run(src.as_bytes())?);
        Ok(())
    }

    #[test]
    fn wide_constant_pool_uses_extended_indexes() -> Result<()> {
        let fields = (0..=131_072)
            .map(|n| (None, Expr::Int(65_537 + n)))
            .collect();
        let proto = generate(&vec![Stmt::Return(vec![Expr::Table(fields)])])?;
        crate::validate::validate(&proto)?;
        let index = proto
            .code
            .iter()
            .position(|&word| Instruction(word).name() == Ok("LOADKX"))
            .ok_or("missing extended constant")?;
        let extra = Instruction(proto.code[index + 1]);
        assert_eq!(extra.name()?, "EXTRAARG");
        assert_eq!(extra.0 >> 7, 131_072);
        Ok(())
    }

    #[test]
    fn long_expressions_reuse_the_accumulator() -> Result<()> {
        let sum = (1..=200)
            .map(|n| n.to_string())
            .collect::<Vec<_>>()
            .join("+");
        let source =
            format!("local a={sum}; assert(a==20100 and a-1-2-3-4==20090 and true or error())");
        let proto = generate(&compile(source.as_bytes())?)?;
        crate::validate::validate(&proto)?;
        let mut vm = crate::Lua::new();
        vm.run(source.as_bytes())?;
        vm.run_bytecode(&crate::chunk::dump(&proto, false)?)?;
        Ok(())
    }

    #[test]
    fn long_concat_uses_one_instruction() -> Result<()> {
        let chain = vec!["x"; 100].join("..");
        let source = format!("local x='a'; print(#({chain}))");
        let proto = generate(&compile(source.as_bytes())?)?;
        let ops = proto.code.iter().map(|&word| Instruction(word));
        assert_eq!(
            ops.filter(|op| op.name() == Ok("CONCAT") && op.b() == 100)
                .count(),
            1
        );
        let mut vm = crate::Lua::new();
        vm.run(source.as_bytes())?;
        vm.run_bytecode(&crate::chunk::dump(&proto, true)?)?;
        assert_eq!(vm.take_output(), b"100\n100\n");
        Ok(())
    }

    #[test]
    fn unlabeled_blocks_keep_the_label_stack_unallocated() -> Result<()> {
        let block = compile(b"do local x=1 if x then print(x) end end")?;
        let mut generator = main_generator(None, None);
        generator.statements(&block, false)?;
        assert_eq!(generator.labels.capacity(), 0);
        Ok(())
    }

    #[test]
    fn jumps_match_lua_5_5_1() -> Result<()> {
        for (source, expected) in [
            (
                "local i=0 ::again:: i=i+1 if i<4 then goto again end print(i)",
                "4\n",
            ),
            ("do goto done local x=9 ::done:: end print(1)", "1\n"),
            (
                "local n=0 ::again:: do do n=n+1 if n<4 then goto again end end end print(n)",
                "4\n",
            ),
            (
                "do do goto out end end print(0) ::out:: do ::a:: end ::a:: print(7)",
                "7\n",
            ),
            (
                "local f={} local i=0 ::l:: i=i+1 local x=i f[i]=function() return x end if i<3 then goto l end print(f[1](),f[3]())",
                "1\t3\n",
            ),
            (
                "for i=1,3 do if i==2 then goto done end print(i) end ::done:: print(4)",
                "1\n4\n",
            ),
        ] {
            let proto = generate(&compile(source.as_bytes())?)?;
            let chunk = crate::chunk::dump(&proto, true)?;
            let mut vm = crate::Lua::new();
            vm.set_budget(Some(10_000));
            vm.run_bytecode(&chunk)?;
            assert_eq!(vm.take_output(), expected.as_bytes(), "{source}");
        }
        Ok(())
    }

    #[test]
    fn lexical_environment_matches_lua_5_5_1() -> Result<()> {
        for (source, expected) in [
            ("local p=print; local _ENV={x=3}; x=x+4; p(x)", "7\n"),
            (
                "local p=print; local _ENV={x=1}; local function f() x=x+1; return x end; _ENV={x=20}; p(f(),x)",
                "21\t21\n",
            ),
            (
                "local function f(_ENV) x=x+1; return x end print(f({x=7}))",
                "8\n",
            ),
            (
                "local p=print; local a,b={},{}; local _ENV=a; x,_ENV=1,b; p(a.x,b.x)",
                "1\tnil\n",
            ),
            (
                "local p=print; local _ENV={}; global a,b=2,3; p(a,b)",
                "2\t3\n",
            ),
            (
                "local p=print; local _ENV={}; do local _ENV={x=3} p(x) end p(x)",
                "3\nnil\n",
            ),
            (
                "this_is_a_long_global_identifier_that_needs_a_register=42; print(this_is_a_long_global_identifier_that_needs_a_register)",
                "42\n",
            ),
        ] {
            let proto = generate(&compile(source.as_bytes())?)?;
            let chunk = crate::chunk::dump(&proto, true)?;
            let mut vm = crate::Lua::new();
            vm.run_bytecode(&chunk)?;
            assert_eq!(vm.take_output(), expected.as_bytes(), "{source}");
        }
        Ok(())
    }

    #[test]
    fn emitted_pool_reuses_field_constants() -> Result<()> {
        for n in [255usize, 256, 260] {
            for reused in [false, true] {
                let fields = (0..n)
                    .map(|i| {
                        if reused && i == 0 {
                            "'value'".to_owned()
                        } else {
                            format!("'field{i}'")
                        }
                    })
                    .collect::<Vec<_>>()
                    .join(",");
                let source = format!("local t={{{fields}}}; value=1; value=2");
                let proto = compile_chunk(source.as_bytes(), b"=pool")?;
                let indices = proto
                    .constants
                    .iter()
                    .enumerate()
                    .filter_map(|(i, k)| {
                        matches!(k, Constant::Bytes(s) if s.as_slice() == b"value").then_some(i)
                    })
                    .collect::<Vec<_>>();
                let expected = if reused { 0 } else { n };
                assert_eq!(indices, [expected]);
            }
        }
        crate::Lua::new().run(include_bytes!("../tests/lua/assignment-pool.lua"))?;
        Ok(())
    }

    #[test]
    fn fixed_tail_adjustment_and_reverse_store_order() -> Result<()> {
        for (total, prefix, encoded) in [
            (0, 0, Some(1)),
            (1, 2, Some(1)),
            (254, 0, Some(255)),
            (usize::MAX, usize::MAX, Some(1)),
            (usize::MAX, 0, None),
        ] {
            assert_eq!(adjusted_arity(total, prefix), encoded);
        }
        let source = include_bytes!("../tests/lua/assignment-order.lua");
        crate::Lua::new().run(source)?;
        let proto = compile_chunk(source, b"=order")?;
        for strip in [false, true] {
            crate::Lua::new().run_bytecode(&crate::chunk::dump(&proto, strip)?)?;
        }
        Ok(())
    }

    #[test]
    fn declarations_check_live_environment_before_each_store() -> Result<()> {
        let source = include_bytes!("../tests/lua/assignment-global.lua");
        crate::Lua::new().run(source)?;
        let proto = compile_chunk(source, b"=globals")?;
        for strip in [false, true] {
            crate::Lua::new().run_bytecode(&crate::chunk::dump(&proto, strip)?)?;
        }
        Ok(())
    }

    #[test]
    fn parentheses_preserve_constant_keys_but_discharge_captured_receivers() -> Result<()> {
        let source = include_bytes!("../tests/lua/assignment-parens.lua");
        crate::Lua::new().run(source)?;
        let proto = compile_chunk(source, b"=parens")?;
        let stores = proto.protos[2]
            .code
            .iter()
            .copied()
            .map(Instruction)
            .filter_map(|i| i.name().ok())
            .filter(|&op| matches!(op, "SETTABUP" | "SETFIELD" | "SETTABLE"))
            .collect::<Vec<_>>();
        assert_eq!(stores, ["SETTABUP", "SETTABUP", "SETFIELD"]);
        for strip in [false, true] {
            crate::Lua::new().run_bytecode(&crate::chunk::dump(&proto, strip)?)?;
        }
        Ok(())
    }

    #[test]
    fn setters_edit_pending_result_slots() -> Result<()> {
        let source = include_bytes!("../tests/lua/assignment-setters.lua");
        crate::Lua::new().run(source)?;
        let proto = compile_chunk(source, b"=setters")?;
        for strip in [false, true] {
            crate::Lua::new().run_bytecode(&crate::chunk::dump(&proto, strip)?)?;
        }
        Ok(())
    }

    #[test]
    fn folded_integer_keys_choose_immediate_opcodes() -> Result<()> {
        let source = b"local a={[1+1]=9,[1.0+1.0]=8}; a[256-1]=7; a[255+1]=6; return a[3*4],a[1-2]";
        let proto = compile_chunk(source, b"=key")?;
        let accesses = proto
            .code
            .iter()
            .copied()
            .map(Instruction)
            .filter_map(|i| i.name().ok())
            .filter(|&op| matches!(op, "SETI" | "SETTABLE" | "GETI" | "GETTABLE"))
            .collect::<Vec<_>>();
        assert_eq!(
            accesses,
            ["SETI", "SETTABLE", "SETI", "SETTABLE", "GETI", "GETTABLE"]
        );
        Ok(())
    }

    #[test]
    fn captured_table_precedes_a_pending_key() -> Result<()> {
        // Tail of each function body, as listed by luac 5.5.1. The fixed
        // parameter is register 0 and the first temporary is register 1.
        let pending = [
            ("#t", vec![("GETUPVAL", 1), ("LEN", 2)]),
            (
                "#t+1",
                vec![("GETUPVAL", 1), ("LEN", 1), ("ADDI", 2), ("MMBINI", 1)],
            ),
            ("p*3.5", vec![("MULK", 2), ("MMBINK", 0)]),
            ("p+p", vec![("ADD", 2), ("MMBIN", 0)]),
            (
                "p+1-p",
                vec![("ADDI", 1), ("MMBINI", 0), ("SUB", 2), ("MMBIN", 1)],
            ),
            ("(-p)", vec![("UNM", 2)]),
            ("not p", vec![("NOT", 2)]),
            ("p.x", vec![("GETFIELD", 2)]),
            ("p[p]", vec![("GETTABLE", 2)]),
            ("nil or -p", vec![("UNM", 2)]),
        ];
        let settled = [
            ("p()", vec![("MOVE", 1), ("CALL", 1)]),
            ("(p())", vec![("MOVE", 1), ("CALL", 1)]),
            ("p..p", vec![("MOVE", 1), ("MOVE", 2), ("CONCAT", 1)]),
            ("p and -p", vec![("TESTSET", 1), ("JMP", 0), ("UNM", 1)]),
        ];
        for (keys, table) in [(&pending[..], 1), (&settled[..], 2)] {
            for (key, words) in keys {
                for (body, access) in [
                    (format!("t[{key}]=p"), vec![("SETTABLE", table)]),
                    (format!("local x=t[{key}]"), vec![("GETTABLE", 1)]),
                    (
                        format!("t[{key}](p)"),
                        vec![("GETTABLE", 1), ("MOVE", 2), ("CALL", 1)],
                    ),
                    (
                        format!("t[{key}]:m()"),
                        vec![("GETTABLE", 1), ("SELF", 1), ("CALL", 1)],
                    ),
                ] {
                    let source = format!("local t; return function(p) {body} end");
                    let proto = compile_chunk(source.as_bytes(), b"=pending")?;
                    crate::validate::validate(&proto)?;
                    let code = &proto.protos[0].code;
                    let actual = code[..code.len() - 1]
                        .iter()
                        .map(|&w| Ok((Instruction(w).name()?, Instruction(w).a())))
                        .collect::<Result<Vec<_>>>()?;
                    let mut expected = words.clone();
                    expected.push(("GETUPVAL", table));
                    expected.extend(access);
                    assert_eq!(actual, expected, "{source}");
                    let access = Instruction(code[words.len() + 1]);
                    let operands = if access.name()? == "SETTABLE" {
                        (access.a(), access.b())
                    } else {
                        (access.b(), access.c())
                    };
                    assert_eq!(operands, (table, 3 - table), "{source}");
                }
            }
        }
        // The hidden vararg parameter occupies register 0.
        let proto = compile_chunk(b"local t; return function(...) t[...]=1 end", b"=vararg")?;
        assert_eq!(
            proto.protos[0].code[1..4],
            [
                Instruction::abc("VARARG", 2, 0, 2, false)?.0,
                Instruction::abc("GETUPVAL", 1, 0, 0, false)?.0,
                Instruction::abc("SETTABLE", 1, 2, 0, true)?.0,
            ]
        );
        Ok(())
    }

    #[test]
    fn indexed_store_order_matches_lua_5_5_1() -> Result<()> {
        // Expected output collected by executing these chunks with Lua 5.5.1.
        for (source, expected) in [
            (
                "local t={1,2}; t[1],t[2]=t[2],t[1]; print(t[1],t[2])",
                "2\t1\n",
            ),
            (
                "local a={}; local t=a; t.x,t=1,{}; print(a.x,t.x)",
                "1\tnil\n",
            ),
            (
                "local t={}; local i=1; t[i],i=11,2; print(t[1],t[2],i)",
                "11\tnil\t2\n",
            ),
            (
                "local t={}; local i=1; i,t[i]=2,11; print(t[1],t[2],i)",
                "11\tnil\t2\n",
            ),
            ("local t={}; t[1],t[1]=20,30; print(t[1])", "20\n"),
            (
                "local t={} local seq='' local function k(s) seq=seq..s return s end local function rhs() seq=seq..'R' return 3,4 end t[k('a')],t[k('b')]=rhs() print(seq,t.a,t.b)",
                "abR\t3\t4\n",
            ),
            (
                "local t={}; local i=1; local function update() i=2 return 7 end; t[i],t.x=update(),3; print(t[1],t[2],t.x)",
                "nil\t7\t3\n",
            ),
            (
                "local t={}; local i=1; local function update() i=2 return 7 end; local function test() t[i],t.x=update(),3 end test(); print(t[1],t[2],t.x)",
                "7\tnil\t3\n",
            ),
        ] {
            let proto = generate(&compile(source.as_bytes())?)?;
            let chunk = crate::chunk::dump(&proto, true)?;
            let mut vm = crate::Lua::new();
            vm.run_bytecode(&chunk)?;
            assert_eq!(vm.take_output(), expected.as_bytes(), "{source}");
        }
        Ok(())
    }

    #[test]
    fn hidden_vararg_forwarding_matches_proof_words() -> Result<()> {
        let p = compile_chunk(b"return function(x, ...) return ... end", b"=forward")?;
        let child = &p.protos[0];
        assert_eq!(child.num_params, 1);
        assert_eq!(child.flags, PF_VAHID);
        assert_eq!(
            child.code,
            [
                Instruction::abc("VARARGPREP", 0, 0, 0, false)?.0,
                Instruction::abc("VARARG", 2, 1, 0, false)?.0,
                Instruction::abc("RETURN", 2, 0, 2, false)?.0,
                Instruction::abc("RETURN", 2, 1, 2, false)?.0,
            ]
        );
        for (case, op, prefix, open) in [
            ("return f(1, 2)", "TAILCALL", 0, false),
            ("return f(g())", "TAILCALL", 0, true),
            ("return 4, f(1, 2)", "CALL", 1, false),
            ("return 4, f(g())", "CALL", 1, true),
        ] {
            let source = format!("return function(f, g) {case} end");
            let proto = compile_chunk(source.as_bytes(), b"=caller")?;
            let words = &proto.protos[0].code;
            let i = words
                .iter()
                .rposition(|w| Instruction(*w).name() == Ok(op))
                .ok_or("missing call")?;
            let start = 2;
            let base = start + prefix;
            let argc = if open { 0 } else { 3 };
            assert_eq!(words[i], Instruction::abc(op, base, argc, 0, false)?.0);
            assert_eq!(
                words[i + 1],
                Instruction::abc("RETURN", start, 0, 0, false)?.0
            );
        }
        Ok(())
    }

    #[test]
    fn fixed_caller_and_aliased_returns_match_proof_words() -> Result<()> {
        for (op, name, event) in [
            ("+", "ADD", 6),
            ("-", "SUB", 7),
            ("*", "MUL", 8),
            ("%", "MOD", 9),
            ("//", "IDIV", 12),
            ("&", "BAND", 13),
            ("|", "BOR", 14),
            ("~", "BXOR", 15),
            ("<<", "SHL", 16),
            (">>", "SHR", 17),
        ] {
            for (expr, result) in [
                (format!("x=x{op}y; return x"), 0),
                (format!("y=x{op}y; return y"), 1),
                (format!("return x{op}y"), 2),
            ] {
                let source = format!("return function(x,y) {expr} end");
                let p = compile_chunk(source.as_bytes(), b"=fixed")?;
                assert_eq!(
                    p.protos[0].code,
                    [
                        Instruction::abc(name, result, 0, 1, false)?.0,
                        Instruction::abc("MMBIN", 0, 1, event, false)?.0,
                        Instruction::abc("RETURN1", result, 2, 0, false)?.0,
                        Instruction::abc("RETURN0", 2, 1, 0, false)?.0,
                    ],
                    "{source}"
                );
            }
        }
        for (dest, reg) in [("x", 1), ("y", 2)] {
            let source = format!("return function(f,x,y) {dest}=f(x,y); return {dest} end");
            let p = compile_chunk(source.as_bytes(), b"=alias")?;
            assert_eq!(
                p.protos[0].code,
                [
                    Instruction::abc("MOVE", 3, 0, 0, false)?.0,
                    Instruction::abc("MOVE", 4, 1, 0, false)?.0,
                    Instruction::abc("MOVE", 5, 2, 0, false)?.0,
                    Instruction::abc("CALL", 3, 3, 2, false)?.0,
                    Instruction::abc("MOVE", reg, 3, 0, false)?.0,
                    Instruction::abc("RETURN1", reg, 2, 0, false)?.0,
                    Instruction::abc("RETURN0", 3, 1, 0, false)?.0,
                ],
                "{source}"
            );
        }
        Ok(())
    }

    #[test]
    fn two_result_calls_match_proof_words() -> Result<()> {
        for (left, l) in [("x", 0), ("y", 1)] {
            for (right, r) in [("x", 0), ("y", 1)] {
                let source = format!("return function(x,y) return {left},{right} end");
                let p = compile_chunk(source.as_bytes(), b"=returns")?;
                assert_eq!(
                    p.protos[0].code,
                    [
                        Instruction::abc("MOVE", 2, l, 0, false)?.0,
                        Instruction::abc("MOVE", 3, r, 0, false)?.0,
                        Instruction::abc("RETURN", 2, 3, 0, false)?.0,
                        Instruction::abc("RETURN0", 2, 1, 0, false)?.0,
                    ],
                    "{source}"
                );
            }
        }
        for (targets, l, r) in [("x,y", 1, 2), ("y,x", 2, 1), ("x,x", 1, 1), ("y,y", 2, 2)] {
            let source = format!("return function(f,x,y) {targets}=f(x,y); return x,y end");
            let p = compile_chunk(source.as_bytes(), b"=targets")?;
            assert_eq!(
                p.protos[0].code,
                [
                    Instruction::abc("MOVE", 3, 0, 0, false)?.0,
                    Instruction::abc("MOVE", 4, 1, 0, false)?.0,
                    Instruction::abc("MOVE", 5, 2, 0, false)?.0,
                    Instruction::abc("CALL", 3, 3, 3, false)?.0,
                    Instruction::abc("MOVE", r, 4, 0, false)?.0,
                    Instruction::abc("MOVE", l, 3, 0, false)?.0,
                    Instruction::abc("MOVE", 3, 1, 0, false)?.0,
                    Instruction::abc("MOVE", 4, 2, 0, false)?.0,
                    Instruction::abc("RETURN", 3, 3, 0, false)?.0,
                    Instruction::abc("RETURN0", 3, 1, 0, false)?.0,
                ],
                "{source}"
            );
        }
        Ok(())
    }

    #[test]
    fn single_target_assignments_keep_operands_across_rhs_calls() -> Result<()> {
        let source = br#"local t, i, n = {}, 1, 0
local function rhs()
  i = i + 1
  n = n + 1
  return 41, 42
end
t[i] = rhs()
assert(t[1] == nil and t[2] == 41 and i == 2)
local k = i
t[k] = k
t.name = k
t[3] = k
t[4] = 11, rhs()
i = rhs()
assert(t[2] == 2 and t.name == 2 and t[3] == 2 and t[4] == 11 and i == 41 and n == 3)"#;
        let proto = compile_chunk(source, b"=single")?;
        crate::validate::validate(&proto)?;
        for strip in [false, true] {
            let mut vm = crate::Lua::new();
            vm.run_bytecode(&crate::chunk::dump(&proto, strip)?)?;
        }
        Ok(())
    }

    #[test]
    fn aliased_result_assignments_match_lua_5_5_1() -> Result<()> {
        // Independent outputs from Lua 5.5.1. Duplicate destinations
        // observe the leftmost returned value, not the rightmost.
        for (projection, expected) in [
            ("x,x", "11,11 11,11 11,22 11,11"),
            ("x,y", "11,22 22,11 11,22 11,11"),
            ("y,x", "22,11 11,22 22,22 11,22"),
            ("y,y", "22,22 22,22 22,22 11,22"),
        ] {
            for (targets, pair) in ["x,y", "y,x", "x,x", "y,y"]
                .into_iter()
                .zip(expected.split_whitespace())
            {
                let source = format!(
                    "local function f(x,y) return {projection} end
                    local function g(f,x,y) {targets}=f(x,y); return x,y end
                    print(g(f,11,22))"
                );
                let proto = compile_chunk(source.as_bytes(), b"=overlap")?;
                crate::validate::validate(&proto)?;
                let mut vm = crate::Lua::new();
                vm.run_bytecode(&crate::chunk::dump(&proto, true)?)?;
                let expected = format!("{}\n", pair.replace(',', "\t"));
                assert_eq!(vm.take_output(), expected.as_bytes(), "{source}");
            }
        }
        Ok(())
    }

    #[test]
    fn tailcall_only_for_unadjusted_final_calls() -> Result<()> {
        for (source, expected) in [
            ("return f(...)", true),
            ("return t:m(1)", true),
            ("return (f())", false),
            ("return 1,f()", false),
            ("for k in pairs(t) do return f(k) end", false),
        ] {
            let proto = generate(&compile(source.as_bytes())?)?;
            let tail = proto
                .code
                .iter()
                .copied()
                .map(Instruction)
                .find(|i| i.name() == Ok("TAILCALL"));
            assert_eq!(tail.is_some(), expected, "{source}");
            if let Some(op) = tail {
                assert_eq!(op.c(), 1);
                assert!(!op.k());
            }
        }
        Ok(())
    }

    #[test]
    fn numeric_loop_offsets_follow_the_body() -> Result<()> {
        let proto = generate(&compile(b"local s=0 for i=1,10 do s=s+i end return s")?)?;
        for (pc, &word) in proto.code.iter().enumerate() {
            let op = Instruction(word);
            if op.name()? == "FORPREP" {
                let end = pc + op.bx() + 1;
                let back = Instruction(proto.code[end]);
                assert_eq!(back.name()?, "FORLOOP");
                assert_eq!(end - back.bx(), pc);
                return Ok(());
            }
        }
        Err("missing FORPREP".into())
    }

    #[test]
    fn vararg_table_is_a_real_register() -> Result<()> {
        let block = compile(b"local function f(x,...v) v[1]=x; return ... end return f(4,5,6)")?;
        let proto = generate(&block)?;
        let nested = &proto.protos[0];
        assert_eq!(nested.flags, PF_VATAB);
        for &word in &nested.code {
            let op = Instruction(word);
            match op.name()? {
                "VARARG" => assert!(op.k() && op.b() == 1),
                "RETURN" => assert_eq!(op.c(), 0),
                _ => {}
            }
        }
        let chunk = crate::chunk::dump(&proto, true)?;
        let expected = vec![crate::Value::Int(4), crate::Value::Int(6)];
        assert_eq!(crate::Lua::new().run_bytecode(&chunk)?, expected);
        Ok(())
    }

    #[test]
    fn repeat_condition_captures_close_on_retry_and_exit() -> Result<()> {
        let source = br#"
            local funcs,n={},0
            repeat
                local x = n
                n = n + 1
            until (function(f) funcs[n] = f; return n == 3 end)(function() return x end)
            return funcs[1](), funcs[2](), funcs[3]()
        "#;
        let expected = vec![
            crate::Value::Int(0),
            crate::Value::Int(1),
            crate::Value::Int(2),
        ];
        assert_eq!(crate::Lua::new().run(source)?, expected);
        let proto = compile_chunk(source, b"=repeat-capture")?;
        let bytes = crate::chunk::dump(&proto, false)?;
        assert_eq!(crate::Lua::new().run_bytecode(&bytes)?, expected);
        Ok(())
    }

    #[test]
    fn inherited_or_absent_upvalues_do_not_force_close() -> Result<()> {
        for source in [
            "local function f(x) return x+1 end;return f(4)",
            "local function f(x) return math.abs(x) end;return f(-5)",
        ] {
            let proto = compile_chunk(source.as_bytes(), b"=no-stack")?;
            assert!(
                !proto
                    .code
                    .iter()
                    .any(|&word| Instruction(word).name() == Ok("CLOSE"))
            );
            let bytes = crate::chunk::dump(&proto, false)?;
            assert_eq!(
                crate::Lua::new().run_bytecode(&bytes)?,
                vec![crate::Value::Int(5)]
            );
        }
        Ok(())
    }

    #[test]
    fn stripped_implicit_return_retains_the_live_register_count() -> Result<()> {
        crate::Lua::new().run(
            br#"
            local function f(a)
                local x = a+1
                local y = x+1
            end
            local stripped = assert(load(string.dump(f, true)))
            local seen = 0
            debug.sethook(function(ev)
                if ev == 'return' and debug.getinfo(2,'f').func == stripped then
                    for i=1,3 do
                        local key,value=debug.getlocal(2,i)
                        assert(key=='(temporary)' and value==i+6)
                    end
                    seen=seen+1
                end
            end,'r')
            stripped(7)
            debug.sethook()
            assert(seen==1)
            "#,
        )?;
        let p = compile_chunk(b"local x=1;local y=x+1", b"=main")?;
        let last = Instruction(*p.code.last().ok_or("missing return")?);
        assert_eq!((last.name()?, last.a(), last.b()), ("RETURN", 2, 1));
        crate::validate::validate(&p)?;
        Ok(())
    }

    #[test]
    fn never_omit_a_pending_close() -> Result<()> {
        let block = compile(b"local x, y <close> = 1, nil; return f()")?;
        let proto = generate(&block)?;
        let mut marked = false;
        for word in proto.code {
            let op = Instruction(word);
            match op.name()? {
                "TBC" => {
                    assert_eq!(op.a(), 1);
                    marked = true;
                }
                "TAILCALL" => return Err("tail call bypasses a pending close".into()),
                "RETURN" => assert!(op.k()),
                _ => {}
            }
        }
        assert!(marked);
        for source in [
            "while true do local x <close> = false; break end",
            "repeat local x <close> = nil until true",
            "for i=1,3 do local x <close> = nil end",
            "do local x <close> = nil end",
        ] {
            let proto = generate(&compile(source.as_bytes())?)?;
            assert!(
                proto
                    .code
                    .iter()
                    .any(|&word| Instruction(word).name() == Ok("CLOSE"))
            );
        }
        Ok(())
    }

    #[test]
    fn generation_rejects_register_overflow() -> Result<()> {
        assert!(compile(format!("return {}0", "1,".repeat(256)).as_bytes()).is_err());
        let block = vec![Stmt::Return(vec![Expr::Int(0); 257])];
        assert!(generate(&block).is_err());
        Ok(())
    }
}

#[test]
fn long_literal_identity_spans_nested_functions() -> Result<()> {
    let source = br#"
        local a = "01234567890123456789012345678901234567890123456789"
        local function b() return "01234567890123456789012345678901234567890123456789" end
        local function id(s) return string.format("%p",s) end
        local c = "0123456789" .. "0123456789012345678901234567890123456789"
        assert(a==c and id(a)==id(b()) and id(a)~=id(c))
    "#;
    let mut vm = crate::Lua::new();
    vm.run(source)?;
    let proto = compile_chunk(source, b"=literal")?;
    for strip in [false, true] {
        vm.run_bytecode(&crate::chunk::dump(&proto, strip)?)?;
    }
    Ok(())
}
