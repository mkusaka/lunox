//! Binary chunk codec for Lua 5.5 with little-endian 32-bit instructions,
//! 64-bit integers and binary64 floats. Decoding checks the container layout,
//! not the semantics of arbitrary instructions. Do not treat it as a verifier.
use std::collections::HashMap;
use std::rc::Rc;

type Result<T> = std::result::Result<T, String>;
// Readers and writers report fixed reasons. In particular, incomplete probes
// should not allocate an error string for every callback.
type WireResult<T> = std::result::Result<T, &'static str>;

// LUAI_MAXSHORTLEN in the standard Lua 5.5.1 build.
pub(crate) const MAX_SHORT_STRING: usize = 40;
const MAX_DEPTH: usize = 100;
pub(crate) const PF_FIXED: u8 = 4;

// Only mark an already validated, bounded tree. Decode ignores the
// incoming marker: the current load mode determines it for every child.
// The runtime still owns its storage and uses only the low two flags
// for argument handling.
pub(crate) fn mark_fixed(proto: &mut Proto) {
    proto.flags |= PF_FIXED;
    for child in &mut proto.protos {
        mark_fixed(child);
    }
}
const MAX_BYTES: usize = 64 * 1024 * 1024;
const MAX_ENTRIES: usize = 2_000_000;

#[derive(Debug, Clone, Default, PartialEq)]
pub struct Proto {
    pub line_defined: u32,
    pub last_line_defined: u32,
    pub num_params: u8,
    pub flags: u8,
    pub max_stack: u8,
    pub code: Vec<u32>,
    pub constants: Vec<Constant>,
    pub upvalues: Vec<Upvalue>,
    pub protos: Vec<Proto>,
    pub source: Option<Vec<u8>>,
    pub debug: DebugInfo,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Constant {
    Nil,
    Bool(bool),
    Int(i64),
    Float(f64),
    Bytes(Rc<Vec<u8>>),
}

#[derive(Debug, Copy, Clone, PartialEq, Eq, Default)]
pub struct Upvalue {
    pub in_stack: bool,
    pub index: u8,
    pub kind: u8,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DebugInfo {
    pub line_deltas: Vec<i8>,
    pub absolute_lines: Vec<(u32, u32)>,
    pub locals: Vec<Local>,
    pub upvalue_names: Vec<Option<Vec<u8>>>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Local {
    pub name: Option<Vec<u8>>,
    pub start_pc: u32,
    pub end_pc: u32,
}

impl DebugInfo {
    // luaF_getlocalname stops at the first declaration that has not
    // started. Inactive functions use this same scan at PC zero.
    pub(crate) fn active_locals(&self, pc: u32) -> impl Iterator<Item = &Local> {
        self.locals
            .iter()
            .take_while(move |v| v.start_pc <= pc)
            .filter(move |v| pc < v.end_pc)
    }
}

// Standard little-endian Lua 5.5.1 header. The four width-prefixed
// reference values below are checked against Rust encodings in the tests.
const HEADER: &[u8; 40] = b"\x1bLua\x55\0\x19\x93\r\n\x1a\n\
    \x04\x88\xa9\xff\xff\x04\x78\x56\x34\x12\
    \x08\x88\xa9\xff\xff\xff\xff\xff\xff\
    \x08\x00\x00\x00\x00\x00\x28\x77\xc0";

// Each field is read completely before Lua checks its contents. These
// are also the callback boundaries used when writing the header.
const HEADER_FIELDS: [(usize, &str); 12] = [
    (4, "not a binary chunk"),
    (5, "version mismatch"),
    (6, "format mismatch"),
    (12, "corrupted chunk"),
    (13, "int size mismatch"),
    (17, "int format mismatch"),
    (18, "instruction size mismatch"),
    (22, "instruction format mismatch"),
    (23, "Lua integer size mismatch"),
    (31, "Lua integer format mismatch"),
    (32, "Lua number size mismatch"),
    (40, "Lua number format mismatch"),
];

fn header_error(data: &[u8], exact: bool) -> &'static str {
    if exact {
        return if HEADER.starts_with(data) {
            "truncated Lua chunk header"
        } else {
            "unsupported Lua chunk header"
        };
    }
    let mut start = 0;
    for (end, reason) in HEADER_FIELDS {
        if data.len() < end {
            break;
        }
        if data[start..end] != HEADER[start..end] {
            return reason;
        }
        start = end;
    }
    "truncated chunk"
}

pub(crate) fn load_error(label: &[u8], reason: &str) -> Vec<u8> {
    let name = match label {
        [b'=' | b'@', rest @ ..] => rest,
        [0x1b, ..] => b"binary string",
        _ => label,
    };
    let reason = match reason {
        "truncated vector" => "truncated chunk",
        "varint overflow" | "integer out of range" => "integer overflow",
        "unknown string index" => "invalid string index",
        "null string constant" => "bad format for constant string",
        "invalid constant tag" => "invalid constant",
        "inconsistent chunk" => "corrupted chunk",
        other => other,
    };
    [name, b": bad binary format (", reason.as_bytes(), b")"].concat()
}

fn validate(p: &Proto) -> WireResult<()> {
    if p.max_stack < p.num_params || p.upvalues.len() > 255 {
        return Err("invalid function descriptor");
    }
    if p.code
        .iter()
        .any(|op| (op & 127) as usize >= crate::opcode::NAMES.len())
    {
        return Err("invalid Lua 5.5 opcode");
    }
    if !p.debug.line_deltas.is_empty() && p.debug.line_deltas.len() != p.code.len() {
        return Err("wrong number of line deltas");
    }
    if !p.debug.upvalue_names.is_empty() && p.debug.upvalue_names.len() != p.upvalues.len() {
        return Err("wrong number of upvalue names");
    }
    if p.debug
        .locals
        .iter()
        .any(|l| l.end_pc < l.start_pc || l.end_pc as usize > p.code.len())
        || p.debug
            .absolute_lines
            .iter()
            .any(|&(pc, _)| pc as usize >= p.code.len())
    {
        return Err("invalid debug program counter");
    }
    Ok(())
}

// Debug strings are copied straight to their owning Vec. A constant
// needs an Rc only on its first use, even when a debug string introduced
// that backreference in a different prototype.
#[derive(Default)]
struct WireString<'a> {
    raw: &'a [u8],
    shared: Option<Rc<Vec<u8>>>,
}

// Keep the first IDs in the reader across all nested prototypes. Later
// IDs use a separate vector so growing it never relocates the prefix.
#[derive(Default)]
struct WireStrings<'a> {
    prefix: [WireString<'a>; 12],
    used: usize,
    rest: Vec<WireString<'a>>,
}

impl<'a> WireStrings<'a> {
    fn insert(&mut self, raw: &'a [u8]) -> &mut WireString<'a> {
        if self.used < self.prefix.len() {
            let entry = &mut self.prefix[self.used];
            self.used += 1;
            entry.raw = raw;
            entry
        } else {
            let index = self.rest.len();
            self.rest.push(WireString { raw, shared: None });
            &mut self.rest[index]
        }
    }

    fn get_mut(&mut self, index: usize) -> Option<&mut WireString<'a>> {
        if index < self.prefix.len() {
            self.prefix[..self.used].get_mut(index)
        } else {
            self.rest.get_mut(index - self.prefix.len())
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum BufferMode {
    Ordinary,
    Fixed,
    #[cfg(feature = "c-host")]
    Probe,
}

// The public Proto owns byte vectors. During executable decoding only,
// relate long debug vectors to their exact wire definitions. Their
// backing buffers cannot move before the Origin tree consumes the map.
pub(crate) type NameOwners = std::collections::BTreeMap<*const u8, Rc<Vec<u8>>>;

struct Reader<'a> {
    owners: Option<NameOwners>,
    mode: BufferMode,
    exact: bool,
    data: &'a [u8],
    pos: usize,
    needed: usize,
    strings: WireStrings<'a>,
    remaining_bytes: usize,
    remaining_entries: usize,
}

// Both definitions and references charge the full decoded string length.
fn string_budget(remaining: usize, len: usize) -> Option<usize> {
    remaining.checked_sub(len)
}

// Literal payloads include a terminator, and string indices are one-based.
// The input is either a budgeted length or an index into allocated storage.
fn string_field(n: usize) -> u64 {
    n as u64 + 1
}

fn field_end(pos: usize, width: usize, len: usize) -> Option<usize> {
    if pos <= len && width <= len - pos {
        Some(pos + width)
    } else {
        None
    }
}

fn split_block(pos: usize, width: usize, len: usize, final_input: bool) -> bool {
    (final_input || pos < len) && field_end(pos, width, len).is_none()
}

fn name_count(exact: bool, marker: usize, captures: usize) -> usize {
    if exact || marker == 0 {
        marker
    } else {
        captures
    }
}

fn extend_group(value: u64, byte: u8) -> Option<u64> {
    if value > u64::MAX >> 7 {
        None
    } else {
        Some(value * 128 + (byte & 127) as u64)
    }
}

// Counts and string references commonly end at the first group. Read
// it once before entering the checked accumulation loop: extending zero
// cannot overflow. The error flag distinguishes overflow from truncation.
fn read_groups(data: &[u8], start: usize) -> std::result::Result<(u64, usize), bool> {
    if start >= data.len() {
        return Err(false);
    }
    let first = data[start];
    let mut pos = start + 1;
    if first < 128 {
        return Ok((first as u64, pos));
    }
    let mut value = (first % 128) as u64;
    while pos < data.len() {
        let byte = data[pos];
        pos += 1;
        match extend_group(value, byte) {
            Some(next) => value = next,
            None => return Err(true),
        }
        if byte < 128 {
            return Ok((value, pos));
        }
    }
    Err(false)
}

fn integer_code(value: i64) -> u64 {
    ((value << 1) ^ (value >> 63)) as u64
}

fn signed_value(bits: u64) -> i64 {
    ((bits >> 1) as i64) ^ -((bits & 1) as i64)
}

fn group_count(value: u64) -> u32 {
    (64 - value.leading_zeros()).max(1).div_ceil(7)
}

fn group(value: u64, shift: u32) -> u8 {
    let byte = ((value >> (7 * shift)) & 127) as u8;
    if shift == 0 { byte } else { byte | 128 }
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> WireResult<&'a [u8]> {
        let Some(end) = field_end(self.pos, n, self.data.len()) else {
            self.needed = self.pos.saturating_add(n);
            return Err("truncated chunk");
        };
        let bytes = &self.data[self.pos..end];
        self.pos = end;
        Ok(bytes)
    }

    // In fixed mode these blocks must each be contiguous. A reader
    // can supply the whole block in the next call only when no byte of
    // it has been consumed. Decoded objects still own their storage.
    fn block(&mut self, n: usize) -> WireResult<&'a [u8]> {
        if self.mode != BufferMode::Ordinary
            && split_block(self.pos, n, self.data.len(), self.mode == BufferMode::Fixed)
        {
            return Err("truncated fixed buffer");
        }
        self.take(n)
    }

    fn fixed<const N: usize>(&mut self) -> WireResult<[u8; N]> {
        self.take(N)?.try_into().map_err(|_| "truncated value")
    }

    fn byte(&mut self) -> WireResult<u8> {
        Ok(self.fixed::<1>()?[0])
    }

    fn align(&mut self) -> WireResult<()> {
        self.take((4 - self.pos % 4) % 4)?;
        Ok(())
    }

    fn var(&mut self) -> WireResult<u64> {
        // Lua accepts redundant leading zero groups. Consume one byte
        // on every step, bounded by the chunk's input limit.
        let (value, end) = read_groups(self.data, self.pos).map_err(|overflow| {
            if overflow {
                "varint overflow"
            } else {
                "truncated chunk"
            }
        })?;
        self.pos = end;
        Ok(value)
    }

    fn int(&mut self) -> WireResult<u32> {
        let n = i32::try_from(self.var()?).map_err(|_| "integer out of range")?;
        Ok(n as u32)
    }

    fn count(&mut self) -> WireResult<usize> {
        let count = self.int()? as usize;
        self.remaining_entries = self
            .remaining_entries
            .checked_sub(count)
            .ok_or("too many entries")?;
        if self.mode == BufferMode::Ordinary && count > self.data.len() - self.pos {
            self.needed = self.pos + count;
            return Err("truncated vector");
        }
        Ok(count)
    }

    fn string(&mut self) -> WireResult<Option<Vec<u8>>> {
        let track = self.owners.is_some();
        let Some(entry) = self.wire_string()? else {
            return Ok(None);
        };
        let bytes = entry.raw.to_vec();
        if track && bytes.len() > MAX_SHORT_STRING {
            let owner = entry
                .shared
                .get_or_insert_with(|| Rc::new(bytes.clone()))
                .clone();
            if let Some(owners) = &mut self.owners {
                owners.insert(bytes.as_ptr(), owner);
            }
        }
        Ok(Some(bytes))
    }

    fn shared_string(&mut self) -> WireResult<Option<Rc<Vec<u8>>>> {
        Ok(self.wire_string()?.map(|entry| {
            let raw = entry.raw;
            entry
                .shared
                .get_or_insert_with(|| Rc::new(raw.to_vec()))
                .clone()
        }))
    }

    fn wire_string(&mut self) -> WireResult<Option<&mut WireString<'a>>> {
        let len = usize::try_from(self.var()?).map_err(|_| "string size overflow")?;
        let entry = if len == 0 {
            let id = usize::try_from(self.var()?).map_err(|_| "invalid string index")?;
            if id == 0 {
                return Ok(None);
            }
            self.strings.get_mut(id - 1).ok_or("unknown string index")?
        } else {
            let data = if len > MAX_SHORT_STRING + 1 {
                self.block(len)?
            } else {
                self.take(len)?
            };
            let (terminator, raw) = data.split_last().ok_or("missing string terminator")?;
            if self.exact && *terminator != 0 {
                return Err("missing string terminator");
            }
            self.strings.insert(raw)
        };
        self.remaining_bytes =
            string_budget(self.remaining_bytes, entry.raw.len()).ok_or("string budget exceeded")?;
        Ok(Some(entry))
    }

    fn constant(&mut self) -> WireResult<Constant> {
        Ok(match self.byte()? {
            0 => Constant::Nil,
            1 => Constant::Bool(false),
            17 => Constant::Bool(true),
            3 => {
                let bits = self.var()?;
                Constant::Int(signed_value(bits))
            }
            19 => Constant::Float(f64::from_le_bytes(self.fixed()?)),
            4 | 20 => Constant::Bytes(self.shared_string()?.ok_or("null string constant")?),
            _ => return Err("invalid constant tag"),
        })
    }

    fn proto(&mut self, depth: usize) -> WireResult<Proto> {
        if depth > MAX_DEPTH {
            return Err("function nesting limit");
        }
        let mut p = Proto {
            line_defined: self.int()?,
            last_line_defined: self.int()?,
            num_params: self.byte()?,
            flags: self.byte()? & !PF_FIXED,
            max_stack: self.byte()?,
            ..Proto::default()
        };
        let n = self.count()?;
        self.align()?;
        // Read the entire instruction section before allocating. The
        // entry budget bounds n by MAX_ENTRIES even for truncated input.
        let (words, _) = self.block(n * 4)?.as_chunks::<4>();
        p.code = words.iter().copied().map(u32::from_le_bytes).collect();
        // Cap speculative reservations for malformed counts. Small vectors
        // can avoid reallocations without trusting the entire wire length.
        let constants = self.count()?;
        p.constants.reserve_exact(constants.min(16));
        for _ in 0..constants {
            p.constants.push(self.constant()?);
        }
        let nu = self.count()?;
        if nu > 255 {
            return Err("too many upvalues");
        }
        p.upvalues.reserve_exact(nu);
        for _ in 0..nu {
            let [location, index, kind] = self.fixed()?;
            if location > 1 {
                return Err("invalid upvalue location");
            }
            p.upvalues.push(Upvalue {
                in_stack: location == 1,
                index,
                kind,
            });
        }
        let children = self.count()?;
        p.protos.reserve_exact(children.min(4));
        for _ in 0..children {
            p.protos.push(self.proto(depth + 1)?);
        }
        p.source = self.string()?;
        let n = self.count()?;
        p.debug.line_deltas = self.block(n)?.iter().map(|&v| v as i8).collect();
        let n = self.count()?;
        if n > 0 {
            self.align()?;
            // Check the complete block before trusting its count.
            let entries = self.block(n * 8)?.as_chunks::<8>().0;
            p.debug.absolute_lines = entries
                .iter()
                .map(|&[a, b, c, d, e, f, g, h]| {
                    (
                        u32::from_le_bytes([a, b, c, d]),
                        u32::from_le_bytes([e, f, g, h]),
                    )
                })
                .collect();
        }
        let locals = self.count()?;
        p.debug.locals.reserve_exact(locals.min(16));
        for _ in 0..locals {
            p.debug.locals.push(Local {
                name: self.string()?,
                start_pc: self.int()?,
                end_pc: self.int()?,
            });
        }
        // loadDebug uses a nonzero marker to read exactly one name
        // per upvalue. Charge the actual number of strings.
        let marker = self.int()? as usize;
        let names = name_count(self.exact, marker, p.upvalues.len());
        self.remaining_entries = self
            .remaining_entries
            .checked_sub(names)
            .ok_or("too many entries")?;
        if names != 0 && names != p.upvalues.len() {
            return Err("wrong number of upvalue names");
        }
        p.debug.upvalue_names.reserve_exact(names);
        for _ in 0..names {
            p.debug.upvalue_names.push(self.string()?);
        }
        validate(&p)?;
        Ok(p)
    }
}

/// Decode exactly one standard Lua 5.5 chunk. Trailing data is rejected.
pub fn load(data: &[u8]) -> Result<Proto> {
    decode(data, true, BufferMode::Ordinary, None, None, None).map_err(str::to_owned)
}

// lua_load stops at the end of the first prototype. The VM validates
// all decoded instructions separately before evaluating that prototype.
#[cfg(test)]
pub(crate) fn load_lua(data: &[u8]) -> Result<Proto> {
    decode(data, false, BufferMode::Ordinary, None, None, None).map_err(str::to_owned)
}

pub(crate) type FixedLiterals = Vec<(usize, Rc<Vec<u8>>)>;

#[cfg(all(test, feature = "c-host"))]
pub(crate) fn load_fixed(data: &[u8], literals: &mut FixedLiterals) -> Result<Proto> {
    decode(data, false, BufferMode::Fixed, Some(literals), None, None).map_err(str::to_owned)
}

// Stop a fixed reader at the first complete prototype, at a malformed
// field, or at a block split across the reader boundary.
#[cfg(feature = "c-host")]
pub(crate) fn fixed_needs_more(data: &[u8]) -> bool {
    matches!(
        decode(data, false, BufferMode::Probe, None, None, None),
        Err("truncated chunk")
    )
}

// Binary readers have no EOF call. Stop on the first complete prototype
// or malformed field. When a vector or string spans many small callbacks,
// wait for its declared extent before probing the accumulated prefix again.
pub(crate) type Decoded = (Proto, NameOwners);

pub(crate) fn binary_threshold(data: &[u8]) -> usize {
    probe_binary(data, None)
}

// For a contiguous first reader result, keep the successfully decoded
// prototype. Split readers still use the cheap threshold-only probe.
pub(crate) fn probe_binary(data: &[u8], output: Option<&mut Option<Decoded>>) -> usize {
    let mut needed = data.len().saturating_add(1);
    let mut owners = output.as_ref().map(|_| NameOwners::new());
    match decode(
        data,
        false,
        BufferMode::Ordinary,
        None,
        Some(&mut needed),
        owners.as_mut(),
    ) {
        Err("truncated chunk" | "truncated vector") => needed.min(MAX_BYTES + 1),
        Ok(proto) => {
            if let (Some(output), Some(owners)) = (output, owners) {
                *output = Some((proto, owners));
            }
            0
        }
        Err(_) => 0,
    }
}

pub(crate) fn executable(
    data: &[u8],
    fixed: Option<&mut FixedLiterals>,
) -> Result<(Proto, NameOwners)> {
    let mode = if fixed.is_some() {
        BufferMode::Fixed
    } else {
        BufferMode::Ordinary
    };
    let mut owners = NameOwners::new();
    let proto = decode(data, false, mode, fixed, None, Some(&mut owners))?;
    Ok((proto, owners))
}

fn decode(
    data: &[u8],
    exact: bool,
    mode: BufferMode,
    literals: Option<&mut FixedLiterals>,
    threshold: Option<&mut usize>,
    owners: Option<&mut NameOwners>,
) -> WireResult<Proto> {
    if data.len() > MAX_BYTES {
        return Err("chunk too large");
    }
    if !data.starts_with(HEADER) {
        return Err(header_error(data, exact));
    }
    let mut reader = Reader {
        owners: owners.as_ref().map(|_| NameOwners::new()),
        mode,
        exact,
        data,
        pos: HEADER.len(),
        needed: data.len() + 1,
        strings: WireStrings::default(),
        remaining_bytes: MAX_BYTES,
        remaining_entries: MAX_ENTRIES,
    };
    let n = reader.byte()?;
    let proto = reader.proto(0);
    if let Some(next) = threshold {
        *next = reader.needed;
    }
    let proto = proto?;
    if usize::from(n) != proto.upvalues.len() || (exact && reader.pos != data.len()) {
        return Err("inconsistent chunk");
    }
    if let (Some(out), Some(names)) = (owners, reader.owners) {
        *out = names;
    }
    if let Some(out) = literals {
        // Each wire definition owns one shared value even when nested
        // functions refer back to it. Raw slices came from this input.
        let strings = reader.strings;
        for entry in strings.prefix[..strings.used].iter().chain(&strings.rest) {
            if let Some(text) = &entry.shared
                && text.len() > MAX_SHORT_STRING
            {
                let offset = entry.raw.as_ptr().addr() - data.as_ptr().addr();
                out.push((offset, text.clone()));
            }
        }
    }
    Ok(proto)
}

// Small functions rarely need a heap-allocated string index. Once the
// inline array fills, migrate its original one-based IDs exactly once.
#[derive(Default)]
struct StringIds<'a> {
    small: [&'a [u8]; 12],
    used: usize,
    map: Option<HashMap<&'a [u8], u64>>,
}

impl<'a> StringIds<'a> {
    fn remember(&mut self, bytes: &'a [u8]) -> Option<u64> {
        if self.map.is_none() {
            if let Some(i) = self.small[..self.used].iter().position(|s| *s == bytes) {
                return Some(string_field(i));
            }
            if self.used < self.small.len() {
                self.small[self.used] = bytes;
                self.used += 1;
                return None;
            }
        }
        self.indexed(bytes)
    }

    // The first overflow creates and seeds the index. Keep migration
    // and hashing outside the writer path for small prototypes.
    #[inline(never)]
    fn indexed(&mut self, bytes: &'a [u8]) -> Option<u64> {
        use std::collections::hash_map::Entry;
        let map = self.map.get_or_insert_with(|| {
            debug_assert_eq!(self.used, self.small.len());
            let mut map = HashMap::with_capacity(self.used + 1);
            for (i, &s) in self.small.iter().enumerate() {
                map.insert(s, string_field(i));
            }
            map
        });
        let next = string_field(map.len());
        match map.entry(bytes) {
            Entry::Occupied(e) => Some(*e.get()),
            Entry::Vacant(e) => {
                e.insert(next);
                None
            }
        }
    }
}

struct Writer<'a, const FRAMED: bool> {
    ends: Vec<u32>,
    data: Vec<u8>,
    strings: StringIds<'a>,
    flag_mask: u8,
    strip: bool,
    remaining_entries: usize,
    remaining_bytes: usize,
}

impl<'a, const FRAMED: bool> Writer<'a, FRAMED> {
    // End offsets include zero-length writes. A high bit marks a fresh
    // literal whose bytes become a key in the writer's scratch table.
    #[inline]
    fn end(&mut self, literal: bool) {
        if FRAMED {
            let mark = u32::from(literal) << 31;
            self.ends.push(self.data.len() as u32 | mark);
        }
    }

    #[inline]
    fn byte(&mut self, byte: u8) {
        self.data.push(byte);
        self.end(false);
    }

    #[inline]
    fn var(&mut self, value: u64) {
        // Small counts and string references are one complete writer
        // block, just like a single tag. Larger values still end once.
        if value < 128 {
            self.byte(value as u8);
            return;
        }
        self.multibyte(value);
    }

    #[inline(never)]
    fn multibyte(&mut self, value: u64) {
        for shift in (0..group_count(value)).rev() {
            self.data.push(group(value, shift));
        }
        self.end(false);
    }

    fn int(&mut self, n: u32) -> WireResult<()> {
        if n > i32::MAX as u32 {
            return Err("integer out of range");
        }
        self.var(n.into());
        Ok(())
    }

    fn count(&mut self, n: usize) -> WireResult<()> {
        self.remaining_entries = self
            .remaining_entries
            .checked_sub(n)
            .ok_or("too many entries")?;
        self.var(n as u64);
        Ok(())
    }

    fn align(&mut self) {
        let next = self.data.len().next_multiple_of(4);
        if next != self.data.len() {
            self.data.resize(next, 0);
            self.end(false);
        }
    }

    fn string(&mut self, value: Option<&'a [u8]>) -> WireResult<()> {
        let Some(s) = value else {
            self.byte(0);
            self.byte(0);
            return Ok(());
        };
        self.remaining_bytes =
            string_budget(self.remaining_bytes, s.len()).ok_or("string budget exceeded")?;
        if let Some(id) = self.strings.remember(s) {
            self.byte(0);
            self.var(id);
        } else {
            self.var(string_field(s.len()));
            if s.len() > self.data.capacity() {
                // A large literal dominates this growth. Reserve its
                // terminator and some trailing metadata in the same step.
                self.data.reserve(s.len().saturating_add(64));
            }
            self.data.extend_from_slice(s);
            self.data.push(0);
            self.end(true);
        }
        Ok(())
    }

    fn constant(&mut self, constant: &'a Constant) -> WireResult<()> {
        match constant {
            Constant::Nil => self.byte(0),
            Constant::Bool(flag) => self.byte(if *flag { 17 } else { 1 }),
            Constant::Int(value) => {
                self.byte(3);
                self.var(integer_code(*value));
            }
            Constant::Float(value) => {
                self.byte(19);
                self.data.extend_from_slice(&value.to_le_bytes());
                self.end(false);
            }
            Constant::Bytes(s) => {
                self.byte(if s.len() <= MAX_SHORT_STRING { 4 } else { 20 });
                self.string(Some(s))?;
            }
        }
        Ok(())
    }

    fn proto(&mut self, p: &'a Proto, depth: usize) -> WireResult<()> {
        if depth > MAX_DEPTH {
            return Err("function nesting limit");
        }
        validate(p)?;
        self.int(p.line_defined)?;
        self.int(p.last_line_defined)?;
        self.byte(p.num_params);
        self.byte(p.flags & self.flag_mask);
        self.byte(p.max_stack);
        self.count(p.code.len())?;
        self.align();
        self.data.reserve(p.code.len() * 4);
        for word in &p.code {
            self.data.extend_from_slice(&word.to_le_bytes());
        }
        self.end(false);
        self.count(p.constants.len())?;
        for constant in &p.constants {
            self.constant(constant)?;
        }
        self.count(p.upvalues.len())?;
        for up in &p.upvalues {
            self.byte(u8::from(up.in_stack));
            self.byte(up.index);
            self.byte(up.kind);
        }
        self.count(p.protos.len())?;
        for child in &p.protos {
            self.proto(child, depth + 1)?;
        }
        if self.strip {
            self.string(None)?;
            self.byte(0);
            if !p.debug.line_deltas.is_empty() {
                self.end(false);
            }
            self.byte(0);
            self.byte(0);
            self.byte(0);
            return Ok(());
        }
        self.string(p.source.as_deref())?;
        let d = &p.debug;
        self.count(d.line_deltas.len())?;
        if !d.line_deltas.is_empty() {
            self.data.extend(d.line_deltas.iter().map(|v| *v as u8));
            self.end(false);
        }
        self.count(d.absolute_lines.len())?;
        if !d.absolute_lines.is_empty() {
            self.align();
            for &(pc, line) in &d.absolute_lines {
                self.data.extend_from_slice(&pc.to_le_bytes());
                self.data.extend_from_slice(&line.to_le_bytes());
            }
            self.end(false);
        }
        self.count(d.locals.len())?;
        for local in &d.locals {
            self.string(local.name.as_deref())?;
            self.int(local.start_pc)?;
            self.int(local.end_pc)?;
        }
        self.count(d.upvalue_names.len())?;
        for name in &d.upvalue_names {
            self.string(name.as_deref())?;
        }
        Ok(())
    }
}

/// Encode a prototype, optionally omitting source names and all debug records.
pub fn dump(proto: &Proto, strip: bool) -> Result<Vec<u8>> {
    encode::<false>(proto, strip, !PF_FIXED)
}

pub(crate) fn dump_live(proto: &Proto, strip: bool) -> Result<Vec<u8>> {
    encode::<false>(proto, strip, u8::MAX)
}

#[cfg(feature = "c-host")]
pub(crate) fn dump_blocks(proto: &Proto, strip: bool) -> Result<Vec<u8>> {
    encode::<true>(proto, strip, u8::MAX)
}

fn encode_writer<const FRAMED: bool>(
    proto: &Proto,
    strip: bool,
    flag_mask: u8,
) -> Result<Writer<'_, FRAMED>> {
    // The header alone takes 40 bytes. Keep the first instruction
    // block, constants and local debug names together for small dumps.
    let mut data = Vec::with_capacity(256);
    data.extend_from_slice(HEADER);
    let mut writer = Writer::<FRAMED> {
        ends: Vec::new(),
        data,
        strings: StringIds::default(),
        flag_mask,
        strip,
        remaining_entries: MAX_ENTRIES,
        remaining_bytes: MAX_BYTES,
    };
    if FRAMED {
        writer.ends.extend(HEADER_FIELDS.map(|(end, _)| end as u32));
    }
    writer.byte(u8::try_from(proto.upvalues.len()).map_err(|_| "too many upvalues")?);
    writer.proto(proto, 0)?;
    if writer.data.len() > MAX_BYTES {
        return Err("chunk too large".into());
    }
    Ok(writer)
}

// string.dump uses the same literal block boundaries as the public C
// writer. Replay only fresh strings, in first-encounter order, without
// adding the private block directory to the published binary.
#[cfg(all(feature = "c-host", target_os = "linux"))]
pub(crate) fn dump_indexed(
    proto: &Proto,
    strip: bool,
    mut remember: impl FnMut(&[u8], i64) -> Result<()>,
) -> Result<Vec<u8>> {
    let writer = encode_writer::<true>(proto, strip, u8::MAX)?;
    let mut start = 0;
    let mut saved = 0;
    for word in writer.ends {
        let end = (word & 0x7fff_ffff) as usize;
        if word >> 31 != 0 {
            let literal = writer
                .data
                .get(start..end)
                .and_then(|v| v.strip_suffix(&[0]))
                .ok_or("invalid literal block")?;
            saved += 1;
            remember(literal, saved)?;
        }
        start = end;
    }
    Ok(writer.data)
}

fn encode<const FRAMED: bool>(proto: &Proto, strip: bool, flag_mask: u8) -> Result<Vec<u8>> {
    let mut writer = encode_writer::<FRAMED>(proto, strip, flag_mask)?;
    if FRAMED {
        let count = u32::try_from(writer.ends.len()).map_err(|_| "too many writer blocks")?;
        for end in writer.ends {
            writer.data.extend_from_slice(&end.to_le_bytes());
        }
        writer.data.extend_from_slice(&count.to_le_bytes());
    }
    Ok(writer.data)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn header_matches_the_reference_width_and_endian_probes() {
        let mut bytes = b"\x1bLua\x55\0\x19\x93\r\n\x1a\n".to_vec();
        for value in [
            &(-0x5678_i32).to_le_bytes()[..],
            &0x12345678_u32.to_le_bytes(),
            &(-0x5678_i64).to_le_bytes(),
            &(-370.5_f64).to_le_bytes(),
        ] {
            bytes.push(value.len() as u8);
            bytes.extend_from_slice(value);
        }
        assert_eq!(bytes.as_slice(), HEADER);
    }

    #[test]
    fn large_literal_does_not_double_writer_capacity() -> Result<()> {
        let proto = Proto {
            max_stack: 2,
            code: vec![71],
            constants: vec![Constant::Bytes(vec![0x61; 256 * 1024].into())],
            ..Proto::default()
        };
        for strip in [false, true] {
            let plain = encode_writer::<false>(&proto, strip, !PF_FIXED)?;
            let framed = encode_writer::<true>(&proto, strip, !PF_FIXED)?;
            assert_eq!(plain.data, framed.data);
            assert_eq!(framed.ends.iter().filter(|&&end| end >> 31 != 0).count(), 1);
            assert_eq!(load(&plain.data)?, proto);
            for data in [&plain.data, &framed.data] {
                assert!(data.capacity() - data.len() <= 64);
            }
        }
        Ok(())
    }

    fn fixture() -> Proto {
        Proto {
            max_stack: 2,
            code: vec![71],
            source: Some(b"@sample.lua".to_vec()),
            constants: vec![
                Constant::Int(i64::MIN),
                Constant::Int(i64::MAX),
                Constant::Int(-1),
                Constant::Int(0),
                Constant::Float(-0.125),
                Constant::Bytes(b"@sample.lua".to_vec().into()),
                Constant::Bytes(vec![0; 200].into()),
                Constant::Bytes(Vec::new().into()),
                Constant::Nil,
                Constant::Bool(false),
                Constant::Bool(true),
            ],
            upvalues: vec![Upvalue {
                in_stack: true,
                index: 0,
                kind: 0,
            }],
            debug: DebugInfo {
                line_deltas: vec![i8::MIN],
                absolute_lines: vec![(0, 1234)],
                locals: vec![Local {
                    name: Some(b"a".to_vec()),
                    start_pc: 0,
                    end_pc: 1,
                }],
                upvalue_names: vec![Some(b"_ENV".to_vec())],
            },
            ..Proto::default()
        }
    }

    #[test]
    fn nested_prototypes_and_reused_strings() -> Result<()> {
        let mut p = fixture();
        p.protos.push(fixture());
        let bytes = dump(&p, false)?;
        assert_eq!(load(&bytes)?, p);
        assert_eq!(dump(&load(&bytes)?, false)?, bytes);
        Ok(())
    }

    #[test]
    fn executable_names_follow_wire_identity_per_load() -> Result<()> {
        let mut p = fixture();
        let label = vec![b'x'; 64];
        p.source = Some(label.clone());
        p.debug.locals[0].name = Some(label.clone());
        p.debug.upvalue_names[0] = Some(label.clone());
        let mut child = fixture();
        child.source = Some(label.clone());
        p.protos = vec![child];
        p.constants.push(Constant::Bytes(Rc::new(label)));
        let bytes = dump(&p, false)?;
        let (decoded, owners) = executable(&bytes, None)?;
        assert_eq!(decoded, p);
        let Constant::Bytes(owner) = decoded.constants.last().unwrap() else {
            return Err("expected string literal".into());
        };
        for name in [
            &decoded.source,
            &decoded.protos[0].source,
            &decoded.debug.locals[0].name,
            &decoded.debug.upvalue_names[0],
        ] {
            let key = name.as_ref().unwrap().as_ptr();
            assert!(Rc::ptr_eq(&owners[&key], owner));
        }
        let (other, separate) = executable(&bytes, None)?;
        let key = other.source.as_ref().unwrap().as_ptr();
        assert!(!Rc::ptr_eq(&separate[&key], owner));
        assert!(executable(&dump(&p, true)?, None)?.1.is_empty());
        Ok(())
    }

    #[test]
    fn string_ids_survive_migration_and_debug_first_references() -> Result<()> {
        let names: Vec<_> = (0..135).map(|n| vec![n; n as usize]).collect();
        let mut ids = StringIds::default();
        for (i, bytes) in names.iter().enumerate() {
            assert_eq!(ids.remember(bytes), None);
            assert_eq!(ids.map.is_some(), i >= ids.small.len());
            for (j, prior) in names[..=i].iter().enumerate() {
                assert_eq!(ids.remember(prior), Some(j as u64 + 1));
            }
        }
        let mut p = fixture();
        let mut first = fixture();
        first.source = Some(names[120].clone());
        let mut second = fixture();
        second.constants = names
            .iter()
            .map(|v| Constant::Bytes(Rc::new(v.clone())))
            .collect();
        second
            .constants
            .push(Constant::Bytes(Rc::new(names[120].clone())));
        p.protos = vec![first, second];
        let blob = dump(&p, false)?;
        let decoded = load(&blob)?;
        assert_eq!(p, decoded);
        let constants = &decoded.protos[1].constants;
        let (Constant::Bytes(x), Constant::Bytes(y)) = (&constants[120], &constants[135]) else {
            return Err("expected string references".into());
        };
        assert!(Rc::ptr_eq(x, y));
        assert_eq!(blob, dump(&decoded, false)?);
        Ok(())
    }

    #[test]
    fn string_backreferences_cannot_address_unpopulated_slots() {
        let mut ids = WireStrings::default();
        for i in 0..30 {
            assert!(ids.get_mut(i).is_none());
            ids.insert(b"");
            assert_eq!(ids.get_mut(i).unwrap().raw, b"");
            assert!(ids.get_mut(i + 1).is_none());
            assert!(ids.get_mut(usize::MAX).is_none());
        }
    }

    #[cfg(feature = "c-host")]
    #[test]
    fn writer_blocks_cover_the_exact_dump() -> Result<()> {
        let mut p = fixture();
        p.protos.push(fixture());
        for strip in [false, true] {
            let chunk = dump(&p, strip)?;
            let framed = dump_blocks(&p, strip)?;
            let blocks = framed.strip_prefix(chunk.as_slice()).unwrap();
            let (words, rest) = blocks.as_chunks::<4>();
            assert!(rest.is_empty());
            let (count, ends) = words.split_last().unwrap();
            assert_eq!(u32::from_le_bytes(*count) as usize, ends.len());
            let mut start = 0;
            for &word in ends {
                let raw = u32::from_le_bytes(word);
                let end = (raw & 0x7fff_ffff) as usize;
                assert!(start <= end && end <= chunk.len());
                if raw >> 31 != 0 {
                    assert!(start < end && chunk[end - 1] == 0);
                }
                start = end;
            }
            assert_eq!(start, chunk.len());
        }
        Ok(())
    }

    #[test]
    fn strip_is_recursive() -> Result<()> {
        let mut p = fixture();
        p.protos.push(fixture());
        let stripped = load(&dump(&p, true)?)?;
        for child in [&stripped, &stripped.protos[0]] {
            assert!(child.source.is_none());
            assert_eq!(child.debug, DebugInfo::default());
            assert_eq!(child.constants, p.constants);
        }
        Ok(())
    }

    #[test]
    fn first_group_controls_consumption_at_nonzero_offsets() {
        assert_eq!(read_groups(&[], usize::MAX), Err(false));
        for first in 0..=u8::MAX {
            let input = [0xff, first, 0, 0xff];
            assert_eq!(read_groups(&input[..1], 1), Err(false));
            if first < 128 {
                assert_eq!(read_groups(&input, 1), Ok((u64::from(first), 2)));
            } else {
                assert_eq!(read_groups(&input[..2], 1), Err(false));
                for last in 0..128u8 {
                    let pair = [0xff, first, last, 0xff];
                    let value = u64::from(first - 128) * 128 + u64::from(last);
                    assert_eq!(read_groups(&pair, 1), Ok((value, 3)));
                }
            }
        }
    }

    #[test]
    fn single_and_multibyte_fields_each_end_one_writer_block() -> Result<()> {
        let mut out = Writer::<true> {
            ends: Vec::new(),
            data: Vec::new(),
            strings: StringIds::default(),
            flag_mask: u8::MAX,
            strip: false,
            remaining_entries: MAX_ENTRIES,
            remaining_bytes: MAX_BYTES,
        };
        for value in [0, 1, 126, 127, 128, 129, 16383, 16384, u64::MAX] {
            let start = out.data.len();
            let blocks = out.ends.len();
            out.var(value);
            assert_eq!(out.ends.len(), blocks + 1);
            assert_eq!(out.ends[blocks] as usize, out.data.len());
            assert_eq!(out.data.len() - start, group_count(value) as usize);
            assert_eq!(read_groups(&out.data, start), Ok((value, out.data.len())));
        }
        let mut p = fixture();
        p.protos = vec![fixture(); 5];
        p.code = vec![p.code[0]; 100];
        p.debug.line_deltas = vec![i8::MIN; 100];
        p.debug.absolute_lines = (0..100).map(|i| (i, i + 1)).collect();
        assert_eq!(load(&dump(&p, false)?)?, p);
        Ok(())
    }

    #[test]
    fn padded_groups_and_overflow() -> Result<()> {
        let p = fixture();
        let mut bytes = dump(&p, false)?;
        let first = HEADER.len() + 1;
        // Keep all instruction alignment unchanged.
        bytes.splice(first..first, [128; 16]);
        assert_eq!(load(&bytes)?, p);
        bytes[first] = 129;
        assert!(load(&bytes).is_err());
        bytes[first] = 128;
        bytes.truncate(first + 16);
        assert!(load(&bytes).is_err());
        Ok(())
    }

    #[cfg(feature = "c-host")]
    #[test]
    fn fixed_buffers_can_split_before_a_long_literal_but_not_inside() -> Result<()> {
        let p = fixture();
        let bytes = dump(&p, false)?;
        let start = bytes.windows(200).position(|w| w == [0; 200]).unwrap();
        assert!(fixed_needs_more(&bytes[..1]));
        assert!(fixed_needs_more(&bytes[..start]));
        assert!(!fixed_needs_more(&bytes[..start + 1]));
        assert!(!fixed_needs_more(&bytes));
        let mut literals = Vec::new();
        assert_eq!(load_fixed(&bytes, &mut literals)?, p);
        assert_eq!(literals.len(), 1);
        assert_eq!(literals[0].0, start);
        Ok(())
    }

    #[test]
    fn fixed_flags_are_live_metadata_only() -> Result<()> {
        let mut p = fixture();
        let ordinary = dump(&p, false)?;
        mark_fixed(&mut p);
        let fixed = dump_live(&p, false)?;
        assert_ne!(fixed, ordinary);
        assert_eq!(dump(&p, false)?, ordinary);
        assert_eq!(dump_live(&load(&fixed)?, false)?, ordinary);
        Ok(())
    }

    #[test]
    fn bad_header_fields_require_their_last_byte() {
        let mut start = 1;
        for (end, reason) in HEADER_FIELDS {
            let mut bad = *HEADER;
            bad[start] ^= 1;
            for n in start..end {
                assert_eq!(header_error(&bad[..n], false), "truncated chunk");
                assert!(binary_threshold(&bad[..n]) > n);
            }
            assert_eq!(load_lua(&bad[..end]).unwrap_err(), reason);
            assert_eq!(binary_threshold(&bad[..end]), 0);
            start = end;
        }
        assert_eq!(start, HEADER.len());
    }

    #[test]
    fn binary_probes_keep_exact_and_streaming_errors_distinct() -> Result<()> {
        assert_eq!(
            load(&HEADER[..1]).unwrap_err(),
            "truncated Lua chunk header"
        );
        assert_eq!(load_lua(&HEADER[..1]).unwrap_err(), "truncated chunk");
        let mut bytes = dump(&fixture(), false)?;
        bytes.push(0);
        assert_eq!(load(&bytes).unwrap_err(), "inconsistent chunk");
        assert_eq!(load_lua(&bytes)?, fixture());
        let first = HEADER.len() + 1;
        bytes.splice(first..first, [255; 16]);
        assert_eq!(load(&bytes).unwrap_err(), "varint overflow");
        assert_eq!(binary_threshold(&bytes), 0);
        Ok(())
    }

    #[test]
    fn complete_reader_probe_retains_owned_prototype() -> Result<()> {
        let mut proto = fixture();
        proto.source = Some(vec![b'x'; 64]);
        let bytes = dump(&proto, false)?;
        let mut retained = None;
        assert!(probe_binary(&bytes[..bytes.len() - 1], Some(&mut retained)) > 0);
        assert!(retained.is_none());
        assert_eq!(probe_binary(&bytes, Some(&mut retained)), 0);
        let (decoded, names) = retained.expect("complete prototype");
        assert_eq!(decoded, proto);
        let source = decoded.source.as_ref().expect("prototype name");
        assert_eq!(names[&source.as_ptr()].as_slice(), source);
        Ok(())
    }

    #[test]
    fn binary_reader_stops_at_first_complete_prototype() -> Result<()> {
        let mut bytes = dump(&fixture(), false)?;
        let end = bytes.len();
        for i in 1..end {
            assert!((i + 1..=end).contains(&binary_threshold(&bytes[..i])));
        }
        let start = bytes.windows(200).position(|w| w == [0; 200]).unwrap();
        assert!(binary_threshold(&bytes[..start + 1]) >= start + 200);
        assert_eq!(binary_threshold(&bytes), 0);
        bytes.push(42);
        assert_eq!(binary_threshold(&bytes), 0);
        bytes[1] = 0;
        assert_eq!(binary_threshold(&bytes), 0);
        Ok(())
    }

    #[test]
    fn lua_load_leaves_suffix_and_uses_a_presence_marker() -> Result<()> {
        let p = Proto {
            max_stack: 2,
            code: vec![71],
            upvalues: vec![Upvalue::default()],
            debug: DebugInfo {
                upvalue_names: vec![Some(b"uv".to_vec())],
                ..DebugInfo::default()
            },
            ..Proto::default()
        };
        let mut bytes = dump(&p, false)?;
        let end = bytes.len();
        assert_eq!(&bytes[end - 5..], &[1, 3, b'u', b'v', 0]);
        for (offset, value) in [(5, 9), (1, 1)] {
            let mut altered = bytes.clone();
            altered[end - offset] = value;
            assert_eq!(load_lua(&altered)?, p);
            assert!(load(&altered).is_err());
        }
        bytes.extend_from_slice(b"not a second prototype");
        assert_eq!(load_lua(&bytes)?, p);
        assert!(load(&bytes).is_err());
        Ok(())
    }

    #[test]
    fn incomplete_chunks_and_unknown_opcodes_are_rejected() -> Result<()> {
        let mut p = fixture();
        let bytes = dump(&p, false)?;
        for i in 0..bytes.len() {
            assert!(load(&bytes[..i]).is_err());
        }
        p.code[0] = 127;
        assert!(dump(&p, false).is_err());
        Ok(())
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;

    #[kani::proof]
    fn chunk_read_fields_and_padding() {
        let pos: usize = kani::any();
        let width: usize = kani::any();
        let len: usize = kani::any();
        let wide = pos as u128 + width as u128;
        let end = field_end(pos, width, len);
        assert_eq!(end.is_some(), wide <= len as u128);
        assert_eq!(split_block(pos, width, len, true), wide > len as u128);
        assert_eq!(
            split_block(pos, width, len, false),
            pos < len && wide > len as u128
        );
        if let Some(n) = end {
            assert!(pos <= n && n <= len && n - pos == width);
        }
        let pad = (4 - pos % 4) % 4;
        if let Some(n) = field_end(pos, pad, len) {
            assert_eq!(n % 4, 0);
            assert!(n - pos < 4);
        }
        let marker: usize = kani::any();
        let n = name_count(false, marker, len);
        assert_eq!(n, if marker != 0 { len } else { 0 });
        assert_eq!(name_count(true, marker, len), marker);
    }

    #[kani::proof]
    fn chunk_integer_matches_lua() {
        let x: i64 = kani::any();
        let bits = integer_code(x);
        let expected = if x >= 0 {
            2 * (x as u64)
        } else {
            2 * !(x as u64) + 1
        };
        assert_eq!(bits, expected);
        assert_eq!(signed_value(bits), x);
        let wire: u64 = kani::any();
        let magnitude = (wire >> 1) as i64;
        assert_eq!(
            signed_value(wire),
            if wire & 1 != 0 { !magnitude } else { magnitude }
        );
        assert_eq!(integer_code(signed_value(wire)), wire);
    }

    #[kani::proof]
    fn chunk_varint_step_matches_lua() {
        let x: u64 = kani::any();
        let b: u8 = kani::any();
        let step = extend_group(x, b);
        if x > (u64::MAX >> 7) {
            assert!(step.is_none());
        } else {
            assert_eq!(step, Some((x << 7) | (u64::from(b) & 127)));
        }
    }

    #[kani::proof]
    #[kani::unwind(11)]
    fn chunk_varint_canonical_roundtrip() {
        let value: u64 = kani::any();
        let n = group_count(value);
        assert_eq!(n == 1, value < 128);
        if value < 128 {
            assert_eq!(group(value, 0), value as u8);
        }
        assert!((1..=10).contains(&n));
        let mut decoded = 0;
        let mut remaining = value;
        for i in 0..n {
            let byte = group(value, i);
            assert_eq!(byte & 127, (remaining & 127) as u8);
            assert_eq!(byte >= 128, i != 0);
            remaining >>= 7;
            assert_eq!(remaining == 0, i + 1 == n);
            decoded = extend_group(decoded, group(value, n - 1 - i)).unwrap();
        }
        assert_eq!(decoded, value);
    }
}
