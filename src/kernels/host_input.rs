//! Kernels proved by verification/host_input.rs.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(all(not(verus_keep_ghost), feature = "c-host", target_os = "linux"))]
use crate::vm::{Value, Values};

#[cfg(any(verus_keep_ghost, all(feature = "c-host", target_os = "linux")))]
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const FILE_BLOCK: usize = 1024;

// Lua 5.5 reads the longest candidate numeral, even if conversion will
// fail (for example an unfinished exponent). Only the lookahead stays
// in the stream. The 200-byte limit excludes initial whitespace.
#[derive(Clone, Copy)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Numeral {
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum NumberStep {
    Space,
    Take(Numeral),
    End,
    TooLong,
}

// Negative file handles distinguish caller-owned streams. Thread zero
// is the main stack. A thread must fit the signed LP64 wire word.
#[cfg(any(verus_keep_ghost, all(feature = "c-host", target_os = "linux")))]
#[cfg_attr(verus_keep_ghost, verus_spec(binding =>
    ensures
        binding.is_some() == (0<raw && thread<=i64::MAX),
        binding.is_some() ==> i64::MIN<binding.unwrap().0<0,
        binding.is_some() ==> -binding.unwrap().0==raw,
        binding.is_some() ==> 0<=binding.unwrap().1==thread,
))]
pub(crate) fn read_binding(raw: i64, thread: usize) -> Option<(i64, i64)> {
    if raw <= 0 || thread as u64 > i64::MAX as u64 {
        None
    } else {
        Some((-raw, thread as i64))
    }
}

// Exclude missing, empty and preallocated memory-error sentinels.
// A negative handle refers to an external string.
#[cfg(any(verus_keep_ghost, all(feature = "c-host", target_os = "linux")))]
#[cfg_attr(verus_keep_ghost, verus_spec(binding =>
    ensures
        binding.is_some() == ((i64::MIN<wire<0 || wire>1) && 1024<len<=i64::MAX),
        binding.is_some() ==> binding.unwrap()==(wire,len as i64),
        binding.is_some() ==> binding.unwrap().1 as usize==len,
))]
pub(crate) fn write_binding(wire: i64, len: usize) -> Option<(i64, i64)> {
    if wire == i64::MIN
        || matches!(wire, 0 | 1)
        || len <= FILE_BLOCK
        || len as u64 > i64::MAX as u64
    {
        None
    } else {
        Some((wire, len as i64))
    }
}

// Zero identifies the end of the line. Each argument carries a length
// and a flag indicating whether a tab should precede it.
#[cfg(any(verus_keep_ghost, all(feature = "c-host", target_os = "linux")))]
#[cfg_attr(verus_keep_ghost, verus_spec(binding =>
    ensures
        binding.is_some() == (wire!=0 && len<=i64::MAX),
        binding.is_some() ==> binding.unwrap().0 as usize==len,
        binding.is_some() ==> binding.unwrap().1==(if tab { 1i64 } else { 0i64 }),
))]
pub(crate) fn print_binding(wire: i64, len: usize, tab: bool) -> Option<(i64, i64)> {
    if wire == 0 || len as u64 > i64::MAX as u64 {
        None
    } else {
        Some((len as i64, if tab { 1 } else { 0 }))
    }
}

#[cfg(any(verus_keep_ghost, all(feature = "c-host", target_os = "linux")))]
#[cfg_attr(verus_keep_ghost, verus_spec(fits =>
    ensures fits == (used + 1024 <= capacity),
))]
pub(crate) fn block_fits(used: usize, capacity: usize) -> bool {
    used <= capacity && FILE_BLOCK <= capacity - used
}

// Only the first growth relocates inline bytes. A virtual reader can
// keep its prefix on the VM side and send a zero-length reservation.
#[cfg(any(verus_keep_ghost, all(feature = "c-host", target_os = "linux")))]
#[cfg_attr(verus_keep_ghost, verus_spec(wire =>
    ensures
        wire.is_some() == (1024<=used<=capacity && used<=i64::MAX && (prior==0 || prior==used)),
        wire.is_some() ==> wire.unwrap().0 == used,
        wire.is_some() && capacity==1024 ==> wire.unwrap().0==1024,
        wire.is_some() ==> wire.unwrap().1 <= prior,
        wire.is_some() ==> (wire.unwrap().1 == 0 ||
            (wire.unwrap().0 == 1024 && wire.unwrap().1 == 1024)),
        wire.is_some() && used==1024 ==> wire.unwrap().1 == prior,
        wire.is_some() && used>1024 ==> wire.unwrap().1 == 0,
))]
pub(crate) fn promotion_request(
    used: usize,
    prior: usize,
    capacity: usize,
) -> Option<(i64, usize)> {
    if used < FILE_BLOCK
        || used > capacity
        || used as u64 > i64::MAX as u64
        || (prior != 0 && prior != used)
    {
        None
    } else {
        let inline = if used == FILE_BLOCK { prior } else { 0 };
        Some((used as i64, inline))
    }
}

#[allow(clippy::manual_is_ascii_check)] // Verus has no contract for is_ascii_digit.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result == step(state,used as int,byte),
        result matches NumberStep::Take(_) ==> used<200,
        result == NumberStep::TooLong ==> used>=200,
))]
pub(crate) fn number_step(state: Numeral, used: usize, byte: u8) -> NumberStep {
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

#[cfg_attr(verus_keep_ghost, verus_spec(span =>
    ensures
        span.0<=span.1<=data.len(),
        span.1-span.0<=200,
        prefix(data@,span.1 as int).is_some(),
        prefix(data@,span.1 as int).unwrap().1==span.0,
        span.1<data.len() ==> step(prefix(data@,span.1 as int).unwrap().0,
            span.1-span.0,data@[span.1 as int])==
                (if span.2 {NumberStep::End} else {NumberStep::TooLong}),
        !span.2 ==> span.1<data.len() && span.1-span.0==200,
))]
pub(crate) fn number_span(data: &[u8]) -> (usize, usize, bool) {
    let mut state = Numeral::Start;
    let mut start = 0;
    let mut end = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start<=end<=data.len(),
            end-start<=200,
            prefix(data@,end as int)==Some((state,start as int)),
        decreases data.len()-end,
    ))]
    while end < data.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(prefix(data@,end+1)==match step(state,end-start,data@[end as int]) {
                NumberStep::Space => Some((state,start+1)),
                NumberStep::Take(next) => Some((next,start as int)),
                _ => None,
            });
        }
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

// Lua 5.5 accepts [rwa], an optional plus and zero or more binary
// extensions. Return the access mode prefix before extensions.
#[cfg_attr(verus_keep_ghost, verus_spec(width =>
    ensures
        width.is_some() == (access(mode@) && binary_tail(mode@,access_width(mode@))),
        width.is_some() ==> width.unwrap()==access_width(mode@),
        width.is_some() ==> 1<=width.unwrap()<=2 && width.unwrap()<=mode.len(),
))]
pub(crate) fn file_mode(mode: &[u8]) -> Option<usize> {
    if mode.is_empty() || !matches!(mode[0], b'r' | b'w' | b'a') {
        return None;
    }
    let core = if mode.len() > 1 && mode[1] == b'+' {
        2
    } else {
        1
    };
    let mut i = core;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            access(mode@),
            1<=core<=2,
            core==access_width(mode@),
            core<=i<=mode.len(),
            binary_tail(mode@,core as int)==binary_tail(mode@,i as int),
        decreases mode.len()-i,
    ))]
    while i < mode.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(binary_tail(mode@,i as int)==(mode@[i as int]==0 ||
                (mode@[i as int]==98 && binary_tail(mode@,i+1))));
        }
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

#[cfg(any(verus_keep_ghost, all(feature = "c-host", target_os = "linux")))]
#[cfg_attr(verus_keep_ghost, verus_spec(frame =>
    requires
        fields.len()+2 <= usize::MAX,
        control.is_some() ==> !default && !write,
    ensures
        frame.len() == fields.len() + if write && !default {2int} else {1int},
        default ==> frame@ =~= fields@.push(*file),
        !default && write ==> frame@ =~= (seq![*file]+fields@).push(*file),
        !default && !write && control.is_none() ==> frame@ =~= seq![*file]+fields@,
        control.is_some() ==> frame@ =~= seq![*control.unwrap()]+fields@,
))]
pub(crate) fn callback_values(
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

#[cfg_attr(verus_keep_ghost, verus_spec(end =>
    ensures
        end.is_some() == (start + pending + len <= limit),
        end.is_some() ==> end.unwrap() == start + pending + len,
        end.is_some() ==> start <= end.unwrap() <= limit,
))]
pub(crate) fn write_end(start: usize, pending: usize, len: usize, limit: usize) -> Option<usize> {
    if start > limit || pending > limit - start || len > limit - start - pending {
        None
    } else {
        Some(start + pending + len)
    }
}

// A newline comes from rposition on the pending write.
#[cfg_attr(verus_keep_ghost, verus_spec(tail =>
    requires newline.is_some() ==> newline.unwrap() < length,
    ensures
        tail <= length,
        capacity == 0 || newline.is_none() ==> tail == 0,
        capacity > 0 ==> tail < capacity,
        newline.is_some() ==> newline.unwrap() < length - tail,
        newline.is_some() && length - newline.unwrap() - 1 < capacity
            ==> tail == length - newline.unwrap() - 1,
))]
pub(crate) fn line_tail(length: usize, newline: Option<usize>, capacity: usize) -> usize {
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

#[cfg(any(verus_keep_ghost, all(feature = "c-host", target_os = "linux")))]
#[cfg_attr(verus_keep_ghost, verus_spec(wire =>
    ensures
        wire.is_some() == ((0 <= role <= 2 && 0 <= action <= 2)
            || (role == 0 && action == 3)),
        wire.is_some() ==> 0 <= wire.unwrap() <= 9,
        wire.is_some() ==> ((wire.unwrap() == 9) == (role == 0 && action == 3)),
        wire.is_some() && wire.unwrap() < 9 ==> wire.unwrap() == 3 * role + action,
        wire.is_some() && wire.unwrap() < 9 ==> wire.unwrap() / 3 == role,
        wire.is_some() && wire.unwrap() < 9 ==> wire.unwrap() % 3 == action,
))]
pub(crate) fn standard_operation(role: i64, action: i64) -> Option<i64> {
    if role == 0 && action == 3 {
        Some(9)
    } else {
        stream_pair(action, role)
    }
}

// Write and buffering commands put the stream in the low digit. Seek
// commands put the origin there instead. Each digit has three choices.
#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(wire =>
    ensures
        wire.is_some() == (0 <= low <= 2 && 0 <= high <= 2),
        wire.is_some() ==> 0 <= wire.unwrap() < 9,
        wire.is_some() ==> wire.unwrap() == low + 3 * high,
        wire.is_some() ==> wire.unwrap() % 3 == low,
        wire.is_some() ==> wire.unwrap() / 3 == high,
        wire.is_some() && high <= 1 ==> wire.unwrap() < 6,
))]
pub(crate) fn stream_pair(low: i64, high: i64) -> Option<i64> {
    if matches!(low, 0..=2) && matches!(high, 0..=2) {
        Some(low + 3 * high)
    } else {
        None
    }
}

#[cfg(any(verus_keep_ghost, all(feature = "c-host", target_os = "linux")))]
#[cfg_attr(verus_keep_ghost, verus_spec(wire =>
    ensures
        size.is_none() ==> wire == 1024,
        size.is_some() ==> wire == size.unwrap(),
        size.is_some() ==> (wire as u64) == (size.unwrap() as u64),
))]
pub(crate) fn host_buffer_size(size: Option<i64>) -> i64 {
    size.unwrap_or(1024)
}

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(next =>
    ensures
        next.is_some() == (before >= 0 && 0 <= written <= requested
            && (success ==> written == requested) && before + written <= i64::MAX),
        next.is_some() ==> next.unwrap() == before + written,
        next.is_some() ==> before <= next.unwrap() <= before + requested,
        next.is_some() && success ==> next.unwrap() == before + requested,
))]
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

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_some() == (done <= goal),
        result.is_some() ==> 0 <= result.unwrap() <= 1024,
        result.is_some() ==> done + result.unwrap() <= goal,
        done < goal ==> result.unwrap() > 0,
        done <= goal <= done + 1024 ==> result.unwrap() == goal - done,
        goal > done + 1024 ==> result.unwrap() == 1024,
))]
pub(crate) fn input_count(goal: usize, done: usize) -> Option<i64> {
    if done > goal {
        None
    } else {
        Some((goal - done).min(1024) as i64)
    }
}

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(wire =>
    ensures -257 <= wire <= -2, -2 - wire == byte,
))]
pub(crate) fn pushback(byte: u8) -> i64 {
    -2 - byte as i64
}

#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(fits =>
    ensures
        fits == ((-257 <= request <= -2 && count == 0)
            || (request == -1 && count <= 1024)
            || (request == 0 && count <= 1)
            || (1 <= request <= 1024 && count <= request)),
        fits ==> count <= 1024,
))]
pub(crate) fn stdin_reply_fits(request: i64, count: usize) -> bool {
    match request {
        -257..=-2 => count == 0,
        -1 => count <= 1024,
        0 => count <= 1,
        1..=1024 => count <= request as usize,
        _ => false,
    }
}

// The transport uses zero for success. A callback can fail without
// setting errno. Negative one is the input marker reservation failure.
#[cfg(any(verus_keep_ghost, feature = "c-host"))]
#[cfg_attr(verus_keep_ghost, verus_spec(code =>
    ensures
        raw == -1 ==> code == -1,
        1<=raw<=4095 ==> code == raw,
        (raw==4096) == (code==0),
        !(raw == -1 || 1<=raw<=4096) ==> code == 5,
))]
pub(crate) fn stream_errno(raw: i64) -> i32 {
    match raw {
        -1 => -1,
        1..=4095 => raw as i32,
        4096 => 0,
        _ => 5,
    }
}
