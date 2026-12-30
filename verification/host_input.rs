//! Bounded standard input requests and result lengths.
use vstd::prelude::*;

verus! {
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

    // Independent transition table in terms of C locale byte codes.
    spec fn token(state: Numeral, c: u8) -> Option<Numeral> {
        let d = 48 <= c <= 57;
        let h = d || 65 <= c <= 70 || 97 <= c <= 102;
        let e = c == 69 || c == 101;
        let p = c == 80 || c == 112;
        match state {
            Numeral::Start | Numeral::Signed =>
                if state==Numeral::Start && (c==43 || c==45) { Some(Numeral::Signed) }
                else if c==48 { Some(Numeral::Zero) }
                else if d { Some(Numeral::Integer) }
                else if c==46 { Some(Numeral::Point) }
                else { None },
            Numeral::Zero | Numeral::Integer =>
                if state==Numeral::Zero && (c==88 || c==120) { Some(Numeral::HexPrefix) }
                else if d { Some(Numeral::Integer) }
                else if c==46 { Some(Numeral::Fraction) }
                else if e { Some(Numeral::Exponent) }
                else { None },
            Numeral::HexPrefix =>
                if h { Some(Numeral::HexInteger) }
                else if c==46 { Some(Numeral::HexPoint) }
                else { None },
            Numeral::HexInteger =>
                if h { Some(Numeral::HexInteger) }
                else if c==46 { Some(Numeral::HexFraction) }
                else if p { Some(Numeral::Exponent) }
                else { None },
            Numeral::Point => if d { Some(Numeral::Fraction) } else { None },
            Numeral::HexPoint => if h { Some(Numeral::HexFraction) } else { None },
            Numeral::Fraction =>
                if d { Some(Numeral::Fraction) }
                else if e { Some(Numeral::Exponent) }
                else { None },
            Numeral::HexFraction =>
                if h { Some(Numeral::HexFraction) }
                else if p { Some(Numeral::Exponent) }
                else { None },
            Numeral::Exponent => if d || c==43 || c==45 { Some(Numeral::Scale) } else { None },
            Numeral::Scale => if d { Some(Numeral::Scale) } else { None },
        }
    }

    spec fn step(state: Numeral, used: int, c: u8) -> NumberStep {
        if state==Numeral::Start && (9<=c<=13 || c==32) { NumberStep::Space }
        else {
            match token(state,c) {
                None => NumberStep::End,
                Some(next) => if used>=200 { NumberStep::TooLong } else { NumberStep::Take(next) },
            }
        }
    }

    spec fn prefix(data: Seq<u8>, n: int) -> Option<(Numeral,int)>
        recommends 0<=n<=data.len()
        decreases n
    {
        if n<=0 { Some((Numeral::Start,0)) }
        else {
            match prefix(data,n-1) {
                None => None,
                Some((phase,first)) => match step(phase,n-1-first,data[n-1]) {
                    NumberStep::Space => Some((phase,first+1)),
                    NumberStep::Take(next) => Some((next,first)),
                    _ => None,
                }
            }
        }
    }

    fn number_step(state: Numeral, used: usize, byte: u8) -> (result: NumberStep)
        ensures
            result == step(state,used as int,byte),
            result matches NumberStep::Take(_) ==> used<200,
            result == NumberStep::TooLong ==> used>=200,
    {
        // START RUST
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
        // END RUST
    }

    fn number_span(data: &[u8]) -> (span: (usize, usize, bool))
        ensures
            span.0<=span.1<=data.len(),
            span.1-span.0<=200,
            prefix(data@,span.1 as int).is_some(),
            prefix(data@,span.1 as int).unwrap().1==span.0,
            span.1<data.len() ==> step(prefix(data@,span.1 as int).unwrap().0,
                span.1-span.0,data@[span.1 as int])==
                    (if span.2 {NumberStep::End} else {NumberStep::TooLong}),
            !span.2 ==> span.1<data.len() && span.1-span.0==200,
    {
        // START RUST
        let mut state = Numeral::Start;
        let mut start = 0;
        let mut end = 0;
        while end < data.len()
            invariant
                start<=end<=data.len(),
                end-start<=200,
                prefix(data@,end as int)==Some((state,start as int)),
            decreases data.len()-end,
        {
            assert(prefix(data@,end+1)==match step(state,end-start,data@[end as int]) {
                NumberStep::Space => Some((state,start+1)),
                NumberStep::Take(next) => Some((next,start as int)),
                _ => None,
            });
            match number_step(state, end - start, data[end]) {
                NumberStep::Space => start += 1,
                NumberStep::Take(next) => state = next,
                NumberStep::End => return (start, end, true),
                NumberStep::TooLong => return (start, end, false),
            }
            end += 1;
        }
        (start, end, true)
        // END RUST
    }

    // Abstract values as tokens. A clone preserves its token.
    type Value = u64;
    type Values = Vec<Value>;

    fn callback_values(
        file: &Value,
        fields: &[Value],
        control: Option<&Value>,
        default: bool,
        write: bool,
    ) -> (frame: Values)
        requires
            fields.len()+2 <= usize::MAX,
            control.is_some() ==> !default && !write,
        ensures
            frame.len() == fields.len() + if write && !default {2int} else {1int},
            default ==> frame@ =~= fields@.push(*file),
            !default && write ==> frame@ =~= (seq![*file]+fields@).push(*file),
            !default && !write && control.is_none() ==> frame@ =~= seq![*file]+fields@,
            control.is_some() ==> frame@ =~= seq![*control.unwrap()]+fields@,
    {
        // START RUST
        let mut frame = Vec::with_capacity(fields.len() + if write && !default { 2 } else { 1 });
        if !default {
            frame.push(control.unwrap_or(file).clone());
        }
        frame.extend_from_slice(fields);
        if default || write {
            frame.push(file.clone());
        }
        frame
        // END RUST
    }

    const FILE_BLOCK: usize = 1024;

    fn promotion_request(used: usize, prior: usize, capacity: usize) -> (wire: Option<(i64, usize)>)
        ensures
            wire.is_some() == (1024<=used<=capacity && used<=i64::MAX && (prior==0 || prior==used)),
            wire.is_some() ==> wire.unwrap().0 == used,
            wire.is_some() && capacity==1024 ==> wire.unwrap().0==1024,
            wire.is_some() ==> wire.unwrap().1 <= prior,
            wire.is_some() ==> (wire.unwrap().1 == 0 ||
                (wire.unwrap().0 == 1024 && wire.unwrap().1 == 1024)),
            wire.is_some() && used==1024 ==> wire.unwrap().1 == prior,
            wire.is_some() && used>1024 ==> wire.unwrap().1 == 0,
    {
        // START RUST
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
        // END RUST
    }

    fn read_binding(raw: i64, thread: usize) -> (binding: Option<(i64, i64)>)
        ensures
            binding.is_some() == (0<raw && thread<=i64::MAX),
            binding.is_some() ==> i64::MIN<binding.unwrap().0<0,
            binding.is_some() ==> -binding.unwrap().0==raw,
            binding.is_some() ==> 0<=binding.unwrap().1==thread,
    {
        // START RUST
        if raw <= 0 || thread as u64 > i64::MAX as u64 {
            None
        } else {
            Some((-raw, thread as i64))
        }
        // END RUST
    }

    fn recover_binding(file: i64, thread: i64) -> (words: (i64, i64))
        requires i64::MIN<file<0, 0<=thread<=usize::MAX,
        ensures words==(file,thread),
    {
        read_binding(-file,thread as usize).unwrap()
    }

    pub(crate) fn stream_errno(raw: i64) -> (code: i32)
        ensures
            raw == -1 ==> code == -1,
            1<=raw<=4095 ==> code == raw,
            (raw==4096) == (code==0),
            !(raw == -1 || 1<=raw<=4096) ==> code == 5,
    {
        // START RUST
        match raw {
            -1 => -1,
            1..=4095 => raw as i32,
            4096 => 0,
            _ => 5,
        }
        // END RUST
    }

    spec fn access(data: Seq<u8>) -> bool {
        data.len()>0 && (data[0]==114 || data[0]==119 || data[0]==97)
    }

    spec fn access_width(data: Seq<u8>) -> int {
        if data.len()>=2 && data[1]==43 { 2 } else { 1 }
    }

    // A NUL ends the C string. The suffix after it is immaterial.
    spec fn binary_tail(data: Seq<u8>, i: int) -> bool
        recommends i>=0
        decreases data.len()-i
    {
        i>=data.len() || data[i]==0 || (data[i]==98 && binary_tail(data,i+1))
    }

    fn file_mode(mode: &[u8]) -> (width: Option<usize>)
        ensures
            width.is_some() == (access(mode@) && binary_tail(mode@,access_width(mode@))),
            width.is_some() ==> width.unwrap()==access_width(mode@),
            width.is_some() ==> 1<=width.unwrap()<=2 && width.unwrap()<=mode.len(),
    {
        // START RUST
        if mode.is_empty() || !matches!(mode[0], b'r' | b'w' | b'a') {
            return None;
        }
        let core = if mode.len() > 1 && mode[1] == b'+' {
            2
        } else {
            1
        };
        let mut i = core;
        while i < mode.len()
            invariant
                access(mode@),
                1<=core<=2,
                core==access_width(mode@),
                core<=i<=mode.len(),
                binary_tail(mode@,core as int)==binary_tail(mode@,i as int),
            decreases mode.len()-i,
        {
            assert(binary_tail(mode@,i as int)==(mode@[i as int]==0 ||
                (mode@[i as int]==98 && binary_tail(mode@,i+1))));
            if mode[i] == 0 {
                return Some(core);
            }
            if mode[i] != b'b' {
                return None;
            }
            i += 1;
        }
        Some(core)
        // END RUST
    }

    fn print_binding(wire: i64, len: usize, tab: bool) -> (binding: Option<(i64, i64)>)
        ensures
            binding.is_some() == (wire!=0 && len<=i64::MAX),
            binding.is_some() ==> binding.unwrap().0 as usize==len,
            binding.is_some() ==> binding.unwrap().1==(if tab { 1i64 } else { 0i64 }),
    {
        // START RUST
        if wire == 0 || len as u64 > i64::MAX as u64 {
            None
        } else {
            Some((len as i64, if tab { 1 } else { 0 }))
        }
        // END RUST
    }

    fn write_binding(wire: i64, len: usize) -> (binding: Option<(i64, i64)>)
        ensures
            binding.is_some() == ((i64::MIN<wire<0 || wire>1) && 1024<len<=i64::MAX),
            binding.is_some() ==> binding.unwrap()==(wire,len as i64),
            binding.is_some() ==> binding.unwrap().1 as usize==len,
    {
        // START RUST
        if wire == i64::MIN
            || matches!(wire, 0 | 1)
            || len <= FILE_BLOCK
            || len as u64 > i64::MAX as u64
        {
            None
        } else {
            Some((wire, len as i64))
        }
        // END RUST
    }

    fn recover_write(wire: i64, len: i64) -> (words: (i64, i64))
        requires i64::MIN<wire<0 || wire>1, 1024<len<=usize::MAX,
        ensures words==(wire,len),
    {
        write_binding(wire,len as usize).unwrap()
    }

    fn block_fits(used: usize, capacity: usize) -> (fits: bool)
        ensures fits == (used + 1024 <= capacity),
    {
        // START RUST
        used <= capacity && FILE_BLOCK <= capacity - used
        // END RUST
    }

    fn advance_block(used: usize, capacity: usize, received: usize) -> (end: usize)
        requires received<=1024,
        ensures
            used+1024<=capacity ==> used<=end<=capacity && end==used+received,
            used+1024>capacity ==> end==used,
    {
        if block_fits(used,capacity) { used+received } else { used }
    }

    fn input_count(goal: usize, done: usize) -> (result: Option<i64>)
        ensures
            result.is_some() == (done <= goal),
            result.is_some() ==> 0 <= result.unwrap() <= 1024,
            result.is_some() ==> done + result.unwrap() <= goal,
            done < goal ==> result.unwrap() > 0,
            done <= goal <= done + 1024 ==> result.unwrap() == goal - done,
            goal > done + 1024 ==> result.unwrap() == 1024,
    {
        // START RUST
        if done > goal {
            None
        } else {
            Some((goal - done).min(1024) as i64)
        }
        // END RUST
    }

    fn pushback(byte: u8) -> (wire: i64)
        ensures -257 <= wire <= -2, -2 - wire == byte,
    {
        // START RUST
        -2 - byte as i64
        // END RUST
    }

    fn stdin_reply_fits(request: i64, count: usize) -> (fits: bool)
        ensures
            fits == ((-257 <= request <= -2 && count == 0)
                || (request == -1 && count <= 1024)
                || (request == 0 && count <= 1)
                || (1 <= request <= 1024 && count <= request)),
            fits ==> count <= 1024,
    {
        // START RUST
        match request {
            -257..=-2 => count == 0,
            -1 => count <= 1024,
            0 => count <= 1,
            1..=1024 => count <= request as usize,
            _ => false,
        }
        // END RUST
    }

    fn write_end(start: usize, pending: usize, len: usize, limit: usize) -> (end: Option<usize>)
        ensures
            end.is_some() == (start + pending + len <= limit),
            end.is_some() ==> end.unwrap() == start + pending + len,
            end.is_some() ==> start <= end.unwrap() <= limit,
    {
        // START RUST
        if start > limit || pending > limit - start || len > limit - start - pending {
            None
        } else {
            Some(start + pending + len)
        }
        // END RUST
    }

    pub(crate) fn write_progress(
        before: i64,
        requested: usize,
        written: i64,
        success: bool,
    ) -> (next: Option<i64>)
        ensures
            next.is_some() == (before >= 0 && 0 <= written <= requested
                && (success ==> written == requested) && before + written <= i64::MAX),
            next.is_some() ==> next.unwrap() == before + written,
            next.is_some() ==> before <= next.unwrap() <= before + requested,
            next.is_some() && success ==> next.unwrap() == before + requested,
    {
        // START RUST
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
        // END RUST
    }

    pub(crate) fn stream_pair(low: i64, high: i64) -> (wire: Option<i64>)
        ensures
            wire.is_some() == (0 <= low <= 2 && 0 <= high <= 2),
            wire.is_some() ==> 0 <= wire.unwrap() < 9,
            wire.is_some() ==> wire.unwrap() == low + 3 * high,
            wire.is_some() ==> wire.unwrap() % 3 == low,
            wire.is_some() ==> wire.unwrap() / 3 == high,
            wire.is_some() && high <= 1 ==> wire.unwrap() < 6,
    {
        // START RUST
        if matches!(low, 0..=2) && matches!(high, 0..=2) {
            Some(low + 3 * high)
        } else {
            None
        }
        // END RUST
    }

    fn host_buffer_size(size: Option<i64>) -> (wire: i64)
        ensures
            size.is_none() ==> wire == 1024,
            size.is_some() ==> wire == size.unwrap(),
            size.is_some() ==> (wire as u64) == (size.unwrap() as u64),
    {
        // START RUST
        size.unwrap_or(1024)
        // END RUST
    }

    proof fn lp64_size_bits(wire: i64)
        ensures
            ((wire as u64) as i64) == wire,
            wire < 0 ==> (wire as u64) > (i64::MAX as u64),
            wire >= 0 ==> (wire as u64) <= (i64::MAX as u64),
    {
        assert(((wire as u64) as i64) == wire) by(bit_vector);
        assert((wire < 0) == ((wire as u64) > (i64::MAX as u64))) by(bit_vector);
    }

    fn standard_operation(role: i64, action: i64) -> (wire: Option<i64>)
        ensures
            wire.is_some() == ((0 <= role <= 2 && 0 <= action <= 2)
                || (role == 0 && action == 3)),
            wire.is_some() ==> 0 <= wire.unwrap() <= 9,
            wire.is_some() ==> ((wire.unwrap() == 9) == (role == 0 && action == 3)),
            wire.is_some() && wire.unwrap() < 9 ==> wire.unwrap() == 3 * role + action,
            wire.is_some() && wire.unwrap() < 9 ==> wire.unwrap() / 3 == role,
            wire.is_some() && wire.unwrap() < 9 ==> wire.unwrap() % 3 == action,
    {
        // START RUST
        if role == 0 && action == 3 {
            Some(9)
        } else {
            stream_pair(action, role)
        }
        // END RUST
    }

    fn line_tail(length: usize, newline: Option<usize>, capacity: usize) -> (tail: usize)
        requires newline.is_some() ==> newline.unwrap() < length,
        ensures
            tail <= length,
            capacity == 0 || newline.is_none() ==> tail == 0,
            capacity > 0 ==> tail < capacity,
            newline.is_some() ==> newline.unwrap() < length - tail,
            newline.is_some() && length - newline.unwrap() - 1 < capacity
                ==> tail == length - newline.unwrap() - 1,
    {
        // START RUST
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
        // END RUST
    }

    fn line_write_slices(start: usize, length: usize, newline: Option<usize>, capacity: usize)
        -> (bounds: (usize, usize))
        requires
            start+length <= usize::MAX,
            newline.is_some() ==> newline.unwrap() < length,
        ensures
            start <= bounds.0 <= start+length,
            bounds.0-start == length-bounds.1,
            start+length-bounds.0 == bounds.1,
            newline.is_some() ==> start+newline.unwrap() < bounds.0,
    {
        let tail = line_tail(length,newline,capacity);
        (start+length-tail,tail)
    }

    fn advance_read(goal: usize, done: usize, received: usize) -> (next: Option<usize>)
        requires done < goal,
        ensures
            next.is_some() ==> done < next.unwrap() <= goal,
            next.is_some() ==> next.unwrap() == done + received,
            next.is_some() == (received > 0 && received <= 1024 && done + received <= goal),
    {
        let request = input_count(goal, done).unwrap();
        if received == 0 || !stdin_reply_fits(request,received) {
            None
        } else {
            Some(done + received)
        }
    }
}
