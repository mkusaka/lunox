//! Bounded standard input requests and result lengths.
use vstd::prelude::*;

verus! {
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
