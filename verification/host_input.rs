//! Bounded standard input requests and result lengths.
use vstd::prelude::*;

verus! {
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
