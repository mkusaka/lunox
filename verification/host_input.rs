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
