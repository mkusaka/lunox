//! Bounded standard input requests and result lengths.
#![feature(proc_macro_hygiene)]
use vstd::prelude::*;

#[path = "../src/kernels/host_input.rs"]
mod kernels;
pub(crate) use kernels::*;

verus! {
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

    // Abstract values as tokens. A clone preserves its token.
    type Value = u64;
    type Values = Vec<Value>;

    fn recover_binding(file: i64, thread: i64) -> (words: (i64, i64))
        requires i64::MIN<file<0, 0<=thread<=usize::MAX,
        ensures words==(file,thread),
    {
        read_binding(-file,thread as usize).unwrap()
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

    fn recover_write(wire: i64, len: i64) -> (words: (i64, i64))
        requires i64::MIN<wire<0 || wire>1, 1024<len<=usize::MAX,
        ensures words==(wire,len),
    {
        write_binding(wire,len as usize).unwrap()
    }

    fn advance_block(used: usize, capacity: usize, received: usize) -> (end: usize)
        requires received<=1024,
        ensures
            used+1024<=capacity ==> used<=end<=capacity && end==used+received,
            used+1024>capacity ==> end==used,
    {
        if block_fits(used,capacity) { used+received } else { used }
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
