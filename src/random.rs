//! Per-state Lua 5.5 pseudo-random stream (xoshiro256**).
//! Intended for simulations and games. Explicit seeds reproduce Lua's sequences.
use crate::stdlib::integer;
use crate::vm::Value::{self, Float, Int, Nil};
use std::hash::{BuildHasher, RandomState};

#[derive(Clone, Debug)]
pub(crate) struct Random([u64; 4]);

fn automatic_seed() -> i64 {
    // The host's randomized hash builder provides a safe, platform-specific
    // initial seed. Lua exposes the seeds so the caller can replay a stream.
    RandomState::new().hash_one(0_u64) as i64
}

impl Default for Random {
    fn default() -> Self {
        Self::seeded(automatic_seed(), 0)
    }
}

impl Random {
    #[cfg(any(feature = "c-host", kani))]
    pub(crate) fn host_bytes(&self) -> [u8; 32] {
        let mut bytes = [0; 32];
        for (chunk, word) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(self.0) {
            chunk.copy_from_slice(&word.to_ne_bytes());
        }
        bytes
    }

    #[cfg(any(feature = "c-host", kani))]
    pub(crate) fn from_host_bytes(bytes: [u8; 32]) -> Self {
        Self(std::array::from_fn(|i| {
            u64::from_ne_bytes(bytes.as_chunks::<8>().0[i])
        }))
    }

    fn seeded(first: i64, second: i64) -> Self {
        let mut stream = Self([first as u64, 255, second as u64, 0]);
        for _ in 0..16 {
            stream.word();
        }
        stream
    }

    fn word(&mut self) -> u64 {
        let [a, b, c, d] = self.0;
        let result = b.wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let ac = a ^ c;
        let bd = b ^ d;
        self.0 = [a ^ bd, b ^ ac, ac ^ (b << 17), bd.rotate_left(45)];
        result
    }

    pub(crate) fn randomseed(&mut self, args: &[Value]) -> Result<Vec<Value>, String> {
        let (first, second) = match args {
            [] => (automatic_seed(), self.word() as i64),
            [x] | [x, Nil, ..] => (integer(x)?, 0),
            [x, y, ..] => (integer(x)?, integer(y)?),
        };
        *self = Self::seeded(first, second);
        Ok(vec![Int(first), Int(second)])
    }

    pub(crate) fn random(&mut self, args: &[Value]) -> Result<Vec<Value>, String> {
        // Lua advances the stream before checking the argument count and range.
        let mut sample = self.word();
        let (lower, upper) = match args {
            [] => return Ok(vec![Float((sample >> 11) as f64 / 9_007_199_254_740_992.0)]),
            [n] => {
                let upper = integer(n)?;
                if upper == 0 {
                    return Ok(vec![Int(sample as i64)]);
                }
                (1, upper)
            }
            [lo, hi] => (integer(lo)?, integer(hi)?),
            _ => return Err("wrong number of arguments".into()),
        };
        if lower > upper {
            return Err("interval is empty".into());
        }
        let span = upper.wrapping_sub(lower) as u64;
        // Use the smallest mask covering the inclusive interval. Rejection
        // avoids modulo bias and also matches Lua's consumption of the stream.
        let mask = u64::MAX.checked_shr(span.leading_zeros()).unwrap_or(0);
        while sample & mask > span {
            sample = self.word();
        }
        Ok(vec![Int(lower.wrapping_add((sample & mask) as i64))])
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(10)]
fn host_random_state_roundtrips() {
    let words: [u64; 4] = kani::any();
    let bytes: [u8; 32] = kani::any();
    let state = Random(words).host_bytes();
    let decoded = Random::from_host_bytes(state).0;
    let encoded = Random::from_host_bytes(bytes).host_bytes();
    for i in 0..4 {
        assert_eq!(decoded[i], words[i]);
        assert_eq!(encoded.as_chunks::<8>().0[i], bytes.as_chunks::<8>().0[i]);
        assert_eq!(state.as_chunks::<8>().0[i], words[i].to_ne_bytes());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn explicit_seed_sequence() -> Result<(), String> {
        let mut r = Random::default();
        assert_eq!(r.randomseed(&[Int(42)])?, [Int(42), Int(0)]);
        assert_eq!(r.random(&[])?, [Float(0.9308121780395682)]);
        assert_eq!(r.random(&[Int(0)])?, [Int(8_333_941_968_102_511_665)]);
        // Third word has low nibble 11 and is rejected for [1,10].
        assert_eq!(r.random(&[Int(10)])?, [Int(6)]);
        assert_eq!(r.random(&[Int(0)])?, [Int(-7_059_243_630_996_204_619)]);
        Ok(())
    }

    #[test]
    fn automatic_seed_can_be_replayed() -> Result<(), String> {
        let mut first = Random::default();
        let mut replay = Random::default();
        let seed = first.randomseed(&[])?;
        replay.randomseed(&seed)?;
        for _ in 0..128 {
            let bounds = [Int(i64::MIN), Int(i64::MAX)];
            assert_eq!(first.random(&bounds)?, replay.random(&bounds)?);
            assert_eq!(first.random(&[Int(-2), Int(-2)])?, [Int(-2)]);
            replay.random(&[Int(1)])?;
        }
        Ok(())
    }

    #[test]
    fn invalid_interval_still_advances_stream() -> Result<(), String> {
        let mut r = Random::seeded(42, 0);
        assert!(r.random(&[Int(1), Int(-1)]).is_err());
        assert_eq!(r.random(&[Int(0)])?, [Int(8_333_941_968_102_511_665)]);
        Ok(())
    }
}
