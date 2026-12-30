//! Scalar decisions shared by reservations and mixed-table rehashing.
//! These functions operate on slot counts and never allocate.
pub(super) const MAX_HINT: usize = 1 << 24;

/// A slot index always comes from an allocated Vec<Value>, whose byte
/// length is bounded by isize::MAX. Lua's array keys start at one.
pub(super) fn slot_key(i: usize) -> i64 {
    i as i64 + 1
}

pub(super) fn array_offset(key: i64) -> Option<usize> {
    usize::try_from(key).ok()?.checked_sub(1)
}

/// Charge physical hash slots so a source constructor and its encoded
/// NEWTABLE instruction face the same limit.
pub(super) fn initial_hash(array: usize, hash: usize) -> Option<usize> {
    let slots = round_slots(hash, false)?;
    (array.checked_add(slots)? <= MAX_HINT).then_some(slots)
}

/// Keep some headroom after deletions to avoid rehashing on every new key.
pub(super) fn round_slots(needed: usize, deleted: bool) -> Option<usize> {
    if needed == 0 {
        return Some(0);
    }
    let extra = if deleted { needed / 4 } else { 0 };
    needed.checked_add(extra)?.checked_next_power_of_two()
}

/// First power-of-two prefix containing this zero-based offset.
pub(super) fn bucket(i: usize) -> usize {
    (usize::BITS - i.leading_zeros()) as usize
}

/// A candidate prefix must add at least one key and be at least one-third
/// full. Return the required number of entries outside the chosen prefix.
pub(super) fn sparse_remainder(
    slots: usize,
    added: usize,
    filled: usize,
    total: usize,
) -> Option<usize> {
    if added == 0 || slots > filled.saturating_mul(3) {
        return None;
    }
    total.checked_sub(filled)
}

/// Pick the largest eligible power-of-two prefix. Each key contributes to
/// at most one bucket. The caller includes the pending insertion in total.
pub(super) fn select_prefix(counts: &[usize], total: usize) -> (usize, usize) {
    let mut capacity = 0;
    let mut sparse = total;
    let mut filled = 0;
    let mut slots = 1usize;
    let mut i = 0;
    while i < counts.len() && slots <= total.saturating_mul(3) {
        let added = counts[i];
        filled += added;
        if let Some(rest) = sparse_remainder(slots, added, filled, total) {
            capacity = slots;
            sparse = rest;
        }
        slots = slots.saturating_mul(2);
        i += 1;
    }
    (capacity, sparse)
}

#[cfg(kani)]
mod proofs {
    use super::*;

    #[kani::proof]
    fn histogram_bucket_matches_every_candidate_capacity() {
        let i: usize = kani::any();
        let bit: u32 = kani::any();
        kani::assume(i < MAX_HINT && bit < usize::BITS);
        let bin = bucket(i);
        assert!(bin < usize::BITS as usize);
        assert_eq!(bin <= bit as usize, i < (1usize << bit));
        assert_eq!(bin == 0, i == 0);
    }

    #[kani::proof]
    fn implicit_table_keys_round_trip() {
        let i: usize = kani::any();
        kani::assume(i < isize::MAX as usize);
        let k = slot_key(i);
        assert!(k > 0 && array_offset(k) == Some(i));
        let key: i64 = kani::any();
        if let Some(offset) = array_offset(key) {
            assert!(key > 0 && slot_key(offset) == key);
        } else {
            assert!(key <= 0 || key as u128 > usize::MAX as u128);
        }
    }

    // Rounding and summing in a wider type leaves room for a rejected
    // hint one slot above the largest representable power of two.
    #[kani::proof]
    fn table_hints_respect_the_initial_limit() {
        let array: usize = kani::any();
        let hash: usize = kani::any();
        let result = initial_hash(array, hash);
        let encoded = if hash == 0 {
            0
        } else {
            (hash as u128).next_power_of_two()
        };
        assert_eq!(result.is_some(), array as u128 + encoded <= 16_777_216);
        if encoded <= usize::MAX as u128 {
            assert_eq!(result, initial_hash(array, encoded as usize));
        }
        if let Some(n) = result {
            assert!(n >= hash && n <= 16_777_216);
            assert_eq!(n == 0, hash == 0);
            if n > 0 {
                assert!(n.is_power_of_two() && n / 2 < hash);
            }
        }
    }

    #[kani::proof]
    fn table_growth_provides_minimal_headroom_or_rejects_overflow() {
        let live: usize = kani::any();
        let deleted: bool = kani::any();
        let needed = live as u128 + if deleted { (live as u128) >> 2 } else { 0 };
        let result = round_slots(live, deleted);
        let largest = 1u128 << (usize::BITS - 1);
        assert_eq!(result.is_some(), needed <= largest);
        if let Some(n) = result {
            assert_eq!(n == 0, live == 0);
            if n > 0 {
                assert!(n.is_power_of_two());
                assert!(((n / 2) as u128) < needed && needed <= n as u128);
            }
        }
    }

    #[kani::proof]
    fn table_prefix_selection_conserves_entries() {
        let slots: usize = kani::any();
        let added: usize = kani::any();
        let filled: usize = kani::any();
        let total: usize = kani::any();
        let result = sparse_remainder(slots, added, filled, total);
        let eligible = added != 0 && filled <= total && slots as u128 <= 3 * filled as u128;
        assert_eq!(result.is_some(), eligible);
        if let Some(rest) = result {
            assert_eq!(rest as u128 + filled as u128, total as u128);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hints_charge_the_encoded_hash_capacity() {
        assert_eq!(initial_hash(MAX_HINT, 0), Some(0));
        assert_eq!(initial_hash(MAX_HINT - 4, 3), Some(4));
        assert_eq!(initial_hash(MAX_HINT - 4, 4), Some(4));
        assert_eq!(initial_hash(MAX_HINT - 3, 3), None);
        assert_eq!(initial_hash(MAX_HINT - 3, 4), None);
        assert_eq!(initial_hash(0, MAX_HINT), Some(MAX_HINT));
        assert_eq!(initial_hash(usize::MAX, 1), None);
    }

    #[test]
    fn growth_handles_zero_slack_and_word_boundaries() {
        assert_eq!(round_slots(0, true), Some(0));
        assert_eq!(round_slots(1, false), Some(1));
        assert_eq!(round_slots(3, true), Some(4));
        assert_eq!(round_slots(4, true), Some(8));
        assert_eq!(round_slots(256, false), Some(256));
        assert_eq!(round_slots(256, true), Some(512));
        let top = 1usize << (usize::BITS - 1);
        assert_eq!(round_slots(top, false), Some(top));
        assert_eq!(round_slots(top, true), None);
        assert_eq!(round_slots(top + 1, false), None);
        assert_eq!(round_slots(usize::MAX, true), None);
    }

    #[test]
    fn largest_eligible_prefix_survives_empty_and_sparse_buckets() {
        assert_eq!(select_prefix(&[], 5), (0, 5));
        assert_eq!(select_prefix(&[0, 0, 0], 3), (0, 3));
        assert_eq!(select_prefix(&[1, 0, 1, 0, 1], 4), (4, 2));
        assert_eq!(select_prefix(&[1, 0, 1, 1, 0], 4), (8, 1));
        let mut high = [0; usize::BITS as usize];
        let top = 1usize << (usize::BITS - 1);
        high[usize::BITS as usize - 1] = top;
        assert_eq!(select_prefix(&high, top), (top, 0));
    }

    #[test]
    fn prefix_requires_new_keys_and_sufficient_density() {
        assert_eq!(sparse_remainder(16, 1, 5, 7), None);
        assert_eq!(sparse_remainder(16, 1, 6, 7), Some(1));
        assert_eq!(sparse_remainder(16, 0, 6, 7), None);
        assert_eq!(sparse_remainder(16, 1, 8, 7), None);
        assert_eq!(
            sparse_remainder(usize::MAX, 1, usize::MAX, usize::MAX),
            Some(0)
        );
        for slots in 1..=64 {
            for fill in 0..=slots {
                let expected = (fill > 0 && slots <= 3 * fill).then_some(64 - fill);
                assert_eq!(sparse_remainder(slots, fill, fill, 64), expected);
            }
        }
    }
}
