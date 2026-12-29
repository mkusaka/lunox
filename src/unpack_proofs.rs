//! Bounds and ordering for table.unpack after the stack limit check.
use super::unpack_offset;

#[kani::proof]
fn sparse_unpack_offsets_cover_the_admitted_interval() {
    let start: i64 = kani::any();
    let end: i64 = kani::any();
    let index: i64 = kani::any();
    let slot: usize = kani::any();
    let width = i128::from(end) - i128::from(start) + 1;

    if start > end {
        assert!(width <= 0);
        return;
    }
    if start.abs_diff(end) >= 999_999 {
        assert!(width >= 1_000_000);
        return;
    }
    let count = start.abs_diff(end) as usize + 1;
    assert!(count as i128 == width && count < 1_000_000);

    // Both endpoints are included. A raw hit selects exactly one slot,
    // including across zero and at either extreme of the integer domain.
    if start <= index && index <= end {
        let offset = unpack_offset(start, index);
        assert!(offset < count);
        assert!(offset as i128 == i128::from(index) - i128::from(start));
        assert!(start + offset as i64 == index);
    }
    if slot < count {
        let key = start + slot as i64;
        assert!(start <= key && key <= end);
        assert_eq!(unpack_offset(start, key), slot);
    }
}
