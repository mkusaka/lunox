use super::*;
mod proofs {
    use super::*;

    #[kani::proof]
    fn logical_shift() {
        let x: i64 = kani::any();
        let n: i64 = kani::any();
        let result = shift(x, n);
        if n.unsigned_abs() >= 64 {
            assert_eq!(result, 0);
        } else if n < 0 {
            assert_eq!(result as u64, (x as u64) >> n.unsigned_abs());
        } else {
            assert_eq!(result as u64, (x as u64) << n);
        }
    }
}

#[kani::proof]
fn signed_division_small_domain() {
    let a = i64::from(kani::any::<i8>());
    let b = i64::from(kani::any::<i8>());
    if b == 0 {
        assert!(div_rem(a, b).is_err());
    } else {
        let (q, r) = div_rem(a, b).unwrap();
        assert_eq!(q * b + r, a);
        assert!(r.abs() < b.abs());
        assert!(r == 0 || r.signum() == b.signum());
    }
}

#[kani::proof]
fn division_by_negative_one_wraps() {
    let a: i64 = kani::any();
    let (q, r) = div_rem(a, -1).unwrap();
    assert_eq!(r, 0);
    if a == i64::MIN {
        assert_eq!(q, i64::MIN);
    } else {
        assert_eq!(q, -a);
    }
}
