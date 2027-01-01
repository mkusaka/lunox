//! Kernels proved by verification/string_batch.rs.
#[cfg(verus_keep_ghost)]
use super::*;

// Number of positive charges up to and including the first checkpoint.
// Subtract before dividing to avoid overflow even at usize::MAX.
#[cfg_attr(verus_keep_ghost, verus_spec(count =>
    requires bytes > 0,
    ensures count>=1,
        debt>=threshold ==> count==1,
        debt<threshold ==> count==(threshold-debt-1)/(bytes as int)+1,
))]
pub(crate) fn charge_count(threshold: usize, debt: usize, bytes: usize) -> usize {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((threshold.saturating_sub(debt).saturating_sub(1) as int)/(bytes as int)<usize::MAX)
            by(nonlinear_arith)
            requires bytes>0, threshold.saturating_sub(debt).saturating_sub(1)<usize::MAX;
    }
    threshold.saturating_sub(debt).saturating_sub(1) / bytes + 1
}

// Divide after saturating the product. Avoid an overflowing +99.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out==ceil_percent(value as int),
        out==0 <==> value==0,
        (out as int)*100>=value,
        out>0 ==> (out-1)*100<value,
))]
pub(crate) fn percent_ceiling(value: usize) -> usize {
    if value == 0 {
        return 0;
    }
    (value - 1) / 100 + 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out>=1,
        ({
            let units=if size>0 {(size as usize) as int} else {(stepsize as int)/64};
            let rounded=ceil_percent(sat(units*stepmul));
            out==(if rounded>0 {rounded} else {1})
        }),
))]
pub(crate) fn step_quota(size: i64, stepsize: usize, stepmul: usize) -> usize {
    let units = if size > 0 {
        size as usize
    } else {
        stepsize / 64
    };
    percent_ceiling(units.saturating_mul(stepmul)).max(1)
}

// str_rep bounds the full period product first, before removing the
// trailing separator. A maximum-length payload then fails separately
// when the auxiliary buffer reserves its terminator. Only that second
// failure has a buffer placeholder on the Lua stack.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures ({
        let full=(len+separator)*count;
        &&& (out==Some(false) <==> count>0 && full>result_limit())
        &&& (out==Some(true) <==> count>0 && full<=result_limit() &&
            full-separator==result_limit())
        &&& (count<=0 ==> out.is_none())
        &&& (count>0 && out.is_none() ==> 0<=full-separator<result_limit())
    }),
))]
pub(crate) fn repeat_overflow(len: usize, separator: usize, count: i64) -> Option<bool> {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(usize::MAX<=u64::MAX);
        if count>0 { repeat_bound(len+separator,count as int,separator as int); }
    }
    if count <= 0 {
        return None;
    }
    let limit = (usize::MAX as u64).min(i64::MAX as u64);
    let period = (len as u64).saturating_add(separator as u64);
    let full = period.saturating_mul(count as u64);
    if full > limit {
        return Some(false);
    }
    (full == limit && separator == 0).then_some(true)
}

// lstrlib checks the fixed field and its alignment against MAX_SIZE
// before writing any bytes or reading the field's argument.
#[cfg_attr(verus_keep_ghost, verus_spec(fits =>
    ensures fits <==> total + padding + size <= result_limit(),
))]
pub(crate) fn pack_field_fits(total: usize, padding: usize, size: usize) -> bool {
    let limit = (usize::MAX as u128).min(i64::MAX as u128) as usize;
    total <= limit && padding <= limit - total && size <= limit - total - padding
}
