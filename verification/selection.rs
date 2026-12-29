//! Selecting an entire suffix out of the borrowed tail of an argument list.
use vstd::prelude::*;

verus! {
spec fn requested(index:i64,len:nat) -> int {
    if index < 0 { -index }
    else if index > len { 0 }
    else { len+1-index }
}

    fn select_offset(index: i64, len: usize, available: usize) -> (out: Option<usize>)
        requires available <= len,
        ensures
            out.is_some() <==> index != 0 && requested(index,len as nat) <= available,
            out.is_some() ==> out.unwrap() + requested(index,len as nat) == available,
    {
        // START RUST
        let count = match index {
            ..=-1 => usize::try_from(index.abs_diff(0)).ok()?,
            0 => return None,
            1.. => len.saturating_sub(usize::try_from(index - 1).unwrap_or(usize::MAX)),
        };
        available.checked_sub(count)
        // END RUST
    }

// Relate the actual machine offset to the values exposed by the
// complete argument list, including an empty selection beyond the end.
fn select<T>(index:i64, all:&Vec<T>, tail:&Vec<T>) -> (out:Option<usize>)
    requires
        tail.len() <= all.len(),
        tail@ == all@.skip(all.len()-tail.len()),
    ensures
        out.is_some() <==> index != 0 && requested(index,all@.len()) <= tail.len(),
        out.is_some() ==> out.unwrap() <= tail.len()
            && tail@.skip(out.unwrap() as int) == all@.skip(all.len()-requested(index,all@.len())),
{
    let offset = select_offset(index,all.len(),tail.len())?;
    assert(tail@.skip(offset as int) =~= all@.skip(all.len()-requested(index,all@.len())));
    Some(offset)
}
}
