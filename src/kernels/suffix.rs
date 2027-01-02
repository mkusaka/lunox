//! Fetch and classify one arithmetic helper or EXTRAARG at the current PC.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::kernels::fetch::fetch_at;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, derive(Structural))]
pub(crate) enum SuffixKind {
    Arithmetic,
    Extra,
    Jump,
    Other,
    Invalid,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum SuffixError {
    Missing,
    Opcode,
    Kind,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) open spec fn suffix_kind(word: u32) -> SuffixKind {
        let tag = word & 127u32;
        if tag == 84 { SuffixKind::Extra }
        else if 46 <= tag <= 48 { SuffixKind::Arithmetic }
        else if tag == 56 { SuffixKind::Jump }
        else if tag < 85 { SuffixKind::Other }
        else { SuffixKind::Invalid }
    }
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires raws@.len() == code.len(),
        forall |i: int| 0 <= i < code.len() ==> raw.requires((#[trigger] code@[i],)),
        forall |i: int, w: u32| 0 <= i < code.len() && #[trigger] raw.ensures((code@[i],), w) ==> w == raws@[i],
    ensures *final(pc) == *old(pc) + if *old(pc) < code.len() { 1int } else { 0int },
        out == if *old(pc) >= code.len() { Err(SuffixError::Missing) }
               else if suffix_kind(raws@[*old(pc) as int]) == SuffixKind::Invalid { Err(SuffixError::Opcode) }
               else if suffix_kind(raws@[*old(pc) as int]) == expected { Ok(code@[*old(pc) as int]) }
               else { Err(SuffixError::Kind) },
))]
pub(crate) fn next_suffix<W: Copy>(
    code: &[W],
    pc: &mut usize,
    expected: SuffixKind,
    raw: impl FnOnce(W) -> u32,
    #[cfg(verus_keep_ghost)] raws: Ghost<Seq<u32>>,
) -> std::result::Result<W, SuffixError> {
    let word = fetch_at(code, pc).ok_or(SuffixError::Missing)?;
    let bits = raw(word);
    #[cfg(verus_keep_ghost)]
    proof! { assert(bits == raws@[*old(pc) as int]); }
    let tag = bits & 127;
    if expected == SuffixKind::Arithmetic && matches!(tag, 46..=48) {
        return Ok(word);
    }
    let actual = match tag {
        84 => SuffixKind::Extra,
        46..=48 => SuffixKind::Arithmetic,
        56 => SuffixKind::Jump,
        0..=83 => SuffixKind::Other,
        _ => SuffixKind::Invalid,
    };
    if actual == SuffixKind::Invalid {
        Err(SuffixError::Opcode)
    } else if actual == expected {
        Ok(word)
    } else {
        Err(SuffixError::Kind)
    }
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == word))]
pub(crate) fn raw_word(word: u32) -> u32 {
    word
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == ((word >> 7) & 33554431u32) as usize,
))]
pub(crate) fn extra_payload(word: u32) -> usize {
    ((word >> 7) & 33554431) as usize
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == if !wide { Some(low) } else if extra * 1024 + low <= usize::MAX {
        Some((extra * 1024 + low) as usize)
    } else { None },
))]
pub(crate) fn list_offset(wide: bool, extra: usize, low: usize) -> Option<usize> {
    if wide {
        extra.checked_mul(1024)?.checked_add(low)
    } else {
        Some(low)
    }
}
