use super::lowered_frame::{fixed_end,frame_covers};
use super::*;
use crate::branch::{same_jump_exits};
use crate::branch::threading::{unchanged_non_jump,is_jump,same_jump_lengths};
use crate::lowering::fixed::sequence::rewritten;

verus! {
pub(super) proof fn count6(w:u32)
    ensures ((w>>16u32)&63u32)==((w>>16u32)&255u32)&63u32,
{ assert(((w>>16u32)&63u32)==((w>>16u32)&255u32)&63u32) by(bit_vector); }

pub(super) proof fn frame_append(code:Seq<u32>,w:u32,old:int,new:int)
    requires frame_covers(code,old), old<=new, fixed_end(w)<=new,
    ensures frame_covers(code.push(w),new),
{
    assert forall |i:int| 0<=i<code.push(w).len() implies fixed_end(#[trigger] code.push(w)[i])<=new by {
        if i<code.len() { assert(code.push(w)[i]==code[i]); }
    }
}

pub(super) proof fn frame_replace(code:Seq<u32>,pc:int,w:u32,top:int)
    requires frame_covers(code,top), 0<=pc<code.len(), fixed_end(w)<=top,
    ensures frame_covers(code.update(pc,w),top),
{
    assert forall |i:int| 0<=i<code.len() implies fixed_end(#[trigger] code.update(pc,w)[i])<=top by {
        if i!=pc { assert(code.update(pc,w)[i]==code[i]); }
    }
}

proof fn rewrite_frame_end(w:u32,v:u32)
    requires rewritten(w,v),
    ensures fixed_end(v)<=fixed_end(w),
{}

pub(super) proof fn frame_finalizes(raw:Seq<u32>,special:Seq<u32>,finished:Seq<u32>,top:int)
    requires frame_covers(raw,top), raw.len()==special.len(),
        raw==special || forall |i:int| 0<=i<raw.len() ==> rewritten(raw[i],#[trigger] special[i]),
        same_jump_exits(special,finished),
    ensures frame_covers(finished,top),
{
    same_jump_lengths(special,finished);
    assert forall |i:int| 0<=i<finished.len() implies fixed_end(#[trigger] finished[i])<=top by {
        if raw!=special { rewrite_frame_end(raw[i],special[i]); }
        unchanged_non_jump(special,finished,i);
        if is_jump(special,i) { assert(tag(finished[i])==56); }
    }
}
}
