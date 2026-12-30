//! Suffix splitting after decoding the C load request's optional sizes.
//! The common source-as-name case has a zero-byte name suffix.
use vstd::prelude::*;

verus! {
    fn load_boundaries(total: usize, name: usize, mode: usize) -> (result: Option<(usize, usize)>)
        ensures
            result.is_some() == (name + mode <= total),
            result.is_some() ==> result.unwrap().0 <= result.unwrap().1 <= total,
            result.is_some() ==> result.unwrap().0 + name == result.unwrap().1,
            result.is_some() ==> result.unwrap().1 + mode == total,
            result.is_some() ==> result.unwrap().0 + name + mode == total,
    {
        // START RUST
        let mode_start = total.checked_sub(mode)?;
        let name_start = mode_start.checked_sub(name)?;
        Some((name_start, mode_start))
        // END RUST
    }
}

verus! {
spec fn extent(n:i64) -> int { if n == -1 { 0 } else { n as int } }

    fn load_length(n: i64) -> (out: std::result::Result<usize, &'static str>)
        ensures
            out.is_ok()==(-1<=n<=usize::MAX),
            out.is_ok() ==> out.unwrap()==extent(n),
    {
        // START RUST
        if n == -1 {
            Ok(0)
        } else {
            usize::try_from(n).map_err(|_| "invalid load length")
        }
        // END RUST
    }

    fn load_splits(
        total: usize,
        name: i64,
        mode: i64,
    ) -> (out: std::result::Result<(usize, usize), &'static str>)
        ensures
            out.is_ok()==(-1<=name && -1<=mode && extent(name)+extent(mode)<=total),
            out.is_ok() ==> {
                let (a,b)=out.unwrap();
                &&& a<=b<=total
                &&& a+extent(name)==b
                &&& b+extent(mode)==total
                &&& name == -1 ==> a==b
                &&& mode == -1 ==> b==total
            },
    {
        // START RUST
        load_boundaries(total, load_length(name)?, load_length(mode)?).ok_or("invalid load frame")
        // END RUST
    }

// The C frame carries no suffix bytes for either sentinel. A missing
// name aliases the source, while a missing mode denotes Lua nil.
proof fn layout(data:Seq<u8>,name:i64,mode:i64,a:usize,b:usize)
    requires -1<=name, -1<=mode, a+extent(name)==b, b+extent(mode)==data.len(),
    ensures
        data.take(a as int)+data.subrange(a as int,b as int)+data.skip(b as int)==data,
        name==-1 ==> data.take(a as int)==data.take(b as int),
        mode==-1 ==> data.skip(b as int).len()==0,
        name>=0 ==> data.subrange(a as int,b as int).len()==name,
        mode>=0 ==> data.skip(b as int).len()==mode,
{
    assert(data.take(a as int)+data.subrange(a as int,b as int)+data.skip(b as int) =~= data);
}
}

verus! {
// Project Vec::split_off to byte slices, preserving the distinction
// between an omitted field and a present, empty byte string.
fn decode<'a>(data:&'a [u8],name:i64,mode:i64)
    -> (r:Result<(&'a [u8],&'a [u8],Option<&'a [u8]>),&'static str>)
    ensures
        r.is_ok()==(-1<=name && -1<=mode && extent(name)+extent(mode)<=data.len()),
        r.is_ok() ==> ({
            let (source,label,flags)=r.unwrap();
            let n=source.len() as int;
            &&& n+extent(name)+extent(mode)==data.len()
            &&& source@==data@.take(n)
            &&& label@==if name<0 {source@} else {data@.subrange(n,n+name)}
            &&& flags.is_none()==(mode<0)
            &&& flags.is_some() ==> flags.unwrap()@==data@.skip(n+extent(name))
        }),
{
    let (a,b)=load_splits(data.len(),name,mode)?;
    let flags=if mode<0 {None}
              else {Some(vstd::slice::slice_subrange(data,b,data.len()))};
    let before=if mode<0 {data} else {vstd::slice::slice_subrange(data,0,b)};
    assert(before@ =~= data@.take(b as int));
    let label=if name>=0 {Some(vstd::slice::slice_subrange(before,a,b))} else {None};
    let source=if name<0 {before} else {vstd::slice::slice_subrange(before,0,a)};
    assert(source@ =~= data@.take(a as int));
    if name>=0 {assert(label.unwrap()@ =~= data@.subrange(a as int,b as int));}
    if mode>=0 {assert(flags.unwrap()@ =~= data@.skip(b as int));}
    Ok((source,label.unwrap_or(source),flags))
}
}
