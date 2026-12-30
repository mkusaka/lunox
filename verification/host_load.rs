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

// The high bit of each private end offset identifies one fresh string.
// Other blocks can repeat an offset, including stripped debug fields.
verus! {
spec fn offset(word:u32) -> usize { (word & 0x7fff_ffffu32) as usize }
spec fn tagged(word:u32) -> bool { word >> 31 != 0u32 }

proof fn writer_flag(end:u32)
    requires end<=67108864u32,
    ensures
        offset(end)==end, !tagged(end),
        offset(end|(1u32<<31))==end, tagged(end|(1u32<<31)),
{
    assert((end & 0x7fff_ffffu32)==end && end>>31==0u32
        && ((end|(1u32<<31)) & 0x7fff_ffffu32)==end
        && (end|(1u32<<31))>>31!=0u32) by(bit_vector)
        requires end<=67108864u32;
}

spec fn block_start(words:Seq<u32>,i:int) -> usize {
    if i<=0 {0usize} else {offset(words[i-1])}
}

spec fn ordered_block(data:Seq<u8>,words:Seq<u32>,i:int) -> bool {
    let start=block_start(words,i);
    let end=offset(words[i]);
    &&& start<=end<=data.len()
    &&& tagged(words[i]) ==> start<end && data[end-1]==0u8
}

type Literal = (usize,usize,i64);

spec fn literal_events(words:Seq<u32>,n:int) -> Seq<Literal>
    decreases n
{
    if n<=0 {Seq::empty()} else {
        let before=literal_events(words,n-1);
        if tagged(words[n-1]) {
            before.push((block_start(words,n-1),(offset(words[n-1])-1) as usize,
                         (before.len()+1) as i64))
        } else {before}
    }
}

// The record (start,stop,id) denotes data[start..stop] and a one-based
// insertion number. Budget is the number of successful callback writes
// before rejection. A rejected write omits that item and all later ones.
fn replay_literals(data:&[u8],words:&[u32],budget:usize) -> (out:(Vec<Literal>,usize))
    requires
        data.len()<=67108864,
        forall |j:int| 0<=j<words.len() ==> #[trigger] ordered_block(data@,words@,j),
    ensures
        out.1<=words.len(),
        out.0@==literal_events(words@,out.1 as int),
        out.0.len()<=budget,
        out.0.len()<=data.len(),
        out.1<words.len() ==> out.0.len()==budget && tagged(words@[out.1 as int]),
        budget>=data.len() ==> out.1==words.len(),
{
    let mut start=0usize;
    let mut saved=0i64;
    let mut records=Vec::new();
    let mut i=0usize;
    while i<words.len()
        invariant
            data.len()<=67108864,i<=words.len(),
            forall |j:int| 0<=j<words.len() ==> #[trigger] ordered_block(data@,words@,j),
            start==block_start(words@,i as int),start<=data.len(),
            saved==records.len(),records.len()<=start,records.len()<=budget,
            records@==literal_events(words@,i as int),
        decreases words.len()-i
    {
        assert(ordered_block(data@,words@,i as int));
        let word=words[i];
        let end=(word & 0x7fff_ffff) as usize;
        if word>>31!=0 {
            assert(start<end<=data.len() && data@[end-1]==0u8);
            let literal=vstd::slice::slice_subrange(data,start,end-1);
            assert(literal@==data@.subrange(start as int,end-1));
            saved+=1;
            if records.len()==budget {return (records,i);}
            records.push((start,end-1,saved));
        }
        assert(records@==literal_events(words@,i+1));
        start=end;
        i+=1;
    }
    (records,i)
}
}
