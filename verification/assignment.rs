//! lparser checks lexical locations before the RHS.
use vstd::prelude::*;

verus! {
#[derive(Clone,Copy,PartialEq,Eq,Structural)]
enum Place {
    Local(usize),
    Upvalue(usize),
    Index(usize, usize),
    Integer(usize, usize),
    Field(usize, usize),
    Upfield(usize, usize),
}

#[derive(Clone,Copy,PartialEq,Eq,Structural)]
enum Source { Reg(usize), Up(usize), Literal(usize), Text(usize), Absent }

spec fn table(place:Place) -> Source {
    match place {
        Place::Index(t,_)|Place::Integer(t,_)|Place::Field(t,_)=>Source::Reg(t),
        Place::Upfield(t,_)=>Source::Up(t),
        _=>Source::Absent,
    }
}

spec fn key(place:Place) -> Source {
    match place {
        Place::Index(_,k)=>Source::Reg(k),
        Place::Integer(_,k)=>Source::Literal(k),
        Place::Field(_,k)|Place::Upfield(_,k)=>Source::Text(k),
        _=>Source::Absent,
    }
}

spec fn overwritten(src:Source,target:Place) -> bool {
    match (src,target) {
        (Source::Reg(i),Place::Local(j))=>i==j,
        (Source::Up(i),Place::Upvalue(j))=>i==j,
        _=>false,
    }
}

spec fn redirect(src:Source,target:Place,next:usize) -> Source {
    if overwritten(src,target) {Source::Reg(next)} else {src}
}

spec fn rewritten(before:Place,after:Place,target:Place,next:usize) -> bool {
    &&& table(after)==redirect(table(before),target,next)
    &&& key(after)==redirect(key(before),target,next)
    &&& !overwritten(table(before),target) && !overwritten(key(before),target) ==> before==after
}

    fn rewrite_conflict(earlier: &mut Place, target: Place, next: usize) -> (out: bool)
        ensures
            out==(overwritten(table(*old(earlier)),target)||overwritten(key(*old(earlier)),target)),
            rewritten(*old(earlier),*final(earlier),target,next),
    {
        // START RUST
        match (target, *earlier) {
            (Place::Local(r), Place::Index(table, key)) if r == table || r == key => {
                *earlier = Place::Index(
                    if r == table { next } else { table },
                    if r == key { next } else { key },
                );
            }
            (Place::Local(r), Place::Integer(table, key)) if r == table => {
                *earlier = Place::Integer(next, key);
            }
            (Place::Local(r), Place::Field(table, key)) if r == table => {
                *earlier = Place::Field(next, key);
            }
            (Place::Upvalue(i), Place::Upfield(table, key)) if i == table => {
                *earlier = Place::Field(next, key);
            }
            _ => return false,
        }
        true
        // END RUST
    }

}

verus! {
spec fn needed(earlier:Place,target:Place) -> bool {
    overwritten(table(earlier),target) || overwritten(key(earlier),target)
}

// Linear projection of the compiler's mutable iterator. A single copy
// serves all conflicts, without skipping any operand after the first.
fn group(places:&mut [Place],target:Place,next:usize) -> (out:bool)
    ensures
        final(places).len()==old(places).len(),
        out==(exists |j:int| 0<=j<old(places).len() && needed(#[trigger] old(places)@[j],target)),
        forall |j:int| 0<=j<old(places).len() ==>
            rewritten(old(places)@[j],#[trigger] final(places)@[j],target,next),
{
    let mut save=false;
    let mut i=0;
    while i<places.len()
        invariant
            i<=places.len()==old(places).len(),
            save==(exists |j:int| 0<=j<i && needed(#[trigger] old(places)@[j],target)),
            forall |j:int| 0<=j<i ==>
                rewritten(old(places)@[j],#[trigger] places@[j],target,next),
            forall |j:int| i<=j<places.len() ==> #[trigger] places@[j]==old(places)@[j],
        decreases places.len()-i,
    {
        let mut current=places[i];
        let changed=rewrite_conflict(&mut current,target,next);
        places[i]=current;
        assert(changed==needed(old(places)@[i as int],target));
        save=save||changed;
        i+=1;
    }
    save
}
}

#[path = "fragments/abc.rs"]
mod abc;

verus! {
    fn frame_size(current: u8, dest: usize) -> (out: Option<u8>)
        ensures
            out.is_some() == (dest < 255),
            out.is_some() ==> out.unwrap() >= current && out.unwrap() > dest,
            out.is_some() ==> out.unwrap() == current || out.unwrap() == dest+1,
    {
        // START RUST
        let end = u8::try_from(dest).ok()?.checked_add(1)?;
        Some(current.max(end))
        // END RUST
    }

spec fn source_index(target:Place) -> usize {
    match target {
        Place::Local(reg)=>reg,Place::Upvalue(id)=>id,_=>0usize,
    }
}

spec fn tag(target:Place) -> u8 {
    if target is Local {0u8} else {9u8}
}

spec fn any(earlier:Seq<Place>,target:Place) -> bool {
    exists |j:int| 0<=j<earlier.len() && needed(#[trigger] earlier[j],target)
}

spec fn packed(word:u32,target:Place,next:usize) -> bool {
    &&& word&127u32==tag(target)
    &&& (word>>7)&255u32==next
    &&& (word>>16)&255u32==source_index(target)
    &&& (word>>24)&255u32==0
    &&& word&32768u32==0
}

// Projection of protect's reservation and one-word emission. An absent
// outer result is an operand overflow. An absent word is a successful
// decision to emit no copy.
fn issue(places:&mut [Place],target:Place,next:usize,current:u8)
    -> (out:Option<(Option<u32>,u8,usize)>)
    ensures
        out.is_some()==(!any(old(places)@,target) || (next<255 && source_index(target)<=255)),
        !any(old(places)@,target) ==> out==Some((None,current,next)),
        out.is_some() && any(old(places)@,target) ==> ({
            let (word,size,after)=out.unwrap();
            &&& word.is_some() && packed(word.unwrap(),target,next)
            &&& size>=current && next<size
            &&& size==current || size==next+1
            &&& after==next+1
        }),
        final(places).len()==old(places).len(),
        forall |j:int| 0<=j<old(places).len() ==>
            rewritten(old(places)@[j],#[trigger] final(places)@[j],target,next),
{
    if !group(places,target,next) {return Some((None,current,next));}
    let (opcode,src)=match target {
        Place::Local(reg)=>(0u8,reg),
        Place::Upvalue(id)=>(9u8,id),
        _=>{
            proof {
                let j=choose |j:int| 0<=j<old(places).len() && needed(old(places)@[j],target);
                assert(!needed(old(places)@[j],target));
            }
            return None;
        }
    };
    let size=frame_size(current,next)?;
    let b=u8::try_from(src).ok()?;
    let word=abc::encode(opcode,next as u8,b,0,false);
    Some((Some(word),size,next+1))
}

spec fn valid(target:Place,registers:Seq<u64>,captures:Seq<u64>) -> bool {
    match target {
        Place::Local(r)=>r<registers.len(),
        Place::Upvalue(i)=>i<captures.len(),
        _=>false,
    }
}

spec fn read(target:Place,registers:Seq<u64>,captures:Seq<u64>) -> u64 {
    match target {
        Place::Local(r)=>registers[r as int],
        Place::Upvalue(i)=>captures[i as int],
        _=>0u64,
    }
}

// Execute the decoded MOVE or GETUPVAL in a frame with the reserved
// slot already present. Capture contents are sampled at instruction time.
fn save(places:&mut [Place],target:Place,next:usize,current:u8,
        regs:&mut [u64],captures:&[u64]) -> (out:bool)
    requires
        valid(target,old(regs)@,captures@),source_index(target)<=255,
        next<255,next<old(regs).len(),
        target is Local ==> source_index(target)<next,
    ensures
        out==any(old(places)@,target),
        final(regs)@==if out {
            old(regs)@.update(next as int,read(target,old(regs)@,captures@))
        } else {old(regs)@},
        forall |j:int| 0<=j<old(places).len() ==>
            rewritten(old(places)@[j],#[trigger] final(places)@[j],target,next),
{
    let result=issue(places,target,next,current);
    let (word,_,_)=result.unwrap();
    let Some(word)=word else {return false;};
    let a=((word>>7)&255u32) as usize;
    let b=((word>>16)&255u32) as usize;
    let value=if word&127u32==0 {regs[b]} else {captures[b]};
    regs[a]=value;
    true
}
}

verus! {
mod chunk {
    pub(crate) const MAX_SHORT_STRING: usize = 40;
}

    fn short_constant(index: usize) -> (out: bool)
        ensures out == (index <= 255),
    {
        // START RUST
        u8::try_from(index).is_ok()
        // END RUST
    }

    fn integer_key(value: i64) -> (index: Option<u8>)
        ensures match index {
            Some(i) => i as int == value as int,
            None => value < 0 || value > 255,
        },
    {
        // START RUST
        u8::try_from(value).ok()
        // END RUST
    }

    fn key_falls_through(conjunction: bool, truth: Option<bool>) -> (direct: bool)
        ensures
            direct == (match truth {
                Some(left) => if conjunction { left } else { !left },
                None => false,
            }),
    {
        // START RUST
        match truth {
            Some(value) => value == conjunction,
            None => false,
        }
        // END RUST
    }

// A dynamic predicate might select the left operand. Every known
// predicate in the prefix must fall through to reuse the final register.
fn direct_suffix(steps:&[(bool,Option<bool>)]) -> (direct:bool)
    ensures direct == (forall |j:int| 0 <= j < steps.len() ==>
        (#[trigger] steps@[j]).1 == Some(steps@[j].0)),
{
    let mut i=0usize;
    while i < steps.len()
        invariant
            i <= steps.len(),
            forall |j:int| 0 <= j < i ==>
                (#[trigger] steps@[j]).1 == Some(steps@[j].0),
        decreases steps.len() - i,
    {
        let (and_op, left) = steps[i];
        if !key_falls_through(and_op, left) {
            assert(steps@[i as int].1 != Some(steps@[i as int].0));
            return false;
        }
        assert(steps@[i as int].1 == Some(steps@[i as int].0));
        i += 1;
    }
    true
}

}

verus! {
    fn adjusted_arity(total: usize, prefix: usize) -> (arity: Option<usize>)
        ensures
            match arity {
                Some(c) => c == (if prefix < total {total-prefix+1} else {1}) && c > 0,
                None => total == usize::MAX && prefix == 0,
            },
    {
        // START RUST
        total.saturating_sub(prefix).checked_add(1)
        // END RUST
    }

// Zero represents nil. Earlier expressions have each already been
// adjusted to one value; tail contains all results of the last expression.
spec fn adjusted(prefix:Seq<u64>, tail:Seq<u64>, i:int) -> u64 {
    if 0 <= i < prefix.len() { prefix[i] }
    else if prefix.len() <= i < prefix.len() + tail.len() { tail[i-prefix.len()] }
    else { 0 }
}

fn fixed_value(prefix:&[u64], tail:&[u64], total:usize, i:usize) -> (value:u64)
    requires i < total, total <= 254,
    ensures value == adjusted(prefix@, tail@, i as int),
{
    let width = total.saturating_sub(prefix.len());
    let encoded = adjusted_arity(total, prefix.len()).unwrap();
    assert(1 <= encoded <= 255 && encoded == width + 1);
    if i < prefix.len() {
        return prefix[i];
    }
    let offset = i - prefix.len();
    assert(offset < width);
    if offset < tail.len() {tail[offset]} else {0}
}

// Observe one arbitrary RHS register. A callback edits one cell only
// after receiving its own copied argument. This includes a nil-filled
// cell in the adjusted tail and edits to already consumed cells.
fn edited_store(prefix:&[u64], tail:&[u64], total:usize, slot:usize,
                writer:usize, cell:usize, replacement:u64) -> (out:u64)
    requires slot < total, writer < total, cell < total, total <= 254,
    ensures out == (if slot == cell && slot < writer {replacement}
                    else {adjusted(prefix@,tail@,slot as int)}),
{
    let mut value = fixed_value(prefix,tail,total,slot);
    let mut i = total;
    while i > slot + 1
        invariant
            slot < i <= total, total <= 254,
            value == (if slot == cell && i <= writer {replacement}
                      else {adjusted(prefix@,tail@,slot as int)}),
        decreases i,
    {
        i -= 1;
        if i == writer && cell == slot {
            value = replacement;
        }
    }
    value
}

// Observe one arbitrary destination. Earlier indices overwrite later
// aliases. An error can interrupt the stores at any suffix boundary.
spec fn winner(targets:Seq<u64>, key:u64, first:int, hit:Option<usize>) -> bool {
    match hit {
        Some(k) => first <= k < targets.len() && targets[k as int] == key &&
            (forall |j:int| first <= j < k ==> #[trigger] targets[j] != key),
        None => forall |j:int| first <= j < targets.len() ==> #[trigger] targets[j] != key,
    }
}

spec fn observation(prefix:Seq<u64>, tail:Seq<u64>, initial:u64, hit:Option<usize>) -> u64 {
    match hit {
        Some(k) => adjusted(prefix, tail, k as int),
        None => initial,
    }
}

fn commit_suffix(prefix:&[u64], tail:&[u64], targets:&[u64], stop:usize,
                 key:u64, initial:u64) -> (out:(Option<usize>,u64))
    requires stop <= targets.len(), targets.len() <= 254,
    ensures
        winner(targets@, key, stop as int, out.0),
        out.1 == observation(prefix@, tail@, initial, out.0),
{
    let mut hit:Option<usize> = None;
    let mut value = initial;
    let mut i = targets.len();
    while i > stop
        invariant
            stop <= i <= targets.len(),
            targets.len() <= 254,
            winner(targets@, key, i as int, hit),
            value == observation(prefix@, tail@, initial, hit),
        decreases i,
    {
        i -= 1;
        if targets[i] == key {
            hit = Some(i);
            value = fixed_value(prefix, tail, targets.len(), i);
        }
    }
    (hit, value)
}
}
