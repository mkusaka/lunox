//! lparser checks lexical locations before the RHS. At runtime two
//! different upvalue indices may share a cell after upvaluejoin.
use vstd::prelude::*;

verus! {
type Slot=usize;

struct Label {
    text:String,
}

impl Label {
    fn as_ref(&self) -> (out:&str)
        ensures out@==self.text@,
    {self.text.as_str()}
}

struct Rc {}

impl Rc {
    fn ptr_eq(slot:&Slot,written:&Slot) -> (out:bool)
        ensures out==(*slot==*written),
    {*slot==*written}
}

enum Operand {
    Live(Slot),
    Captured(Label,Slot),
    Saved(u64),
    Staged(usize),
}

spec fn conflict(op:Operand,written:Slot,upvalue:Option<&str>) -> bool {
    match (op,upvalue) {
        (Operand::Live(slot),None)=>slot==written,
        (Operand::Captured(label,_),Some(name))=>label.text@==name@,
        _=>false,
    }
}

    fn assignment_conflict(operand: &Operand, written: &Slot, upvalue: Option<&str>) -> (out: bool)
        ensures out==conflict(*operand,*written,upvalue),
    {
        // START RUST
        match (operand, upvalue) {
            (Operand::Live(slot), None) => Rc::ptr_eq(slot, written),
            (Operand::Captured(label, _), Some(name)) => label.as_ref() == name,
            _ => false,
        }
        // END RUST
    }

// Registers are distinct local cells. Upvalue *names* are unique in
// the capture table. No injectivity is required of upvalue cells.
spec fn layout(names:Seq<String>,locals:Seq<Slot>) -> bool {
    &&& forall |i:int,j:int| 0<=i<names.len() && 0<=j<names.len() && i!=j
        ==> (#[trigger] names[i])@!=(#[trigger] names[j])@
    &&& forall |i:int,j:int| 0<=i<locals.len() && 0<=j<locals.len() && i!=j
        ==> #[trigger] locals[i]!=#[trigger] locals[j]
}

spec fn location(op:Operand,names:Seq<String>,locals:Seq<Slot>,i:int) -> bool {
    match op {
        Operand::Live(cell)=>0<=i<locals.len() && locals[i]==cell,
        Operand::Captured(label,_)=>0<=i<names.len() && names[i]@==label.text@,
        Operand::Saved(_)=>true,
        Operand::Staged(_)=>true,
    }
}

spec fn destination(written:Slot,upvalue:Option<&str>,names:Seq<String>,locals:Seq<Slot>,j:int) -> bool {
    match upvalue {
        Some(label)=>0<=j<names.len() && names[j]@==label@,
        None=>0<=j<locals.len() && locals[j]==written,
    }
}

spec fn copy(op:Operand,captured:bool,i:int,j:int) -> bool {
    match op {
        Operand::Live(_)=>!captured && i==j,
        Operand::Captured(_,_)=>captured && i==j,
        Operand::Saved(_)=>false,
        Operand::Staged(_)=>false,
    }
}

fn compare(op:&Operand,written:&Slot,upvalue:Option<&str>,
           Ghost(names):Ghost<Seq<String>>,Ghost(locals):Ghost<Seq<Slot>>,
           Ghost(i):Ghost<int>,Ghost(j):Ghost<int>) -> (out:bool)
    requires
        layout(names,locals),
        location(*op,names,locals,i),
        destination(*written,upvalue,names,locals,j),
    ensures out==copy(*op,upvalue.is_some(),i,j),
{
    assignment_conflict(op,written,upvalue)
}

// The field write runs after the later upvalue assignment. If x and y
// are distinct captures joined to the same cell, x.key,y=v,t therefore
// addresses t. With x.key,x=v,t the compiler protects the original x.
fn joined(label:&str,name:&str,cell:Slot,previous:u64,replacement:u64)
    -> (out:u64)
    ensures out==if label@==name@ {previous} else {replacement},
{
    let base=Operand::Captured(Label{text:label.to_owned()},cell);
    let save=assignment_conflict(&base,&cell,Some(name));
    if save {previous} else {replacement}
}
}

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

// A frozen operand has been evaluated to a temporary or is a constant.
// No later lexical local can name the temporary.
spec fn denotes(op:Operand,src:Source,names:Seq<String>,locals:Seq<Slot>) -> bool {
    match (op,src) {
        (Operand::Live(slot),Source::Reg(i))=>i<locals.len() && locals[i as int]==slot,
        (Operand::Captured(label,_),Source::Up(i))=>i<names.len() && names[i as int]@==label.text@,
        (Operand::Saved(_),Source::Reg(i))=>i>=locals.len(),
        (Operand::Staged(_),Source::Reg(i))=>i>=locals.len(),
        (Operand::Saved(_),Source::Literal(_))=>true,
        (Operand::Saved(_),Source::Text(_))=>true,
        _=>false,
    }
}

spec fn target_location(written:Slot,upvalue:Option<&str>,target:Place,
                        names:Seq<String>,locals:Seq<Slot>) -> bool {
    match (upvalue,target) {
        (None,Place::Local(j))=>j<locals.len() && locals[j as int]==written,
        (Some(label),Place::Upvalue(j))=>j<names.len() && names[j as int]@==label@,
        _=>false,
    }
}

proof fn same_decision(op:Operand,written:Slot,upvalue:Option<&str>,src:Source,target:Place,
                       names:Seq<String>,locals:Seq<Slot>)
    requires
        layout(names,locals), denotes(op,src,names,locals),
        target_location(written,upvalue,target,names,locals),
    ensures conflict(op,written,upvalue)==overwritten(src,target),
{
    match (src,target) {
        (Source::Reg(i),Place::Local(j))=> {
            if i!=j && i<locals.len() {assert(locals[i as int]!=locals[j as int]);}
        }
        (Source::Up(i),Place::Upvalue(j))=> {
            if i!=j {assert(names[i as int]@!=names[j as int]@);}
        }
        _=>{}
    }
}

// Compare both source-side decisions against the actual compiler
// rewrite, including a simultaneous conflict at table and key.
fn indexed(base:&Operand,index:&Operand,written:&Slot,upvalue:Option<&str>,
           earlier:&mut Place,target:Place,next:usize,
           Ghost(names):Ghost<Seq<String>>,Ghost(locals):Ghost<Seq<Slot>>)
    -> (out:(bool,bool,bool))
    requires
        layout(names,locals),
        denotes(*base,table(*old(earlier)),names,locals),
        denotes(*index,key(*old(earlier)),names,locals),
        target_location(*written,upvalue,target,names,locals),
    ensures
        out.0==overwritten(table(*old(earlier)),target),
        out.1==overwritten(key(*old(earlier)),target),
        out.2==(out.0||out.1),
        rewritten(*old(earlier),*final(earlier),target,next),
{
    proof {
        same_decision(*base,*written,upvalue,table(*earlier),target,names,locals);
        same_decision(*index,*written,upvalue,key(*earlier),target,names,locals);
    }
    let x=assignment_conflict(base,written,upvalue);
    let y=assignment_conflict(index,written,upvalue);
    let emitted=rewrite_conflict(earlier,target,next);
    (x,y,emitted)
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

    fn save_environment(captured: bool, length: usize, wide: bool) -> (save: bool)
        ensures save == (captured && (length > 40 || wide)),
    {
        // START RUST
        captured && (length > crate::chunk::MAX_SHORT_STRING || wide)
        // END RUST
    }

// A pool entry is the identity of a literal (equal bytes have the same
// identity). Even if a later slot repeats the spelling only its first
// occurrence determines the assignment target. A local stays live.
fn cached_receiver(captured:bool, length:usize, pool:&[u64], key:u64, first:usize)
    -> (save:bool)
    requires
        first < pool.len(), pool@[first as int] == key,
        forall |j:int| 0 <= j < first ==> #[trigger] pool@[j] != key,
    ensures save == (captured && (length > 40 || first > 255)),
{
    let mut seen = false;
    let mut i = 0usize;
    while i < pool.len() && i < 256
        invariant
            i <= pool.len(), i <= 256,
            first < pool.len(), pool@[first as int] == key,
            forall |j:int| 0 <= j < first ==> #[trigger] pool@[j] != key,
            seen == (first < i),
        decreases pool.len() - i,
    {
        let inline = short_constant(i);
        assert(inline);
        if pool[i] == key {
            if i < first {
                assert(pool@[i as int] != key);
            }
            seen = true;
        }
        i += 1;
    }
    assert(seen == (first < 256));
    let wide = pool.len() > 256 && !seen;
    save_environment(captured, length, wide)
}

// Receiver identities may coincide. The initializer and the name
// lookup can each replace _ENV independently.
fn declaration(captured:bool, length:usize, wide:bool, before:u64, after_rhs:u64,
               after_lookup:u64, defined:bool) -> (out:(u64,Option<u64>))
    ensures
        out.0 == after_rhs,
        match out.1 {
            None => defined,
            Some(receiver) => !defined &&
                receiver == (if captured && (length > 40 || wide) {before} else {after_lookup}),
        },
{
    let saved = if save_environment(captured, length, wide) {Some(before)} else {None};
    if defined {
        return (after_rhs, None);
    }
    let receiver = match saved {
        Some(value) => value,
        _ => after_lookup,
    };
    (after_rhs, Some(receiver))
}
}

verus! {
    fn vararg_width(total: usize, prefix: usize) -> (width: usize)
        ensures width == if prefix < total {total-prefix} else {0},
    {
        // START RUST
        total.saturating_sub(prefix)
        // END RUST
    }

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
    let width = vararg_width(total, prefix.len());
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

verus! {
type Value = u64;

    fn push_pending(slots: &mut Vec<(usize, Value)>, depth: usize, value: Value) -> (index: usize)
        requires old(slots).len() < usize::MAX,
        ensures
            index == old(slots).len(),
            final(slots)@ == old(slots)@.push((depth, value)),
    {
        // START RUST
        let index = slots.len();
        slots.push((depth, value));
        index
        // END RUST
    }

// Project one protected destination shared by multiple conflicting
// operands. A nested callback may append any suffix and rewrite the
// shared entry. Popping either scope preserves the earlier prefix.
fn staged_alias(slots:&mut Vec<(usize,Value)>, nested:&[(usize,Value)],
                depth:usize, original:Value, replacement:Value)
    -> (observed:(Value,Value))
    requires old(slots).len() + nested.len() < usize::MAX,
    ensures final(slots)@ == old(slots)@, observed == (replacement,replacement),
{
    let ghost initial = slots@;
    let start = slots.len();
    let index = push_pending(slots, depth, original);
    let alias = index;
    let child = slots.len();
    slots.extend_from_slice(nested);
    assert(slots@[index as int] == (depth, original));
    slots.set(index, (depth, replacement));
    slots.truncate(child);
    let a = slots[index].1;
    let b = slots[alias].1;
    slots.truncate(start);
    assert(slots@ =~= initial);
    (a,b)
}
}

verus! {
// Project the saved receiver and computed key as distinct registers.
// The two register contents can be equal, even after either is edited.
spec fn prefix_cell(cell:Option<u64>) -> Seq<u64> {
    if let Some(value)=cell {seq![value]} else {Seq::empty()}
}

spec fn field_prefix(receiver:Option<u64>,index:Option<u64>,key_first:bool) -> Seq<u64> {
    let (first,last)=if key_first {(index,receiver)} else {(receiver,index)};
    prefix_cell(first)+prefix_cell(last)
}

fn edited_field(receiver:Option<u64>,index:Option<u64>,key_first:bool,edited:&[u64])
    -> (out:(Option<u64>,Option<u64>))
    requires edited.len()==field_prefix(receiver,index,key_first).len(),
    ensures
        field_prefix(out.0,out.1,key_first)==edited@,
        out.0.is_some()==receiver.is_some(),out.1.is_some()==index.is_some(),
        receiver.is_some() ==> out.0==Some(edited@[if key_first && index.is_some() {1int} else {0int}]),
        index.is_some() ==> out.1==Some(edited@[if !key_first && receiver.is_some() {1int} else {0int}]),
{
    let (first,last)=if key_first {(index,receiver)} else {(receiver,index)};
    let head=if first.is_some() {Some(edited[0])} else {None};
    let tail=if last.is_some() {
        Some(edited[if first.is_some() {1usize} else {0usize}])
    } else {None};
    let out=if key_first {(tail,head)} else {(head,tail)};
    assert(field_prefix(out.0,out.1,key_first) =~= edited@);
    out
}
}

verus! {
// An evaluated receiver, call key and call result make three slots.
// The callback owns a distinct argument copy after __newindex redirects.
fn setter_copy(receiver:u64,redirect:u64,key:u64,value:u64,key_first:bool,
               slot:usize,replacement:u64) -> (out:(Vec<u64>,Vec<u64>))
    requires slot<3,
    ensures
        out.0@==(field_prefix(Some(receiver),Some(key),key_first).push(value))
            .update(slot as int,replacement),
        out.1@==seq![redirect,key,value],
{
    let mut caller=Vec::new();
    let (first,last)=if key_first {(key,receiver)} else {(receiver,key)};
    caller.push(first);
    caller.push(last);
    assert(caller@ =~= field_prefix(Some(receiver),Some(key),key_first));
    caller.push(value);
    let mut callback=Vec::new();
    callback.push(redirect);
    callback.push(key);
    callback.push(value);
    caller.set(slot,replacement);
    assert(callback@ =~= seq![redirect,key,value]);
    (caller,callback)
}
}


verus! {
// 'index' belongs to the current destination list. Later operands and
// a nested assignment can grow the suffix but cannot reuse that index.
// Conflict aliases point at the same index, so they observe one edit.
proof fn assignment_suffix(outer:Seq<u64>,places:Seq<u64>,nested:Seq<u64>,
                           index:int,alias:int,edit:u64,failed:bool)
    requires outer.len()<=index<outer.len()+places.len(),alias==index,
    ensures ({
        let live=outer+places;
        let changed=(live+nested).update(index,edit);
        let restored=changed.take(live.len() as int);
        let snapshot=if failed {Some(restored)} else {None};
        let read=if failed {None} else {Some(restored[alias])};
        &&& restored==live.update(index,edit)
        &&& restored.take(outer.len() as int)==outer
        &&& failed ==> snapshot==Some(live.update(index,edit)) && read.is_none()
        &&& !failed ==> read==Some(edit) && snapshot.is_none()
        &&& forall|k:int| 0<=k<live.len() && k!=index ==> #[trigger] restored[k]==live[k]
    }),
{
    let live=outer+places;
    let changed=(live+nested).update(index,edit);
    let restored=changed.take(live.len() as int);
    assert(restored =~= live.update(index,edit));
    assert(restored.take(outer.len() as int) =~= outer);
}
}

verus! {
spec fn global_width(captured:bool,wide:bool) -> int {
    if !wide {0} else if captured {2} else {1}
}

    fn global_start(end: usize, captured: bool, wide: bool) -> (start: Option<usize>)
        ensures match start {
            Some(i) => i + global_width(captured,wide) == end,
            None => end < global_width(captured,wide),
        },
    {
        // START RUST
        if wide {
            end.checked_sub(if captured { 2 } else { 1 })
        } else {
            Some(end)
        }
        // END RUST
    }

// A fresh lookup overwrites only consumed results or scratch registers.
// All saved target cells end before the pending value list.
fn declaration_slots(first:usize, total:usize, i:usize, end:usize, captured:bool,
                     wide:bool, last_wide:bool) -> (out:(usize,usize))
    requires
        i < total, total <= 254, first <= usize::MAX - 256,
        global_width(captured,wide) <= end <= first,
        i + 1 == total ==> wide == last_wide,
    ensures
        out.0 + global_width(captured,wide) == end,
        out.0 <= first,
        out.1 == first + i + 1,
        out.1 + (if captured && wide {1int} else {0int})
            < first + total + 1 + (if captured && last_wide {1int} else {0int}),
        wide ==> out.0 + (if captured {1int} else {0int}) < first,
        first + i < out.1,
{
    let start = global_start(end, captured, wide).unwrap();
    let temp = first + i + 1;
    (start,temp)
}
}
