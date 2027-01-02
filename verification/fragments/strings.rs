//! CONCAT over an immutable pool of arbitrary byte strings. Resolve the
//! actual joined bytes by search, with no lookup table of precomputed
//! pairs. A trace needs a canonical pool entry for each new suffix.
use super::Layout;
use crate::{Value,Instruction,a_of,b_of,tag};
use vstd::prelude::*;

verus! {
spec fn present(l:&Layout,v:Value) -> bool {
    &&& v is Text
    &&& v->Text_0<l.strings.len()
    &&& v->Text_1==l.strings@[v->Text_0 as int].len()
}

pub(super) closed spec fn data(l:&Layout,v:Value) -> Seq<u8> {
    l.strings@[v->Text_0 as int]@
}

pub(super) proof fn same_data(a:&Layout,b:&Layout,v:Value)
    requires a.strings@==b.strings@,
    ensures data(a,v)==data(b,v),
{}

fn equal(a:&Vec<u8>, b:&Vec<u8>) -> (ok:bool)
    ensures ok==(a@==b@),
{
    if a.len()!=b.len() { return false; }
    let mut i=0usize;
    while i<a.len()
        invariant
            i<=a.len(), a.len()==b.len(),
            forall |j:int| 0<=j<i ==> #[trigger] a@[j]==b@[j],
        decreases a.len()-i,
    {
        if a[i]!=b[i] { return false; }
        i+=1;
    }
    assert(a@ =~= b@);
    true
}

spec fn locate(l:&Layout,bytes:Seq<u8>,n:nat) -> Option<usize>
    decreases n,
{
    if n==0 { None }
    else if l.strings@[n-1]@==bytes { Some((n-1) as usize) }
    else { locate(l,bytes,(n-1) as nat) }
}

pub(super) closed spec fn name(l:&Layout,bytes:Seq<u8>) -> Option<usize> {
    locate(l,bytes,l.strings@.len())
}

proof fn same_locate(a:&Layout,b:&Layout,bytes:Seq<u8>,n:nat)
    requires a.strings@==b.strings@, n<=a.strings.len(),
    ensures locate(a,bytes,n)==locate(b,bytes,n),
    decreases n,
{
    if n>0 && a.strings@[n-1]@!=bytes { same_locate(a,b,bytes,(n-1) as nat); }
}

pub(super) proof fn same_name(a:&Layout,b:&Layout,bytes:Seq<u8>)
    requires a.strings@==b.strings@,
    ensures name(a,bytes)==name(b,bytes),
{
    same_locate(a,b,bytes,a.strings@.len());
}

proof fn located_data(l:&Layout,bytes:Seq<u8>,n:nat,i:usize)
    requires n<=l.strings@.len(), locate(l,bytes,n)==Some(i),
    ensures i<n, l.strings@[i as int]@==bytes,
    decreases n,
{
    vstd::std_specs::vec::axiom_spec_len(&l.strings);
    reveal_with_fuel(locate,2);
    assert(0<n<=usize::MAX);
    if l.strings@[n-1]@!=bytes { located_data(l,bytes,(n-1) as nat,i); }
    else { assert(locate(l,bytes,n)==Some((n-1) as usize)); }
}

pub(super) proof fn named_data(l:&Layout,bytes:Seq<u8>)
    requires name(l,bytes).is_some(),
    ensures name(l,bytes).unwrap()<l.strings@.len(),
        data(l,Value::Text(name(l,bytes).unwrap() as u64,bytes.len() as usize))==bytes,
{
    located_data(l,bytes,l.strings@.len(),name(l,bytes).unwrap());
}

fn intern(l:&Layout,bytes:&Vec<u8>) -> (id:usize)
    requires name(l,bytes@).is_some(),
    ensures name(l,bytes@)==Some(id), id<l.strings.len(), l.strings@[id as int]@==bytes@,
{
    let mut n=l.strings.len();
    while n>0
        invariant
            n<=l.strings.len(), name(l,bytes@).is_some(),
            locate(l,bytes@,n as nat)==name(l,bytes@),
        decreases n,
    {
        if equal(&l.strings[n-1],bytes) { return n-1; }
        n-=1;
    }
    assert(false);
    0
}

pub(super) closed spec fn suffix(l:&Layout,cells:Seq<Value>,i:int,end:int) -> Seq<u8>
    decreases end-i,
{
    if i>=end { Seq::empty() }
    else if i+1==end { data(l,cells[i]) }
    else { data(l,cells[i])+suffix(l,cells,i+1,end) }
}

spec fn ready(l:&Layout,cells:Seq<Value>,a:int,end:int) -> bool {
    &&& 0<=a && a+2<=end<=cells.len()
    &&& forall |i:int| a<=i<end ==> present(l,#[trigger] cells[i])
    &&& forall |i:int| a<=i<end-1 ==> (#[trigger] name(l,suffix(l,cells,i,end))).is_some()
}

pub(super) closed spec fn admitted(l:&Layout,cells:Seq<Value>,w:u32) -> bool {
    &&& tag(w)==53 && a_of(w)+b_of(w)<=l.regs.len()<=cells.len()
    &&& ready(l,cells,a_of(w),a_of(w)+b_of(w))
}

spec fn item(l:&Layout,cells:Seq<Value>,i:int,end:int) -> Value {
    let bytes=suffix(l,cells,i,end);
    Value::Text(name(l,bytes).unwrap() as u64,bytes.len() as usize)
}

pub(super) closed spec fn writes(l:&Layout,cells:Seq<Value>,w:u32) -> Seq<Value> {
    let a=a_of(w);
    let end=a+b_of(w);
    Seq::new(cells.len(),|i:int| if a<=i<end-1 { item(l,cells,i,end) } else { cells[i] })
}

// A source list has the same meaning as its window in the register model.
spec fn decimal_digits(n:nat) -> Seq<u8>
    decreases n,
{
    if n < 10 { seq![(48+n) as u8] }
    else { decimal_digits((n / 10) as nat).push((48+n%10) as u8) }
}

// Numeric string coercion observes the same native formatting operation
// from source concatenation and from the emitted CONCAT word.
pub(super) uninterp spec fn formatted_float(v:Value) -> Seq<u8>;

spec fn bytes(l:&Layout, v:Value) -> Option<Seq<u8>> {
    if present(l,v) { Some(data(l,v)) }
    else if let Value::Int(i) = v {
        Some(if i < 0 { seq![45u8] + decimal_digits((- (i as int)) as nat) }
            else { decimal_digits(i as nat) })
    } else if v is FloatImmediate || v is FloatBits { Some(formatted_float(v)) }
    else { None }
}

// Exact byte join, with concrete integer and abstract binary64 formatting. The immutable
// pool represents the interning of the result, not its allocation cost.
pub(super) closed spec fn joined(l:&Layout,a:Value,b:Value) -> Option<Value> {
    match (bytes(l,a),bytes(l,b)) {
        (Some(x),Some(y)) => match name(l,x+y) {
            Some(i) => Some(Value::Text(i as u64,(x.len()+y.len()) as usize)),
            None => None,
        },
        _ => None,
    }
}

pub(super) proof fn token_bytes(l:&Layout, i:usize)
    requires i<l.strings.len(),
    ensures data(l,Value::Text(i as u64,l.strings@[i as int].len())) == l.strings@[i as int]@,
{}

pub(super) proof fn named_last(l:&Layout, bytes:Seq<u8>)
    requires l.strings.len()>0, l.strings@.last()@ == bytes,
    ensures name(l,bytes) == Some((l.strings.len()-1) as usize),
{
    assert(l.strings@[l.strings.len()-1] == l.strings@.last());
}

pub(super) proof fn formatted_join(l:&Layout, a:Value, b:Value)
    requires a is FloatBits || a is FloatImmediate,
        b is Text, b->Text_0<l.strings.len(), b->Text_1==data(l,b).len(),
        name(l,formatted_float(a)+data(l,b)).is_some(),
    ensures joined(l,a,b) == Some(Value::Text(name(l,formatted_float(a)+data(l,b)).unwrap() as u64,
        (formatted_float(a).len()+data(l,b).len()) as usize)),
{}

pub(super) closed spec fn result(l:&Layout, parts:Seq<Value>) -> Option<Value> {
    if ready(l,parts,0,parts.len() as int) { Some(item(l,parts,0,parts.len() as int)) } else { None }
}

proof fn same_suffix(a:&Layout,b:&Layout,vs:Seq<Value>,i:int)
    requires a.strings@==b.strings@, 0<=i<=vs.len(),
    ensures suffix(a,vs,i,vs.len() as int)==suffix(b,vs,i,vs.len() as int),
    decreases vs.len()-i,
{
    reveal(suffix);
    if i+1<vs.len() { same_suffix(a,b,vs,i+1); }
}

pub(super) proof fn same_result(a:&Layout,b:&Layout,vs:Seq<Value>)
    requires a.strings@==b.strings@,
    ensures result(a,vs)==result(b,vs), result(a,vs).is_some() ==> result(a,vs).unwrap() is Text,
{
    let end=vs.len() as int;
    assert forall |i:int| 0<=i<end implies present(a,#[trigger] vs[i])==present(b,vs[i]) by {};
    assert forall |i:int| #![trigger name(a,suffix(a,vs,i,end))] #![trigger name(b,suffix(b,vs,i,end))]
        0<=i<end-1 implies name(a,suffix(a,vs,i,end))==name(b,suffix(b,vs,i,end)) by {
        same_suffix(a,b,vs,i);
        same_name(a,b,suffix(a,vs,i,end));
    }
    assert(ready(a,vs,0,end)==ready(b,vs,0,end));
    if ready(a,vs,0,end) {
        same_suffix(a,b,vs,0);
        same_name(a,b,suffix(a,vs,0,end));
    }
}

pub(super) proof fn same_joined(a:&Layout,b:&Layout,l:Value,r:Value)
    requires a.strings@==b.strings@,
    ensures joined(a,l,r)==joined(b,l,r), joined(a,l,r).is_some() ==> joined(a,l,r).unwrap() is Text,
{
    if let (Some(x),Some(y))=(bytes(a,l),bytes(a,r)) { same_name(a,b,x+y); }
}

pub(super) proof fn reject_nontext(l:&Layout, parts:Seq<Value>, at:int)
    requires 0<=at<parts.len(), !(parts[at] is Text),
    ensures result(l,parts).is_none(),
{
}

proof fn suffix_in_window(l:&Layout, cells:Seq<Value>, parts:Seq<Value>, base:int, i:int)
    requires
        0<=base && base+parts.len()<=cells.len(), 0<=i<=parts.len(),
        forall |j:int| 0<=j<parts.len() ==> cells[base+j]==#[trigger] parts[j],
    ensures suffix(l,cells,base+i,base+parts.len())==suffix(l,parts,i,parts.len() as int),
    decreases parts.len()-i,
{
    if i<parts.len() {
        assert(cells[base+i]==parts[i]);
        if i+1<parts.len() { suffix_in_window(l,cells,parts,base,i+1); }
    }
}

pub(super) proof fn execute_window(l:&Layout, cells:Seq<Value>, parts:Seq<Value>, w:u32)
    requires
        tag(w)==53 && b_of(w)==parts.len(), a_of(w)+parts.len()<=l.regs.len()<=cells.len(),
        forall |j:int| 0<=j<parts.len() ==> cells[a_of(w)+j]==#[trigger] parts[j],
        result(l,parts).is_some(),
    ensures
        admitted(l,cells,w), writes(l,cells,w)[a_of(w)]==result(l,parts).unwrap(),
        writes(l,cells,w).len()==cells.len(),
        forall |j:int| 0<=j<cells.len() && !(a_of(w)<=j<a_of(w)+b_of(w)-1) ==>
            #[trigger] writes(l,cells,w)[j]==cells[j],
{
    let base=a_of(w);
    let end=base+parts.len();
    assert forall |i:int| base<=i<end implies present(l,#[trigger] cells[i]) by {
        assert(parts[i-base]==cells[i]);
    }
    assert forall |i:int| base<=i<end-1 implies (#[trigger] name(l,suffix(l,cells,i,end))).is_some() by {
        suffix_in_window(l,cells,parts,base,i-base);
    }
    suffix_in_window(l,cells,parts,base,0);
}

pub(super) proof fn admitted_window(l:&Layout, cells:Seq<Value>, parts:Seq<Value>, w:u32)
    requires
        admitted(l,cells,w), b_of(w)==parts.len(),
        forall |j:int| 0<=j<parts.len() ==> cells[a_of(w)+j]==#[trigger] parts[j],
    ensures result(l,parts).is_some(),
{
    let base=a_of(w);
    let end=base+parts.len();
    assert forall |i:int| 0<=i<parts.len() implies present(l,#[trigger] parts[i]) by {
        assert(parts[i]==cells[base+i]);
    }
    assert forall |i:int| 0<=i<parts.len()-1 implies (#[trigger] name(l,suffix(l,parts,i,parts.len() as int))).is_some() by {
        suffix_in_window(l,cells,parts,base,i);
        assert(base<=base+i<end-1);
    }
}

fn join(l:&Layout,left:Value,right:Value) -> (v:Value)
    requires
        present(l,left), present(l,right),
        name(l,data(l,left)+data(l,right)).is_some(),
    ensures ({
        let bytes=data(l,left)+data(l,right);
        &&& present(l,v)
        &&& data(l,v)==bytes
        &&& v==Value::Text(name(l,bytes).unwrap() as u64,bytes.len() as usize)
    }),
{
    let Value::Text(a,_)=left else { return Value::Nil; };
    let Value::Text(b,_)=right else { return Value::Nil; };
    let first=&l.strings[a as usize];
    let second=&l.strings[b as usize];
    assert(first@==data(l,left));
    assert(second@==data(l,right));
    let mut bytes=first.clone();
    assert(bytes@ =~= first@);
    bytes.extend_from_slice(second);
    assert(bytes@ =~= data(l,left)+data(l,right));
    let id=intern(l,&bytes);
    Value::Text(id as u64,bytes.len())
}

pub(super) fn apply(l:&Layout,cells:&mut Vec<Value>,w:u32)
    requires admitted(l,old(cells)@,w),
    ensures
        final(cells).len()==old(cells).len(),
        final(cells)@==writes(l,old(cells)@,w),
        forall |j:int| a_of(w)<=j<a_of(w)+b_of(w) ==>
            data(l,#[trigger] final(cells)@[j])==suffix(l,old(cells)@,j,a_of(w)+b_of(w)),
{
    let a=Instruction(w).a();
    let end=a+Instruction(w).b();
    let ghost init=cells@;
    let mut i=end-1;
    while a<i
        invariant
            a<=i<end, ready(l,init,a as int,end as int),
            cells.len()==init.len(), init==old(cells)@,
            forall |j:int| 0<=j<init.len() ==> #[trigger] cells@[j] ==
                if i<=j<end-1 { item(l,init,j,end as int) } else { init[j] },
            forall |j:int| i<=j<end ==> present(l,#[trigger] cells@[j])
                && data(l,cells@[j])==suffix(l,init,j,end as int),
        decreases i-a,
    {
        let left=i-1;
        assert(cells@[left as int]==init[left as int]);
        assert(present(l,init[left as int]));
        assert(name(l,suffix(l,init,left as int,end as int)).is_some());
        assert(suffix(l,init,left as int,end as int)
            ==data(l,init[left as int])+data(l,cells@[i as int]));
        let v=join(l,cells[left],cells[i]);
        assert(v==item(l,init,left as int,end as int));
        cells.set(left,v);
        i=left;
    }
    assert(cells@ =~= writes(l,init,w));
}
}
