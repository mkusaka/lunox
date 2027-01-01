//! Parser binding selection and the pre-store ERRNNIL instruction.
use super::*;

#[path = "../../src/kernels/declarations.rs"]
mod kernels;

verus! {

// The resolver preserves kinds without interpreting folded values.
#[derive(Clone,Copy)]
pub(crate) enum LocalKind { Mutable, ReadOnly, Vararg, Foldable, Opaque(u64) }
pub(crate) enum Attribute { Mutable, Const, Close }

pub(crate) open spec fn attribute_kind(attr:Attribute,equals:bool) -> LocalKind {
    if attr is Mutable { LocalKind::Mutable }
    else if attr is Const && equals { LocalKind::Foldable }
    else { LocalKind::ReadOnly }
}
pub(crate) enum Binding { Local(String, LocalKind), Global(String, bool), Wildcard(bool) }

pub(crate) open spec fn kind_for_global(ro:bool) -> LocalKind {
    if ro { LocalKind::ReadOnly } else { LocalKind::Mutable }
}

// Resolve the newest explicit name. In its absence, implicit _ENV
// wins, then the newest wildcard, or the implicit default if not strict.
pub(crate) closed spec fn resolve_inner(b:Seq<Binding>,name:Seq<char>,n:nat,wildcard:Option<bool>,strict:bool)
    -> Option<(bool,LocalKind)>
    decreases n,
{
    if n==0 {
        if name=="_ENV"@ { Some((false,LocalKind::Mutable)) }
        else if strict && wildcard.is_none() { None }
        else { Some((true,kind_for_global(wildcard.unwrap_or(false)))) }
    } else {
        match b[n-1] {
            Binding::Local(bound, kind) if bound@==name => Some((false,kind)),
            Binding::Global(bound, ro) if bound@==name => Some((true,kind_for_global(ro))),
            Binding::Global(..) => resolve_inner(b,name,(n-1) as nat,wildcard,true),
            Binding::Wildcard(ro) if wildcard.is_none() => resolve_inner(b,name,(n-1) as nat,Some(ro),strict),
            _ => resolve_inner(b,name,(n-1) as nat,wildcard,strict),
        }
    }
}

pub(crate) closed spec fn emits_global_check(a:Gen,b:Gen,dest:int,key:int) -> bool {
    let w=b.code.last();
    pushed(a,b,w) && tag(w)==82 && a_of(w)==dest && bx_of(w)==if key<131071 { key+1 } else { 0 }
}

// No state is changed by the check. It allows the following store
// precisely when the checked environment lookup gave nil.
proof fn global_check(a:Gen,b:Gen,dest:int,key:int,reg:Seq<Value>,pool:Seq<Value>)
    requires emits_global_check(a,b,dest,key), 0<=dest<reg.len(),
    ensures crate::trace(b.code,pool,reg,a.code.len() as int,1)
        == if reg[dest]==Value::Nil { Some((reg,b.code.len() as int)) } else { None },
{
    reveal_with_fuel(crate::trace,2);
}

} // verus!
