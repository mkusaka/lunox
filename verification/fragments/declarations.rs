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

pub(crate) open spec fn shadows_binding(b:Binding,name:Seq<char>) -> bool {
    b is Local && b->Local_0@==name
}

pub(crate) open spec fn lexical_shadow(bindings:Seq<Binding>,name:Seq<char>) -> bool {
    exists |i:int| 0<=i<bindings.len() && shadows_binding(#[trigger] bindings[i],name)
}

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

pub(crate) open spec fn emits_global_check(a:Gen,b:Gen,dest:int,key:int) -> bool {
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

// The check observes the value returned by the actual read, not an
// initializer slot or the value from an earlier declaration in the group.
proof fn live_global_check(a:Gen,read:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,
    p:Place,r:Ref,dest:int,key:int,out:(Value,Store)) -> (result:Snapshot)
    requires
        pushed(a,read,read.code.last()), loads(read.code.last(),p,dest),
        emits_global_check(read,b,dest,key), r is Field, denotes(x,c.0,p,r),
        a.top<=dest<a.stack, starts(a.code.len() as int,b,x,code,c),
        read_ref(x,r,store(b,x,c))==Some(out),
    ensures
        reaches(x.l,code,c,result), result.3==read.code.len(), result.0[dest]==out.0,
        store(b,x,result)==out.1,
        world_trace(x.l,result,code,1)==if out.0==Value::Nil {
            Some((result.0,result.1,result.2,b.code.len() as int))
        } else { None },
{
    grown(a,read,b);
    assert(code[c.3]==read.code.last());
    let s=store(b,x,c);
    assert(reflects(b,x,c,s));
    load_place(b,x,code,c,p,r,dest,s,out);
    action_projection(b,x,c,s,out,dest,c.3+1);
    let d=after_value(x,c,out,dest,c.3+1);
    assert(d.0.skip(x.l.regs.len() as int) =~= out.1.outside);
    assert(code[d.3]==b.code.last());
    assert(d.0.take(x.l.regs.len() as int)[dest]==out.0);
    assert(indexed_answer(x.l,d,code).is_none());
    assert(drained(x.l,d,code).is_none()) by {
        reveal_with_fuel(drain_calls,2);
    }
    reveal_with_fuel(world_trace,2);
    if out.0==Value::Nil {
        assert(d.0.take(x.l.regs.len() as int)+d.0.skip(x.l.regs.len() as int) =~= d.0);
    }
    d
}

fn lower_global_check(g:&mut Generator<'_>, p:Place, dest:usize, key:usize) -> (out:Result<()>)
    requires sane(old(g)@), old(g)@.top<=dest<old(g)@.stack,
    ensures out.is_ok() ==> forall |x:Ctx,code:Seq<u32>,c:Snapshot,r:Ref|
        #![trigger starts(old(g)@.code.len() as int,final(g)@,x,code,c), denotes(x,c.0,p,r)] {
        let a=old(g)@;
        let b=final(g)@;
        let looked=read_ref(x,r,store(b,x,c));
        let o=looked.unwrap();
        starts(a.code.len() as int,b,x,code,c) && r is Field && denotes(x,c.0,p,r)
            && looked.is_some() ==>
            exists |d:Snapshot| #[trigger] reaches(x.l,code,c,d) && d.3==b.code.len()-1
                && store(b,x,d)==o.1 && d.0[dest as int]==o.0
                && world_trace(x.l,d,code,1)==if o.0==Value::Nil {
                    Some((d.0,d.1,d.2,b.code.len() as int))
                } else { None }
    },
{
    read(g,dest,p)?;
    let ghost checked=g@;
    g.emit_global_check(dest,key)?;
    proof {
        let a=old(g)@;
        let b=g@;
        assert forall |x:Ctx,code:Seq<u32>,c:Snapshot,r:Ref|
            #![trigger starts(a.code.len() as int,b,x,code,c), denotes(x,c.0,p,r)] {
            starts(a.code.len() as int,b,x,code,c) && r is Field && denotes(x,c.0,p,r)
                && read_ref(x,r,store(b,x,c)).is_some()
        } implies {
            let o=read_ref(x,r,store(b,x,c)).unwrap();
            exists |d:Snapshot| #[trigger] reaches(x.l,code,c,d) && d.3==b.code.len()-1
                && store(b,x,d)==o.1 && d.0[dest as int]==o.0
                && world_trace(x.l,d,code,1)==if o.0==Value::Nil {
                    Some((d.0,d.1,d.2,b.code.len() as int))
                } else { None }
        } by {
            live_global_check(a,checked,b,x,code,c,p,r,dest as int,key as int,read_ref(x,r,store(b,x,c)).unwrap());
        }
    }
    Ok(())
}

fn lower_plain_globals(g:&mut Generator<'_>, bindings:&mut Vec<Binding>, prefix:Vec<Binding>, last:Binding)
    -> (out:Result<Stmt>)
    requires sane(old(g)@),
    ensures out.is_ok() ==> ({
        &&& final(g)@==old(g)@ && final(bindings)@==old(bindings)@+prefix@+seq![last]
        &&& out.unwrap() is Do
        &&& forall |x:Ctx,s:Store| #[trigger] statement::block_run(out.unwrap()->Do_0,old(g)@.scope,x,s)
            ==Some((statement::Outcome::Normal,s))
    }),
{
    let st=kernels::plain_globals(bindings,prefix,last);
    let Stmt::Do(body)=&st else { return failure("expected empty declaration"); };
    let mut layout = Ghost(statement::source_layout::empty_layout(0));
    statement::scope(g,&mut Vec::new(),body,&mut layout)?;
    proof {
        assert forall |x:Ctx,s:Store| #[trigger] statement::block_run(st->Do_0,old(g)@.scope,x,s)
            ==Some((statement::Outcome::Normal,s)) by {
            statement::empty_do(st,old(g)@.scope,x,s);
        }
    }
    Ok(st)
}

} // verus!
