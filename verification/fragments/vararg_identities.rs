//! Identity correspondence for the public portion of a vararg frame.
use super::*;
use super::reply_frame::{empty_heap_frame,inaccessible,private_log,private_write,public_clock,public_heap,public_lookup,public_operands};

#[path = "vararg_closing.rs"]
mod closing_pair;

verus! {

pub(super) enum Identity {
    Table(usize), Closure(usize), Userdata(usize), Thread(usize), Upvalue(u64),
}

pub(super) type Renaming = Map<Identity, Identity>;

spec fn same_kind(a:Identity,b:Identity) -> bool {
    a is Table && b is Table || a is Closure && b is Closure || a is Userdata && b is Userdata
        || a is Thread && b is Thread || a is Upvalue && b is Upvalue
}

pub(super) closed spec fn in_range(r:Renaming,b:Identity) -> bool {
    exists |a:Identity| r.dom().contains(a) && #[trigger] r[a]==b
}

pub(super) closed spec fn injective(r:Renaming) -> bool {
    &&& forall |a:Identity| r.dom().contains(a) ==> same_kind(a,#[trigger] r[a])
    &&& forall |a:Identity,b:Identity| r.dom().contains(a) && r.dom().contains(b)
        && #[trigger] r[a]==#[trigger] r[b] ==> a==b
}

pub(super) open spec fn extends(old:Renaming,new:Renaming) -> bool {
    forall |a:Identity| #[trigger] old.dom().contains(a) ==> new.dom().contains(a) && new[a]==old[a]
}

proof fn extend_fresh(r:Renaming,h:Identity,p:Identity,private:usize)
    requires injective(r), !r.dom().contains(h), !in_range(r,p), same_kind(h,p),
        !in_range(r,Identity::Table(private)), p!=Identity::Table(private),
    ensures injective(r.insert(h,p)), extends(r,r.insert(h,p)), !in_range(r.insert(h,p),Identity::Table(private)),
{
    let next=r.insert(h,p);
    reveal(injective);
    reveal(in_range);
    assert forall |a:Identity| next.dom().contains(a) implies same_kind(a,#[trigger] next[a]) by {
        if a!=h { assert(next[a]==r[a]); }
    }
    assert forall |a:Identity,b:Identity| next.dom().contains(a) && next.dom().contains(b)
        && #[trigger] next[a]==#[trigger] next[b] implies a==b by {
        if a==h && b!=h { assert(r[b]==p); }
        else if a!=h && b==h { assert(r[a]==p); }
        else if a!=h && b!=h { assert(r[a]==r[b]); }
    }
    if in_range(next,Identity::Table(private)) {
        let a=choose |a:Identity| next.dom().contains(a) && #[trigger] next[a]==Identity::Table(private);
        assert(a!=h && r[a]==Identity::Table(private));
    }
}

pub(super) open spec fn identity(v:Value) -> Option<Identity> {
    match v {
        Value::Table(id)=>Some(Identity::Table(id)),
        Value::Closure(id,_)=>Some(Identity::Closure(id)),
        Value::Userdata(id)=>Some(Identity::Userdata(id)),
        Value::Thread(id)=>Some(Identity::Thread(id)),
        Value::UpvalueId(id)=>Some(Identity::Upvalue(id)),
        _=>None,
    }
}

pub(super) open spec fn names(r:Renaming,v:Value) -> bool {
    identity(v).is_some() ==> r.dom().contains(identity(v).unwrap())
}

pub(super) closed spec fn rename(r:Renaming,v:Value) -> Value {
    match v {
        Value::Table(id)=>Value::Table(r[Identity::Table(id)]->Table_0),
        Value::Closure(id,proto)=>Value::Closure(r[Identity::Closure(id)]->Closure_0,proto),
        Value::Userdata(id)=>Value::Userdata(r[Identity::Userdata(id)]->Userdata_0),
        Value::Thread(id)=>Value::Thread(r[Identity::Thread(id)]->Thread_0),
        Value::UpvalueId(id)=>Value::UpvalueId(r[Identity::Upvalue(id)]->Upvalue_0),
        _=>v,
    }
}

pub(super) proof fn rename_nil(r:Renaming)
    ensures rename(r,Value::Nil)==Value::Nil,
{}

pub(super) proof fn preserves_external(r:Renaming,l:Layout,k:Layout,v:Value)
    requires l.bodies.len()==k.bodies.len(),
    ensures super::super::calls::external(&l,v)==super::super::calls::external(&k,rename(r,v)),
{}

pub(super) proof fn preserves_equality(r:Renaming,a:Value,b:Value)
    requires injective(r), names(r,a), names(r,b),
    ensures (rename(r,a)==rename(r,b))==(a==b),
{
    reveal(injective);
    reveal(rename);
    if let Some(i)=identity(a) {
        assert(same_kind(i,r[i]));
        assert(identity(rename(r,a))==Some(r[i]));
    }
    if let Some(i)=identity(b) {
        assert(same_kind(i,r[i]));
        assert(identity(rename(r,b))==Some(r[i]));
    }
    if rename(r,a)==rename(r,b) && identity(a).is_some() {
        assert(r[identity(a).unwrap()]==r[identity(b).unwrap()]);
    }
}

pub(super) proof fn stable_name(r:Renaming,next:Renaming,v:Value)
    requires extends(r,next), names(r,v),
    ensures rename(r,v)==rename(next,v), names(next,v),
{
    if let Some(i)=identity(v) { assert(r[i]==next[i]); }
}

pub(super) proof fn extend_table(r:Renaming,h:usize,p:usize,private:usize)
    requires injective(r), !r.dom().contains(Identity::Table(h)), !in_range(r,Identity::Table(p)),
        !in_range(r,Identity::Table(private)), p!=private,
    ensures ({let next=r.insert(Identity::Table(h),Identity::Table(p));
        &&& injective(next) && extends(r,next) && !in_range(next,Identity::Table(private))
        &&& rename(next,Value::Table(h))==Value::Table(p)
    }),
{ extend_fresh(r,Identity::Table(h),Identity::Table(p),private); }

pub(super) proof fn extend_closure(r:Renaming,h:usize,p:usize,proto:usize,private:usize)
    requires injective(r), !r.dom().contains(Identity::Closure(h)), !in_range(r,Identity::Closure(p)),
        !in_range(r,Identity::Table(private)),
    ensures ({let next=r.insert(Identity::Closure(h),Identity::Closure(p));
        &&& injective(next) && extends(r,next) && !in_range(next,Identity::Table(private))
        &&& rename(next,Value::Closure(h,proto))==Value::Closure(p,proto)
    }),
{ extend_fresh(r,Identity::Closure(h),Identity::Closure(p),private); }

pub(super) open spec fn rename_values(r:Renaming,vs:Seq<Value>) -> Seq<Value> {
    vs.map_values(|v:Value| rename(r,v))
}

pub(super) open spec fn names_values(r:Renaming,vs:Seq<Value>) -> bool {
    forall |i:int| 0<=i<vs.len() ==> names(r,#[trigger] vs[i])
}

pub(super) open spec fn rename_address(r:Renaming,at:Address) -> Address {
    Address {table:r[Identity::Table(at.table)]->Table_0,key:rename(r,at.key)}
}

pub(super) open spec fn names_address(r:Renaming,at:Address) -> bool {
    r.dom().contains(Identity::Table(at.table)) && names(r,at.key)
}

pub(super) open spec fn rename_entry(r:Renaming,e:Entry) -> Entry {
    match e {
        Entry::Write {at,value}=>Entry::Write{at:rename_address(r,at),value:rename(r,value)},
        Entry::Metatable {table,meta}=>Entry::Metatable {
            table:r[Identity::Table(table)]->Table_0,
            meta:if let Some(id)=meta {Some(r[Identity::Table(id)]->Table_0)} else {None},
        },
        Entry::CloseError(v)=>Entry::CloseError(rename(r,v)),
        Entry::Closers(_)=>e,
    }
}

spec fn names_entry(r:Renaming,e:Entry) -> bool {
    match e {
        Entry::Write {at,value}=>names_address(r,at) && names(r,value),
        Entry::Metatable {table,meta}=>r.dom().contains(Identity::Table(table))
            && (meta.is_some() ==> r.dom().contains(Identity::Table(meta.unwrap()))),
        Entry::CloseError(v)=>names(r,v),
        _=>true,
    }
}

pub(super) closed spec fn names_heap(r:Renaming,h:Heap) -> bool {
    names_values(r,h.outside) && forall |i:int| 0<=i<h.log.len() ==> names_entry(r,#[trigger] h.log[i])
}

pub(super) open spec fn rename_heap(r:Renaming,h:Heap,clock:usize) -> Heap {
    Heap {outside:rename_values(r,h.outside),log:h.log.map_values(|e:Entry| rename_entry(r,e)),id:clock}
}

proof fn rename_key(r:Renaming,v:Value)
    requires injective(r), names(r,v),
    ensures bind::table_key(rename(r,v))==match bind::table_key(v) {Some(k)=>Some(rename(r,k)),None=>None},
        bind::table_key(v).is_some() ==> names(r,bind::table_key(v).unwrap()),
{
    reveal(rename);
    reveal(bind::float_key);
}

proof fn same_renamed_address(r:Renaming,a:Address,b:Address)
    requires injective(r), names_address(r,a), names_address(r,b),
    ensures bind::same_address(rename_address(r,a),rename_address(r,b))==bind::same_address(a,b),
{
    preserves_equality(r,Value::Table(a.table),Value::Table(b.table));
    assert(rename(r,Value::Table(a.table))==Value::Table(rename_address(r,a).table));
    assert(rename(r,Value::Table(b.table))==Value::Table(rename_address(r,b).table));
    rename_key(r,a.key);
    rename_key(r,b.key);
    if let (Some(l),Some(m))=(bind::table_key(a.key),bind::table_key(b.key)) {
        preserves_equality(r,l,m);
    }
}

proof fn raw_image(r:Renaming,log:Seq<Entry>,at:Address)
    requires injective(r), names_address(r,at), forall |i:int| 0<=i<log.len() ==> names_entry(r,#[trigger] log[i]),
    ensures raw(log.map_values(|e:Entry| rename_entry(r,e)),rename_address(r,at))==rename(r,raw(log,at)),
        names(r,raw(log,at)),
    decreases log.len(),
{
    let translated=log.map_values(|e:Entry| rename_entry(r,e));
    if log.len()==0 { reveal(raw); }
    else {
        let e=log.last();
        let rest=log.drop_last();
        let pub_rest=rest.map_values(|e:Entry| rename_entry(r,e));
        assert(log =~= rest.push(e));
        assert(translated =~= pub_rest.push(rename_entry(r,e)));
        bind::last_write(rest,e,at);
        bind::last_write(pub_rest,rename_entry(r,e),rename_address(r,at));
        if let Entry::Write{at:written,value}=e {
            same_renamed_address(r,written,at);
        }
        assert forall |i:int| 0<=i<rest.len() implies names_entry(r,#[trigger] rest[i]) by { assert(rest[i]==log[i]); }
        raw_image(r,rest,at);
    }
}

// The packed clock is not part of the identity correspondence.
pub(super) open spec fn related_heap(r:Renaming,h:Heap,p:Heap,private:usize) -> bool {
    &&& injective(r) && !in_range(r,Identity::Table(private)) && names_heap(r,h)
    &&& inaccessible(private,Seq::empty(),p)
    &&& public_heap(private,p)==rename_heap(r,h,p.id)
}

pub(super) open spec fn related_frame(r:Renaming,h:Store,p:Store,private:usize,slot:usize) -> bool {
    &&& related_heap(r,store_heap(h),store_heap(p),private)
    &&& names_values(r,h.locals) && slot<h.locals.len()
    &&& h.locals[slot as int]==Value::Nil
    &&& p.locals==rename_values(r,h.locals).update(slot as int,Value::Table(private))
}

pub(super) proof fn public_raw(r:Renaming,h:Heap,p:Heap,private:usize,at:Address)
    requires related_heap(r,h,p,private), names_address(r,at),
    ensures raw(p.log,rename_address(r,at))==rename(r,raw(h.log,at)), names(r,raw(h.log,at)),
{
    reveal(in_range);
    reveal(injective);
    reveal(names_heap);
    assert(r[Identity::Table(at.table)] is Table);
    assert(rename_address(r,at).table!=private);
    public_lookup(private,p,rename_address(r,at));
    raw_image(r,h.log,at);
}

proof fn stable_entry(r:Renaming,m:Renaming,e:Entry)
    requires extends(r,m), names_entry(r,e),
    ensures names_entry(m,e), rename_entry(r,e)==rename_entry(m,e),
{
    match e {
        Entry::Write{at,value}=>{
            assert(r[Identity::Table(at.table)]==m[Identity::Table(at.table)]);
            stable_name(r,m,at.key);
            stable_name(r,m,value);
        },
        Entry::Metatable{table,meta}=>{
            assert(r[Identity::Table(table)]==m[Identity::Table(table)]);
            if let Some(id)=meta { assert(r[Identity::Table(id)]==m[Identity::Table(id)]); }
        },
        Entry::CloseError(v)=>stable_name(r,m,v),
        _=>{},
    }
}

pub(super) open spec fn identity_names(r:Renaming) -> bool {
    forall |i:Identity| r.dom().contains(i) ==> #[trigger] r[i]==i
}

pub(super) proof fn identity_excludes(r:Renaming,i:Identity)
    requires identity_names(r), !r.dom().contains(i),
    ensures !in_range(r,i),
{
    reveal(in_range);
    if in_range(r,i) {
        let j=choose |j:Identity| r.dom().contains(j) && #[trigger] r[j]==i;
        assert(r[j]==j);
    }
}

proof fn identity_value(r:Renaming,v:Value)
    requires identity_names(r), names(r,v),
    ensures rename(r,v)==v,
{
    reveal(rename);
    if let Some(i)=identity(v) { assert(r[i]==i); }
}

pub(super) proof fn identity_values(r:Renaming,vs:Seq<Value>)
    requires identity_names(r), names_values(r,vs),
    ensures rename_values(r,vs)==vs,
{
    assert forall |i:int| 0<=i<vs.len() implies rename(r,#[trigger] vs[i])==vs[i] by { identity_value(r,vs[i]); }
    assert(rename_values(r,vs) =~= vs);
}

pub(super) proof fn identity_heap(r:Renaming,h:Heap,next:usize)
    requires identity_names(r), names_heap(r,h),
    ensures injective(r), rename_heap(r,h,next)==(Heap{id:next,..h}),
{
    reveal(injective);
    reveal(names_heap);
    identity_values(r,h.outside);
    assert forall |i:int| 0<=i<h.log.len() implies rename_entry(r,#[trigger] h.log[i])==h.log[i] by {
        match h.log[i] {
            Entry::Write{at,value}=>{
                assert(r[Identity::Table(at.table)]==Identity::Table(at.table));
                identity_value(r,at.key);
                identity_value(r,value);
            },
            Entry::Metatable{table,meta}=>{
                assert(r[Identity::Table(table)]==Identity::Table(table));
                if let Some(id)=meta { assert(r[Identity::Table(id)]==Identity::Table(id)); }
            },
            Entry::CloseError(value)=>identity_value(r,value),
            _=>{},
        }
    }
    assert(h.log.map_values(|e:Entry| rename_entry(r,e)) =~= h.log);
}

pub(super) proof fn stable_values(r:Renaming,m:Renaming,vs:Seq<Value>)
    requires extends(r,m), names_values(r,vs),
    ensures names_values(m,vs), rename_values(r,vs)==rename_values(m,vs),
{
    assert forall |i:int| 0<=i<vs.len() implies names(m,#[trigger] vs[i]) && rename(r,vs[i])==rename(m,vs[i]) by {
        stable_name(r,m,vs[i]);
    }
    assert(rename_values(r,vs) =~= rename_values(m,vs));
}

pub(super) proof fn extend_heap(r:Renaming,m:Renaming,h:Heap,p:Heap,private:usize,h_next:usize,p_next:usize)
    requires related_heap(r,h,p,private), extends(r,m), injective(m), !in_range(m,Identity::Table(private)),
    ensures related_heap(m,Heap{id:h_next,..h},Heap{id:p_next,..p},private),
{
    reveal(names_heap);
    stable_values(r,m,h.outside);
    assert forall |i:int| 0<=i<h.log.len() implies names_entry(m,#[trigger] h.log[i])
        && rename_entry(r,h.log[i])==rename_entry(m,h.log[i]) by {
        stable_entry(r,m,h.log[i]);
    }
    assert(h.log.map_values(|e:Entry| rename_entry(r,e)) =~= h.log.map_values(|e:Entry| rename_entry(m,e)));
    public_clock(private,p,p_next);
}

pub(super) proof fn allocate_table_pair(r:Renaming,private:usize,e:Expr,g:Scope,q:Scope,x:Ctx,y:Ctx,s:Store,t:Store)
    requires e is Table, e->Table_0.len()==0, related_heap(r,store_heap(s),store_heap(t),private),
        s.id<usize::MAX, t.id<usize::MAX, s.log.len()<=usize::MAX, t.log.len()<=usize::MAX,
        !r.dom().contains(Identity::Table(s.id)), !in_range(r,Identity::Table(t.id)), t.id!=private,
    ensures ({let m=r.insert(Identity::Table(s.id),Identity::Table(t.id));
        let a=Store{id:(s.id+1) as usize,..s}; let b=Store{id:(t.id+1) as usize,..t};
        &&& eval(e,g,x,s)==Some((Value::Table(s.id),a)) && eval(e,q,y,t)==Some((Value::Table(t.id),b))
        &&& extends(r,m) && rename(m,Value::Table(s.id))==Value::Table(t.id)
        &&& related_heap(m,store_heap(a),store_heap(b),private)
    }),
{
    extend_table(r,s.id,t.id,private);
    extend_heap(r,r.insert(Identity::Table(s.id),Identity::Table(t.id)),store_heap(s),store_heap(t),
        private,(s.id+1) as usize,(t.id+1) as usize);
    table_lowering::empty_table_value(g,x,s);
    table_lowering::empty_table_value(q,y,t);
    assert(e->Table_0@ =~= Seq::<(Option<Expr>,Expr)>::empty());
    reveal(eval);
    reveal(store_heap);
}

pub(super) proof fn allocate_closure_pair(r:Renaming,private:usize,e:Expr,g:Scope,q:Scope,x:Ctx,y:Ctx,s:Store,t:Store)
    requires e is Function, related_heap(r,store_heap(s),store_heap(t),private), s.id<usize::MAX, t.id<usize::MAX,
        !r.dom().contains(Identity::Closure(s.id)), !in_range(r,Identity::Closure(t.id)),
        child_prototype::child_index(x,s.id)==child_prototype::child_index(y,t.id),
    ensures ({let m=r.insert(Identity::Closure(s.id),Identity::Closure(t.id));
        let a=Store{id:(s.id+1) as usize,..s}; let b=Store{id:(t.id+1) as usize,..t};
        let proto=child_prototype::child_index(x,s.id);
        &&& eval(e,g,x,s)==Some((Value::Closure(s.id,proto),a)) && eval(e,q,y,t)==Some((Value::Closure(t.id,proto),b))
        &&& extends(r,m) && rename(m,Value::Closure(s.id,proto))==Value::Closure(t.id,proto)
        &&& related_heap(m,store_heap(a),store_heap(b),private)
    }),
{
    extend_closure(r,s.id,t.id,child_prototype::child_index(x,s.id),private);
    extend_heap(r,r.insert(Identity::Closure(s.id),Identity::Closure(t.id)),store_heap(s),store_heap(t),
        private,(s.id+1) as usize,(t.id+1) as usize);
    reveal(eval);
    reveal(store_heap);
}

pub(super) open spec fn rename_request(r:Renaming,req:Request) -> Request {
    match req {
        Request::Close(level,active,error)=>Request::Close(level,active,
            if let Some(v)=error {Some(rename(r,v))} else {None}),
        _=>req,
    }
}

spec fn names_request(r:Renaming,req:Request) -> bool {
    match req {Request::Close(_,_,Some(v))=>names(r,v),_=>true}
}

pub(super) proof fn names_no_pack(r:Renaming,v:Value,private:usize)
    requires injective(r), !in_range(r,Identity::Table(private)), names(r,v),
    ensures rename(r,v)!=Value::Table(private),
{
    reveal(rename);
    reveal(in_range);
    reveal(injective);
    if let Value::Table(id)=v { assert(r[Identity::Table(id)] is Table); }
}

pub(super) proof fn renamed_operands(r:Renaming,h:Heap,p:Heap,args:Seq<Value>,private:usize)
    requires related_heap(r,h,p,private), names_values(r,args),
    ensures inaccessible(private,rename_values(r,args),p),
{
    let vs=rename_values(r,args);
    if vs.contains(Value::Table(private)) {
        let i=choose |i:int| 0<=i<vs.len() && vs[i]==Value::Table(private);
        assert(vs[i]==rename(r,args[i]));
        names_no_pack(r,args[i],private);
    }
    public_operands(private,vs,p);
}

// A Lua reply may allocate more public objects, but it cannot change the
// names of old ones or gain a path to the pack. Address text is excluded
// by the caller's observers premise, not equated here.
pub(super) closed spec fn renamed_replies(r:Renaming,req:Request,args:Seq<Value>,h:Heap,p:Heap,private:usize) -> bool {
    &&& related_heap(r,h,p,private) && names_values(r,args) && names_request(r,req)
    &&& match (response(req,args,h),response(rename_request(r,req),rename_values(r,args),p)) {
        (Reply::Raw,Reply::Raw) | (Reply::Call(None),Reply::Call(None)) | (Reply::Coerce(None),Reply::Coerce(None))=>true,
        (Reply::Call(Some((vs,next))),Reply::Call(Some((ws,other))))
        | (Reply::Coerce(Some((vs,next))),Reply::Coerce(Some((ws,other))))=>exists |more:Renaming|
            extends(r,more) && names_values(more,vs) && #[trigger] related_heap(more,next,other,private)
                && ws==rename_values(more,vs) && private_log(private,p.log)==private_log(private,other.log),
        _=>false,
    }
}

pub(super) proof fn paired_answer(r:Renaming,req:Request,args:Seq<Value>,h:Heap,p:Heap,private:usize)
    requires renamed_replies(r,req,args,h,p,private),
    ensures match (ask(req,args,h),ask(rename_request(r,req),rename_values(r,args),p)) {
        (None,None)=>true,
        (Some((vs,next)),Some((ws,other)))=>exists |more:Renaming|
            extends(r,more) && names_values(more,vs) && #[trigger] related_heap(more,next,other,private)
                && ws==rename_values(more,vs) && private_log(private,p.log)==private_log(private,other.log),
        _=>false,
    },
{ reveal(renamed_replies); reveal(ask); }

// The two clocks differ at entry and still differ after ordinary eval.
fn unequal_table_ids(Ghost(x):Ghost<Ctx>,Ghost(g):Ghost<Scope>) {
    let e=Expr::Table(Vec::new());
    proof {
        let private=2usize;
        let r=Map::<Identity,Identity>::empty();
        let s=Store{locals:Seq::empty(),outside:Seq::empty(),log:Seq::empty(),id:2};
        let t=Store{locals:seq![Value::Table(private)],outside:Seq::empty(),
            log:seq![Entry::Metatable{table:private,meta:None}],id:3};
        let empty=Heap{outside:Seq::empty(),log:Seq::empty(),id:3};
        empty_heap_frame(private,3);
        let meta=t.log[0];
        private_write(private,Seq::empty(),empty,meta);
        assert(empty.log.push(meta) =~= t.log);
        assert(rename_heap(r,store_heap(s),t.id)==empty) by {
            reveal(store_heap);
            assert(rename_values(r,s.outside) =~= Seq::<Value>::empty());
            assert(s.log.map_values(|entry:Entry| rename_entry(r,entry)) =~= Seq::<Entry>::empty());
        }
        reveal(store_heap);
        reveal(names_heap);
        reveal(injective);
        reveal(in_range);
        allocate_table_pair(r,private,e,g,g,x,x,s,t);
        assert(eval(e,g,x,s)==Some((Value::Table(2),Store{id:3,..s})));
        assert(eval(e,g,x,t)==Some((Value::Table(3),Store{id:4,..t})));
        assert(rename(r.insert(Identity::Table(2),Identity::Table(3)),Value::Table(2))==Value::Table(3));
    }
}

} // verus!
