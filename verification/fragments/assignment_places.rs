//! Source assignment places, and the correspondence for a conflict copy.
use super::*;
use crate::places::{self, Source};
use super::super::super::strings;

verus! {

// These identify lexical bindings, not their current values. In particular,
// a capture is identified by its name's position in the capture list.
pub(in crate::bindings::interleave::expression) enum BindingName { Local(usize), Capture(usize) }
pub(in crate::bindings::interleave::expression) enum Operand { Named(BindingName), Saved(Value) }
pub(in crate::bindings::interleave::expression) enum TargetPlace { Name(BindingName), Index(Operand, Operand) }

closed spec fn binding_ref(x:Ctx,n:BindingName) -> Ref {
    match n {
        BindingName::Local(i) => Ref::Slot(i as int),
        BindingName::Capture(i) => Ref::Outside(x.l.up@[i as int]-x.l.regs.len()),
    }
}

closed spec fn read_operand(x:Ctx,s:Store,o:Operand) -> Value {
    match o {
        Operand::Named(n) => deref(binding_ref(x,n),s),
        Operand::Saved(v) => v,
    }
}

pub(super) closed spec fn resolve(x:Ctx,s:Store,p:TargetPlace) -> Option<Ref> {
    match p {
        TargetPlace::Name(n) => Some(binding_ref(x,n)),
        TargetPlace::Index(t,k) => field(read_operand(x,s,t),read_operand(x,s,k)),
    }
}

pub(super) proof fn saved_index_resolves(x:Ctx,s:Store,at:Address)
    ensures resolve(x,s,TargetPlace::Index(Operand::Saved(Value::Table(at.table)),Operand::Saved(at.key)))==Some(Ref::Field(at)),
{}

closed spec fn protect_operand(o:Operand,n:BindingName,old:Value) -> Operand {
    if o==Operand::Named(n) { Operand::Saved(old) } else { o }
}

pub(super) closed spec fn protect_place(p:TargetPlace,target:TargetPlace,x:Ctx,s:Store) -> TargetPlace {
    match (p,target) {
        (TargetPlace::Index(t,k),TargetPlace::Name(n)) => {
            let old=read_operand(x,s,Operand::Named(n));
            TargetPlace::Index(protect_operand(t,n,old),protect_operand(k,n,old))
        },
        _ => p,
    }
}

closed spec fn binding_name(name:Seq<char>,g:Scope,x:Ctx) -> Option<BindingName> {
    if let Some(i)=slot(name,g) { Some(BindingName::Local(i)) }
    else if let Some(i)=find(x.cap,name) { Some(BindingName::Capture(i as usize)) }
    else { None }
}

closed spec fn target_operand(e:Expr,g:Scope,x:Ctx,s:Store) -> Option<(Operand,Store)> {
    match eval(e,g,x,s) {
        Some((v,t)) => Some((match operand_slot(e,g) {
            Some(i)=>Operand::Named(BindingName::Local(i)), None=>Operand::Saved(v),
        },t)),
        None => None,
    }
}

closed spec fn short_literal_field(x:Ctx,v:Value) -> bool {
    v is Text && v->Text_1<=MAX_SHORT_STRING && exists |k:int|
        0<=k<256 && k<x.l.constants@.len() && #[trigger] x.l.constants@[k]==v
}

proof fn same_allocated_bytes(l:Layout,a:Seq<u8>,b:Seq<u8>)
    requires text(l,a)==text(l,b), strings::name(&l,a).is_some(),
    ensures a==b,
{
    strings::named_data(&l,a);
    vstd::std_specs::vec::axiom_spec_len(&l.strings);
    assert(strings::name(&l,a).unwrap()<u64::MAX);
    assert(strings::name(&l,b).is_some());
    strings::named_data(&l,b);
}

proof fn short_literal_agrees(g:Gen,x:Ctx,k:int)
    requires sane(g), serves(x,g), 0<=k<g.constants.len(), g.constants[k] is Bytes,
        strings::name(&x.l,g.constants[k]->Bytes_0@).is_some(),
    ensures short_literal_field(x,constant_value(g.constants[k],x.l))==
        (k<=255 && g.constants[k]->Bytes_0@.len()<=MAX_SHORT_STRING),
{
    let literal=g.constants[k]->Bytes_0;
    vstd::std_specs::vec::axiom_spec_len(&literal);
    let bytes=literal@;
    let value=constant_value(g.constants[k],x.l);
    assert(value==text(x.l,bytes) && value is Text && value->Text_1==bytes.len());
    if short_literal_field(x,value) {
        assert(bytes.len()<=MAX_SHORT_STRING);
        let j=choose |j:int| 0<=j<256 && j<x.l.constants@.len() && #[trigger] x.l.constants@[j]==value;
        if k>255 {
            assert(j<g.constants.len() && constant_value(g.constants[j],x.l)==value);
            assert(g.constants[j] is Bytes);
            same_allocated_bytes(x.l,bytes,g.constants[j]->Bytes_0@);
            assert(constant_key(g.constants[j])==constant_key(g.constants[k]));
            assert(false);
        }
    } else if k<=255 && bytes.len()<=MAX_SHORT_STRING {
        assert(x.l.constants@[k]==value);
        assert(short_literal_field(x,value));
    }
}

closed spec fn named_receiver(x:Ctx,s:Store,n:BindingName,key:Operand,literal_field:bool) -> Operand {
    let o=Operand::Named(n);
    match (n,key) {
        (BindingName::Capture(_),Operand::Saved(v)) if !literal_field || !short_literal_field(x,v) =>
            Operand::Saved(read_operand(x,s,o)),
        (BindingName::Capture(_),Operand::Named(_)) => Operand::Saved(read_operand(x,s,o)),
        _ => o,
    }
}

// Evaluating the place does not inspect the target field. A retained
// binding can still get a different receiver or key before its store.
pub(in crate::bindings::interleave::expression) closed spec fn target_place(e:Expr,g:Scope,x:Ctx,s:Store) -> Option<(TargetPlace,Store)> {
    match e {
        Expr::Var(name) if binding_name(name@,g,x).is_some() =>
            Some((TargetPlace::Name(binding_name(name@,g,x).unwrap()),s)),
        Expr::Var(name) => match binding_name("_ENV"@,g,x) {
            Some(n) => {
                let bytes=vstd::utf8::encode_utf8(name@);
                let key=Operand::Saved(text(x.l,bytes));
                if n is Capture && strings::name(&x.l,bytes).is_none() { None }
                else { Some((TargetPlace::Index(named_receiver(x,s,n,key,true),key),s)) }
            },
            None => None,
        },
        Expr::Index(table,key) if !hidden(*table,g) => {
            if let Some(id)=captured_receiver(*table,g,x) {
                let bytes=operand_syntax(*key).bytes;
                if bytes.is_some() && strings::name(&x.l,bytes.unwrap()).is_none() { None }
                else { match target_operand(*key,g,x,s) {
                    Some((k,u))=>Some((TargetPlace::Index(named_receiver(x,u,BindingName::Capture(id as usize),k,
                        bytes.is_some()),k),u)),
                    None=>None,
                } }
            } else if let Some((t,u))=target_operand(*table,g,x,s) {
                match target_operand(*key,g,x,u) {
                    Some((k,w))=>Some((TargetPlace::Index(t,k),w)), None=>None,
                }
            } else {None}
        },
        _ => None,
    }
}

pub(super) closed spec fn target_places(es:Seq<Expr>,g:Scope,x:Ctx,s:Store) -> Option<(Seq<TargetPlace>,Store)>
    decreases es.len(),
{
    if es.len()==0 { Some((Seq::empty(),s)) }
    else if let Some((prior,t))=target_places(es.drop_last(),g,x,s) {
        match target_place(es.last(),g,x,t) {
            Some((p,u)) => Some((prior.map_values(|q:TargetPlace| protect_place(q,p,x,u)).push(p),u)),
            None => None,
        }
    } else {None}
}

pub(super) closed spec fn put_places(x:Ctx,s:Store,ps:Seq<TargetPlace>,vs:Seq<Value>,i:int) -> Option<Store>
    decreases ps.len()-i,
{
    if i>=ps.len() { Some(s) }
    else if let Some(t)=put_places(x,s,ps,vs,i+1) {
        match resolve(x,t,ps[i]) { Some(r)=>put_ref(x,t,r,vs[i]), None=>None }
    } else {None}
}

pub(super) closed spec fn projected_targets(g:Gen,x:Ctx,d:Snapshot,ps:Seq<Place>) -> Seq<TargetPlace> {
    ps.map_values(|p:Place| project_place(x,d.0,g.top,p))
}

closed spec fn list_values(x:Ctx,s:Store,ps:Seq<TargetPlace>,es:Seq<Expr>,g:Scope) -> Option<(Seq<Value>,Store)> {
    if ps.len()==1 && ps[0] is Index && es.len()==1 { evals(es,g,x,s) }
    else { given(es,ps.len() as int,g,x,s) }
}

pub(super) closed spec fn assign(x:Ctx,s:Store,ps:Seq<TargetPlace>,es:Seq<Expr>,g:Scope) -> Option<Store> {
    let count=ps.len() as int;
    match list_values(x,s,ps,es,g) {
        Some((vs,t))=>put_places(x,t,ps,padded(vs,count),0),
        None=>None,
    }
}

pub(super) proof fn assign_one_local(targets:Seq<Expr>,values:Seq<Expr>,g:Scope,x:Ctx,s:Store,i:usize)
    requires targets.len()==1, targets[0] is Var, slot(targets[0]->Var_0@,g)==Some(i),
    ensures live_assignment(targets,values,g)(x,s)==match given(values,1,g,x,s) {
        Some((vs,t))=>Some(put(t,Ref::Slot(i as int),padded(vs,1)[0])), None=>None,
    },
{
    assert(targets.drop_last() =~= Seq::<Expr>::empty());
    assert(targets.last()==targets[0]);
    let p=TargetPlace::Name(BindingName::Local(i));
    let qs=seq![p];
    assert(target_place(targets[0],g,x,s)==Some((p,s)));
    reveal_with_fuel(target_places,2);
    assert(target_places(targets,g,x,s)==Some((qs,s)));
    if let Some((vs,t))=given(values,1,g,x,s) {
        assert(put_places(x,t,qs,padded(vs,1),1)==Some(t));
    }
}

pub(super) proof fn assign_one_index(g:Scope,x:Ctx,s:Store,q:TargetPlace,values:Seq<Expr>)
    requires q is Index, values.len()==1,
    ensures assign(x,s,seq![q],values,g)==match eval(values[0],g,x,s) {
        Some((v,t))=>match resolve(x,t,q) { Some(r)=>put_ref(x,t,r,v), None=>None },
        None=>None,
    },
{
    assert(values.drop_last() =~= Seq::<Expr>::empty() && values.last()==values[0]);
    if let Some((v,t))=eval(values[0],g,x,s) {
        assert(padded(seq![v],1) =~= seq![v]);
        assert(put_places(x,t,seq![q],seq![v],1)==Some(t));
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn index_assignment(targets:Seq<Expr>,values:Seq<Expr>,g:Scope,x:Ctx,s:Store,
    table:Expr,key:Expr,a:Value,k:Value,v:Value,t:Store,u:Store,w:Store)
    requires targets.len()==1, values.len()==1, targets[0] is Index,
        *targets[0]->Index_0==table, *targets[0]->Index_1==key, !hidden(table,g), captured_receiver(table,g,x).is_none(),
        eval(table,g,x,s)==Some((a,t)), eval(key,g,x,t)==Some((k,u)), eval(values[0],g,x,u)==Some((v,w)),
    ensures assignment(targets,values,g)(x,s)==match field(operand_read(table,g,w,a),operand_read(key,g,w,k)) {
        Some(r)=>put_ref(x,w,r,v), None=>None,
    },
{
    let (receiver,_)=target_operand(table,g,x,s).unwrap();
    let (index,_)=target_operand(key,g,x,t).unwrap();
    let p=TargetPlace::Index(receiver,index);
    assert(targets.drop_last() =~= Seq::<Expr>::empty());
    assert(targets.last()==targets[0]);
    assert(target_place(targets[0],g,x,s)==Some((p,u)));
    reveal_with_fuel(target_places,2);
    assert(target_places(targets,g,x,s)==Some((seq![p],u)));
    assign_one_index(g,x,u,p,values);
    operand_syntax_agrees(table,g,x,s,a,t);
    operand_syntax_agrees(key,g,x,t,k,u);
    eval_locals(table,g,x,s);
    eval_locals(key,g,x,t);
    eval_locals(values[0],g,x,u);
    assert(s.locals.len()==t.locals.len()==u.locals.len()==w.locals.len());
    assert(read_operand(x,w,receiver)==operand_read(table,g,w,a));
    assert(read_operand(x,w,index)==operand_read(key,g,w,k));
}

closed spec fn project_operand(x:Ctx,cells:Seq<Value>,locals:int,src:Source) -> Operand {
    match src {
        Source::Reg(i) => if i<locals { Operand::Named(BindingName::Local(i)) } else { Operand::Saved(cells[i as int]) },
        Source::Up(i) => Operand::Named(BindingName::Capture(i)),
        Source::Literal(i) => Operand::Saved(Value::Int(i as i64)),
        Source::Text(i) => Operand::Saved(x.l.constants@[i as int]),
        Source::Absent => Operand::Saved(Value::Nil),
    }
}

pub(in crate::bindings::interleave::expression) closed spec fn project_place(x:Ctx,cells:Seq<Value>,locals:int,p:Place) -> TargetPlace {
    match p {
        Place::Local(i) => TargetPlace::Name(BindingName::Local(i)),
        Place::Upvalue(i) => TargetPlace::Name(BindingName::Capture(i)),
        _ => TargetPlace::Index(project_operand(x,cells,locals,table(p)),project_operand(x,cells,locals,key(p))),
    }
}

pub(in crate::bindings::interleave::expression) open spec fn formed(x:Ctx,p:Place) -> bool {
    settled(p,x.l.regs.len() as int) && match p {
        Place::Upvalue(i)=>i<x.l.up.len(),
        Place::Upfield(i,k)=>i<x.l.up.len() && k<x.l.constants.len(),
        Place::Field(_,k)=>k<x.l.constants.len(),
        Place::Integer(_,i)=>i<=255,
        _=>true,
    }
}

proof fn regular_operands(e:Expr,g:Scope,x:Ctx,s:Store)
    requires e is Index, target_place(e,g,x,s).is_some(), captured_receiver(*e->Index_0,g,x).is_none(),
    ensures !hidden(*e->Index_0,g), eval(*e->Index_0,g,x,s).is_some(),
        eval(*e->Index_1,g,x,eval(*e->Index_0,g,x,s).unwrap().1).is_some(),
{}

proof fn bytes_operand(e:Expr,g:Scope)
    requires e is Bytes,
    ensures operand_syntax(e).bytes==Some(e->Bytes_0@), operand_syntax(e).name.is_none(), operand_slot(e,g).is_none(),
{
    assert(operand_syntax(e)==operand_leaf_syntax(e));
}

pub(in crate::bindings::interleave::expression) proof fn captured_key_exists(e:Expr,g:Scope,x:Ctx,s:Store)
    requires e is Index, target_place(e,g,x,s).is_some(), captured_receiver(*e->Index_0,g,x).is_some(),
    ensures eval(*e->Index_1,g,x,s).is_some(), !hidden(*e->Index_0,g),
{}

pub(in crate::bindings::interleave::expression) proof fn relocated_projection(g:Gen,x:Ctx,e:Expr,id:int,s:Store,d:Snapshot,t:int,k:int,v:Value,u:Store)
    requires e is Index, captured_receiver(*e->Index_0,g.scope,x)==Some(id), 0<=id<x.l.up.len(),
        operand_slot(*e->Index_1,g.scope).is_none(), operand_syntax(*e->Index_1).bytes.is_none(),
        eval(*e->Index_1,g.scope,x,s)==Some((v,u)), !hidden(*e->Index_0,g.scope),
        0<=g.top<=t<x.l.regs.len()<=d.0.len(), g.top<=k<x.l.regs.len(),
        0<=x.l.up@[id]-x.l.regs.len()<u.outside.len(),
        d.0[t]==u.outside[x.l.up@[id]-x.l.regs.len()], d.0[k]==v,
    ensures target_place(e,g.scope,x,s)==Some((project_place(x,d.0,g.top,Place::Index(t as usize,k as usize)),u)),
{
    let r=Operand::Saved(d.0[t]);
    let key=Operand::Saved(v);
    let n=BindingName::Capture(id as usize);
    assert(target_operand(*e->Index_1,g.scope,x,s)==Some((key,u)));
    assert(named_receiver(x,u,n,key,false)==r);
    assert(project_place(x,d.0,g.top,Place::Index(t as usize,k as usize))==TargetPlace::Index(r,key));
}

pub(in crate::bindings::interleave::expression) proof fn constructor_field_ref(
    g:Gen,x:Ctx,d:Snapshot,p:Place,id:usize,k:Value,key:Expr,u:Store)
    requires denotes(x,d.0,p,Ref::Field(Address {table:id,key:k})), x.l.regs.len()<=d.0.len(),
        u.locals.len()==g.top,
        match p {
            Place::Index(t,i)=>g.top<=t && operand_index(key,g.scope)==if i<g.top {i as int} else {-1},
            Place::Integer(t,_) | Place::Field(t,_)=>g.top<=t,
            _=>false,
        },
    ensures formed(x,p), field_target_ref(g,x,d,p,u)==field(Value::Table(id),
        if p is Index {operand_read(key,g.scope,u,k)} else {k}),
{
    match p {
        Place::Index(t,i)=>{
            assert(d.0[t as int]==Value::Table(id) && d.0[i as int]==k);
            assert(project_operand(x,d.0,g.top,Source::Reg(t))==Operand::Saved(Value::Table(id)));
            assert(read_operand(x,u,project_operand(x,d.0,g.top,Source::Reg(i)))==operand_read(key,g.scope,u,k));
        },
        Place::Integer(t,_) | Place::Field(t,_)=>assert(d.0[t as int]==Value::Table(id)),
        _=>{},
    }
}

proof fn projected_value(g:Gen,x:Ctx,d:Snapshot,src:Source)
    requires g.top<=x.l.regs.len()<=d.0.len(),
        src is Reg ==> src->Reg_0<x.l.regs.len(),
        src is Up ==> x.l.regs.len()<=x.l.up@[src->Up_0 as int]<d.0.len(),
    ensures read_operand(x,store(g,x,d),project_operand(x,d.0,g.top,src))==match src {
        Source::Reg(i)=>d.0[i as int], Source::Up(i)=>d.0[x.l.up@[i as int] as int],
        Source::Literal(i)=>Value::Int(i as i64), Source::Text(i)=>x.l.constants@[i as int],
        Source::Absent=>Value::Nil,
    },
{}

pub(super) proof fn project_resolves(g:Gen,x:Ctx,d:Snapshot,p:Place,r:Ref)
    requires formed(x,p), g.top<=x.l.regs.len()<=d.0.len(),
        forall |i:int| 0<=i<x.l.up.len() ==> x.l.regs.len()<=#[trigger] x.l.up@[i]<d.0.len(),
    ensures (resolve(x,store(g,x,d),project_place(x,d.0,g.top,p))==Some(r))==denotes(x,d.0,p,r),
{
    if !(p is Local || p is Upvalue) {
        projected_value(g,x,d,table(p));
        projected_value(g,x,d,key(p));
    }
}

pub(super) proof fn project_kept(x:Ctx,old:Seq<Value>,new:Seq<Value>,p:Place,top:int,limit:int)
    requires settled(p,limit),
        forall |i:int| top<=i<limit ==> #[trigger] new[i]==old[i],
    ensures project_place(x,new,top,p)==project_place(x,old,top,p),
{
    if !(p is Local || p is Upvalue) {
        let t=table(p);
        let k=key(p);
        if t is Reg && top<=t->Reg_0 { assert(new[t->Reg_0 as int]==old[t->Reg_0 as int]); }
        if k is Reg && top<=k->Reg_0 { assert(new[k->Reg_0 as int]==old[k->Reg_0 as int]); }
    }
}

pub(crate) closed spec fn target_locates(a:Gen,b:Gen,e:Expr,p:Place,lo:int) -> bool {
    forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c) ==>
        match target_place(e,a.scope,x,store(b,x,c)) {
            Some((q,t)) => formed(x,p) && exists |d:Snapshot| #[trigger] moved(x,code,c,d,b.code.len() as int,lo)
                && reflects(b,x,d,t) && project_place(x,d.0,b.top,p)==q,
            None => true,
        }
}

pub(in crate::bindings::interleave::expression) proof fn record_placement(a:Gen,b:Gen,e:Expr,p:Place,lo:int)
    requires forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
        && target_place(e,a.scope,x,store(b,x,c)).is_some() ==>
        formed(x,p) && (exists |f:Snapshot| #[trigger] moved(x,code,c,f,b.code.len() as int,lo)
            && reflects(b,x,f,target_place(e,a.scope,x,store(b,x,c)).unwrap().1)
            && project_place(x,f.0,b.top,p)==target_place(e,a.scope,x,store(b,x,c)).unwrap().0),
    ensures target_locates(a,b,e,p,lo),
{}

pub(crate) proof fn local_target(g:Gen,e:Expr,reg:usize,lo:int)
    requires sane(g), e is Var, slot(e->Var_0@,g.scope)==Some(reg),
    ensures target_locates(g,g,e,Place::Local(reg),lo),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(g.code.len() as int,g,x,code,c) implies
        formed(x,Place::Local(reg)) && (exists |d:Snapshot| #[trigger] moved(x,code,c,d,g.code.len() as int,lo)
            && reflects(g,x,d,store(g,x,c)) && project_place(x,d.0,g.top,Place::Local(reg))
                ==target_place(e,g.scope,x,store(g,x,c)).unwrap().0) by { stayed(x,code,c,lo); }
}

pub(crate) proof fn capture_target(a:Gen,b:Gen,e:Expr,id:usize,lo:int)
    requires extended(a,b), e is Var, slot(e->Var_0@,a.scope).is_none(), captures(b,e->Var_0@,id as int),
    ensures target_locates(a,b,e,Place::Upvalue(id),lo),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c) implies
        formed(x,Place::Upvalue(id)) && (exists |d:Snapshot| #[trigger] moved(x,code,c,d,b.code.len() as int,lo)
            && reflects(b,x,d,store(b,x,c)) && project_place(x,d.0,b.top,Place::Upvalue(id))
                ==target_place(e,a.scope,x,store(b,x,c)).unwrap().0) by {
        super::super::served(x,b,e->Var_0@,id as int);
        stayed(x,code,c,lo);
    }
}

#[verifier::spinoff_prover]
pub(in crate::bindings::interleave::expression) proof fn paired_target(a:Gen,read:Gen,b:Gen,e:Expr,key:Expr,t:int,k:int,lo:int,low:int,next:int)
    requires e is Index, grows(a,read), grows(read,b), stands_for(key,*e->Index_1),
        operand_syntax(key)==operand_syntax(*e->Index_1),
        placed(read,b,key,k,low,next),
        operand_index(*e->Index_0,a.scope)==if t<a.top {t} else {-1},
        a.top<=lo, 0<=t<=usize::MAX, 0<=k<=usize::MAX,
        paired(a.code.len() as int,b,meaning(*e->Index_0,a.scope),meaning(key,a.scope),t,k,lo),
        *e->Index_0 is Var && slot((*e->Index_0)->Var_0@,a.scope).is_none() ==> !visible(b.outer,(*e->Index_0)->Var_0@),
    ensures target_locates(a,b,e,Place::Index(t as usize,k as usize),lo),
{
    let start=a.code.len() as int;
    let table=*e->Index_0;
    let p=Place::Index(t as usize,k as usize);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && target_place(e,a.scope,x,store(b,x,c)).is_some() implies
        formed(x,p) && (exists |d:Snapshot| #[trigger] moved(x,code,c,d,b.code.len() as int,lo)
            && reflects(b,x,d,target_place(e,a.scope,x,store(b,x,c)).unwrap().1)
            && project_place(x,d.0,b.top,p)==target_place(e,a.scope,x,store(b,x,c)).unwrap().0) by {
        let s=store(b,x,c);
        if table is Var && slot(table->Var_0@,a.scope).is_none() {
            let name=table->Var_0@;
            assert(forall |i:int| 0<=i<x.cap.len() ==> #[trigger] x.cap[i]@!=name);
            find_none(x.cap,name);
        }
        let (v,u)=eval(table,a.scope,x,s).unwrap();
        let (w,z)=eval(*e->Index_1,a.scope,x,u).unwrap();
        assert(eval(key,a.scope,x,u)==Some((w,z)));
        let d=choose |d:Snapshot| #[trigger] lands(b,x,code,c,(w,z),d,k,lo,false)
            && 0<=t<x.l.regs.len() && d.0[t]==operand_value(z,t,v);
        assert(z.locals.len()==b.top && 0<=k<x.l.regs.len());
        assert(operand_slot(key,a.scope)==operand_slot(*e->Index_1,a.scope));
        assert(project_place(x,d.0,b.top,p)==target_place(e,a.scope,x,s).unwrap().0);
        assert(moved(x,code,c,d,b.code.len() as int,lo) && reflects(b,x,d,z));
    }
}

#[verifier::spinoff_prover]
pub(in crate::bindings::interleave::expression) proof fn pure_capture_paired(a:Gen,b:Gen,e:Expr,key:Expr,id:int,lo:int,k:int)
    requires grows(a,b), e is Index, *e->Index_0 is Var, slot((*e->Index_0)->Var_0@,a.scope).is_none(),
        captures(b,(*e->Index_0)->Var_0@,id), stands_for(key,*e->Index_1), operand_syntax(key)==operand_syntax(*e->Index_1),
        operand_slot(key,a.scope).is_none(), operand_syntax(key).bytes.is_none(), pure_key(key),
        a.top<=lo<=usize::MAX, a.top<=k<=usize::MAX,
        paired(a.code.len() as int,b,meaning(*e->Index_0,a.scope),meaning(key,a.scope),lo,k,lo),
    ensures target_locates(a,b,e,Place::Index(lo as usize,k as usize),lo),
{
    let table=*e->Index_0;
    let p=Place::Index(lo as usize,k as usize);
    let start=a.code.len() as int;
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && target_place(e,a.scope,x,store(b,x,c)).is_some() implies formed(x,p)
        && (exists |d:Snapshot| #[trigger] moved(x,code,c,d,b.code.len() as int,lo)
            && reflects(b,x,d,target_place(e,a.scope,x,store(b,x,c)).unwrap().1)
            && project_place(x,d.0,b.top,p)==target_place(e,a.scope,x,store(b,x,c)).unwrap().0) by {
        let s=store(b,x,c);
        super::super::served(x,b,table->Var_0@,id);
        assert(captured_receiver(table,a.scope,x)==Some(id));
        captured_key_exists(e,a.scope,x,s);
        let at=x.l.up@[id]-x.l.regs.len();
        let (v,u)=eval(*e->Index_1,a.scope,x,s).unwrap();
        assert(eval(key,a.scope,x,s)==Some((v,u)) && u==s);
        assert(0<=at<s.outside.len());
        assert(place_of(table,a.scope,x,s)==Some((Ref::Outside(at),s)));
        assert(eval(table,a.scope,x,s)==Some((s.outside[at],s)));
        let d=choose |d:Snapshot| #[trigger] lands(b,x,code,c,(v,u),d,k,lo,false)
            && 0<=lo<x.l.regs.len() && d.0[lo]==operand_value(u,lo,s.outside[at]);
        relocated_projection(b,x,e,id,s,d,lo,k,v,u);
        assert(formed(x,p) && moved(x,code,c,d,b.code.len() as int,lo));
    }
}

proof fn find_bound(xs:Seq<String>,name:Seq<char>)
    ensures find(xs,name).is_some() ==> 0<=find(xs,name).unwrap()<xs.len(),
    decreases xs.len(),
{
    if xs.len()>0 { find_bound(xs.drop_last(),name); }
}

#[verifier::spinoff_prover]
pub(in crate::bindings::interleave::expression) proof fn integer_target(a:Gen,begin:Gen,b:Gen,e:Expr,key:Expr,reg:int,k:int,lo:int,next:int)
    requires e is Index, extended(a,begin), grows(begin,b), grows(a,b), stands_for(key,*e->Index_1),
        folding::unfolded_number(key)==Some(Value::Int(k as i64)), operand_syntax(key)==operand_syntax(*e->Index_1),
        folds_to(key,Constant::Int(k as i64)), 0<=k<=255, 0<=reg<=usize::MAX, a.top<=lo,
        placed(begin,b,*e->Index_0,reg,lo,next),
    ensures target_locates(a,b,e,Place::Integer(reg as usize,k as usize),lo),
{
    let start=a.code.len() as int;
    let table=*e->Index_0;
    let p=Place::Integer(reg as usize,k as usize);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && target_place(e,a.scope,x,store(b,x,c)).is_some() implies
        formed(x,p) && (exists |d:Snapshot| #[trigger] moved(x,code,c,d,b.code.len() as int,lo)
            && reflects(b,x,d,target_place(e,a.scope,x,store(b,x,c)).unwrap().1)
            && project_place(x,d.0,b.top,p)==target_place(e,a.scope,x,store(b,x,c)).unwrap().0) by {
        let s=store(b,x,c);
        if let Some(id)=captured_receiver(table,a.scope,x) {
            assert(table is Var && slot(table->Var_0@,a.scope).is_none());
            find_bound(x.cap,table->Var_0@);
            assert(0<=id<x.l.up.len());
            let at=x.l.up@[id]-x.l.regs.len();
            assert(0<=at<s.outside.len());
            assert(place_of(table,a.scope,x,s)==Some((Ref::Outside(at),s)));
            assert(eval(table,a.scope,x,s)==Some((s.outside[at],s)));
            local_operand(table,a.scope);
        }
        let (v,t)=eval(table,a.scope,x,s).unwrap();
        assert(eval(*e->Index_1,a.scope,x,t).is_some());
        assert(eval(key,a.scope,x,t)==Some((Value::Int(k as i64),t)));
        folding::numeral_operand(key,a.scope);
        let bound=if next==lo {255} else {lo};
        let d=run(start,b,meaning(table,a.scope),reg,bound,false,x,code,c);
        assert(reg<x.l.regs.len() && d.0[reg]==v);
        assert(operand_slot(key,a.scope)==operand_slot(*e->Index_1,a.scope));
        assert(project_operand(x,d.0,b.top,Source::Literal(k as usize))==Operand::Saved(Value::Int(k as i64)));
        assert(project_place(x,d.0,b.top,p)==target_place(e,a.scope,x,s).unwrap().0);
        moved_down(x,code,c,d,b.code.len() as int,bound,lo);
    }
}

#[verifier::spinoff_prover]
proof fn string_register_projection(g:Gen,x:Ctx,e:Expr,p:Place,reg:usize,k:int,low:int,s:Store,t:Store,v:Value,kv:Value,f:Snapshot)
    requires e is Index, !hidden(*e->Index_0,g.scope), captured_receiver(*e->Index_0,g.scope,x).is_none(),
        eval(*e->Index_0,g.scope,x,s)==Some((v,t)), eval(*e->Index_1,g.scope,x,t)==Some((kv,t)),
        operand_slot(*e->Index_1,g.scope).is_none(),
        operand_index(*e->Index_0,g.scope)==if reg<g.top {reg as int} else {-1},
        g.top<=low<=usize::MAX, 0<=k<=usize::MAX, p==Place::Field(reg,k as usize) || p==Place::Index(reg,low as usize),
        place_pair(x,f.0,p)==Some((v,kv)),
    ensures formed(x,p), target_place(e,g.scope,x,s)==Some((project_place(x,f.0,g.top,p),t)),
{
    assert(project_operand(x,f.0,g.top,Source::Reg(reg))==target_operand(*e->Index_0,g.scope,x,s).unwrap().0);
    assert(project_operand(x,f.0,g.top,places::key(p))==Operand::Saved(kv));
}

#[verifier::spinoff_prover]
proof fn reached_register_field(a:Gen,read:Gen,pool:Gen,b:Gen,table:Expr,reg:usize,k:int,p:Place,lo:int,low:int,bound:int,
                                 x:Ctx,code:Seq<u32>,c:Snapshot,v:Value,t:Store) -> (f:Snapshot)
    requires grows(a,read), extended(read,pool), grows(pool,b), grows(read,b), grows(a,b),
        a.top<=lo<=low, lo<=bound || bound==255, reg<low,
        yields(a.code.len() as int,read,meaning(table,a.scope),reg as int,bound,false),
        starts(a.code.len() as int,b,x,code,c), eval(table,a.scope,x,store(b,x,c))==Some((v,t)),
        field_place(pool,b,TableSource::Register(reg),k,p,low),
    ensures moved(x,code,c,f,b.code.len() as int,lo), reflects(b,x,f,t),
        place_pair(x,f.0,p)==Some((v,constant_value(pool.constants[k],x.l))),
{
    let start=a.code.len() as int;
    earlier(start,read,b,x,code,c);
    let d=run(start,read,meaning(table,a.scope),reg as int,bound,false,x,code,c);
    resume(start,read,b,x,code,c,(v,t),d,reg as int,bound);
    assert(starts(pool.code.len() as int,b,x,code,d));
    assert(source_ok(TableSource::Register(reg),x,low));
    let kv=constant_value(pool.constants[k],x.l);
    let f=choose |f:Snapshot| #[trigger] moved(x,code,d,f,b.code.len() as int,low)
        && place_pair(x,f.0,p)==Some((v,kv)) && store(b,x,f)==t;
    moved_down(x,code,c,d,read.code.len() as int,bound,lo);
    moved_on(x,code,c,d,f,read.code.len() as int,b.code.len() as int,lo,low,lo);
    assert(reflects(b,x,f,t));
    f
}

#[verifier::spinoff_prover]
pub(in crate::bindings::interleave::expression) proof fn string_register_target(
    a:Gen,begin:Gen,read:Gen,pool:Gen,b:Gen,e:Expr,key:Expr,reg:usize,k:int,p:Place,lo:int,low:int)
    requires extended(a,begin), grows(begin,read), extended(read,pool), grows(pool,b), grows(a,b),
        e is Index, key is Bytes, stands_for(key,*e->Index_1), operand_syntax(key)==operand_syntax(*e->Index_1),
        0<=k<pool.constants.len(), same_constant(pool.constants[k],Constant::Bytes(key->Bytes_0)),
        placed(begin,read,*e->Index_0,reg as int,lo,low), a.top<=lo, low<=usize::MAX, k<=usize::MAX,
        p==Place::Field(reg,k as usize) || p==Place::Index(reg,low as usize),
        field_place(pool,b,TableSource::Register(reg),k,p,low),
        *e->Index_0 is Var && slot((*e->Index_0)->Var_0@,a.scope).is_none() ==> !visible(b.outer,(*e->Index_0)->Var_0@),
    ensures target_locates(a,b,e,p,lo),
{
    let start=a.code.len() as int;
    let table=*e->Index_0;
    grown(a,begin,read);
    grown(a,read,pool);
    grown(a,pool,b);
    grown(read,pool,b);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && target_place(e,a.scope,x,store(b,x,c)).is_some() implies
        formed(x,p) && (exists |f:Snapshot| #[trigger] moved(x,code,c,f,b.code.len() as int,lo)
            && reflects(b,x,f,target_place(e,a.scope,x,store(b,x,c)).unwrap().1)
            && project_place(x,f.0,b.top,p)==target_place(e,a.scope,x,store(b,x,c)).unwrap().0) by {
        let s=store(b,x,c);
        if table is Var && slot(table->Var_0@,a.scope).is_none() {
            let name=table->Var_0@;
            assert(forall |i:int| 0<=i<x.cap.len() ==> #[trigger] x.cap[i]@!=name);
            find_none(x.cap,name);
        }
        assert(captured_receiver(table,a.scope,x).is_none());
        regular_operands(e,a.scope,x,s);
        bytes_operand(key,a.scope);
        let (v,t)=eval(table,a.scope,x,s).unwrap();
        let kv=constant_value(pool.constants[k],x.l);
        assert(eval(key,a.scope,x,t)==Some((kv,t)));
        let bound=if low==lo {255} else {lo};
        let f=reached_register_field(a,read,pool,b,table,reg,k,p,lo,low,bound,x,code,c,v,t);
        assert(operand_index(table,a.scope)==if low==lo {reg as int} else {-1});
        assert(operand_syntax(*e->Index_1).name.is_none());
        assert(operand_slot(*e->Index_1,a.scope).is_none());
        assert(eval(*e->Index_1,a.scope,x,t)==Some((kv,t)));
        string_register_projection(b,x,e,p,reg,k,low,s,t,v,kv,f);
    }
}

#[verifier::spinoff_prover]
pub(in crate::bindings::interleave::expression) proof fn string_capture_target(
    a:Gen,pool:Gen,b:Gen,e:Expr,key:Expr,id:usize,k:int,p:Place,lo:int)
    requires extended(a,pool), grows(pool,b), grows(a,b), e is Index, *e->Index_0 is Var,
        slot((*e->Index_0)->Var_0@,a.scope).is_none(), captures(b,(*e->Index_0)->Var_0@,id as int),
        key is Bytes, stands_for(key,*e->Index_1), operand_syntax(key)==operand_syntax(*e->Index_1),
        0<=k<pool.constants.len(), k<=usize::MAX, 0<=lo<=usize::MAX, a.top<=lo,
        k>255 || key->Bytes_0@.len()>MAX_SHORT_STRING ==> lo<usize::MAX,
        same_constant(pool.constants[k],Constant::Bytes(key->Bytes_0)),
        p==if k<=255 && key->Bytes_0@.len()<=MAX_SHORT_STRING {Place::Upfield(id,k as usize)}
            else {Place::Index(lo as usize,(lo+1) as usize)},
        field_place(pool,b,TableSource::Upvalue(id),k,p,lo),
    ensures target_locates(a,b,e,p,lo),
{
    let table=*e->Index_0;
    let start=a.code.len() as int;
    let bytes=key->Bytes_0@;
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && target_place(e,a.scope,x,store(b,x,c)).is_some() implies
        formed(x,p) && (exists |f:Snapshot| #[trigger] moved(x,code,c,f,b.code.len() as int,lo)
            && reflects(b,x,f,target_place(e,a.scope,x,store(b,x,c)).unwrap().1)
            && project_place(x,f.0,b.top,p)==target_place(e,a.scope,x,store(b,x,c)).unwrap().0) by {
        super::super::served(x,b,table->Var_0@,id as int);
        assert(captured_receiver(table,a.scope,x)==Some(id as int));
        let s=store(b,x,c);
        captured_key_exists(e,a.scope,x,s);
        assert(eval(*e->Index_1,a.scope,x,s)==eval(key,a.scope,x,s));
        bytes_operand(key,a.scope);
        assert(operand_syntax(*e->Index_1).bytes==Some(bytes));
        assert(operand_slot(*e->Index_1,a.scope).is_none());
        let kv=text(x.l,bytes);
        assert(strings::name(&x.l,bytes).is_some());
        assert(pool.constants[k] is Bytes && pool.constants[k]->Bytes_0@==bytes);
        let at=x.l.up@[id as int]-x.l.regs.len();
        let v=s.outside[at];
        assert(source_value(TableSource::Upvalue(id),x,c.0)==v);
        assert(starts(pool.code.len() as int,b,x,code,c));
        earlier(start,pool,b,x,code,c);
        short_literal_agrees(pool,x,k);
        let f=choose |f:Snapshot| #[trigger] moved(x,code,c,f,b.code.len() as int,lo)
            && place_pair(x,f.0,p)==Some((v,kv)) && store(b,x,f)==s;
        assert(formed(x,p) && reflects(b,x,f,s));
        let operand=Operand::Saved(kv);
        assert(project_operand(x,f.0,b.top,places::key(p))==operand);
        if p is Index {
            assert(places::table(p)==Source::Reg(lo as usize) && f.0[lo]==v);
        } else {
            assert(places::table(p)==Source::Up(id));
        }
        assert(project_operand(x,f.0,b.top,places::table(p))==named_receiver(x,s,BindingName::Capture(id),operand,true));
        assert(project_place(x,f.0,b.top,p)==target_place(e,a.scope,x,s).unwrap().0);
    }
}

#[verifier::spinoff_prover]
pub(in crate::bindings::interleave::expression) proof fn capture_last_target(
    a:Gen,mid:Gen,read:Gen,ready:Gen,b:Gen,e:Expr,key:Expr,id:int,t:int,k:int,lo:int,klo:int,next:int)
    requires extended(a,mid), grows(mid,read), extended(read,ready), grows(a,b), e is Index,
        *e->Index_0 is Var, slot((*e->Index_0)->Var_0@,a.scope).is_none(), captures(b,(*e->Index_0)->Var_0@,id),
        stands_for(key,*e->Index_1), operand_syntax(key)==operand_syntax(*e->Index_1), operand_syntax(key).bytes.is_none(),
        placed(mid,read,key,k,klo,next), emitted(ready,b,9,t,id,0,false), a.top<=lo<=klo<=255,
        lo<=t<b.stack, t!=k, 0<=k<=usize::MAX,
    ensures target_locates(a,b,e,Place::Index(t as usize,k as usize),lo),
{
    grown(read,ready,b);
    grown(mid,read,b);
    let start=a.code.len() as int;
    let table=*e->Index_0;
    let p=Place::Index(t as usize,k as usize);
    let bound=if next==klo {255} else {klo};
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && target_place(e,a.scope,x,store(b,x,c)).is_some() implies
        formed(x,p) && (exists |f:Snapshot| #[trigger] moved(x,code,c,f,b.code.len() as int,lo)
            && reflects(b,x,f,target_place(e,a.scope,x,store(b,x,c)).unwrap().1)
            && project_place(x,f.0,b.top,p)==target_place(e,a.scope,x,store(b,x,c)).unwrap().0) by {
        let s=store(b,x,c);
        super::super::served(x,b,table->Var_0@,id);
        let (v,u)=eval(*e->Index_1,a.scope,x,s).unwrap();
        assert(eval(key,a.scope,x,s)==Some((v,u)));
        earlier(start,read,b,x,code,c);
        let d=run(start,read,meaning(key,a.scope),k,bound,false,x,code,c);
        assert(code[d.3]==b.code[d.3]);
        upvalue_step(b,x,code,d,t,id);
        let at=x.l.up@[id]-x.l.regs.len();
        let receiver=d.0[x.l.up@[id] as int];
        assert(receiver==u.outside[at]);
        let f:Snapshot=(d.0.update(t,receiver),d.1,d.2,b.code.len() as int);
        join(x.l,code,c,d,f);
        assert(f.0.take(b.top) =~= d.0.take(b.top));
        assert(f.0.skip(x.l.regs.len() as int) =~= d.0.skip(x.l.regs.len() as int));
        assert(formed(x,p) && reflects(b,x,f,u));
        assert(operand_slot(key,a.scope)==operand_slot(*e->Index_1,a.scope));
        assert(project_place(x,f.0,b.top,p)==target_place(e,a.scope,x,s).unwrap().0);
        assert(moved(x,code,c,f,b.code.len() as int,lo));
    }
}

#[verifier::spinoff_prover]
pub(in crate::bindings::interleave::expression) proof fn global_target(a:Gen,b:Gen,e:Expr,p:Place,k:usize,lo:int,hi:int)
    requires sane(a), grows(a,b), e is Var, slot(e->Var_0@,a.scope).is_none(), !visible(b.outer,e->Var_0@),
        named_access(a.code.len() as int,b,e->Var_0@,p,lo), global_place_layout(a,b,e->Var_0@,p,k,lo,hi),
        k<b.constants.len(), constant_key(b.constants[k as int])==Key::Bytes(vstd::utf8::encode_utf8(e->Var_0@)),
        a.top<=lo<=hi<=usize::MAX,
    ensures target_locates(a,b,e,p,lo),
{
    reveal(selected_field);
    let name=e->Var_0@;
    let bytes=vstd::utf8::encode_utf8(name);
    let start=a.code.len() as int;
    let compact=bytes.len()<=MAX_SHORT_STRING && k<=255;
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && target_place(e,a.scope,x,store(b,x,c)).is_some() implies
        formed(x,p) && (exists |f:Snapshot| #[trigger] moved(x,code,c,f,b.code.len() as int,lo)
            && reflects(b,x,f,target_place(e,a.scope,x,store(b,x,c)).unwrap().1)
            && project_place(x,f.0,b.top,p)==target_place(e,a.scope,x,store(b,x,c)).unwrap().0) by {
        let s=store(b,x,c);
        assert(forall |i:int| 0<=i<x.cap.len() ==> #[trigger] x.cap[i]@!=name);
        find_none(x.cap,name);
        let kv=text(x.l,bytes);
        let n=binding_name("_ENV"@,a.scope,x).unwrap();
        let env=binding_ref(x,n);
        if let Some(reg)=slot("_ENV"@,a.scope) {
            slot_below(a,"_ENV"@);
            assert(n==BindingName::Local(reg));
            assert(selected_field(TableSource::Register(reg),k,compact,lo,hi,p));
        } else {
            let id=choose |i:usize| #[trigger] captures(b,"_ENV"@,i as int)
                && selected_field(TableSource::Upvalue(i),k,compact,lo,hi,p);
            super::super::served(x,b,"_ENV"@,id as int);
            assert(n==BindingName::Capture(id));
            assert(strings::name(&x.l,bytes).is_some());
            short_literal_agrees(b,x,k as int);
            assert(short_literal_field(x,kv)==compact);
        }
        assert(binding("_ENV"@,b.scope.locals,x,s)==Some(env));
        let f=choose |f:Snapshot| #[trigger] moved(x,code,c,f,b.code.len() as int,lo)
            && place_pair(x,f.0,p)==Some((deref(env,s),kv)) && store(b,x,f)==s;
        assert(formed(x,p) && reflects(b,x,f,s));
        let key=Operand::Saved(kv);
        if let Place::Index(_,j)=p {
            assert(b.top<=j && f.0[j as int]==kv);
        } else {
            assert(places::key(p)==Source::Text(k) && x.l.constants@[k as int]==kv);
        }
        assert(project_operand(x,f.0,b.top,places::key(p))==key);
        match n {
            BindingName::Local(i)=>assert(table(p)==Source::Reg(i)),
            BindingName::Capture(i)=>if compact { assert(table(p)==Source::Up(i)); }
                else {
                    assert(lo<x.l.regs.len() && table(p)==Source::Reg(lo as usize));
                    assert(f.0[lo]==deref(env,s));
                },
        }
        assert(project_operand(x,f.0,b.top,table(p))==named_receiver(x,s,n,key,true));
        assert(project_place(x,f.0,b.top,p)==target_place(e,a.scope,x,s).unwrap().0);
    }
}

// Both projections update one cell, even if several captures name it.
proof fn capture_write_agrees(g:Gen,x:Ctx,d:Snapshot,i:int,v:Value,pc:int)
    requires reflects(g,x,d,store(g,x,d)), 0<=i<store(g,x,d).outside.len(),
    ensures ({
        let s=store(g,x,d);
        let t=put(s,Ref::Outside(i),v);
        let e=written(x,d,Ref::Outside(i),v,pc);
        &&& reflects(g,x,e,t) && e.0.len()==d.0.len()
        &&& forall |j:int| 0<=j<x.l.up.len() && x.l.regs.len()<=x.l.up@[j]<d.0.len() ==> {
            let at=x.l.up@[j] as int;
            let observed=if at==x.l.regs.len()+i {v} else {d.0[at]};
            &&& #[trigger] e.0[x.l.up@[j] as int]==observed
            &&& deref(binding_ref(x,BindingName::Capture(j as usize)),t)==observed
        }
    }),
{
    let s=store(g,x,d);
    let t=put(s,Ref::Outside(i),v);
    let e=written(x,d,Ref::Outside(i),v,pc);
    let n=x.l.regs.len() as int;
    assert(e.0.take(g.top) =~= s.locals);
    assert(e.0.skip(n) =~= s.outside.update(i,v));
    assert(reflects(g,x,e,t));
    assert forall |j:int| 0<=j<x.l.up.len() && n<=x.l.up@[j]<d.0.len() implies {
        let at=x.l.up@[j] as int;
        let observed=if at==n+i {v} else {d.0[at]};
        &&& #[trigger] e.0[x.l.up@[j] as int]==observed
        &&& deref(binding_ref(x,BindingName::Capture(j as usize)),t)==observed
    } by {
        let at=x.l.up@[j] as int;
        assert(e.0.skip(n)[at-n]==e.0[at]);
    }
}

#[verifier::spinoff_prover]
proof fn written_agrees(g:Gen,x:Ctx,d:Snapshot,r:Ref,v:Value,pc:int,t:Store)
    requires reflects(g,x,d,store(g,x,d)), put_ref(x,store(g,x,d),r,v)==Some(t),
        r is Slot ==> 0<=r->Slot_0<g.top,
        r is Outside ==> 0<=r->Outside_0<store(g,x,d).outside.len(),
    ensures ({
        let e=written(x,d,r,v,pc);
        &&& reflects(g,x,e,t) && e.0.len()==d.0.len()
        &&& forall |i:int| g.top<=i<x.l.regs.len() ==> #[trigger] e.0[i]==d.0[i]
    }),
{
    let s=store(g,x,d);
    let e=written(x,d,r,v,pc);
    let n=x.l.regs.len() as int;
    match r {
        Ref::Slot(i)=>{
            assert(e.0.take(g.top) =~= s.locals.update(i,v));
            assert(e.0.skip(n) =~= s.outside);
        },
        Ref::Outside(i)=>capture_write_agrees(g,x,d,i,v,pc),
        Ref::Field(_) | Ref::Index(..)=>{
            let h=write_index(x.l,r,v,store_heap(s)).unwrap();
            write_keeps_registrations(x.l,r,v,store_heap(s),h);
            reply_projection(x.l,d,s,h);
            let regs=reply_regs(x.l,d,h);
            assert(h.open.dom()==store_heap(s).open.dom());
            use super::super::super::super::capture;
            capture::published(capture::open_slots(s.log),s.locals);
            capture::refresh_length(d.0.take(n),h.open);
            assert(e.0.take(g.top) =~= t.locals);
            assert(e.0.skip(n) =~= t.outside);
            assert forall |i:int| g.top<=i<n implies #[trigger] e.0[i]==d.0[i] by {
                capture::refreshed(d.0.take(n),h.open,i);
                assert(regs[i]==d.0[i]);
            }
        },
    }
}

// Resolve from the state left by the stores to its right. The value list
// itself is saved, including a reused last value at the head of this run.
pub(crate) closed spec fn live_written(g:Gen,x:Ctx,d:Snapshot,ps:Seq<Place>,vs:Seq<Value>,i:int,pc:int) -> Option<Snapshot>
    decreases ps.len()-i,
{
    if i>=ps.len() { Some((d.0,d.1,d.2,pc)) }
    else if let Some(e)=live_written(g,x,d,ps,vs,i+1,pc) {
        let s=store(g,x,e);
        match resolve(x,s,project_place(x,e.0,g.top,ps[i])) {
            Some(r) if put_ref(x,s,r,vs[i]).is_some()=>Some(written(x,e,r,vs[i],pc)),
            _=>None,
        }
    } else { None }
}

#[verifier::spinoff_prover]
pub(super) proof fn live_written_agrees(g:Gen,x:Ctx,d:Snapshot,ps:Seq<Place>,vs:Seq<Value>,i:int,pc:int)
    requires reflects(g,x,d,store(g,x,d)), 0<=i<=ps.len()==vs.len(),
        forall |j:int| 0<=j<ps.len() ==> formed(x,#[trigger] ps[j]) && homed(ps[j],g.top),
        forall |j:int| 0<=j<x.l.up.len() ==> x.l.regs.len()<=#[trigger] x.l.up@[j]<d.0.len(),
    ensures ({
        let targets=ps.map_values(|p:Place| project_place(x,d.0,g.top,p));
        let r=put_places(x,store(g,x,d),targets,vs,i);
        let out=live_written(g,x,d,ps,vs,i,pc);
        &&& out.is_some()==r.is_some()
        &&& out.is_some() ==> ({
            let e=out.unwrap();
            &&& reflects(g,x,e,r.unwrap()) && e.0.len()==d.0.len()
            &&& forall |j:int| g.top<=j<x.l.regs.len() ==> #[trigger] e.0[j]==d.0[j]
        })
    }),
    decreases ps.len()-i,
{
    if i<ps.len() {
        live_written_agrees(g,x,d,ps,vs,i+1,pc);
        if let Some(e)=live_written(g,x,d,ps,vs,i+1,pc) {
            let targets=ps.map_values(|p:Place| project_place(x,d.0,g.top,p));
            project_kept(x,d.0,e.0,ps[i],g.top,x.l.regs.len() as int);
            assert(targets[i]==project_place(x,e.0,g.top,ps[i]));
            let s=store(g,x,e);
            if let Some(r)=resolve(x,s,targets[i]) {
                project_resolves(g,x,e,ps[i],r);
                if let Some(t)=put_ref(x,s,r,vs[i]) {
                    written_agrees(g,x,e,r,vs[i],pc,t);
                    let f=written(x,e,r,vs[i],pc);
                    assert forall |j:int| g.top<=j<x.l.regs.len() implies #[trigger] f.0[j]==d.0[j] by {
                        assert(f.0[j]==e.0[j]);
                    }
                }
            }
        }
    }
}

proof fn live_written_pc(g:Gen,x:Ctx,d:Snapshot,ps:Seq<Place>,vs:Seq<Value>,i:int,pc:int,next:int)
    ensures live_written(g,x,d,ps,vs,i,next)==match live_written(g,x,d,ps,vs,i,pc) {
        Some(e)=>Some((e.0,e.1,e.2,next)), None=>None,
    },
    decreases ps.len()-i,
{
    if i<ps.len() { live_written_pc(g,x,d,ps,vs,i+1,pc,next); }
}

pub(crate) closed spec fn live_stores(a:Gen,b:Gen,ps:Seq<Place>,srcs:Seq<int>,i:int) -> bool {
    forall |x:Ctx,code:Seq<u32>,d:Snapshot,vs:Seq<Value>| #[trigger] starts(a.code.len() as int,b,x,code,d)
        && 0<=i<=ps.len()==vs.len()==srcs.len()
        && (forall |j:int| 0<=j<ps.len() ==> formed(x,#[trigger] ps[j]) && homed(ps[j],a.top))
        && (forall |j:int| 0<=j<ps.len() ==> 0<=#[trigger] srcs[j]<x.l.regs.len() && d.0[srcs[j]]==vs[j])
        && #[trigger] live_written(a,x,d,ps,vs,i,b.code.len() as int).is_some()
        ==> reaches(x.l,code,d,live_written(a,x,d,ps,vs,i,b.code.len() as int).unwrap())
}

pub(super) proof fn live_no_stores(a:Gen,ps:Seq<Place>,srcs:Seq<int>)
    ensures live_stores(a,a,ps,srcs,ps.len() as int),
{
    assert forall |x:Ctx,code:Seq<u32>,d:Snapshot,vs:Seq<Value>| #[trigger] starts(a.code.len() as int,a,x,code,d)
        && #[trigger] live_written(a,x,d,ps,vs,ps.len() as int,a.code.len() as int).is_some()
        implies reaches(x.l,code,d,live_written(a,x,d,ps,vs,ps.len() as int,a.code.len() as int).unwrap()) by {
        stay(x.l,code,d);
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn live_next_store(a:Gen,mid:Gen,b:Gen,ps:Seq<Place>,srcs:Seq<int>,i:int)
    requires grows(a,mid), stored(mid,b,ps[i],srcs[i]), live_stores(a,mid,ps,srcs,i+1),
        0<=i<ps.len()==srcs.len(), 0<=srcs[i]<=usize::MAX,
        forall |j:int| 0<=j<srcs.len()-1 ==> a.top<=#[trigger] srcs[j],
    ensures live_stores(a,b,ps,srcs,i),
{
    grown(a,mid,b);
    let start=a.code.len() as int;
    let pc=b.code.len() as int;
    assert forall |x:Ctx,code:Seq<u32>,d:Snapshot,vs:Seq<Value>| #[trigger] starts(start,b,x,code,d)
        && 0<=i<ps.len()==vs.len()==srcs.len()
        && (forall |j:int| 0<=j<ps.len() ==> formed(x,#[trigger] ps[j]) && homed(ps[j],a.top))
        && (forall |j:int| 0<=j<ps.len() ==> 0<=#[trigger] srcs[j]<x.l.regs.len() && d.0[srcs[j]]==vs[j])
        && #[trigger] live_written(a,x,d,ps,vs,i,pc).is_some()
        implies reaches(x.l,code,d,live_written(a,x,d,ps,vs,i,pc).unwrap()) by {
        earlier(start,mid,b,x,code,d);
        assert(starts(start,mid,x,code,d));
        let e=live_written(a,x,d,ps,vs,i+1,mid.code.len() as int).unwrap();
        live_written_pc(a,x,d,ps,vs,i+1,pc,mid.code.len() as int);
        assert(live_written(a,x,d,ps,vs,i+1,mid.code.len() as int).is_some());
        assert(reaches(x.l,code,d,e));
        live_written_agrees(a,x,d,ps,vs,i+1,mid.code.len() as int);
        let s=store(a,x,e);
        let r=resolve(x,s,project_place(x,e.0,a.top,ps[i])).unwrap();
        project_resolves(a,x,e,ps[i],r);
        assert(put_ref(x,s,r,vs[i]).is_some());
        let v=vs[i];
        if i+1==ps.len() { assert(e.0==d.0); }
        assert(e.0[srcs[i]]==v);
        let f=written(x,e,r,v,pc);
        assert(f==live_written(a,x,d,ps,vs,i,pc).unwrap());
        if ps[i]==Place::Local(srcs[i] as usize) { assert(e.0.update(srcs[i],v) =~= e.0); }
        else {
            assert(code[e.3]==b.code[e.3]);
            reflected_heap(a,x,e,s);
            store_step(b,x,code,e,ps[i],r,srcs[i],false);
            join(x.l,code,d,e,f);
        }
    }
}

pub(crate) closed spec fn fills_live(a:Gen,b:Gen,ps:Seq<Place>,values:Seq<Expr>) -> bool {
    forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c)
        && (forall |j:int| 0<=j<ps.len() ==> formed(x,#[trigger] ps[j])) ==>
        match assign(x,store(b,x,c),projected_targets(a,x,c,ps),values,a.scope) {
            Some(t)=>exists |d:Snapshot| #[trigger] ended(b,x,code,c,d,t), None=>true,
        }
}

#[verifier::spinoff_prover]
pub(super) proof fn one_field_live(a:Gen,b:Gen,ps:Seq<Place>,values:Seq<Expr>,lo:int)
    requires ps.len()==1, values.len()==1, grows(a,b), a.top<=lo, field_stored(a,b,ps[0],values[0],lo),
        !(ps[0] is Local || ps[0] is Upvalue),
    ensures fills_live(a,b,ps,values),
{
    let p=ps[0];
    let start=a.code.len() as int;
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && (forall |j:int| 0<=j<ps.len() ==> formed(x,#[trigger] ps[j]))
        && #[trigger] assign(x,store(b,x,c),projected_targets(a,x,c,ps),values,a.scope).is_some()
        implies exists |d:Snapshot| #[trigger] ended(b,x,code,c,d,
            assign(x,store(b,x,c),projected_targets(a,x,c,ps),values,a.scope).unwrap()) by {
        let s=store(b,x,c);
        let q=project_place(x,c.0,a.top,p);
        assert(q is Index && projected_targets(a,x,c,ps) =~= seq![q]);
        assign_one_index(a.scope,x,s,q,values);
        let e=values[0];
        let (v,u)=eval(e,a.scope,x,s).unwrap();
        if table_lowering::table_expr(e) { table_lowering::started_fresh(start,b,x,code,c); }
        let r=resolve(x,u,q).unwrap();
        assert(is_index(r) && formed(x,p) && field_target_ref(b,x,c,p,u)==Some(r));
        assert(eval(e,table_lowering::at_slot(e,a.scope,lo),x,s)==Some((v,u)));
        let d=run_field_store(a,b,x,code,c,p,r,e,lo,v,u);
        assert(ended(b,x,code,c,d,put_ref(x,u,r,v).unwrap()));
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn stored_live_all(a:Gen,ready:Gen,b:Gen,ps:Seq<Place>,values:Seq<Expr>,srcs:Seq<int>,next:int)
    requires grows(a,ready), grows(ready,b), valued(a,ready,values,srcs,next), live_stores(ready,b,ps,srcs,0),
        a.top<=next, apart(ps,a.top), srcs.len()==ps.len(),
        ps.len()==1 && values.len()==1 && tail_open(values) ==> ps[0] is Local || ps[0] is Upvalue,
        forall |j:int| 0<=j<ps.len() ==> settled(#[trigger] ps[j],next),
    ensures fills_live(a,b,ps,values),
{
    grown(a,ready,b);
    let start=a.code.len() as int;
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && (forall |j:int| 0<=j<ps.len() ==> formed(x,#[trigger] ps[j]))
        && #[trigger] assign(x,store(b,x,c),projected_targets(a,x,c,ps),values,a.scope).is_some()
        implies exists |e:Snapshot| #[trigger] ended(b,x,code,c,e,
            assign(x,store(b,x,c),projected_targets(a,x,c,ps),values,a.scope).unwrap()) by {
        let s=store(b,x,c);
        let targets=projected_targets(a,x,c,ps);
        let count=ps.len() as int;
        assert(list_values(x,s,targets,values,a.scope)==given(values,count,a.scope,x,s)) by {
            if count==1 && values.len()==1 && targets[0] is Index {
                assert(!(ps[0] is Local || ps[0] is Upvalue) && !tail_open(values));
                assert(values.drop_last() =~= Seq::<Expr>::empty());
            }
        };
        let (out,u)=given(values,count,a.scope,x,s).unwrap();
        let vs=padded(out,count);
        earlier(start,ready,b,x,code,c);
        let d=choose |d:Snapshot| #[trigger] carries(x,code,c,d,vs,srcs,next,ready.code.len() as int)
            && reflects(ready,x,d,u);
        carried_on(start,ready,b,x,code,c,d,u,next);
        assert forall |j:int| 0<=j<ps.len() implies
            #[trigger] project_place(x,d.0,ready.top,ps[j])==project_place(x,c.0,a.top,ps[j]) by {
            let limit=if next<x.l.regs.len() {next} else {x.l.regs.len() as int};
            assert(settled(ps[j],limit));
            assert forall |i:int| a.top<=i<limit implies #[trigger] d.0[i]==c.0[i] by {
                assert(!super::super::super::super::capture::open_slots(d.1).contains(i));
            }
            project_kept(x,c.0,d.0,ps[j],a.top,limit);
        }
        assert(projected_targets(ready,x,d,ps) =~= targets);
        assert(starts(ready.code.len() as int,b,x,code,d));
        let pc=b.code.len() as int;
        live_written_agrees(ready,x,d,ps,vs,0,pc);
        let e=live_written(ready,x,d,ps,vs,0,pc).unwrap();
        assert(reaches(x.l,code,d,e));
        join(x.l,code,c,d,e);
        assert(ended(b,x,code,c,e,assign(x,s,targets,values,a.scope).unwrap()));
    }
}

pub(crate) closed spec fn located_live(a:Gen,b:Gen,es:Seq<Expr>,ps:Seq<Place>,next:int) -> bool {
    &&& es.len()==ps.len()
    &&& forall |j:int| 0<=j<ps.len() ==> settled(#[trigger] ps[j],next)
    &&& forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c) ==>
        match target_places(es,a.scope,x,store(b,x,c)) {
            Some((qs,t)) => (forall |j:int| 0<=j<ps.len() ==> formed(x,#[trigger] ps[j])) &&
                (exists |d:Snapshot| #[trigger] moved(x,code,c,d,b.code.len() as int,a.top)
                    && reflects(b,x,d,t) && projected_targets(b,x,d,ps)==qs),
            None=>true,
        }
}

pub(super) proof fn project_frame_kept(g:Gen,x:Ctx,c:Snapshot,d:Snapshot,p:Place,lo:int)
    requires formed(x,p), settled(p,lo), frame(x,c,d,lo,0,false), reflects(g,x,d,store(g,x,d)),
    ensures project_place(x,d.0,g.top,p)==project_place(x,c.0,g.top,p),
{
    let limit=if lo<x.l.regs.len() {lo} else {x.l.regs.len() as int};
    assert(settled(p,limit));
    assert forall |i:int| g.top<=i<limit implies #[trigger] d.0[i]==c.0[i] by {
        assert(!super::super::super::super::capture::open_slots(d.1).contains(i));
    }
    project_kept(x,c.0,d.0,p,g.top,limit);
}

pub(super) proof fn no_live_targets(a:Gen,b:Gen)
    requires grows(a,b), a.code==b.code,
    ensures located_live(a,b,Seq::empty(),Seq::empty(),a.top as int),
{
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(a.code.len() as int,b,x,code,c) implies
        exists |d:Snapshot| #[trigger] moved(x,code,c,d,b.code.len() as int,a.top)
            && reflects(b,x,d,store(b,x,c)) && projected_targets(b,x,d,Seq::empty())==Seq::<TargetPlace>::empty() by {
        stayed(x,code,c,a.top);
    }
}

proof fn unchanged_protection(g:Gen,x:Ctx,d:Snapshot,q:Place,p:Place,temp:usize)
    requires rewritten(q,q,p,temp), settled(q,temp as int), homed(p,g.top), g.top<=temp,
    ensures project_place(x,d.0,g.top,q)==protect_place(project_place(x,d.0,g.top,q),
        project_place(x,d.0,g.top,p),x,store(g,x,d)),
{
    if let Place::Local(i)=p { assert(i<g.top && i<temp); }
    assert(!overwritten(table(q),p) && !overwritten(key(q),p));
}

proof fn copy_conflict(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,d:Snapshot,old:Seq<Place>,new:Seq<Place>,p:Place,temp:usize)
    -> (f:Snapshot)
    requires protected(a,b,old,new,p,temp,(temp+1) as usize), temp<usize::MAX, a.top<=temp,
        starts(a.code.len() as int,b,x,code,d), homed(p,a.top), formed(x,p),
    ensures moved(x,code,d,f,b.code.len() as int,temp as int), reflects(b,x,f,store(b,x,d)),
        f.0==d.0.update(temp as int,read_operand(x,store(b,x,d),Operand::Named(project_place(x,d.0,b.top,p)->Name_0))),
{
    assert(code[d.3]==b.code[d.3]);
    let v=match p {
        Place::Local(i)=>{
            write_value(x,code,d,temp as int,d.0[i as int],d.3+1);
            d.0[i as int]
        },
        Place::Upvalue(i)=>{
            upvalue_step(b,x,code,d,temp as int,i as int);
            d.0[x.l.up@[i as int] as int]
        },
        _=>{ assert(false); Value::Nil },
    };
    let f:Snapshot=(d.0.update(temp as int,v),d.1,d.2,b.code.len() as int);
    assert(f.0.take(b.top) =~= d.0.take(b.top));
    assert(f.0.skip(x.l.regs.len() as int) =~= d.0.skip(x.l.regs.len() as int));
    f
}

proof fn preserved_formation(x:Ctx,old:Place,new:Place,p:Place,temp:usize)
    requires formed(x,old), rewritten(old,new,p,temp), temp<x.l.regs.len(),
    ensures formed(x,new),
{
    if !conflicts(old,p) { assert(old==new); }
    else {
        assert(table(new)==places::redirect(table(old),p,temp));
        assert(key(new)==places::redirect(key(old),p,temp));
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn next_live_target(a:Gen,before:Gen,mid:Gen,b:Gen,es:Seq<Expr>,e:Expr,old:Seq<Place>,new:Seq<Place>,
                                    p:Place,low:int,temp:usize,next:usize)
    requires grows(a,before), grows(before,mid), located_live(a,before,es,old,low),
        target_locates(before,mid,e,p,low), protected(mid,b,old,new,p,temp,next),
        a.top<=low<=temp<=next, temp<usize::MAX, homed(p,a.top), settled(p,temp as int),
        forall |j:int| 0<=j<new.len() ==> settled(#[trigger] new[j],next as int),
    ensures located_live(a,b,es.push(e),new.push(p),next as int),
{
    grown(a,before,mid);
    grown(a,mid,b);
    grown(before,mid,b);
    let all=new.push(p);
    let list=es.push(e);
    let start=a.code.len() as int;
    assert(list.drop_last() =~= es);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && target_places(list,a.scope,x,store(b,x,c)).is_some() implies
        (forall |j:int| 0<=j<all.len() ==> formed(x,#[trigger] all[j])) &&
        (exists |f:Snapshot| #[trigger] moved(x,code,c,f,b.code.len() as int,a.top)
            && reflects(b,x,f,target_places(list,a.scope,x,store(b,x,c)).unwrap().1)
            && projected_targets(b,x,f,all)==target_places(list,a.scope,x,store(b,x,c)).unwrap().0) by {
        let s=store(b,x,c);
        earlier(start,before,b,x,code,c);
        assert(starts(start,before,x,code,c));
        let (prior,t)=target_places(es,a.scope,x,s).unwrap();
        let d=choose |d:Snapshot| #[trigger] moved(x,code,c,d,before.code.len() as int,a.top)
            && reflects(before,x,d,t) && projected_targets(before,x,d,old)==prior;
        onward(start,before,b,x,code,c,d,a.top);
        earlier(before.code.len() as int,mid,b,x,code,d);
        let (q,u)=target_place(e,a.scope,x,t).unwrap();
        let z=choose |z:Snapshot| #[trigger] moved(x,code,d,z,mid.code.len() as int,low)
            && reflects(mid,x,z,u) && project_place(x,z.0,mid.top,p)==q;
        moved_twice(x,code,c,d,z,before.code.len() as int,mid.code.len() as int,a.top,low);
        assert(formed(x,p));
        let updated=prior.map_values(|r:TargetPlace| protect_place(r,q,x,u));
        assert(target_places(list,a.scope,x,s)==Some((updated.push(q),u)));
        let f=if next==temp {z} else {
            onward(start,mid,b,x,code,c,z,a.top);
            let r=copy_conflict(mid,b,x,code,z,old,new,p,temp);
            moved_twice(x,code,c,z,r,mid.code.len() as int,b.code.len() as int,a.top,temp as int);
            project_frame_kept(b,x,z,r,p,temp as int);
            r
        };
        assert forall |j:int| 0<=j<old.len() implies formed(x,#[trigger] new[j])
            && project_place(x,f.0,b.top,new[j])==updated[j] by {
            let prev=old[j];
            let after=new[j];
            assert(formed(x,prev) && settled(prev,low) && rewritten(prev,after,p,temp));
            project_frame_kept(mid,x,d,z,prev,low);
            if next==temp {
                assert(prev==after);
                unchanged_protection(mid,x,z,prev,p,temp);
            } else {
                let v=read_operand(x,store(mid,x,z),Operand::Named(q->Name_0));
                assert(f.0==z.0.update(temp as int,v));
                protect_projects(mid,x,z,prev,after,p,temp,v);
                preserved_formation(x,prev,after,p,temp);
            }
        }
        assert(formed(x,all[all.len()-1]));
        assert(projected_targets(b,x,f,all) =~= updated.push(q));
        assert(moved(x,code,c,f,b.code.len() as int,a.top) && reflects(b,x,f,u));
    }
}

pub(super) closed spec fn live_assignment(targets:Seq<Expr>,values:Seq<Expr>,g:Scope) -> Act {
    |x:Ctx,s:Store| match target_places(targets,g,x,s) {
        Some((ps,t))=>assign(x,t,ps,values,g), None=>None,
    }
}

pub(super) proof fn assignment_prepared(targets:Seq<Expr>,values:Seq<Expr>,g:Scope,x:Ctx,s:Store,ps:Seq<TargetPlace>,t:Store)
    requires target_places(targets,g,x,s)==Some((ps,t)),
    ensures assignment(targets,values,g)(x,s)==assign(x,t,ps,values,g),
{}

pub(super) proof fn all_live_assigned(a:Gen,mid:Gen,b:Gen,targets:Seq<Expr>,values:Seq<Expr>,ps:Seq<Place>,next:int)
    requires grows(a,mid), grows(mid,b), located_live(a,mid,targets,ps,next), fills_live(mid,b,ps,values), a.top<=next,
    ensures performs(a,b,live_assignment(targets,values,a.scope)),
{
    grown(a,mid,b);
    let start=a.code.len() as int;
    let act=live_assignment(targets,values,a.scope);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot| #[trigger] starts(start,b,x,code,c)
        && act(x,store(a,x,c)).is_some() implies
        exists |d:Snapshot| #[trigger] ended(b,x,code,c,d,act(x,store(a,x,c)).unwrap()) by {
        earlier(start,mid,b,x,code,c);
        assert(starts(start,mid,x,code,c));
        let (qs,t)=target_places(targets,a.scope,x,store(a,x,c)).unwrap();
        let z=choose |z:Snapshot| #[trigger] moved(x,code,c,z,mid.code.len() as int,a.top)
            && reflects(mid,x,z,t) && projected_targets(mid,x,z,ps)==qs;
        onward(start,mid,b,x,code,c,z,a.top);
        assert(starts(mid.code.len() as int,b,x,code,z));
        assert(forall |j:int| 0<=j<ps.len() ==> formed(x,#[trigger] ps[j]));
        let out=act(x,store(a,x,c)).unwrap();
        assert(assign(x,store(b,x,z),projected_targets(mid,x,z,ps),values,mid.scope)==Some(out));
        let f=choose |f:Snapshot| #[trigger] ended(b,x,code,z,f,out);
        join(x.l,code,c,z,f);
        assert(ended(b,x,code,c,f,out));
    }
}

#[verifier::spinoff_prover]
proof fn witness_rhs(g:Scope,x:Ctx,s:Store,u:Store,rhs:Expr,vs:Seq<Expr>)
    requires vs==seq![rhs,Expr::Int(7)], eval(rhs,g,x,s)==Some((Value::Int(1),u)),
    ensures given(vs,2,g,x,s)==Some((seq![Value::Int(1),Value::Int(7)],u)),
{
    assert(vs.drop_last() =~= seq![rhs] && vs.drop_last().drop_last() =~= Seq::<Expr>::empty());
    reveal_with_fuel(evals,3);
}

#[verifier::spinoff_prover]
pub(super) proof fn witness_write(x:Ctx,s:Store)
    requires !needs_field(Request::NewIndex,Address {table:0,key:Value::Int(1)},store_heap(s)),
    ensures put_ref(x,s,Ref::Field(Address {table:0,key:Value::Int(1)}),Value::Int(1))==Some(Store {
        log:s.log.push(Entry::Write {at:Address {table:0,key:Value::Int(1)},value:Value::Int(1)}),..s }),
{
    let at=Address {table:0,key:Value::Int(1)};
    let h=write_index(x.l,Ref::Field(at),Value::Int(1),store_heap(s)).unwrap();
    use super::super::super::super::capture;
    capture::published(capture::open_slots(s.log),s.locals);
    capture::refresh_length(s.locals,h.open);
    assert(reply_store(s,h).locals =~= s.locals) by {
        assert forall |j:int| 0<=j<s.locals.len() implies #[trigger] reply_store(s,h).locals[j]==s.locals[j] by {
            reply_local(s,h,j);
        }
    };
}

#[verifier::spinoff_prover]
proof fn witness_stores(x:Ctx,u:Store,out:Store,index:TargetPlace,other:TargetPlace)
    requires index==TargetPlace::Index(Operand::Named(BindingName::Local(1)),Operand::Named(BindingName::Local(0))),
        other==TargetPlace::Name(BindingName::Local(2)),
        u.locals.len()==3 && u.locals[0]==Value::Int(1) && u.locals[1]==Value::Table(0),
        super::super::super::super::capture::open_slots(u.log)==Set::empty().insert(0int),
        !needs_field(Request::NewIndex,Address {table:0,key:Value::Int(1)},store_heap(u)),
        out==(Store {locals:u.locals.update(2,Value::Int(7)),log:u.log.push(Entry::Write {
            at:Address {table:0,key:Value::Int(1)},value:Value::Int(1)}),..u}),
    ensures put_places(x,u,seq![index,other],seq![Value::Int(1),Value::Int(7)],0)==Some(out),
{
    let values=seq![Value::Int(1),Value::Int(7)];
    let after=Store {locals:u.locals.update(2,Value::Int(7)),..u};
    assert(resolve(x,u,other)==Some(Ref::Slot(2)));
    assert(put_ref(x,u,Ref::Slot(2),values[1])==Some(after));
    assert(put_places(x,u,seq![index,other],values,2)==Some(u));
    reveal_with_fuel(put_places,3);
    assert(put_places(x,u,seq![index,other],values,1)==Some(after));
    let at=Address {table:0,key:Value::Int(1)};
    assert(resolve(x,after,index)==Some(Ref::Field(at)));
    let slots=Set::empty().insert(0int);
    use super::super::super::super::capture;
    capture::published(slots,u.locals);
    capture::published(slots,after.locals);
    assert(store_heap(u).open =~= store_heap(after).open);
    assert(store_heap(u)==store_heap(after));
    witness_write(x,after);
}

#[verifier::spinoff_prover]
pub(super) proof fn two_local_targets(g:Scope,x:Ctx,s:Store,u:Store,first:Expr,second:Expr,rhs:Expr,
    es:Seq<Expr>,vs:Seq<Expr>,out:Store)
    requires first is Index, *first->Index_0 is Var, *first->Index_1 is Var, second is Var,
        slot((*first->Index_0)->Var_0@,g)==Some(1usize), slot((*first->Index_1)->Var_0@,g)==Some(0usize),
        slot(second->Var_0@,g)==Some(2usize), !hidden(*first->Index_0,g),
        s.locals.len()==3, s.locals[1]==Value::Table(0), u.locals.len()==3,
        u.locals[0]==Value::Int(1), u.locals[1]==Value::Table(0),
        super::super::super::super::capture::open_slots(u.log)==Set::empty().insert(0int),
        es==seq![first,second], vs==seq![rhs,Expr::Int(7)], eval(rhs,g,x,s)==Some((Value::Int(1),u)),
        !needs_field(Request::NewIndex,Address {table:0,key:Value::Int(1)},store_heap(u)),
        out==(Store {locals:u.locals.update(2,Value::Int(7)),log:u.log.push(Entry::Write {
            at:Address {table:0,key:Value::Int(1)},value:Value::Int(1)}),..u}),
    ensures assignment(es,vs,g)(x,s)==Some(out),
        assignment(seq![first],seq![rhs],g)(x,s)==Some(Store {
            log:u.log.push(Entry::Write {at:Address {table:0,key:Value::Int(1)},value:Value::Int(1)}),..u }),
{
    let table=*first->Index_0;
    let key=*first->Index_1;
    let index=TargetPlace::Index(Operand::Named(BindingName::Local(1)),Operand::Named(BindingName::Local(0)));
    let other=TargetPlace::Name(BindingName::Local(2));
    assert(place_of(table,g,x,s)==Some((Ref::Slot(1),s)) && place_of(key,g,x,s)==Some((Ref::Slot(0),s)));
    assert(eval(table,g,x,s)==Some((s.locals[1],s)) && eval(key,g,x,s)==Some((s.locals[0],s)));
    assert(captured_receiver(table,g,x).is_none());
    local_operand(table,g);
    local_operand(key,g);
    index_assignment(seq![first],seq![rhs],g,x,s,table,key,s.locals[1],s.locals[0],Value::Int(1),s,s,u);
    witness_write(x,u);
    assert(protect_place(index,other,x,s)==index);
    assert(es.drop_last() =~= seq![first] && es.last()==second);
    assert(es.drop_last().drop_last() =~= Seq::<Expr>::empty());
    assert(target_place(first,g,x,s)==Some((index,s)) && target_place(second,g,x,s)==Some((other,s)));
    reveal_with_fuel(target_places,3);
    assert(target_places(es,g,x,s)==Some((seq![index,other],s)));
    witness_rhs(g,x,s,u,rhs,vs);
    witness_stores(x,u,out,index,other);
    let values=seq![Value::Int(1),Value::Int(7)];
    assert(padded(values,2) =~= values);
}

proof fn copied_conflict_keeps_the_earlier_key(x:Ctx,s:Store,t:Store)
    requires s.locals.len()>0 && t.locals.len()>0,
        s.locals[0]==Value::Int(1), t.locals[0]==Value::Int(5),
    ensures ({
        let n=BindingName::Local(0);
        let p=TargetPlace::Index(Operand::Saved(Value::Table(0)),Operand::Named(n));
        let q=protect_place(p,TargetPlace::Name(n),x,s);
        &&& resolve(x,t,p)==Some(Ref::Field(Address {table:0,key:Value::Int(5)}))
        &&& resolve(x,t,q)==Some(Ref::Field(Address {table:0,key:Value::Int(1)}))
    }),
{}

proof fn redirect_operand(x:Ctx,cells:Seq<Value>,locals:int,src:Source,p:Place,n:BindingName,temp:usize,old:Value)
    requires p==match n {BindingName::Local(i)=>Place::Local(i),BindingName::Capture(i)=>Place::Upvalue(i)},
        homed(p,locals), locals<=temp<cells.len(),
        src is Reg ==> src->Reg_0<temp,
    ensures project_operand(x,cells.update(temp as int,old),locals,places::redirect(src,p,temp))
        ==protect_operand(project_operand(x,cells,locals,src),n,old),
{
    if let Source::Reg(i)=src {
        if i>=locals { assert(cells.update(temp as int,old)[i as int]==cells[i as int]); }
    }
}

pub(super) proof fn protect_projects(g:Gen,x:Ctx,d:Snapshot,before:Place,after:Place,p:Place,temp:usize,old:Value)
    requires rewritten(before,after,p,temp), settled(before,temp as int), homed(p,g.top), g.top<=temp<d.0.len(),
        p is Local || p is Upvalue,
        old==match p {
            Place::Local(i)=>d.0[i as int], Place::Upvalue(i)=>d.0[x.l.up@[i as int] as int], _=>Value::Nil,
        },
        match p { Place::Upvalue(i)=>x.l.regs.len()<=x.l.up@[i as int]<d.0.len(), _=>true },
    ensures project_place(x,d.0.update(temp as int,old),g.top,after)
        ==protect_place(project_place(x,d.0,g.top,before),project_place(x,d.0,g.top,p),x,store(g,x,d)),
{
    let n=match p {
        Place::Local(i)=>BindingName::Local(i), Place::Upvalue(i)=>BindingName::Capture(i), _=>arbitrary(),
    };
    if before is Local || before is Upvalue {
        assert(before==after);
    } else {
        assert(!(after is Local || after is Upvalue));
        redirect_operand(x,d.0,g.top,table(before),p,n,temp,old);
        redirect_operand(x,d.0,g.top,key(before),p,n,temp,old);
        assert(read_operand(x,store(g,x,d),Operand::Named(n))==old);
    }
}

}
