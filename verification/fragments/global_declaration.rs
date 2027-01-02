//! Source evaluation of checked global declarations.
use super::*;
use super::declarations::emits_global_check;
use crate::bindings::strings;
use super::statement::{Outcome, Run, Step, adjust, adjusted, adjusted_result, block_run, emit_store, emitted_store_word, field_put_keeps_frame, given, given_locals, global_block_view, padded, padded_len, put_ref, store_word, stored};

#[path = "../../src/kernels/global_declaration.rs"]
mod kernels;

verus! {

// The constant layout is that of the enclosing function, not the size
// of the literal alone: index 256 forces the indexed form even for "a".
closed spec fn compact_key(x: Ctx, key: Value, spelling: Seq<u8>) -> bool {
    spelling.len() <= MAX_SHORT_STRING && exists |i: int| 0 <= i < 256 && i < x.l.constants@.len()
        && #[trigger] x.l.constants@[i] == key
}

pub(super) struct GlobalTarget { name: Seq<char>, key: Value, saved: Option<Value> }

closed spec fn prepare(x: Ctx, env: Ref, s: Store, name: Seq<char>) -> GlobalTarget {
    let spelling = vstd::utf8::encode_utf8(name);
    let key = text(x.l, spelling);
    GlobalTarget {
        name,
        key,
        saved: if env is Outside && !compact_key(x, key, spelling) { Some(deref(env, s)) } else { None },
    }
}

closed spec fn get(x: Ctx, receiver: Value, key: Value, s: Store) -> Option<(Value, Store)> {
    match field(receiver, key) {
        Some(r) => read_ref(x, r, s),
        None => request_value(x, Request::Index, seq![receiver, key], s),
    }
}

closed spec fn put(x: Ctx, receiver: Value, key: Value, value: Value, s: Store) -> Option<Store> {
    match field(receiver, key) {
        Some(r) => put_ref(x, s, r, value),
        None => if crate::bindings::capture::detached(&x.l, 0) {
            match ask(Request::NewIndex, seq![receiver, key, value], store_heap(s)) {
                Some((_, h)) => Some(reply_store(s,h)),
                None => None,
            }
        } else { None },
    }
}

closed spec fn error_message(x:Ctx,name:Seq<u8>) -> Value {
    text(x.l,vstd::utf8::encode_utf8("global '"@)+name+vstd::utf8::encode_utf8("' already defined"@))
}

closed spec fn already_defined(x: Ctx, target: GlobalTarget) -> Value {
    let fits = exists |i: int| 0 <= i < 131071 && i < x.l.constants@.len()
        && #[trigger] x.l.constants@[i] == target.key;
    let name = if fits { target.name } else { "?"@ };
    error_message(x,vstd::utf8::encode_utf8(name))
}

// Initializers finish before any check; each check sees the heap left by
// the following name. A successful check can itself replace _ENV.
closed spec fn checked_stores(x: Ctx, env: Ref, targets: Seq<GlobalTarget>, values: Seq<Value>, s: Store)
    -> Option<(Outcome, Store)>
    decreases targets.len(),
{
    if targets.len() == 0 { Some((Outcome::Normal, s)) } else {
        let target = targets.last();
        match get(x, deref(env, s), target.key, s) {
            Some((Value::Nil, t)) => {
                let receiver = match target.saved { Some(value) => value, None => deref(env, t) };
                match put(x, receiver, target.key, values.last(), t) {
                    Some(u) => checked_stores(x, env, targets.drop_last(), values.drop_last(), u),
                    None => None,
                }
            }
            Some((_, t)) => Some((Outcome::Raised(already_defined(x, target)), t)),
            None => None,
        }
    }
}

pub(super) closed spec fn globals(names: Seq<String>, es: Seq<Expr>, g: Scope, x: Ctx, s: Store) -> Step {
    match binding("_ENV"@, g.locals, x, s) {
        Some(env) => {
            let targets = Seq::new(names.len(), |i: int| prepare(x, env, s, names[i]@));
            match given(es, names.len() as int, g, x, s) {
                Some((vs, t)) => match checked_stores(x, env, targets, padded(vs, names.len() as int), t) {
                    Some((out, u)) => Some((g, out, u)),
                    None => None,
                },
                None => None,
            }
        }
        None => None,
    }
}

struct CheckedWords { registered:Gen, addressed:Gen, loaded:Gen, checked:Gen, check:Place }

closed spec fn check_range(a:Gen,b:Gen,name:Seq<char>,place:Place,key:int,temp:int,value:int,r:CheckedWords) -> bool {
    &&& grows(a,r.registered) && a.code == r.registered.code && temp < r.registered.stack
    &&& grows(r.registered,r.addressed)
    &&& if place is Index {
        named_access(r.registered.code.len() as int,r.addressed,name,r.check,temp)
    } else { r.addressed == r.registered && r.check == place }
    &&& pushed(r.addressed,r.loaded,r.loaded.code.last()) && loads(r.loaded.code.last(),r.check,temp)
    &&& emits_global_check(r.loaded,r.checked,temp,key)
    &&& stored(r.checked,b,place,value)
}

pub(crate) closed spec fn checked_store_words(a: Gen, b: Gen, name: Seq<char>, place: Place, key: int,
    temp: int, value: int) -> bool {
    &&& grows(a,b)
    &&& exists |r:CheckedWords| #[trigger] check_range(a,b,name,place,key,temp,value,r)
}

proof fn checked_store_order(a:Gen,registered:Gen,addressed:Gen,loaded:Gen,checked:Gen,b:Gen,
    name:Seq<char>,check:Place,place:Place,key:int,temp:int,value:int)
    requires
        grows(a,registered), a.code == registered.code, temp < registered.stack,
        grows(registered,addressed),
        if place is Index { named_access(registered.code.len() as int,addressed,name,check,temp) }
        else { addressed == registered && check == place },
        pushed(addressed,loaded,loaded.code.last()), loads(loaded.code.last(),check,temp),
        emits_global_check(loaded,checked,temp,key), stored(checked,b,place,value), !(place is Local),
    ensures checked_store_words(a,b,name,place,key,temp,value),
{
    reveal(pushed);
    reveal(grows);
    grown(a,registered,addressed);
    grown(a,addressed,loaded);
    grown(a,loaded,checked);
    emitted_store_word(checked,b,place,value);
    grown(a,checked,b);
    let r=CheckedWords {registered,addressed,loaded,checked,check};
    assert(check_range(a,b,name,place,key,temp,value,r));
    reveal(checked_store_words);
}

proof fn checked_store_grows(a:Gen,b:Gen,name:Seq<char>,place:Place,key:int,temp:int,value:int)
    requires checked_store_words(a,b,name,place,key,temp,value),
    ensures grows(a,b),
{ reveal(checked_store_words); }

struct Prepared { before: Gen, after: Gen, place: Place, key: usize, lo: int, hi: int }
struct CheckRange { before: Gen, after: Gen }

closed spec fn named_place(p: Prepared, name: Seq<char>) -> bool {
    &&& grows(p.before,p.after) && p.before.top <= p.lo <= p.hi <= usize::MAX
    &&& settled(p.place,p.hi) && !(p.place is Local)
    &&& p.key < p.after.constants.len()
    &&& constant_key(p.after.constants[p.key as int]) == Key::Bytes(vstd::utf8::encode_utf8(name))
    &&& global_place_layout(p.before,p.after,name,p.place,p.key,p.lo,p.hi)
    &&& named_access(p.before.code.len() as int,p.after,name,p.place,p.lo)
}

closed spec fn prepared(a: Gen, b:Gen, names:Seq<String>, plan:Seq<Prepared>, next:int) -> bool {
    &&& plan.len() <= names.len()
    &&& b == (if plan.len() == 0 { a } else { plan.last().after })
    &&& next == (if plan.len() == 0 { a.top } else { plan.last().hi })
    &&& forall |i:int| 0<=i<plan.len() ==> {
        let p = #[trigger] plan[i];
        &&& named_place(p,names[i]@)
        &&& p.before == if i == 0 { a } else { plan[i-1].after }
        &&& p.lo == if i == 0 { a.top } else { plan[i-1].hi }
    }
}

proof fn prepared_not_local(a:Gen,b:Gen,names:Seq<String>,plan:Seq<Prepared>,next:int,j:int)
    requires prepared(a,b,names,plan,next), 0<=j<plan.len(),
    ensures !(plan[j].place is Local),
{
    reveal(prepared);
    assert(named_place(plan[j],names[j]@));
    reveal(named_place);
}

proof fn no_prepared(a:Gen,names:Seq<String>)
    ensures prepared(a,a,names,Seq::empty(),a.top),
{ reveal(prepared); }

proof fn extend_prepared(a:Gen,names:Seq<String>,plan:Seq<Prepared>,p:Prepared)
    requires prepared(a,p.before,names,plan,p.lo), plan.len()<names.len(),
        grows(p.before,p.after), p.before.top<=p.lo<=p.hi<=usize::MAX,
        settled(p.place,p.hi), !(p.place is Local), p.key < p.after.constants.len(),
        constant_key(p.after.constants[p.key as int])==Key::Bytes(vstd::utf8::encode_utf8(names[plan.len() as int]@)),
        global_place_layout(p.before,p.after,names[plan.len() as int]@,p.place,p.key,p.lo,p.hi),
        named_access(p.before.code.len() as int,p.after,names[plan.len() as int]@,p.place,p.lo),
    ensures prepared(a,p.after,names,plan.push(p),p.hi),
{
    reveal(prepared);
    reveal(named_place);
    let ext=plan.push(p);
    assert forall |i:int| 0<=i<ext.len() implies {
        let q=#[trigger] ext[i];
        &&& named_place(q,names[i]@)
        &&& q.before == if i==0 { a } else { ext[i-1].after }
        &&& q.lo == if i==0 { a.top } else { ext[i-1].hi }
    } by {
        if i<plan.len() { assert(ext[i]==plan[i]); }
        else { assert(ext[i]==p); }
    }
}

closed spec fn checked(rhs:Gen,b:Gen,names:Seq<String>,plan:Seq<Prepared>,checks:Seq<CheckRange>,base:int) -> bool {
    &&& checks.len()<=names.len()==plan.len()
    &&& b == if checks.len()==0 { rhs } else { checks.last().after }
    &&& forall |i:int| 0<=i<checks.len() ==> {
        let q=#[trigger] checks[i];
        let j=names.len()-1-i;
        let p=plan[j];
        &&& q.before == if i==0 { rhs } else { checks[i-1].after }
        &&& checked_store_words(q.before,q.after,names[j]@,p.place,p.key as int,base+j+1,base+j)
    }
}

proof fn no_check(rhs:Gen,names:Seq<String>,plan:Seq<Prepared>,base:int)
    requires plan.len()==names.len(),
    ensures checked(rhs,rhs,names,plan,Seq::empty(),base),
{ reveal(checked); }

proof fn extend_check(rhs:Gen,names:Seq<String>,plan:Seq<Prepared>,checks:Seq<CheckRange>,q:CheckRange,base:int)
    requires checked(rhs,q.before,names,plan,checks,base), checks.len()<names.len(),
        ({ let j=names.len()-1-checks.len(); let p=plan[j];
            checked_store_words(q.before,q.after,names[j]@,p.place,p.key as int,base+j+1,base+j) }),
    ensures checked(rhs,q.after,names,plan,checks.push(q),base),
{
    reveal(checked);
    let ext=checks.push(q);
    assert forall |i:int| 0<=i<ext.len() implies {
        let r=#[trigger] ext[i];
        let j=names.len()-1-i;
        let p=plan[j];
        &&& r.before == if i==0 { rhs } else { ext[i-1].after }
        &&& checked_store_words(r.before,r.after,names[j]@,p.place,p.key as int,base+j+1,base+j)
    } by {
        if i<checks.len() { assert(ext[i]==checks[i]); }
        else { assert(ext[i]==q); }
    }
}

pub(crate) closed spec fn declaration_words(a:Gen,b:Gen,names:Seq<String>,es:Seq<Expr>) -> bool {
    &&& grows(a,b)
    &&& exists |p:Seq<Prepared>,located:Gen,rhs:Gen,checks:Seq<CheckRange>,base:int|
        #![trigger prepared(a,located,names,p,base), checked(rhs,b,names,p,checks,base)] {
        &&& a.top<=base && p.len()==checks.len()==names.len()
        &&& prepared(a,located,names,p,base)
        &&& grows(located,rhs) && adjusted(located,rhs,es,base,names.len() as int)
        &&& checked(rhs,b,names,p,checks,base)
    }
}

proof fn full_declaration(a:Gen,b:Gen,names:Seq<String>,es:Seq<Expr>,p:Seq<Prepared>,located:Gen,rhs:Gen,
    checks:Seq<CheckRange>,base:int)
    requires grows(a,b), a.top<=base, p.len()==checks.len()==names.len(), prepared(a,located,names,p,base),
        grows(located,rhs), adjusted(located,rhs,es,base,names.len() as int), checked(rhs,b,names,p,checks,base),
    ensures declaration_words(a,b,names,es),
{ reveal(declaration_words); }

// The frame projection includes the byte strings represented by its
// literal pool. It does not constrain any call or metamethod answer.
closed spec fn literal_frame(x:Ctx,g:Gen) -> bool {
    forall |j:int| 0<=j<g.constants.len() && #[trigger] g.constants[j] is Bytes ==>
        strings::name(&x.l,g.constants[j]->Bytes_0@).is_some()
}

proof fn pool_key(x:Ctx,b:Gen,spelling:Seq<u8>,k:int)
    requires serves(x,b), sane(b), literal_frame(x,b), 0<=k<b.constants.len(),
        constant_key(b.constants[k])==Key::Bytes(spelling),
    ensures x.l.constants@[k]==text(x.l,spelling),
        compact_key(x,text(x.l,spelling),spelling)==(spelling.len()<=MAX_SHORT_STRING && k<=255),
        (exists |j:int| 0<=j<131071 && j<x.l.constants@.len() && #[trigger] x.l.constants@[j]==text(x.l,spelling))
            == (k<131071),
        strings::data(&x.l,x.l.constants@[k])==spelling,
{
    reveal(serves);
    reveal(sane);
    reveal(constant_key);
    reveal(constant_value);
    reveal(text);
    reveal(literal_frame);
    let s=b.constants[k]->Bytes_0@;
    assert(s==spelling);
    strings::named_data(&x.l,s);
    assert forall |j:int| 0<=j<b.constants.len() && j!=k implies
        #[trigger] x.l.constants@[j]!=text(x.l,spelling) by {
        if x.l.constants@[j]==text(x.l,spelling) {
            let c=b.constants[j];
            assert(x.l.constants@[j]==constant_value(c,x.l));
            assert(c is Bytes) by { reveal(float_result); }
            strings::named_data(&x.l,c->Bytes_0@);
            assert(c->Bytes_0@==spelling);
            reveal(distinct);
            if j<k { assert(constant_key(c)!=constant_key(b.constants[k])); }
            else { assert(constant_key(b.constants[k])!=constant_key(c)); }
        }
    }
    reveal(compact_key);
}

// The live operand names the same binding; a saved operand is a
// register pair below the RHS and the check's scratch frontier.
closed spec fn write_target(x:Ctx,c:Snapshot,env:Ref,t:GlobalTarget,p:Place,top:int,base:int) -> bool {
    let n=x.l.regs.len();
    match p {
        Place::Field(r,k) => env==Ref::Slot(r as int) && r<base && r<n && k<x.l.constants.len()
            && x.l.constants@[k as int]==t.key && t.saved.is_none(),
        Place::Upfield(id,k) => id<x.l.up.len() && env==Ref::Outside(x.l.up@[id as int]-n)
            && k<x.l.constants.len() && x.l.constants@[k as int]==t.key && t.saved.is_none(),
        Place::Index(r,k) => r<base && top<=k<base && r<n && k<n && c.0[k as int]==t.key
            && match t.saved { Some(v) => top<=r && c.0[r as int]==v, None => env==Ref::Slot(r as int) },
        _ => false,
    }
}

proof fn moved_target(x:Ctx,c:Snapshot,d:Snapshot,env:Ref,t:GlobalTarget,p:Place,top:int,base:int)
    requires write_target(x,c,env,t,p,top,base), frame(x,c,d,base,0,false), x.l.regs.len()<=c.0.len(),
        capture::open_below(d.1,top),
    ensures write_target(x,d,env,t,p,top,base),
{
    reveal(write_target);
    if let Place::Index(r,k)=p {
        assert(d.0[k as int]==c.0[k as int]);
        if t.saved.is_some() { assert(d.0[r as int]==c.0[r as int]); }
    }
}

closed spec fn receiver(env:Ref,t:GlobalTarget,s:Store) -> Value {
    match t.saved { Some(v) => v, None => deref(env,s) }
}

proof fn pair_for_store(x:Ctx,c:Snapshot,b:Gen,env:Ref,t:GlobalTarget,p:Place,base:int)
    requires write_target(x,c,env,t,p,b.top,base), b.top<=x.l.regs.len()<=c.0.len(),
        env is Slot ==> 0<=env->Slot_0<b.top,
        env is Outside ==> 0<=env->Outside_0<c.0.len()-x.l.regs.len(),
    ensures place_pair(x,c.0,p)==Some((receiver(env,t,store(b,x,c)),t.key)),
{
    reveal(write_target);
    reveal(receiver);
    reveal(place_pair);
    if let Ref::Outside(i)=env {
        assert(store(b,x,c).outside[i]==c.0[x.l.regs.len()+i]);
    } else if let Ref::Slot(i)=env { assert(store(b,x,c).locals[i]==c.0[i]); }
}

// A stop at a failing ERRNNIL carries the reached instruction and its
// already-defined error. No following store word is executed.
struct CheckedResult { state: Snapshot, error: Option<Value> }

closed spec fn with_heap(x:Ctx,d:Snapshot,s:Store,pc:int) -> Snapshot {
    (s.locals+d.0.subrange(s.locals.len() as int,x.l.regs.len() as int)+s.outside,s.log,s.id,pc)
}

closed spec fn global_load(b:Gen,x:Ctx,code:Seq<u32>,d:Snapshot,p:Place,temp:int) -> Option<Snapshot> {
    if 0<=d.3<code.len() && 0<=temp<x.l.regs.len() && loads(code[d.3],p,temp) {
        match place_pair(x,d.0,p) {
            Some((r,k)) => match get(x,r,k,store(b,x,d)) {
                Some((v,s)) => {
                    let a=with_heap(x,d,s,d.3+1);
                    Some((a.0.update(temp,v),a.1,a.2,a.3))
                },
                None => None,
            },
            None => None,
        }
    } else { None }
}

closed spec fn global_store(b:Gen,x:Ctx,code:Seq<u32>,d:Snapshot,p:Place,value:int) -> Option<Snapshot> {
    if 0<=d.3<code.len() && 0<=value<x.l.regs.len() && store_word(code[d.3],p,value,false) {
        match place_pair(x,d.0,p) {
            Some((r,k)) => match put(x,r,k,d.0[value],store(b,x,d)) {
                Some(s) => Some(with_heap(x,d,s,d.3+1)),
                None => None,
            },
            None => None,
        }
    } else { None }
}

closed spec fn global_fault(x:Ctx,w:u32) -> Value {
    let k=bx_of(w)-1;
    let name=if 0<=k<x.l.constants@.len() && x.l.constants@[k] is Text {
        strings::data(&x.l,x.l.constants@[k])
    } else { vstd::utf8::encode_utf8("?"@) };
    error_message(x,name)
}

closed spec fn published_fault_name(p:Proto,x:Ctx,pc:int) -> Seq<u8> {
    match pool_consumers::pool_value(p,x.l,pc,pool_consumers::PoolUse::DiagnosticName) {
        Some(v) if v is Text => strings::data(&x.l,v),
        _ => vstd::utf8::encode_utf8("?"@),
    }
}

proof fn published_errnnil_name_refines(a:Gen,site:Gen,b:Gen,p:Proto,x:Ctx,dest:int,key:int,name:Seq<char>)
    requires emits_global_check(a,site,dest,key), grows(site,b), pool_consumers::pool_image(p,b),
        serves(x,b), sane(b), literal_frame(x,b), 0<=key<b.constants.len(),
        constant_key(b.constants[key])==Key::Bytes(vstd::utf8::encode_utf8(name)),
    ensures
        published_fault_name(p,x,a.code.len() as int)
            == vstd::utf8::encode_utf8(if key<131071 {name} else {"?"@}),
        global_fault(x,site.code.last())==error_message(x,published_fault_name(p,x,a.code.len() as int)),
{
    reveal(constant_key);
    assert(b.constants[key] is Bytes);
    pool_consumers::published_diagnostic_name(a,site,b,p,x,dest,key,name);
    if key<131071 {
        pool_key(x,b,vstd::utf8::encode_utf8(name),key);
        reveal(text);
    }
    reveal(global_fault);
}

closed spec fn ran_check(b:Gen,x:Ctx,code:Seq<u32>,start:Snapshot,p:Place,temp:int,value:int,d:CheckedResult) -> bool {
    exists |addressed:Snapshot,check:Place,test:Snapshot|
        #![trigger global_load(b,x,code,addressed,check,temp), reaches(x.l,code,start,addressed),test.0[temp]] {
        &&& reaches(x.l,code,start,addressed)
        &&& global_load(b,x,code,addressed,check,temp)==Some(test)
        &&& 0<=test.3<code.len() && tag(code[test.3])==82 && a_of(code[test.3])==temp
        &&& if test.0[temp]==Value::Nil {
            let after=(test.0,test.1,test.2,test.3+1);
            d.error.is_none() && global_store(b,x,code,after,p,value)==Some(d.state)
        } else { d.error==Some(global_fault(x,code[test.3])) && d.state==test }
    }
}

proof fn previous_cells(x:Ctx,d:Snapshot,e:Snapshot,lo:int,hi:int)
    requires frame(x,d,e,hi,0,false), lo<=hi,
    ensures frame(x,d,e,lo,0,false),
{ reveal(frame); }

proof fn get_frame(x:Ctx,receiver:Value,key:Value,s:Store,v:Value,t:Store)
    requires get(x,receiver,key,s)==Some((v,t)),
    ensures expression_effect(s,t),
{
    reveal(get);
    reveal(read_ref);
    reveal(request_value);
    reveal(value_reply);
    reveal(ask);
    if t!=s {
        let args=seq![receiver,key];
        if let Some(Ref::Field(at))=field(receiver,key) {
            assert(at.table==receiver->Table_0 && at.key==key) by { reveal(field); }
            assert(args =~= seq![Value::Table(at.table),at.key]);
        }
        let (_,h)=ask(Request::Index,args,store_heap(s)).unwrap();
        reply_keeps_locals(s,h);
    }
}

proof fn put_frame(x:Ctx,receiver:Value,key:Value,v:Value,s:Store,t:Store)
    requires put(x,receiver,key,v,s)==Some(t),
    ensures expression_effect(s,t),
{
    reveal(put);
    reveal(ask);
    if let Some(r)=field(receiver,key) {
        reveal(field);
        field_put_keeps_frame(x,s,r,v,t);
    } else {
        let (_,h)=ask(Request::NewIndex,seq![receiver,key,v],store_heap(s)).unwrap();
        reply_keeps_locals(s,h);
    }
}

proof fn new_heap(x:Ctx,b:Gen,d:Snapshot,s:Store,pc:int)
    requires 0<=b.top<=x.l.regs.len()<=d.0.len(), expression_effect(store(b,x,d),s),
    ensures ({let a=with_heap(x,d,s,pc);
        &&& store(b,x,a)==s && frame(x,d,a,x.l.regs.len() as int,0,false)
        &&& forall |i:int| b.top<=i<x.l.regs.len() ==> #[trigger] a.0[i]==d.0[i]
    }),
{
    let n=x.l.regs.len() as int;
    let a=with_heap(x,d,s,pc);
    assert(s.locals.len()==b.top);
    assert(a.0.take(b.top) =~= s.locals);
    assert(a.0.skip(n) =~= s.outside);
    assert forall |i:int| 0<=i<n && !capture::open_slots(a.1).contains(i) implies #[trigger] a.0[i]==d.0[i] by {
        if i<b.top { assert(a.0[i]==s.locals[i] && s.locals[i]==store(b,x,d).locals[i]); }
    }
}

proof fn reached_check(a:Gen,end:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,env:Ref,t:GlobalTarget,p:Place,key:int,
    temp:int,value:int,read:(Value,Store)) -> (res:CheckedResult)
    requires
        checked_store_words(a,end,t.name,p,key,temp,value), grows(end,b), wired(a.code.len() as int,b,x,code,c),
        literal_frame(x,b), sane(b), 0<=key<b.constants.len(),
        constant_key(b.constants[key])==Key::Bytes(vstd::utf8::encode_utf8(t.name)),
        t.key==text(x.l,vstd::utf8::encode_utf8(t.name)),
        binding("_ENV"@,b.scope.locals,x,store(b,x,c))==Some(env),
        env is Slot ==> 0<=env->Slot_0<b.top,
        env is Outside ==> 0<=env->Outside_0<c.0.len()-x.l.regs.len(),
        b.top<=value<temp<x.l.regs.len(), write_target(x,c,env,t,p,b.top,temp),
        get(x,deref(env,store(b,x,c)),t.key,store(b,x,c))==Some(read),
        read.0 is Nil ==> put(x,receiver(env,t,read.1),t.key,c.0[value],read.1).is_some(),
    ensures
        ran_check(b,x,code,c,p,temp,value,res), frame(x,c,res.state,temp,0,false),
        capture::open_below(res.state.1,b.top),
        if read.0 is Nil {
            res.error.is_none() && res.state.3==end.code.len()
            && store(b,x,res.state)==put(x,receiver(env,t,read.1),t.key,c.0[value],read.1).unwrap()
        } else {
            &&& res.error==Some(already_defined(x,t)) && store(b,x,res.state)==read.1
            &&& forall |proto:Proto| #[trigger] pool_consumers::pool_image(proto,b) ==>
                res.error==Some(error_message(x,published_fault_name(proto,x,res.state.3)))
        },
{
    reveal(checked_store_words);
    let r=choose |r:CheckedWords| #[trigger] check_range(a,end,t.name,p,key,temp,value,r);
    reveal(check_range);
    reveal(pushed);
    reveal(grows);
    assert(!(p is Local)) by { reveal(write_target); }
    emitted_store_word(r.checked,end,p,value);
    let first=a.code.len() as int;
    grown(r.addressed,r.loaded,r.checked);
    grown(r.addressed,r.checked,end);
    grown(r.addressed,end,b);
    earlier_wired(first,r.addressed,b,x,code,c);
    let s=store(b,x,c);
    let keyval=t.key;
    let current=deref(env,s);
    let d=if p is Index {
        reveal(named_access);
        let d=choose |d:Snapshot| #[trigger] moved(x,code,c,d,r.addressed.code.len() as int,temp)
            && place_pair(x,d.0,r.check)==Some((current,keyval)) && heap(x.l,d)==heap(x.l,c);
        d
    } else {
        reveal(write_target);
        assert(t.saved.is_none());
        pair_for_store(x,c,b,env,t,p,temp);
        stayed(x,code,c,temp);
        c
    };
    reveal(moved);
    reveal(frame);
    same_store(b,x,c,d,temp);
    assert(store(b,x,d)==s);
    assert(code[d.3]==r.loaded.code.last());
    get_frame(x,current,keyval,s,read.0,read.1);
    new_heap(x,b,d,read.1,d.3+1);
    let loaded=with_heap(x,d,read.1,d.3+1);
    let test:Snapshot=(loaded.0.update(temp,read.0),loaded.1,loaded.2,loaded.3);
    reveal(global_load);
    assert(global_load(b,x,code,d,r.check,temp)==Some(test));
    assert(test.0.take(b.top) =~= loaded.0.take(b.top));
    assert(test.0.skip(x.l.regs.len() as int) =~= loaded.0.skip(x.l.regs.len() as int));
    assert(store(b,x,test)==read.1);
    assert(capture::open_below(test.1,b.top));
    assert(frame(x,d,test,temp,0,false));
    compose_frame(x,c,d,test,temp,temp,temp);
    assert(test.0[temp]==read.0 && test.0[value]==c.0[value]);
    assert(code[test.3]==r.checked.code.last());
    let res=if read.0 is Nil {
        moved_target(x,c,test,env,t,p,b.top,temp);
        pair_for_store(x,test,b,env,t,p,temp);
        let next:Snapshot=(test.0,test.1,test.2,test.3+1);
        assert(code[next.3]==end.code.last());
        let tv=receiver(env,t,read.1);
        let u=put(x,tv,keyval,c.0[value],read.1).unwrap();
        put_frame(x,tv,keyval,c.0[value],read.1,u);
        new_heap(x,b,next,u,next.3+1);
        let last=with_heap(x,next,u,next.3+1);
        reveal(global_store);
        assert(global_store(b,x,code,next,p,value)==Some(last));
        assert(frame(x,test,last,temp,0,false));
        compose_frame(x,c,test,last,temp,temp,temp);
        CheckedResult { state:last,error:None }
    } else {
        pool_key(x,b,vstd::utf8::encode_utf8(t.name),key);
        reveal(global_fault);
        reveal(already_defined);
        let error=global_fault(x,code[test.3]);
        assert(error==already_defined(x,t));
        grown(r.checked,end,b);
        assert(test.3==r.loaded.code.len());
        assert forall |proto:Proto| #[trigger] pool_consumers::pool_image(proto,b) implies
            error==error_message(x,published_fault_name(proto,x,test.3)) by {
            published_errnnil_name_refines(r.loaded,r.checked,b,proto,x,temp,key,t.name);
        }
        CheckedResult { state:test,error:Some(error) }
    };
    reveal(ran_check);
    res
}

proof fn split_prepared(a:Gen,b:Gen,names:Seq<String>,plan:Seq<Prepared>,next:int)
    requires prepared(a,b,names,plan,next), plan.len()>0,
    ensures ({ let p=plan.last();
        &&& p.after==b && p.hi==next
        &&& prepared(a,p.before,names,plan.drop_last(),p.lo)
        &&& named_place(p,names[plan.len()-1]@)
    }),
{
    reveal(prepared);
    assert(plan.last()==plan[plan.len()-1]);
    assert forall |i:int| 0<=i<plan.drop_last().len() implies {
        let p=#[trigger] plan.drop_last()[i];
        &&& named_place(p,names[i]@)
        &&& p.before==if i==0 { a } else { plan.drop_last()[i-1].after }
        &&& p.lo==if i==0 { a.top } else { plan.drop_last()[i-1].hi }
    } by { assert(plan.drop_last()[i]==plan[i]); }
}

proof fn prepare_growth(a:Gen,b:Gen,names:Seq<String>,plan:Seq<Prepared>,next:int)
    requires sane(a), prepared(a,b,names,plan,next),
    ensures grows(a,b),
    decreases plan.len(),
{
    if plan.len()==0 { reveal(prepared); same(a); }
    else {
        split_prepared(a,b,names,plan,next);
        let p=plan.last();
        prepare_growth(a,p.before,names,plan.drop_last(),p.lo);
        reveal(named_place);
        grown(a,p.before,b);
    }
}

proof fn continues(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,pc:int)
    requires starts(a.code.len() as int,b,x,code,c), d.3==pc, d.0.len()==c.0.len(), a.code.len()<=pc<=b.code.len(),
        reaches(x.l,code,c,d), capture::open_below(d.1,b.top),
    ensures starts(pc,b,x,code,d),
{
    allocation_schedule_reached(x,code,c,d);
    continues_wired(a,b,x,code,c,d,pc);
}

proof fn continues_wired(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,pc:int)
    requires wired(a.code.len() as int,b,x,code,c), d.3==pc, d.0.len()==c.0.len(), a.code.len()<=pc<=b.code.len(),
        capture::open_below(d.1,b.top),
    ensures wired(pc,b,x,code,d),
{
    reveal(wired);
    assert forall |i:int| pc<=i<b.code.len() implies #[trigger] code[i]==b.code[i] by {}
}

proof fn same_store(b:Gen,x:Ctx,c:Snapshot,d:Snapshot,lo:int)
    requires frame(x,c,d,lo,0,false), 0<=b.top<=lo, b.top<=x.l.regs.len()<=c.0.len(), heap(x.l,c)==heap(x.l,d),
    ensures store(b,x,c)==store(b,x,d),
{
    let slots=capture::open_slots(d.1);
    capture::published(slots,c.0);
    capture::published(slots,d.0);
    assert(c.1==d.1);
    assert forall |i:int| 0<=i<b.top implies #[trigger] d.0[i]==c.0[i] by {
        if slots.contains(i) { assert(heap(x.l,c).open[i]==heap(x.l,d).open[i]); }
    }
    assert(c.0.take(b.top) =~= d.0.take(b.top));
}

proof fn target_widen(x:Ctx,c:Snapshot,env:Ref,t:GlobalTarget,p:Place,top:int,lo:int,hi:int)
    requires write_target(x,c,env,t,p,top,lo),lo<=hi,
    ensures write_target(x,c,env,t,p,top,hi),
{ reveal(write_target); }

proof fn materialized(a:Gen,b:Gen,x:Ctx,s:Store,d:Snapshot,env:Ref,name:Seq<char>,p:Prepared)
    requires named_place(p,name), p.after==a, grows(a,b), serves(x,b), literal_frame(x,b),
        binding("_ENV"@,b.scope.locals,x,s)==Some(env),
        0<=b.top<=x.l.regs.len()<=d.0.len(),
        place_pair(x,d.0,p.place)==Some((deref(env,s),text(x.l,vstd::utf8::encode_utf8(name)))),
    ensures write_target(x,d,env,prepare(x,env,s,name),p.place,b.top,p.hi),
{
    reveal(named_place);
    reveal(grows);
    reveal(later);
    assert(b.constants[p.key as int]==a.constants[p.key as int]);
    let bytes=vstd::utf8::encode_utf8(name);
    pool_key(x,b,bytes,p.key as int);
    reveal(prepare);
    reveal(global_place_layout);
    reveal(selected_field);
    reveal(write_target);
    reveal(place_pair);
    later_scope(p.before,a);
    later_scope(a,b);
    nonnegative_top(b);
    assert(0<=b.top==p.before.top<=p.lo);
    if let Some(reg)=slot("_ENV"@,p.before.scope) {
        assert(env==Ref::Slot(reg as int));
        if let Place::Index(_,k)=p.place { assert(k==p.lo && b.top<=k); }
    } else {
        let id=choose |id:usize| #[trigger] captures(a,"_ENV"@,id as int)
            && selected_field(TableSource::Upvalue(id),p.key,bytes.len()<=MAX_SHORT_STRING && p.key<=255,p.lo,p.hi,p.place);
        earlier_frame(x,a,b);
        served(x,a,"_ENV"@,id as int);
        assert(env==Ref::Outside(x.l.up@[id as int]-x.l.regs.len()));
        if let Place::Index(r,k)=p.place { assert(r==p.lo && k==p.lo+1 && b.top<=r<k); }
    }
}

proof fn earlier_frame(x:Ctx,a:Gen,b:Gen)
    requires grows(a,b), serves(x,b),
    ensures serves(x,a),
{
    reveal(grows);
    reveal(later);
    reveal(serves);
    assert(prefix(a.captured,x.cap)) by {
        reveal(prefix);
        assert forall |i:int| 0<=i<a.captured.len() implies #[trigger] x.cap[i]==a.captured[i] by {
            assert(x.cap[i]==b.captured[i]);
        }
    }
    assert forall |i:int| 0<=i<a.constants.len() implies x.l.constants@[i]==constant_value(#[trigger] a.constants[i],x.l) by {
        assert(a.constants[i]==b.constants[i]);
    }
    descriptor_prefix(x.l,a.children,b.children);
}

closed spec fn targets_ready(x:Ctx,d:Snapshot,env:Ref,ts:Seq<GlobalTarget>,plan:Seq<Prepared>,top:int,next:int) -> bool {
    ts.len()==plan.len() && forall |j:int| 0<=j<plan.len() ==>
        write_target(x,d,env,ts[j],#[trigger] plan[j].place,top,next)
}

proof fn targets_moved(x:Ctx,c:Snapshot,d:Snapshot,env:Ref,ts:Seq<GlobalTarget>,plan:Seq<Prepared>,top:int,next:int)
    requires targets_ready(x,c,env,ts,plan,top,next), frame(x,c,d,next,0,false), x.l.regs.len()<=c.0.len(),
        capture::open_below(d.1,top),
    ensures targets_ready(x,d,env,ts,plan,top,next),
{
    reveal(targets_ready);
    assert forall |j:int| 0<=j<plan.len() implies write_target(x,d,env,ts[j],#[trigger] plan[j].place,top,next) by {
        moved_target(x,c,d,env,ts[j],plan[j].place,top,next);
    }
}

proof fn later_scope(a:Gen,b:Gen)
    requires grows(a,b),
    ensures a.top==b.top, a.scope==b.scope, a.code.len()<=b.code.len(),
{ reveal(grows); reveal(later); }

proof fn snapshot_at(x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,pc:int,lo:int)
    requires moved(x,code,c,d,pc,lo),
    ensures d.3==pc, d.0.len()==c.0.len(), frame(x,c,d,lo,0,false), reaches(x.l,code,c,d),
{ reveal(moved); reveal(frame); }

proof fn reached_moved(x:Ctx,code:Seq<u32>,c:Snapshot,d:Snapshot,e:Snapshot,pc:int,end:int,lo:int,hi:int)
    requires moved(x,code,c,d,pc,lo), moved(x,code,d,e,end,hi), lo<=hi,
    ensures moved(x,code,c,e,end,lo),
{
    reveal(moved);
    compose_frame(x,c,d,e,lo,hi,lo);
    join(x.l,code,c,d,e);
}

#[verifier::spinoff_prover]
proof fn reach_named(b:Gen,x:Ctx,code:Seq<u32>,d:Snapshot,env:Ref,name:Seq<char>,p:Prepared) -> (e:Snapshot)
    requires named_place(p,name), grows(p.after,b), starts(p.before.code.len() as int,b,x,code,d),
        literal_frame(x,b), binding("_ENV"@,b.scope.locals,x,store(b,x,d))==Some(env),
    ensures moved(x,code,d,e,p.after.code.len() as int,p.lo), heap(x.l,e)==heap(x.l,d),
        write_target(x,e,env,prepare(x,env,store(b,x,d),name),p.place,b.top,p.hi),
{
    reveal(named_place);
    earlier(p.before.code.len() as int,p.after,b,x,code,d);
    let s=store(b,x,d);
    reveal(named_access);
    let e=choose |e:Snapshot| #[trigger] moved(x,code,d,e,p.after.code.len() as int,p.lo)
        && place_pair(x,e.0,p.place)==Some((deref(env,s),text(x.l,vstd::utf8::encode_utf8(name))))
        && heap(x.l,e)==heap(x.l,d);
    materialized(p.after,b,x,s,e,env,name,p);
    e
}

proof fn append_prepared_target(x:Ctx,e:Snapshot,env:Ref,s:Store,names:Seq<String>,plan:Seq<Prepared>,top:int,base:int)
    requires 0<plan.len()<=names.len(),
        targets_ready(x,e,env,Seq::new((plan.len()-1) as nat,|j:int| prepare(x,env,s,names[j]@)),plan.drop_last(),top,plan.last().lo),
        write_target(x,e,env,prepare(x,env,s,names[plan.len()-1]@),plan.last().place,top,base),
        plan.last().lo<=base,
    ensures targets_ready(x,e,env,Seq::new(plan.len(),|j:int| prepare(x,env,s,names[j]@)),plan,top,base),
{
    let prior=Seq::new((plan.len()-1) as nat,|j:int| prepare(x,env,s,names[j]@));
    let targets=Seq::new(plan.len(),|j:int| prepare(x,env,s,names[j]@));
    assert forall |i:int| 0<=i<plan.len() implies write_target(x,e,env,targets[i],#[trigger] plan[i].place,top,base) by {
        if i<plan.len()-1 {
            assert(plan.drop_last()[i]==plan[i] && prior[i]==targets[i]);
            target_widen(x,e,env,targets[i],plan[i].place,top,plan.last().lo,base);
        } else { assert(plan[i]==plan.last()); }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn reach_prepared(a:Gen,located:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,env:Ref,
    names:Seq<String>,plan:Seq<Prepared>,base:int) -> (d:Snapshot)
    requires sane(a), prepared(a,located,names,plan,base), grows(located,b),
        starts(a.code.len() as int,b,x,code,c), literal_frame(x,b),
        binding("_ENV"@,b.scope.locals,x,store(b,x,c))==Some(env),
    ensures moved(x,code,c,d,located.code.len() as int,a.top), heap(x.l,d)==heap(x.l,c),
        targets_ready(x,d,env,Seq::new(plan.len(),|j:int| prepare(x,env,store(b,x,c),names[j]@)),plan,b.top,base),
    decreases plan.len(),
{
    hide(prefix);
    hide(prepared);
    hide(sane);
    hide(distinct);
    hide(grows);
    hide(later);
    let s=store(b,x,c);
    if plan.len()==0 {
        reveal(prepared);
        stayed(x,code,c,a.top);
        c
    } else {
        split_prepared(a,located,names,plan,base);
        let p=plan.last();
        let j=plan.len()-1;
        assert(0<=j<names.len()) by { reveal(prepared); }
        assert(grows(p.before,located)) by { reveal(named_place); }
        grown(p.before,located,b);
        let d=reach_prepared(a,p.before,b,x,code,c,env,names,plan.drop_last(),p.lo);
        snapshot_at(x,code,c,d,p.before.code.len() as int,a.top);
        prepare_growth(a,p.before,names,plan.drop_last(),p.lo);
        grown(a,p.before,b);
        later_scope(a,p.before);
        later_scope(p.before,b);
        assert(p.before.top<=p.lo) by { reveal(named_place); }
        assert(0<=b.top) by { reveal(sane); }
        assert(b.top<=x.l.regs.len()<=c.0.len()) by { reveal(starts); reveal(wired); reveal(serves); }
        same_store(b,x,c,d,a.top);
        continues(a,b,x,code,c,d,p.before.code.len() as int);
        let e=reach_named(b,x,code,d,env,names[j]@,p);
        reached_moved(x,code,c,d,e,p.before.code.len() as int,located.code.len() as int,a.top,p.lo);
        let prior=Seq::new(plan.drop_last().len(),|i:int| prepare(x,env,s,names[i]@));
        targets_moved(x,d,e,env,prior,plan.drop_last(),b.top,p.lo);
        append_prepared_target(x,e,env,s,names,plan,b.top,base);
        e
    }
}

#[verifier::spinoff_prover]
proof fn checked_prefix_growth(rhs:Gen,b:Gen,names:Seq<String>,plan:Seq<Prepared>,checks:Seq<CheckRange>,base:int,n:nat)
    requires sane(rhs), checked(rhs,b,names,plan,checks,base), n<=checks.len(),
    ensures grows(rhs,if n==0 {rhs} else {checks[n-1].after}),
    decreases n,
{
    hide(sane);
    hide(grows);
    hide(checked);
    hide(checked_store_words);
    if n==0 { same(rhs); }
    else {
        let i=n-1;
        let q=checks[i];
        let j=names.len()-n;
        let p=plan[j];
        checked_at(rhs,b,names,plan,checks,base,i);
        checked_prefix_growth(rhs,b,names,plan,checks,base,i as nat);
        checked_store_grows(q.before,q.after,names[j]@,p.place,p.key as int,base+j+1,base+j);
        grown(rhs,q.before,q.after);
    }
}

proof fn checked_growth(rhs:Gen,b:Gen,names:Seq<String>,plan:Seq<Prepared>,checks:Seq<CheckRange>,base:int)
    requires sane(rhs), checked(rhs,b,names,plan,checks,base),
    ensures grows(rhs,b),
{
    checked_end(rhs,b,names,plan,checks,base);
    checked_prefix_growth(rhs,b,names,plan,checks,base,checks.len());
}

proof fn checked_at(rhs:Gen,b:Gen,names:Seq<String>,plan:Seq<Prepared>,checks:Seq<CheckRange>,base:int,i:int)
    requires checked(rhs,b,names,plan,checks,base), 0<=i<checks.len(),
    ensures ({ let r=checks[i]; let j=names.len()-1-i; let p=plan[j];
        &&& r.before==if i==0 { rhs } else { checks[i-1].after }
        &&& checked_store_words(r.before,r.after,names[j]@,p.place,p.key as int,base+j+1,base+j)
    }),
{ reveal(checked); }

proof fn checked_end(rhs:Gen,b:Gen,names:Seq<String>,plan:Seq<Prepared>,checks:Seq<CheckRange>,base:int)
    requires checked(rhs,b,names,plan,checks,base),
    ensures checks.len()<=names.len()==plan.len(), b==if checks.len()==0 { rhs } else { checks.last().after },
{ reveal(checked); }

proof fn checked_from_steps(rhs:Gen,b:Gen,names:Seq<String>,plan:Seq<Prepared>,checks:Seq<CheckRange>,base:int)
    requires checks.len()<=names.len()==plan.len(), b==if checks.len()==0 { rhs } else { checks.last().after },
        forall |i:int| 0<=i<checks.len() ==> {
            let r=#[trigger] checks[i];
            let j=names.len()-1-i;
            let p=plan[j];
            &&& r.before==if i==0 { rhs } else { checks[i-1].after }
            &&& checked_store_words(r.before,r.after,names[j]@,p.place,p.key as int,base+j+1,base+j)
        },
    ensures checked(rhs,b,names,plan,checks,base),
{ reveal(checked); }

proof fn split_check(rhs:Gen,b:Gen,names:Seq<String>,plan:Seq<Prepared>,checks:Seq<CheckRange>,base:int)
    requires checked(rhs,b,names,plan,checks,base), checks.len()>0,
    ensures ({ let q=checks[0]; let j=names.len()-1; let p=plan[j];
        &&& q.before==rhs
        &&& checked_store_words(rhs,q.after,names[j]@,p.place,p.key as int,base+j+1,base+j)
        &&& checked(q.after,b,names.drop_last(),plan.drop_last(),checks.drop_first(),base)
    }),
{
    hide(checked);
    hide(checked_store_words);
    hide(check_range);
    hide(sane);
    hide(grows);
    hide(prefix);
    checked_at(rhs,b,names,plan,checks,base,0);
    checked_end(rhs,b,names,plan,checks,base);
    let q=checks[0];
    let tail=checks.drop_first();
    let ns=names.drop_last();
    let ps=plan.drop_last();
    if tail.len()==0 { assert(checks.last()==q); }
    else { assert(tail.last()==checks.last()); }
    assert forall |i:int| 0<=i<tail.len() implies {
        let r=#[trigger] tail[i];
        let j=ns.len()-1-i;
        let p=ps[j];
        &&& r.before==if i==0 { q.after } else { tail[i-1].after }
        &&& checked_store_words(r.before,r.after,ns[j]@,p.place,p.key as int,base+j+1,base+j)
    } by {
        let j=ns.len()-1-i;
        checked_at(rhs,b,names,plan,checks,base,i+1);
        assert(tail[i]==checks[i+1]);
        if i>0 { assert(tail[i-1]==checks[i]); }
        assert(ns[j]==names[j] && ps[j]==plan[j]);
    }
    checked_from_steps(q.after,b,ns,ps,tail,base);
}

proof fn checked_bounds(a:Gen,b:Gen,program:Gen,x:Ctx,name:Seq<char>,p:Place,key:int,temp:int,value:int)
    requires checked_store_words(a,b,name,p,key,temp,value), grows(b,program), serves(x,program), !(p is Local),
    ensures temp<x.l.regs.len(), grows(a,b),
{
    reveal(checked_store_words);
    let r=choose |r:CheckedWords| #[trigger] check_range(a,b,name,p,key,temp,value,r);
    reveal(check_range);
    reveal(pushed);
    reveal(grows);
    reveal(later);
    reveal(serves);
    emitted_store_word(r.checked,b,p,value);
}

proof fn stable_binding(g:Gen,x:Ctx,env:Ref,s:Store,t:Store)
    requires binding("_ENV"@,g.scope.locals,x,s)==Some(env), s.locals.len()==t.locals.len(),
        s.outside.len()==t.outside.len(),
    ensures binding("_ENV"@,g.scope.locals,x,t)==Some(env),
        env is Slot ==> 0<=env->Slot_0<t.locals.len(),
        env is Outside ==> 0<=env->Outside_0<t.outside.len(),
{ reveal(binding); }

closed spec fn global_trace(b:Gen,x:Ctx,code:Seq<u32>,start:Snapshot,count:nat,result:CheckedResult) -> bool
    decreases count,
{
    if count==0 { result.state==start && result.error.is_none() } else {
        exists |p:Place,temp:int,value:int,first:CheckedResult| #[trigger] ran_check(b,x,code,start,p,temp,value,first)
            && if first.error.is_some() { result==first }
            else { global_trace(b,x,code,first.state,(count-1) as nat,result) }
    }
}

proof fn trace_tail(b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,p:Place,temp:int,value:int,first:CheckedResult,n:nat,res:CheckedResult)
    requires n>0, ran_check(b,x,code,c,p,temp,value,first),
        if first.error.is_some() { res==first } else { global_trace(b,x,code,first.state,(n-1) as nat,res) },
    ensures global_trace(b,x,code,c,n,res),
{ reveal(global_trace); }

proof fn source_check(x:Ctx,env:Ref,ts:Seq<GlobalTarget>,vs:Seq<Value>,s:Store) -> (read:(Value,Store))
    requires ts.len()>0, checked_stores(x,env,ts,vs,s).is_some(),
    ensures get(x,deref(env,s),ts.last().key,s)==Some(read),
        if read.0 is Nil {
            let put_out=put(x,receiver(env,ts.last(),read.1),ts.last().key,vs.last(),read.1);
            &&& put_out.is_some()
            &&& checked_stores(x,env,ts,vs,s)==checked_stores(x,env,ts.drop_last(),vs.drop_last(),put_out.unwrap())
        } else { checked_stores(x,env,ts,vs,s)==Some((Outcome::Raised(already_defined(x,ts.last())),read.1)) },
{
    reveal(checked_stores);
    reveal(receiver);
    get(x,deref(env,s),ts.last().key,s).unwrap()
}

proof fn framed_len(x:Ctx,c:Snapshot,d:Snapshot,base:int)
    requires frame(x,c,d,base,0,false),
    ensures d.0.len()==c.0.len(),
{ reveal(frame); }

proof fn drop_targets(x:Ctx,c:Snapshot,d:Snapshot,env:Ref,ts:Seq<GlobalTarget>,plan:Seq<Prepared>,top:int,base:int)
    requires targets_ready(x,c,env,ts,plan,top,base), frame(x,c,d,base,0,false), x.l.regs.len()<=c.0.len(),
        ts.len()==plan.len()>0, capture::open_below(d.1,top),
    ensures targets_ready(x,d,env,ts.drop_last(),plan.drop_last(),top,base),
{
    targets_moved(x,c,d,env,ts,plan,top,base);
    reveal(targets_ready);
    assert forall |i:int| 0<=i<plan.drop_last().len() implies write_target(x,d,env,
        ts.drop_last()[i],#[trigger] plan.drop_last()[i].place,top,base) by {
        assert(ts.drop_last()[i]==ts[i] && plan.drop_last()[i]==plan[i]);
    }
}

#[verifier::spinoff_prover]
proof fn carry_checked_prefix(b:Gen,x:Ctx,c:Snapshot,d:Snapshot,env:Ref,ts:Seq<GlobalTarget>,plan:Seq<Prepared>,
    vs:Seq<Value>,base:int,temp:int)
    requires 0<=b.top<=base<=temp, b.top<=x.l.regs.len()<=c.0.len(), frame(x,c,d,temp,0,false),
        capture::open_below(d.1,b.top), binding("_ENV"@,b.scope.locals,x,store(b,x,c))==Some(env),
        targets_ready(x,c,env,ts,plan,b.top,base), vs.len()==plan.len()==ts.len()>0,
        forall |i:int| 0<=i<vs.len() ==> 0<=base+i<x.l.regs.len() && #[trigger] vs[i]==c.0[base+i],
        base+vs.len()<=temp && base+vs.len()<=x.l.regs.len(),
    ensures binding("_ENV"@,b.scope.locals,x,store(b,x,d))==Some(env),
        targets_ready(x,d,env,ts.drop_last(),plan.drop_last(),b.top,base),
        d.0.subrange(base,base+vs.len()-1)==vs.drop_last(),
{
    assert(d.0.len()==c.0.len());
    assert(store(b,x,c).locals.len()==b.top && store(b,x,d).locals.len()==b.top);
    stable_binding(b,x,env,store(b,x,c),store(b,x,d));
    previous_cells(x,c,d,base,temp);
    drop_targets(x,c,d,env,ts,plan,b.top,base);
    let n=vs.len()-1;
    assert(0<=base<=base+n<=d.0.len());
    assert(d.0.subrange(base,base+n) =~= vs.drop_last()) by {
        assert forall |i:int| 0<=i<n implies #[trigger] d.0[base+i]==vs[i] by {
            assert(!capture::open_slots(d.1).contains(base+i));
            assert(vs[i]==c.0[base+i]);
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn run_checks(rhs:Gen,end:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,env:Ref,names:Seq<String>,plan:Seq<Prepared>,
    checks:Seq<CheckRange>,base:int,ts:Seq<GlobalTarget>,vs:Seq<Value>) -> (res:CheckedResult)
    requires
        sane(rhs), sane(b), grows(end,b), checked(rhs,end,names,plan,checks,base),
        wired(rhs.code.len() as int,b,x,code,c), literal_frame(x,b), b.top<=base,
        binding("_ENV"@,b.scope.locals,x,store(b,x,c))==Some(env),
        names.len()==plan.len()==checks.len()==ts.len()==vs.len(), targets_ready(x,c,env,ts,plan,b.top,base),
        forall |i:int| 0<=i<names.len() ==> #[trigger] ts[i].name==names[i]@
            && ts[i].key==text(x.l,vstd::utf8::encode_utf8(ts[i].name)),
        forall |i:int| 0<=i<names.len() ==> plan[i].key<b.constants.len()
            && constant_key(b.constants[#[trigger] plan[i].key as int])==Key::Bytes(vstd::utf8::encode_utf8(names[i]@)),
        forall |i:int| 0<=i<vs.len() ==> 0<=base+i<x.l.regs.len() && #[trigger] vs[i]==c.0[base+i],
        checked_stores(x,env,ts,vs,store(b,x,c)).is_some(),
    ensures
        global_trace(b,x,code,c,names.len(),res), res.state.0.len()==c.0.len(),
        ({ let (o,s)=checked_stores(x,env,ts,vs,store(b,x,c)).unwrap();
            &&& store(b,x,res.state)==s
            &&& if o is Raised { res.error==Some(o->Raised_0) }
                else { res.error.is_none() && res.state.3==end.code.len() }
        }),
    decreases names.len(),
{
    hide(sane);
    hide(checked);
    hide(checked_store_words);
    hide(targets_ready);
    hide(ran_check);
    hide(global_trace);
    hide(prefix);
    hide(distinct);
    hide(grows);
    hide(later);
    if names.len()==0 {
        let res=CheckedResult {state:c,error:None};
        checked_end(rhs,end,names,plan,checks,base);
        reveal(global_trace);
        reveal(checked_stores);
        res
    } else {
        split_check(rhs,end,names,plan,checks,base);
        let q=checks[0];
        let j=names.len()-1;
        let p=plan[j];
        let value=base+j;
        let temp=value+1;
        let t=ts[j];
        let s=store(b,x,c);
        assert(t==ts.last() && vs[j]==vs.last());
        assert(write_target(x,c,env,t,p.place,base)) by { reveal(targets_ready); }
        assert(!(p.place is Local)) by { reveal(write_target); }
        checked_store_grows(rhs,q.after,names[j]@,p.place,p.key as int,temp,value);
        assert(sane(q.after)) by { reveal(grows); reveal(later); }
        checked_growth(q.after,end,names.drop_last(),plan.drop_last(),checks.drop_first(),base);
        grown(q.after,end,b);
        checked_bounds(rhs,q.after,b,x,names[j]@,p.place,p.key as int,temp,value);
        assert(0<=b.top) by { reveal(sane); }
        assert(x.l.regs.len()<=c.0.len()) by { reveal(wired); }
        target_widen(x,c,env,t,p.place,b.top,base,temp);
        assert(s.locals.len()==b.top && s.outside.len()==c.0.len()-x.l.regs.len());
        stable_binding(b,x,env,s,s);
        assert(t.name==names[j]@ && t.key==text(x.l,vstd::utf8::encode_utf8(t.name)));
        nonnegative_top(b);
        assert(b.top<=x.l.regs.len()<=c.0.len()) by { reveal(wired); }
        assert(s.locals.len()==b.top && s.outside.len()==c.0.len()-x.l.regs.len()) by { reveal(store); }
        assert(env is Slot ==> 0<=env->Slot_0<b.top) by { reveal(binding); }
        assert(env is Outside ==> 0<=env->Outside_0<c.0.len()-x.l.regs.len()) by { reveal(binding); }
        assert(constant_key(b.constants[p.key as int])==Key::Bytes(vstd::utf8::encode_utf8(t.name)));
        let read=source_check(x,env,ts,vs,s);
        let first=reached_check(rhs,q.after,b,x,code,c,env,t,p.place,p.key as int,temp,value,read);
        framed_len(x,c,first.state,temp);
        let res=if read.0 is Nil {
            let d=first.state;
            let u=store(b,x,d);
            assert(put(x,receiver(env,t,read.1),t.key,c.0[value],read.1)==Some(u));
            later_scope(rhs,q.after);
            later_scope(q.after,b);
            continues_wired(rhs,b,x,code,c,d,q.after.code.len() as int);
            carry_checked_prefix(b,x,c,d,env,ts,plan,vs,base,temp);
            let head=vs.drop_last();
            assert forall |i:int| 0<=i<head.len() implies 0<=base+i<x.l.regs.len() && #[trigger] head[i]==d.0[base+i] by {
                assert(d.0.subrange(base,base+vs.len()-1)[i]==d.0[base+i]);
            }
            assert forall |i:int| 0<=i<j implies #[trigger] ts.drop_last()[i].name==names.drop_last()[i]@
                && ts.drop_last()[i].key==text(x.l,vstd::utf8::encode_utf8(ts.drop_last()[i].name)) by {
                assert(ts.drop_last()[i]==ts[i] && names.drop_last()[i]==names[i]);
            }
            assert forall |i:int| 0<=i<plan.drop_last().len() implies plan.drop_last()[i].key<b.constants.len()
                && constant_key(b.constants[#[trigger] plan.drop_last()[i].key as int])==Key::Bytes(vstd::utf8::encode_utf8(names.drop_last()[i]@)) by {
                assert(plan.drop_last()[i]==plan[i] && names.drop_last()[i]==names[i]);
            }
            run_checks(q.after,end,b,x,code,d,env,names.drop_last(),plan.drop_last(),checks.drop_first(),base,ts.drop_last(),head)
        } else { first };
        trace_tail(b,x,code,c,p.place,temp,value,first,names.len(),res);
        res
    }
}

proof fn checked_locals(x:Ctx,env:Ref,ts:Seq<GlobalTarget>,vs:Seq<Value>,s:Store)
    requires checked_stores(x,env,ts,vs,s).is_some(),
    ensures expression_effect(s,checked_stores(x,env,ts,vs,s).unwrap().1),
        checked_stores(x,env,ts,vs,s).unwrap().0 is Normal || checked_stores(x,env,ts,vs,s).unwrap().0 is Raised,
    decreases ts.len(),
{
    reveal(checked_stores);
    if ts.len()>0 {
        let target=ts.last();
        let current=deref(env,s);
        let (v,t)=get(x,current,target.key,s).unwrap();
        if let Some(r)=field(current,target.key) { read_effect(x,r,s); }
        else { request_effect(x,Request::Index,seq![current,target.key],s); }
        if v is Nil {
            let tv=receiver(env,target,t);
            let u=put(x,tv,target.key,vs.last(),t).unwrap();
            if let Some(r)=field(tv,target.key) { field_put_keeps_frame(x,t,r,vs.last(),u); }
            else {
                let (_,h)=ask(Request::NewIndex,seq![tv,target.key,vs.last()],store_heap(t)).unwrap();
                reply_keeps_locals(t,h);
            }
            checked_locals(x,env,ts.drop_last(),vs.drop_last(),u);
            effect_trans(t,u,checked_stores(x,env,ts,vs,s).unwrap().1);
            effect_trans(s,t,checked_stores(x,env,ts,vs,s).unwrap().1);
        }
    }
}

pub(super) proof fn globals_keep_locals(names:Seq<String>,es:Seq<Expr>,g:Scope,x:Ctx,s:Store)
    ensures globals(names,es,g,x,s).is_some() ==> ({ let o=globals(names,es,g,x,s).unwrap();
        o.0==g && expression_effect(s,o.2) && (o.1 is Normal || o.1 is Raised) }),
{
    reveal(globals);
    if globals(names,es,g,x,s).is_some() {
        let env=binding("_ENV"@,g.locals,x,s).unwrap();
        let (vs,t)=given(es,names.len() as int,g,x,s).unwrap();
        given_locals(es,names.len() as int,g,x,s);
        checked_locals(x,env,Seq::new(names.len(),|i:int|prepare(x,env,s,names[i]@)),padded(vs,names.len() as int),t);
        effect_trans(s,t,globals(names,es,g,x,s).unwrap().2);
    }
}

proof fn prepared_key(a:Gen,located:Gen,b:Gen,names:Seq<String>,plan:Seq<Prepared>,base:int,i:int)
    requires prepared(a,located,names,plan,base), grows(located,b), 0<=i<plan.len(),
    ensures plan[i].key<b.constants.len(),
        constant_key(b.constants[plan[i].key as int])==Key::Bytes(vstd::utf8::encode_utf8(names[i]@)),
    decreases plan.len(),
{
    split_prepared(a,located,names,plan,base);
    let p=plan.last();
    reveal(named_place);
    if i==plan.len()-1 {
        reveal(grows);
        reveal(later);
        assert(plan[i]==p);
        assert(b.constants[p.key as int]==p.after.constants[p.key as int]);
    } else {
        grown(p.before,located,b);
        prepared_key(a,p.before,b,names,plan.drop_last(),p.lo,i);
        assert(plan.drop_last()[i]==plan[i]);
    }
}

// The whole compiled declaration: a mixed-machine prefix evaluates the
// operands and initializers; the word-decoded global trace then includes
// either the final store or the first reached, rejecting ERRNNIL.
closed spec fn observes_declaration(b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,count:nat,run:Run) -> bool {
    run.is_some() && exists |ready:Snapshot,res:CheckedResult|
        #![trigger reaches(x.l,code,c,ready),global_trace(b,x,code,ready,count,res)] {
        &&& reaches(x.l,code,c,ready)
        &&& global_trace(b,x,code,ready,count,res)
        &&& store(b,x,res.state)==run.unwrap().1
        &&& if run.unwrap().0 is Raised { res.error==Some(run.unwrap().0->Raised_0) }
            else { run.unwrap().0 is Normal && res.error.is_none() && res.state.3==b.code.len() }
    }
}

proof fn prepared_entry(a:Gen,located:Gen,rhs:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,
    names:Seq<String>,p:Seq<Prepared>,base:int,env:Ref) -> (d:Snapshot)
    requires sane(a), grows(a,b), grows(located,rhs), grows(rhs,b), prepared(a,located,names,p,base),
        names.len()==p.len(), a.top<=base, starts(a.code.len() as int,b,x,code,c), literal_frame(x,b),
        binding("_ENV"@,a.scope.locals,x,store(b,x,c))==Some(env),
    ensures starts(located.code.len() as int,rhs,x,code,d), reaches(x.l,code,c,d), d.0.len()==c.0.len(),
        store(rhs,x,d)==store(b,x,c),
        targets_ready(x,d,env,Seq::new(names.len(),|i:int|prepare(x,env,store(b,x,c),names[i]@)),p,b.top,base),
{
    grown(located,rhs,b);
    prepare_growth(a,located,names,p,base);
    grown(a,located,rhs);
    later_scope(a,b);
    later_scope(a,rhs);
    let d=reach_prepared(a,located,b,x,code,c,env,names,p,base);
    snapshot_at(x,code,c,d,located.code.len() as int,a.top);
    same_store(b,x,c,d,a.top);
    continues(a,b,x,code,c,d,located.code.len() as int);
    earlier(located.code.len() as int,rhs,b,x,code,d);
    assert(store(rhs,x,d)==store(b,x,c));
    d
}

proof fn nonnegative_top(a:Gen)
    requires sane(a),
    ensures 0<=a.top,
{ reveal(sane); }

closed spec fn rhs_values(x:Ctx,e:Snapshot,base:int,values:Seq<Value>) -> bool {
    &&& x.l.regs.len()<=e.0.len()
    &&& 0<=base && (values.len()>0 ==> base+values.len()<=x.l.regs.len())
    &&& forall |i:int| 0<=i<values.len() ==> e.0[base+i]==#[trigger] values[i]
}

proof fn rhs_value_at(x:Ctx,e:Snapshot,base:int,values:Seq<Value>,i:int)
    requires rhs_values(x,e,base,values), 0<=i<values.len(),
    ensures 0<=base+i<x.l.regs.len(), e.0[base+i]==values[i],
{
    reveal(rhs_values);
    assert(e.0[base+i]==values[i]);
}

proof fn initializer_segment(located:Gen,rhs:Gen,b:Gen,x:Ctx,code:Seq<u32>,d:Snapshot,es:Seq<Expr>,
    base:int,count:nat,vs:Seq<Value>,t:Store) -> (e:Snapshot)
    requires adjusted(located,rhs,es,base,count as int), grows(rhs,b), 0<=rhs.top<=base,
        starts(located.code.len() as int,rhs,x,code,d),
        given(es,count as int,located.scope,x,store(rhs,x,d))==Some((vs,t)),
    ensures moved(x,code,d,e,rhs.code.len() as int,base), reflects(b,x,e,t),
        rhs_values(x,e,base,padded(vs,count as int)),
{
    padded_len(vs,count as int);
    let e=adjusted_result(located,rhs,es,base,count as int,x,code,d,vs,t);
    assert(count>0 ==> base+count<=x.l.regs.len());
    snapshot_at(x,code,d,e,rhs.code.len() as int,base);
    later_scope(rhs,b);
    assert(reflects(b,x,e,t));
    reveal(rhs_values);
    assert forall |i:int| 0<=i<padded(vs,count as int).len() implies 0<=base+i<x.l.regs.len()
        && e.0[base+i]==#[trigger] padded(vs,count as int)[i] by {
        assert(base+i<base+count<=x.l.regs.len());
        assert(e.0[base+i]==padded(vs,count as int)[i]);
    }
    e
}

proof fn start_size(pc:int,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot)
    requires starts(pc,b,x,code,c),
    ensures x.l.regs.len()<=c.0.len(),
{ reveal(starts); }

proof fn rhs_reached(a:Gen,located:Gen,rhs:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,
    names:Seq<String>,es:Seq<Expr>,p:Seq<Prepared>,base:int,env:Ref,vs:Seq<Value>,t:Store) -> (e:Snapshot)
    requires sane(a), grows(a,b), grows(located,rhs), grows(rhs,b), prepared(a,located,names,p,base),
        names.len()==p.len(), a.top<=base, adjusted(located,rhs,es,base,names.len() as int),
        starts(a.code.len() as int,b,x,code,c), literal_frame(x,b),
        binding("_ENV"@,a.scope.locals,x,store(b,x,c))==Some(env),
        given(es,names.len() as int,a.scope,x,store(b,x,c))==Some((vs,t)),
    ensures
        starts(rhs.code.len() as int,b,x,code,e), reaches(x.l,code,c,e), store(b,x,e)==t, e.0.len()==c.0.len(),
        targets_ready(x,e,env,Seq::new(names.len(),|i:int|prepare(x,env,store(b,x,c),names[i]@)),p,b.top,base),
        rhs_values(x,e,base,padded(vs,names.len() as int)),
    {
    hide(sane);
    hide(prepared);
    hide(grows);
    hide(later);
    hide(prefix);
    hide(frame);
    hide(targets_ready);
    hide(starts);
    let s=store(b,x,c);
    let d=prepared_entry(a,located,rhs,b,x,code,c,names,p,base,env);
    start_size(located.code.len() as int,rhs,x,code,d);
    prepare_growth(a,located,names,p,base);
    later_scope(a,b);
    later_scope(a,located);
    later_scope(located,rhs);
    later_scope(rhs,b);
    nonnegative_top(a);
    assert(0<=rhs.top<=base);
    assert(given(es,names.len() as int,located.scope,x,store(rhs,x,d))==Some((vs,t)));
    let e=initializer_segment(located,rhs,b,x,code,d,es,base,names.len(),vs,t);
    snapshot_at(x,code,d,e,rhs.code.len() as int,base);
    join(x.l,code,c,d,e);
    continues(a,b,x,code,c,e,rhs.code.len() as int);
    let targets=Seq::new(names.len(),|i:int|prepare(x,env,s,names[i]@));
    assert(targets_ready(x,d,env,targets,p,b.top,base));
    targets_moved(x,d,e,env,targets,p,b.top,base);
    e
}

proof fn global_observation(b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot,ready:Snapshot,res:CheckedResult,count:nat,out:(Outcome,Store))
    requires reaches(x.l,code,c,ready), global_trace(b,x,code,ready,count,res), store(b,x,res.state)==out.1,
        out.0 is Normal || out.0 is Raised,
        if out.0 is Raised { res.error==Some(out.0->Raised_0) }
        else { res.error.is_none() && res.state.3==b.code.len() },
    ensures observes_declaration(b,x,code,c,count,Some(out)),
{ reveal(observes_declaration); }

proof fn global_inputs(body:Block,names:Vec<String>,es:Vec<Expr>,g:Scope,x:Ctx,s:Store)
    -> (input:(Ref,Seq<Value>,Store))
    requires body@==seq![Stmt::Global(names,es)], s.locals.len()<=usize::MAX, block_run(body,g,x,s).is_some(),
        capture::open_below(s.log,s.locals.len() as int),
    ensures ({ let (env,vs,t)=input;
        &&& binding("_ENV"@,g.locals,x,s)==Some(env)
        &&& given(es@,names@.len() as int,g,x,s)==Some((vs,t))
        &&& checked_stores(x,env,Seq::new(names@.len(),|i:int|prepare(x,env,s,names@[i]@)),
            padded(vs,names@.len() as int),t)==block_run(body,g,x,s)
        &&& block_run(body,g,x,s).unwrap().0 is Normal || block_run(body,g,x,s).unwrap().0 is Raised
    }),
{
    global_block_view(body,names,es,g,x,s);
    globals_keep_locals(names@,es@,g,x,s);
    reveal(globals);
    let env=binding("_ENV"@,g.locals,x,s).unwrap();
    let (vs,t)=given(es@,names@.len() as int,g,x,s).unwrap();
    (env,vs,t)
}

proof fn grown_sane(a:Gen,b:Gen)
    requires grows(a,b),
    ensures sane(b),
{ reveal(grows); reveal(later); }

proof fn store_shape(b:Gen,x:Ctx,c:Snapshot,e:Snapshot)
    requires e.0.len()==c.0.len(), 0<=b.top<=x.l.regs.len()<=c.0.len(),
    ensures store(b,x,e).locals.len()==store(b,x,c).locals.len(),
        store(b,x,e).outside.len()==store(b,x,c).outside.len(),
{ reveal(store); }

proof fn store_level_bound(a:Gen,b:Gen,x:Ctx,code:Seq<u32>,c:Snapshot)
    requires sane(a), grows(a,b), starts(a.code.len() as int,b,x,code,c),
    ensures store(a,x,c).locals.len()<=255,
{
    later_scope(a,b);
    nonnegative_top(a);
    reveal(starts);
    reveal(serves);
    reveal(store);
}

proof fn global_words_refine_block(a:Gen,b:Gen,names:Vec<String>,es:Vec<Expr>,body:Block,
    x:Ctx,code:Seq<u32>,c:Snapshot)
    requires sane(a), declaration_words(a,b,names@,es@), body@==seq![Stmt::Global(names,es)],
        starts(a.code.len() as int,b,x,code,c), literal_frame(x,b),
        block_run(body,a.scope,x,store(a,x,c)).is_some(),
    ensures observes_declaration(b,x,code,c,names@.len(),block_run(body,a.scope,x,store(a,x,c))),
{
    hide(sane);
    hide(grows);
    hide(later);
    hide(prefix);
    hide(frame);
    hide(checked);
    hide(prepared);
    hide(targets_ready);
    reveal(declaration_words);
    let (p,located,rhs,checks,base)=choose |p:Seq<Prepared>,located:Gen,rhs:Gen,checks:Seq<CheckRange>,base:int|
        #![trigger prepared(a,located,names@,p,base),checked(rhs,b,names@,p,checks,base)] {
        &&& a.top<=base && p.len()==checks.len()==names@.len()
        &&& prepared(a,located,names@,p,base)
        &&& grows(located,rhs) && adjusted(located,rhs,es@,base,names@.len() as int)
        &&& checked(rhs,b,names@,p,checks,base)
    };
    prepare_growth(a,located,names@,p,base);
    grown(a,located,rhs);
    grown_sane(a,rhs);
    grown_sane(a,b);
    checked_growth(rhs,b,names@,p,checks,base);
    grown(located,rhs,b);
    later_scope(a,b);
    later_scope(a,rhs);
    let s=store(b,x,c);
    store_level_bound(a,b,x,code,c);
    let (env,vs,t)=global_inputs(body,names,es,a.scope,x,s);
    let ts=Seq::new(names@.len(),|i:int|prepare(x,env,s,names@[i]@));
    let values=padded(vs,names@.len() as int);
    padded_len(vs,names@.len() as int);
    let e=rhs_reached(a,located,rhs,b,x,code,c,names@,es@,p,base,env,vs,t);
    nonnegative_top(a);
    assert(0<=b.top<=x.l.regs.len()<=c.0.len()) by { reveal(starts); }
    store_shape(b,x,c,e);
    assert(t.locals.len()==s.locals.len() && t.outside.len()==s.outside.len());
    stable_binding(b,x,env,s,t);
    assert forall |i:int| 0<=i<names@.len() implies #[trigger] ts[i].name==names@[i]@
        && ts[i].key==text(x.l,vstd::utf8::encode_utf8(ts[i].name)) by { reveal(prepare); }
    assert forall |i:int| 0<=i<names@.len() implies p[i].key<b.constants.len()
        && constant_key(b.constants[#[trigger] p[i].key as int])==Key::Bytes(vstd::utf8::encode_utf8(names@[i]@)) by {
        prepared_key(a,located,b,names@,p,base,i);
    }
    assert(targets_ready(x,e,env,ts,p,b.top,base));
    assert(checked_stores(x,env,ts,values,store(b,x,e)).is_some());
    assert forall |i:int| 0<=i<values.len() implies 0<=base+i<x.l.regs.len() && #[trigger] values[i]==e.0[base+i] by {
        rhs_value_at(x,e,base,values,i);
    };
    same(b);
    let res=run_checks(rhs,b,b,x,code,e,env,names@,p,checks,base,ts,values);
    let out=block_run(body,a.scope,x,s).unwrap();
    assert(store(b,x,res.state)==out.1);
    global_observation(b,x,code,c,e,res,names@.len(),out);
}

} // verus!
