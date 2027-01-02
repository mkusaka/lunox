//! E-Vararg.one/open: classify count errors separately from open spill.
use super::*;

#[path = "../../src/kernels/vararg_count.rs"]
mod count;
#[path = "../../src/kernels/stack_limit.rs"]
mod stack_limit;

verus! {
enum VarargRead { Values(Seq<Value>), InvalidCount, NotTable, SpillLimit }

// Distinguish an open resource failure from the count validation that
// must precede even a fixed request for one value.
spec fn requested(values:Option<Seq<Value>>,is_table:bool,open:bool,budget:int) -> VarargRead {
    match values {
        Some(vs) => if open && vs.len()>budget {VarargRead::SpillLimit}
            else if open || vs.len()==0 {VarargRead::Values(vs)} else {VarargRead::Values(vs.take(1))},
        None => if is_table {VarargRead::InvalidCount} else {VarargRead::NotTable},
    }
}

spec fn source_vararg(g:Scope,l:Layout,s:Store,open:bool,budget:int) -> VarargRead {
    requested(extra_values(g,l,s),g.flags==2 && 0<=g.fixed<s.locals.len() && s.locals[g.fixed] is Table,open,budget)
}

spec fn word_vararg(l:Layout,d:Snapshot,w:u32,budget:int) -> VarargRead {
    requested(super::super::variadic::bulk(&l,d.0,d.1,w), w&32768u32!=0 && 0<=b_of(w)<d.0.len()
        && d.0[b_of(w)] is Table,c_of(w)==0,budget)
}

proof fn classify_word(a:Gen,b:Gen,x:Ctx,d:Snapshot,dest:int,count:int,budget:int)
    requires emitted(a,b,80,dest,a.scope.fixed,count,a.scope.flags==2),
        hidden_args(a.scope,x.l) || (a.scope.flags==2 && !x.l.hidden && a.scope.fixed==x.l.fixed
            && 0<=a.scope.fixed<store(a,x,d).locals.len() && a.scope.fixed<x.l.regs.len()),
        0<=a.top<=x.l.regs.len()<=d.0.len(), count==0 || count==2,
    ensures word_vararg(x.l,d,b.code.last(),budget)==source_vararg(a.scope,x.l,store(a,x,d),count==0,budget),
{
    reveal(emitted);
    reveal(word);
    reveal(extra_values);
    reveal(hidden_args);
    reveal(store);
    let w=b.code.last();
    assert(b_of(w)==a.scope.fixed);
    if a.scope.flags==2 { assert(store(a,x,d).locals[a.scope.fixed]==d.0[a.scope.fixed]); }
}

proof fn ordinary_vararg(g:Scope,x:Ctx,s:Store,budget:int)
    ensures ({
        let fixed=source_vararg(g,x.l,s,false,budget);
        let open=source_vararg(g,x.l,s,true,budget);
        &&& fixed is Values ==> eval(Expr::Vararg,g,x,s)==Some((first_result(fixed->Values_0),s))
        &&& open is Values ==> eval_all(Expr::Vararg,g,x,s)==Some((open->Values_0,s))
        &&& fixed is InvalidCount ==> eval(Expr::Vararg,g,x,s).is_none()
        &&& open is InvalidCount ==> eval_all(Expr::Vararg,g,x,s).is_none()
    }),
{
    reveal_with_fuel(eval,2);
    reveal_with_fuel(eval_all,2);
    reveal(first_result);
    if let Some(vs)=extra_values(g,x.l,s) {
        if vs.len()>0 { assert(vs.take(1)[0]==vs[0]); }
    }
}

proof fn vararg_outcomes(a:Gen,b:Gen,x:Ctx,d:Snapshot,dest:int,count:int,budget:int)
    requires emitted(a,b,80,dest,a.scope.fixed,count,a.scope.flags==2),
        hidden_args(a.scope,x.l) || (a.scope.flags==2 && !x.l.hidden && a.scope.fixed==x.l.fixed
            && 0<=a.scope.fixed<store(a,x,d).locals.len() && a.scope.fixed<x.l.regs.len()),
        0<=a.top<=x.l.regs.len()<=d.0.len(), count==0 || count==2,
    ensures ({
        let s=store(a,x,d);
        let out=word_vararg(x.l,d,b.code.last(),budget);
        &&& out==source_vararg(a.scope,x.l,s,count==0,budget)
        &&& count==2 && out is Values ==> eval(Expr::Vararg,a.scope,x,s)==Some((first_result(out->Values_0),s))
        &&& count==0 && out is Values ==> eval_all(Expr::Vararg,a.scope,x,s)==Some((out->Values_0,s))
        &&& count==2 && out is InvalidCount ==> eval(Expr::Vararg,a.scope,x,s).is_none()
        &&& count==0 && out is InvalidCount ==> eval_all(Expr::Vararg,a.scope,x,s).is_none()
    }),
{
    classify_word(a,b,x,d,dest,count,budget);
    ordinary_vararg(a.scope,x,store(a,x,d),budget);
}

enum Admission { Read(usize), InvalidCount, SpillLimit }

spec fn admission(out:VarargRead) -> Admission {
    match out {
        VarargRead::Values(vs)=>Admission::Read(vs.len() as usize),
        VarargRead::SpillLimit=>Admission::SpillLimit,
        _=>Admission::InvalidCount,
    }
}

// Same count selector and full-activation budget as expand_varargs.
// The adapter has already checked that its receiver is a table.
fn admit_named(l:&Layout,log:&Vec<Entry>,id:usize,open:bool,live:usize,limit:usize) -> (out:Admission)
    ensures out==admission(requested(super::super::variadic::packed(l,log@,Value::Table(id)),true,open,limit as int-live)),
{
    proof { super::super::variadic::packed_count(l,log@,id); }
    let got=crate::bindings::lookup(log,Address {table:id,key:Value::Text(l.n_token,1)});
    let Value::Int(n)=got else { return Admission::InvalidCount; };
    let Some(k)=count::vararg_count(n,if open { None } else { Some(1) })
        else { return Admission::InvalidCount; };
    if open && !stack_limit::stack_fits(live,k,limit) { Admission::SpillLimit }
    else { Admission::Read(k) }
}

// Invalid n is not a missing reply. This is the one named assumption
// to replace when the source raised-error adapter can see the fault.
closed spec fn invalid_named_count_raises(out:VarargRead,at:int,raised:Option<(int,Seq<u8>)>) -> bool {
    out is InvalidCount ==> raised==Some((at,vstd::utf8::encode_utf8("vararg table has no proper 'n'"@)))
}

proof fn fetched_vararg(a:Gen,b:Gen,x:Ctx,d:Snapshot,code:Seq<u32>,dest:int,count:int,live:usize,limit:usize,
    raised:Option<(int,Seq<u8>)>)
    requires emitted(a,b,80,dest,a.scope.fixed,count,a.scope.flags==2), count==0 || count==2,
        hidden_args(a.scope,x.l) || (a.scope.flags==2 && !x.l.hidden && a.scope.fixed==x.l.fixed
            && 0<=a.scope.fixed<a.top && a.scope.fixed<x.l.regs.len() && d.0[a.scope.fixed] is Table),
        0<=dest<x.l.regs.len()<=d.0.len(), 0<=a.top<=x.l.regs.len(),
        0<d.3<code.len() && d.3==a.code.len() && code[d.3]==b.code.last() && tag(code[0])==83,
        invalid_named_count_raises(source_vararg(a.scope,x.l,store(a,x,d),count==0,limit as int-live),d.3,raised),
    ensures ({
        let s=store(a,x,d);
        match word_vararg(x.l,d,code[d.3],limit as int-live) {
            VarargRead::Values(vs) if count==2 => {
                let v=first_result(vs);
                &&& eval(Expr::Vararg,a.scope,x,s)==Some((v,s))
                &&& reaches(x.l,code,d,(d.0.update(dest,v),d.1,d.2,d.3+1))
            },
            VarargRead::Values(vs) => {
                &&& eval_all(Expr::Vararg,a.scope,x,s)==Some((vs,s))
                &&& live+vs.len()<=limit
                &&& open_step(x.l,d,code,None).is_some()
                &&& {
                    let (e,top)=open_step(x.l,d,code,None).unwrap();
                    e.3==d.3+1 && open_values(x.l,e,dest,top)==vs && store(a,x,e).outside==s.outside
                }
            },
            VarargRead::InvalidCount => raised==Some((d.3,vstd::utf8::encode_utf8("vararg table has no proper 'n'"@))),
            VarargRead::SpillLimit => count==0 && live+super::super::variadic::bulk(&x.l,d.0,d.1,code[d.3]).unwrap().len()>limit,
            VarargRead::NotTable => false,
        }
    }),
{
    let budget=limit as int-live;
    vararg_outcomes(a,b,x,d,dest,count,budget);
    reveal(invalid_named_count_raises); reveal(emitted); reveal(word); reveal(hidden_args);
    let w=code[d.3];
    let args=super::super::variadic::bulk(&x.l,d.0,d.1,w);
    if let VarargRead::Values(vs)=word_vararg(x.l,d,w,budget) {
        let all=args.unwrap();
        if count==2 {
            assert(valid(&x.l,d.0,d.1,d.2,d.3,code));
            super::super::variadic::one_value(&x.l,d.0,d.1,w,all);
            reveal(first_result);
            if all.len()>0 { assert(vs[0]==all[0]); }
            once(x.l,code,d);
        } else {
            let (e,t)=open_step(x.l,d,code,None).unwrap();
            open_reconstruct(x.l,e,dest,vs);
            assert(e.0.skip(x.l.regs.len() as int) =~= d.0.skip(x.l.regs.len() as int));
        }
    }
}

// The preceding fixed CALL adjusts results in scratch slots, not in the
// live local prefix. Its reply still edits any registered captured cell.
closed spec fn call_before_vararg(a:Gen,b:Gen,x:Ctx,c:Snapshot,code:Seq<u32>,dest:int,count:int,h:Heap) -> bool {
    let w=code[c.3];
    let s=store(a,x,c);
    &&& reflects(a,x,c,s) && 0<=c.3 && c.3+1==a.code.len()<code.len() && tag(code[0])==83
    &&& tag(w)==68 && a.top<=a_of(w) && 0<b_of(w) && 0<c_of(w)
    &&& a_of(w)+b_of(w)<=x.l.regs.len() && a_of(w)+c_of(w)-1<=x.l.regs.len()
    &&& ({let reply=ask(Request::Call(c_of(w)-1),c.0.subrange(a_of(w),a_of(w)+b_of(w)),store_heap(s));
        reply.is_some() && reply.unwrap().1==h})
    &&& emitted(a,b,80,dest,a.scope.fixed,count,a.scope.flags==2)
    &&& a.top<=dest<x.l.regs.len() && code[a.code.len() as int]==b.code.last()
}

proof fn reached_vararg_reply(a:Gen,b:Gen,x:Ctx,c:Snapshot,code:Seq<u32>,dest:int,count:int,h:Heap,vs:Seq<Value>)
    requires call_before_vararg(a,b,x,c,code,dest,count,h),
        extra_values(a.scope,x.l,reply_store(store(a,x,c),h))==Some(vs),
    ensures ({let d=answered(x.l,c,code); let s=reply_store(store(a,x,c),h);
        &&& reaches(x.l,code,c,d) && d.3==a.code.len() && store(a,x,d)==s
        &&& 0<=a.top<=x.l.regs.len()<=d.0.len()
        &&& (hidden_args(a.scope,x.l) || (a.scope.flags==2 && !x.l.hidden && a.scope.fixed==x.l.fixed
            && 0<=a.scope.fixed<a.top && a.scope.fixed<x.l.regs.len() && d.0[a.scope.fixed] is Table))
    }),
{
    let w=code[c.3];
    let s=store(a,x,c);
    let args=c.0.subrange(a_of(w),a_of(w)+b_of(w));
    reveal(reflects); reveal(store); reveal(super::super::capture::open_below);
    let results=ask(Request::Call(c_of(w)-1),args,store_heap(s)).unwrap().0;
    fixed_answer_agrees(x.l,c,code,s,args,results,h);
    let d=answered(x.l,c,code);
    assert(x.l.regs.len()<=d.0.len()) by { reveal(answered); reveal(place_reply); }
    let t=reply_store(s,h);
    reveal(reply_store);
    assert(store(a,x,d)==t);
    reveal(extra_values);
    if !hidden_args(a.scope,x.l) {
        super::super::variadic::packed_receiver(&x.l,t.log,t.locals[a.scope.fixed]);
        assert(t.locals[a.scope.fixed]==d.0[a.scope.fixed]);
    }
}

// E-Vararg.one: use the refreshed caller, including an open cell that a
// preceding reply edited, and then write the first result (or nil).
proof fn vararg_one_after_reply(a:Gen,b:Gen,x:Ctx,c:Snapshot,code:Seq<u32>,dest:int,h:Heap,vs:Seq<Value>)
    requires call_before_vararg(a,b,x,c,code,dest,2,h),
        extra_values(a.scope,x.l,reply_store(store(a,x,c),h))==Some(vs),
    ensures ({let d=answered(x.l,c,code); let s=reply_store(store(a,x,c),h); let v=first_result(vs);
        let e=(d.0.update(dest,v),d.1,d.2,d.3+1);
        eval(Expr::Vararg,a.scope,x,s)==Some((v,s)) && reaches(x.l,code,c,e) && store(a,x,e)==s
    }),
{
    reached_vararg_reply(a,b,x,c,code,dest,2,h,vs);
    reveal(call_before_vararg);
    reveal(invalid_named_count_raises);
    let d=answered(x.l,c,code);
    let w=code[d.3];
    classify_word(a,b,x,d,dest,2,0);
    fetched_vararg(a,b,x,d,code,dest,2,0,0,None);
    reveal(first_result);
    if vs.len()>0 { assert(vs.take(1)[0]==vs[0]); }
    let e=(d.0.update(dest,first_result(vs)),d.1,d.2,d.3+1);
    join(x.l,code,c,d,e);
    reveal(store);
    assert(e.0.take(a.top) =~= d.0.take(a.top));
    assert(e.0.skip(x.l.regs.len() as int) =~= d.0.skip(x.l.regs.len() as int));
}

// E-Vararg.open: the refreshed store determines both the elements and n.
// The open window is observable to the next consumer, not yet closed.
proof fn vararg_open_after_reply(a:Gen,b:Gen,x:Ctx,c:Snapshot,code:Seq<u32>,dest:int,h:Heap,vs:Seq<Value>,live:usize,limit:usize)
    requires call_before_vararg(a,b,x,c,code,dest,0,h), live+vs.len()<=limit,
        extra_values(a.scope,x.l,reply_store(store(a,x,c),h))==Some(vs),
    ensures ({let d=answered(x.l,c,code); let s=reply_store(store(a,x,c),h);
        &&& eval_all(Expr::Vararg,a.scope,x,s)==Some((vs,s)) && reaches(x.l,code,c,d)
        &&& open_step(x.l,d,code,None).is_some()
        &&& { let (e,top)=open_step(x.l,d,code,None).unwrap();
            open_values(x.l,e,dest,top)==vs && e.3==d.3+1 && store(a,x,e)==s
        }
    }),
{
    reached_vararg_reply(a,b,x,c,code,dest,0,h,vs);
    reveal(call_before_vararg);
    reveal(invalid_named_count_raises);
    let d=answered(x.l,c,code);
    classify_word(a,b,x,d,dest,0,limit as int-live);
    fetched_vararg(a,b,x,d,code,dest,0,live,limit,None);
    let (e,top)=open_step(x.l,d,code,None).unwrap();
    reveal(open_step); reveal(store); reveal(emitted); reveal(word);
    assert(e.0.take(a.top) =~= d.0.take(a.top));
}
}
