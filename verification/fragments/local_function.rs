//! The fresh local is in scope at closure creation, and is the cell written.
use super::*;
use super::super::closure_lowering::{binds_child_slot,binds_named_slot,child_slot_layout,named_slot_exact};
use super::super::child_prototype::{child_index,make_source_closure,source_closure_effect,source_closure_log};
use super::super::function_body::{body_adjustment,body_returns,compiled_block_returns,function_body_words};
use crate::bindings::capture;
use crate::lowering::fixed::sequence::upvalues;

#[path = "../../src/kernels/local_function.rs"]
pub(super) mod kernels;

verus! {

pub(super) closed spec fn local_definition(name:String,rhs:Expr,g:Scope,x:Ctx,s:Store) -> Step {
    if rhs is Function {
        let base=s.locals.len() as int;
        let h=bound(g,seq![name],base);
        let reserved=Store {locals:s.locals.push(Value::Nil),..s};
        match make_source_closure(x,reserved) {
            Some((value,next)) => Some((h,Outcome::Normal,Store {locals:next.locals.update(base,value),..next})),
            None => None,
        }
    } else { None }
}

pub(super) proof fn vararg_plan_definition(name:String,rhs:Expr,g:Scope,x:Ctx,s:Store)
    ensures local_definition(name,rhs,g,x,s)==if rhs is Function {
        let base=s.locals.len() as int;
        let h=bound(g,seq![name],base);
        let reserved=Store{locals:s.locals.push(Value::Nil),..s};
        match eval(rhs,h,x,reserved) {
            Some((value,next))=>Some((h,Outcome::Normal,Store{locals:next.locals.update(base,value),..next})),
            None=>None,
        }
    } else {None},
{ reveal(local_definition); }

pub(super) proof fn local_preserves_closing(name:String,rhs:Expr,g:Scope,x:Ctx,s:Store)
    requires local_definition(name,rhs,g,x,s).is_some(),
    ensures no_live_exit(s,local_definition(name,rhs,g,x,s).unwrap().2),
        local_definition(name,rhs,g,x,s).unwrap().1 is Normal,
{
    reveal(local_definition);
    let reserved=Store {locals:s.locals.push(Value::Nil),..s};
    source_closure_effect(x,reserved);
    reveal(no_live_exit);
}

proof fn local_scope(a:Gen,reserved:Gen,b:Gen,name:String)
    requires binds_child_slot(a,reserved,name@), grows(reserved,b), 0<=a.top<255,
        reserved.scope.locals==a.scope.locals.push((name,a.top as usize)), b.top<=b.stack,
    ensures entered(a,b), housed(a,b), a.exits==b.exits,
        b.scope==bound(a.scope,seq![name],a.top), b.top==a.top+1, a.code==reserved.code,
{
    child_slot_layout(a,reserved,name@);
    reveal(grows);
    reveal(later);
    reveal(entered);
    reveal(housed);
    reveal(bound);
    let names=seq![name];
    assert(Seq::new(names.len(),|i:int| (names[i],(a.top+i) as usize)) =~= seq![(name,a.top as usize)]);
    assert(b.scope.locals =~= bound(a.scope,names,a.top).locals);
    assert(prefix(a.constants,b.constants) && prefix(a.captured,b.captured));
    assert(prefix(a.scope.locals,b.scope.locals));
}

#[verifier::spinoff_prover]
pub(super) proof fn installed_local(a:Gen,reserved:Gen,b:Gen,name:String,rhs:Expr)
    requires rhs is Function, sane(a), binds_child_slot(a,reserved,name@), binds_named_slot(a,reserved,name),
        grows(reserved,b), a.top<b.stack,
        emits(reserved,b,rhs,a.top,255,true),
    ensures entered(a,b), housed(a,b), a.exits==b.exits, a.goto_sites==b.goto_sites,
        steps(a,b,one(Stmt::LocalFunction(name,rhs),a.scope)),
{
    child_slot_layout(a,reserved,name@);
    reveal(grows);
    reveal(later);
    named_slot_exact(a,reserved,name);
    local_scope(a,reserved,b,name);
    let st=Stmt::LocalFunction(name,rhs);
    let act=one(st,a.scope);
    assert forall |x:Ctx,code:Seq<u32>,c:Snapshot,to:int| #[trigger] halts(a,b,x,code,c,to)
        && act(x,store(a,x,c)).is_some() implies stepped(a,b,x,code,c,to,act(x,store(a,x,c)).unwrap()) by {
        plain(a,b,x,code,c,to);
        begins_frame(a.code.len() as int,b,x,code,c);
        let s=store(a,x,c);
        assert(s.locals.len()==a.top) by { reveal(store); reveal(starts); reveal(wired); }
        let target=act(x,s).unwrap();
        assert(act(x,s)==local_definition(name,rhs,a.scope,x,s)) by {
            reveal(one); reveal(stmt_step); reveal(step_in);
        }
        let seed=Store {locals:s.locals.push(Value::Nil),..s};
        let (value,next)=make_source_closure(x,seed).unwrap();
        assert(target==(b.scope,Outcome::Normal,Store {locals:next.locals.update(a.top,value),..next})) by {
            reveal(local_definition);
        }
        let m=meaning(rhs,reserved.scope);
        let old=store(b,x,c);
        assert(old.locals.len()==seed.locals.len());
        let out=(value,Store {locals:old.locals,..next});
        assert(m(x,old)==Some(out));
        let d=run(a.code.len() as int,b,m,a.top,255,true,x,code,c);
        assert(old.locals.update(a.top,value) =~= seed.locals.update(a.top,value));
        assert(ended(b,x,code,c,d,target.2));
        witness(a,b,x,code,c,d,Outcome::Normal,target.2,to);
    }
}

// A capture of this name resolves to the prebound cell, regardless of
// the old contents of that cell when CLOSURE creates the value.
proof fn recursive_cell(a:Gen,reserved:Gen,name:Seq<char>,parent:Seq<String>,d:crate::lowering::fixed::sequence::Upvalue)
    requires binds_child_slot(a,reserved,name), 0<=a.top<255, upvalues::selects(reserved.scope.locals,parent,name,d),
    ensures d.in_stack && d.index==a.top,
{
    super::super::closure_lowering::child_slot_is_visible(a,reserved,name);
    upvalues::selected_local(reserved.scope.locals,parent,name,d,a.top as usize);
}

proof fn defined_fresh(name:String,rhs:Expr,g:Scope,x:Ctx,s:Store)
    requires rhs is Function, s.id<usize::MAX, s.locals.len()<usize::MAX,
        capture::open_below(source_closure_log(x,s.id,s.log),s.locals.len() as int+1),
    ensures stmt_step(Stmt::LocalFunction(name,rhs),g,x,s)==Some((bound(g,seq![name],s.locals.len() as int),
        Outcome::Normal,Store {locals:s.locals.push(Value::Closure(s.id,child_index(x,s.id))),
            log:source_closure_log(x,s.id,s.log),id:(s.id+1) as usize,..s})),
{
    reveal(local_definition);
    reveal(eval);
    let value=Value::Closure(s.id,child_index(x,s.id));
    assert(s.locals.push(Value::Nil).update(s.locals.len() as int,value) =~= s.locals.push(value));
    reveal(stmt_step);
    local_preserves_closing(name,rhs,g,x,s);
}

pub(super) proof fn return_bound(ret:Vec<Expr>,name:String,g:Scope,x:Ctx,s:Store,base:int,value:Value)
    requires ret@==seq![Expr::Var(name)], 0<=base<s.locals.len()<=usize::MAX, s.locals[base]==value,
        lookup(g.locals,name@,g.locals.len())==Some(base as usize),
    ensures stmt_step(Stmt::Return(ret),g,x,s)==Some((g,Outcome::Returned(seq![value],s.locals),s)),
{
    let e=Expr::Var(name);
    let r=Ref::Slot(base);
    assert(binding(name@,g.locals,x,s)==Some(r)) by { reveal(binding); }
    assert(place_of(e,g,x,s)==Some((r,s))) by { reveal(place_of); reveal(variable); }
    assert(read_ref(x,r,s)==Some((value,s))) by { reveal(read_ref); reveal(deref); }
    assert(eval(e,g,x,s)==Some((value,s))) by { reveal(eval); }
    assert(argument_values(ret@,g,x,s)==Some((seq![value],s))) by {
        reveal(argument_values);
        reveal_with_fuel(evals,2);
    }
    reveal(stmt_step);
}

// Ordinary source witness: a declaration followed by `return f`
// returns the new identity, not the previous binding with the same name.
proof fn declared_value_returned(block:Block,name:String,rhs:Expr,ret:Vec<Expr>,g:Scope,x:Ctx,s:Store)
    requires rhs is Function, ret@==seq![Expr::Var(name)],
        block@==seq![Stmt::LocalFunction(name,rhs),Stmt::Return(ret)],
        s.id<usize::MAX, s.locals.len()<usize::MAX, !close_pending(s.log,s.locals.len() as int),
        capture::open_below(source_closure_log(x,s.id,s.log),s.locals.len() as int+1),
    ensures ({ let v=Value::Closure(s.id,child_index(x,s.id));
        &&& linear_block_run(block,g,x,s).is_some()
        &&& block_run(block,g,x,s)==Some((Outcome::Returned(seq![v],s.locals.push(v)),
            Store {log:source_closure_log(x,s.id,s.log),id:(s.id+1) as usize,..s})) }),
{
    let base=s.locals.len() as int;
    let head=Stmt::LocalFunction(name,rhs);
    let tail=Stmt::Return(ret);
    let h=bound(g,seq![name],base);
    let value=Value::Closure(s.id,child_index(x,s.id));
    let t=Store {locals:s.locals.push(value),log:source_closure_log(x,s.id,s.log),id:(s.id+1) as usize,..s};
    reveal(bound);
    let added=Seq::new(1,|i:int| (seq![name][i],(base+i) as usize));
    assert(added =~= seq![(name,base as usize)]);
    assert(h.locals =~= g.locals.push((name,base as usize)));
    assert(lookup(h.locals,name@,h.locals.len())==Some(base as usize));
    defined_fresh(name,rhs,g,x,s);
    return_bound(ret,name,h,x,t,base,value);
    singleton_run(head,g,x,s);
    assert(block@.drop_last() =~= seq![head]);
    reveal_with_fuel(stmt_run,1);
    reveal(linear_block_run);
    reveal(run_block);
    reveal(clip);
    assert(t.locals.take(base) =~= s.locals);
    assert(linear_block_run(block,g,x,s).is_some());
    linear_agrees(block,g,x,s);
}

proof fn compiled_self_return(a:Gen,b:Gen,block:Block,name:String,rhs:Expr,ret:Vec<Expr>,x:Ctx,c:Snapshot)
    requires function_body_words(a,b,block,body_adjustment(a),false), a.exits==b.exits,
        begins(a.code.len() as int,b,x,b.code,c), 0<=a.top<=255,
        (!x.l.hidden && a.scope.flags!=2 || a.code.len()>0 && tag(a.code[0])==83),
        rhs is Function, ret@==seq![Expr::Var(name)],
        block@==seq![Stmt::LocalFunction(name,rhs),Stmt::Return(ret)],
        c.2<usize::MAX, !close_pending(c.1,a.top), capture::open_below(source_closure_log(x,c.2,c.1),a.top+1),
    ensures ({ let s=store(a,x,c); let v=Value::Closure(c.2,child_index(x,c.2));
        body_returns(b,x,c,a.top,Some((Outcome::Returned(seq![v],s.locals.push(v)),
            Store {log:source_closure_log(x,c.2,c.1),id:(c.2+1) as usize,..s}))) }),
{
    begins_frame(a.code.len() as int,b,x,b.code,c);
    assert(store(a,x,c).locals.len()==a.top && store(a,x,c).log==c.1) by { reveal(store); reveal(starts); reveal(wired); }
    declared_value_returned(block,name,rhs,ret,a.scope,x,store(a,x,c));
    compiled_block_returns(a,b,block,body_adjustment(a),false,x,c);
}

proof fn recursive_cell_written(a:Gen,reserved:Gen,name:Seq<char>,parent:Seq<String>,d:crate::lowering::fixed::sequence::Upvalue,
    l:&Layout,items:Seq<capture::Descriptor>,i:int,cells:Seq<Value>,v:Value)
    requires binds_child_slot(a,reserved,name), 0<=a.top<l.regs.len()<=cells.len(), a.top<255,
        l.regs@[a.top]==a.top, upvalues::selects(reserved.scope.locals,parent,name,d),
        0<=i<items.len(), items[i].in_stack==d.in_stack && items[i].index==d.index,
    ensures capture::captured(l,items)[i]==a.top
        && cells.update(a.top,v)[capture::captured(l,items)[i] as int]==v,
{
    recursive_cell(a,reserved,name,parent,d);
    capture::captured_at(l,items,i);
}

} // verus!
