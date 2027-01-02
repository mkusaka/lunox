//! E-Vararg.one/open: classify count errors separately from open spill.
use super::*;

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
        0<=a.top<=x.l.regs.len()<=d.0.len(), budget>=0, count==0 || count==2,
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
        0<=a.top<=x.l.regs.len()<=d.0.len(), budget>=0, count==0 || count==2,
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
}
