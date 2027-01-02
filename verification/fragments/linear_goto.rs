//! A linear source exit names an actual pending site in the emitted layout.
use super::*;
use super::super::goto_lowering::SiteOrigin;

verus! {

spec fn jumps_out(r:Run,name:Seq<char>) -> bool {
    r.is_some() && r.unwrap().0 is Goto && r.unwrap().0->Goto_0==name
}

proof fn while_goto_input(test:Expr,g:Scope,round:spec_fn(Store)->Run,x:Ctx,s:Store,n:nat,name:Seq<char>)
    -> (t:Store)
    requires jumps_out(whirl(test,g,round,n,x,s),name),
    ensures jumps_out(round(t),name),
    decreases n,
{
    reveal(whirl);
    let (v,t)=meaning(test,g)(x,s).unwrap();
    assert(n>0 && live(v) && round(t).is_some());
    let (o,u)=round(t).unwrap();
    if o is Normal { while_goto_input(test,g,round,x,u,(n-1) as nat,name) } else { t }
}

proof fn settled_goto_input(test:Expr,g:Scope,round:spec_fn(Store)->Run,x:Ctx,s:Store,name:Seq<char>)
    -> (t:Store)
    requires jumps_out(settle(test,g,round,x,s),name),
    ensures jumps_out(round(t),name),
{
    let n=choose |n:nat| #[trigger] whirl(test,g,round,n,x,s).is_some();
    assert(jumps_out(whirl(test,g,round,n,x,s),name)) by { reveal(settle); reveal(while_leave); }
    while_goto_input(test,g,round,x,s,n,name)
}

#[verifier::spinoff_prover]
proof fn block_goto_origin(b:Block,l:LayoutBlock,g:Scope,x:Ctx,s:Store,name:Seq<char>) -> (o:SiteOrigin)
    requires layout_block(b,l), jumps_out(linear_block_run(b,g,x,s),name),
    ensures l.pending.contains(o), o.name==name,
    decreases b,2int,
{
    reveal(linear_block_run);
    reveal(run_block);
    assert(!declares_label(b@));
    let r=stmt_run(b@,g,x,s).unwrap();
    assert(r.1 is Goto && r.1->Goto_0==name) by { reveal(leave_store); }
    let o=prefix_goto_origin(b@,l.sites,g,x,s,name);
    label_declared_view(b@);
    label_index_view(b@,name);
    assert(label_index(b@,name).is_none());
    o
}

proof fn goto_prefix_step(ss:Seq<Stmt>,g:Scope,x:Ctx,s:Store,name:Seq<char>)
    requires stmt_run(ss,g,x,s).is_some(), stmt_run(ss,g,x,s).unwrap().1 is Goto,
        stmt_run(ss,g,x,s).unwrap().1->Goto_0==name,
    ensures ss.len()>0, stmt_run(ss.drop_last(),g,x,s).is_some(), ({
        let (h,o,t)=stmt_run(ss.drop_last(),g,x,s).unwrap();
        if o is Normal { stmt_step(ss.last(),h,x,t)==stmt_run(ss,g,x,s) }
        else { stmt_run(ss.drop_last(),g,x,s)==stmt_run(ss,g,x,s) }
    }),
{
    reveal_with_fuel(stmt_run,1);
}

#[verifier::spinoff_prover]
proof fn prefix_goto_origin(ss:Seq<Stmt>,sites:Seq<LayoutSite>,g:Scope,x:Ctx,s:Store,name:Seq<char>) -> (o:SiteOrigin)
    requires sites.len()==ss.len(), forall |i:int| 0<=i<ss.len() ==> layout_site(ss[i],#[trigger] sites[i]),
        stmt_run(ss,g,x,s).is_some(), stmt_run(ss,g,x,s).unwrap().1 is Goto,
        stmt_run(ss,g,x,s).unwrap().1->Goto_0==name,
    ensures block_goto(sites,o), o.name==name,
    decreases ss,1int,ss.len(),
{
    hide(stmt_run);
    goto_prefix_step(ss,g,x,s,name);
    let i=ss.len()-1;
    let (h,end,t)=stmt_run(ss.drop_last(),g,x,s).unwrap();
    if end is Normal {
        assert(ss.last()==ss[i]);
        let o=step_goto_origin(ss[i],sites[i],h,x,t,name);
        goto_in_block(sites,i,o);
        o
    } else {
        let prefix=sites.drop_last();
        assert forall |j:int| 0<=j<ss.drop_last().len() implies layout_site(ss.drop_last()[j],#[trigger] prefix[j]) by {
            assert(ss.drop_last()[j]==ss[j] && prefix[j]==sites[j]);
        }
        let o=prefix_goto_origin(ss.drop_last(),prefix,g,x,s,name);
        let j=goto_site_index(prefix,o);
        assert(prefix[j]==sites[j]);
        goto_in_block(sites,j,o);
        o
    }
}

#[verifier::spinoff_prover]
proof fn step_goto_origin(st:Stmt,p:LayoutSite,g:Scope,x:Ctx,s:Store,name:Seq<char>) -> (o:SiteOrigin)
    requires layout_site(st,p), stmt_step(st,g,x,s).is_some(), stmt_step(st,g,x,s).unwrap().1 is Goto,
        stmt_step(st,g,x,s).unwrap().1->Goto_0==name,
    ensures site_goto(p,o), o.name==name,
    decreases st,0int,
{
    reveal(layout_site);
    reveal(stmt_step);
    reveal(step_in);
    let (o,i)=match st {
        Stmt::Goto(_) => (p.jump.unwrap(),0int),
        Stmt::Do(b) => (block_goto_origin(b,p.blocks[0],g,x,s,name),0int),
        Stmt::If(bs,tail) => {
            let (i,t)=first_true(bs@,g,x,s).unwrap();
            if 0<=i<bs@.len() {
                assert(decreases_to!(st => bs));
                assert(decreases_to!(bs => bs@));
                assert(decreases_to!(bs@ => bs@[i]));
                (block_goto_origin(bs@[i].1,p.blocks[i],g,x,t,name),i)
            } else {
                let j=bs@.len() as int;
                (block_goto_origin(tail,p.blocks[j],g,x,t,name),j)
            }
        },
        Stmt::While(test,b) => {
            let t=settled_goto_input(test,g,rounds(b,g,x),x,s,name);
            (block_goto_origin(b,p.blocks[0],g,x,t,name),0int)
        },
        Stmt::ForIn(names,es,b) => {
            generic_linear_cannot_goto(names@,es@,iterator_body_in(b,false),g,x,s);
            assert(false);
            (p.jump.unwrap(),0int)
        },
        Stmt::Global(names,values) => {
            super::super::global_declaration::globals_keep_locals(names@,values@,g,x,s);
            assert(false);
            (p.jump.unwrap(),0int)
        },
        Stmt::LocalFunction(name,rhs) => {
            local_functions::local_preserves_closing(name,rhs,g,x,s);
            assert(false);
            (p.jump.unwrap(),0int)
        },
        // The other linear loop-exit adapters also propagate no goto.
        _ => {
            assert(false) by {
                reveal(for_exit_in);
                reveal(lasted_in);
                reveal(leave_store);
                reveal(close_init);
            }
            (p.jump.unwrap(),0int)
        },
    };
    goto_in_site(p,o,i);
    o
}

pub(in super::super) proof fn linear_function_cannot_goto(body:Block,l:LayoutBlock,g:Scope,x:Ctx,s:Store)
    requires layout_block(body,l), l.pending.is_empty(), linear_block_run(body,g,x,s).is_some(),
        stmt_run(body@,g,x,s).is_some(),
    ensures !(stmt_run(body@,g,x,s).unwrap().1 is Goto),
{
    if let Outcome::Goto(name,_) = stmt_run(body@,g,x,s).unwrap().1 {
        assert(jumps_out(linear_block_run(body,g,x,s),name)) by { reveal(linear_block_run); reveal(run_block); }
        block_goto_origin(body,l,g,x,s,name);
    }
}

} // verus!
