// JMPs are silent: observable exits are the first non-JMP pc, not
// intermediate JMP pcs or instruction counts. Cycles have no exit.
use super::*;

verus! {

pub(crate) open spec fn is_jump(code:Seq<u32>, pc:int) -> bool {
    0 <= pc < code.len() && tag(code[pc]) == 56
}

pub(crate) open spec fn target_pc(code:Seq<u32>, pc:int) -> int {
    pc + 1 + delta(code[pc])
}

pub(crate) open spec fn edge(code:Seq<u32>, pc:int) -> bool {
    is_jump(code,pc) && 0 <= target_pc(code,pc) < code.len()
}

spec fn same_sites(a:Seq<u32>, b:Seq<u32>) -> bool {
    &&& a.len() == b.len()
    &&& forall |p:int| 0 <= p < a.len() ==> {
        let x = #[trigger] a[p];
        let y = #[trigger] b[p];
        (tag(x) == 56) == (tag(y) == 56) && (tag(x) != 56 ==> x == y)
        && edge(a,p) == edge(b,p)
    }
}

pub(crate) open spec fn exit_in(code:Seq<u32>, pc:int, out:int, n:nat) -> bool
    decreases n,
{
    if n == 0 { pc == out && !is_jump(code,pc) }
    else { edge(code,pc) && exit_in(code,target_pc(code,pc),out,(n-1) as nat) }
}

pub(crate) open spec fn has_exit(code:Seq<u32>, pc:int, out:int) -> bool {
    exists |n:nat| #[trigger] exit_in(code,pc,out,n)
}

pub(crate) closed spec fn same_jump_exits(a:Seq<u32>, b:Seq<u32>) -> bool {
    same_sites(a,b)
    && forall |p:int, q:int| #[trigger] has_exit(a,p,q) == #[trigger] has_exit(b,p,q)
}

pub(crate) proof fn same_jump_lengths(a:Seq<u32>,b:Seq<u32>)
    requires same_jump_exits(a,b),
    ensures a.len()==b.len(),
{ reveal(same_jump_exits); }

pub(super) proof fn same_original(code:Seq<u32>)
    ensures same_jump_exits(code,code),
{
}

pub(super) proof fn compose_jump_exits(a:Seq<u32>, b:Seq<u32>, c:Seq<u32>)
    requires same_jump_exits(a,b), same_jump_exits(b,c),
    ensures same_jump_exits(a,c),
{
    assert forall |p:int| 0<=p<a.len() implies {
        let x = #[trigger] a[p];
        let y = #[trigger] c[p];
        (tag(x)==56) == (tag(y)==56) && (tag(x)!=56 ==> x==y)
        && edge(a,p)==edge(c,p)
    } by { let middle = b[p]; }
    assert forall |p:int,q:int| #[trigger] has_exit(a,p,q) == #[trigger] has_exit(c,p,q) by {
        assert(has_exit(a,p,q) == has_exit(b,p,q));
        assert(has_exit(b,p,q) == has_exit(c,p,q));
    }
}

proof fn split_first(code:Seq<u32>, p:int, n:nat)
    requires n>0, jump_walk(code,p,n).is_some(),
    ensures edge(code,p), jump_walk(code,target_pc(code,p),(n-1) as nat)==jump_walk(code,p,n),
    decreases n,
{
    reveal_with_fuel(jump_walk, 2);
    if n>1 { split_first(code,p,(n-1) as nat); }
}

proof fn skip_prefix(code:Seq<u32>, p:int, q:int, out:int, skip:nat, n:nat)
    requires jump_walk(code,p,skip)==Some(q), exit_in(code,p,out,n),
    ensures skip<=n, exit_in(code,q,out,(n-skip) as nat),
    decreases skip,
{
    if skip>0 {
        split_first(code,p,skip);
        assert(n>0);
        skip_prefix(code,target_pc(code,p),q,out,(skip-1) as nat,(n-1) as nat);
    }
}

proof fn prepend_prefix(code:Seq<u32>, p:int, q:int, out:int, skip:nat, n:nat)
    requires jump_walk(code,p,skip)==Some(q), exit_in(code,q,out,n),
    ensures exit_in(code,p,out,skip+n),
    decreases skip,
{
    if skip>0 {
        split_first(code,p,skip);
        prepend_prefix(code,target_pc(code,p),q,out,(skip-1) as nat,n);
    }
}

spec fn expands(a:Seq<u32>, b:Seq<u32>, p:int, n:nat) -> bool {
    n>0 && jump_walk(a,p,n)==Some(target_pc(b,p))
}

proof fn preserve_exit(a:Seq<u32>, b:Seq<u32>, p:int, q:int, n:nat, forward:bool)
    requires same_sites(a,b),
        forall |i:int| #[trigger] edge(b,i) ==> exists |k:nat| #[trigger] expands(a,b,i,k),
        if forward { exit_in(a,p,q,n) } else { exit_in(b,p,q,n) },
    ensures if forward { has_exit(b,p,q) } else { has_exit(a,p,q) },
    decreases n,
{
    if n==0 {
        assert(is_jump(a,p)==is_jump(b,p));
        if forward { assert(exit_in(b,p,q,0)); }
        else { assert(exit_in(a,p,q,0)); }
    } else {
        assert(edge(a,p)==edge(b,p));
        let k = choose |k:nat| expands(a,b,p,k);
        let t = target_pc(b,p);
        if forward {
            skip_prefix(a,p,t,q,k,n);
            preserve_exit(a,b,t,q,(n-k) as nat,true);
            let m = choose |m:nat| exit_in(b,t,q,m);
            assert(exit_in(b,p,q,m+1));
        } else {
            preserve_exit(a,b,t,q,(n-1) as nat,false);
            let m = choose |m:nat| exit_in(a,t,q,m);
            prepend_prefix(a,p,t,q,k,m);
        }
    }
}

pub(super) proof fn replace_jump(a:Seq<u32>, pc:int, word:u32)
    requires 0<=pc<a.len(), threaded_word(a,pc,word),
    ensures same_jump_exits(a,a.update(pc,word)),
{
    let b = a.update(pc,word);
    let k = choose |k:nat| rewrites_at(a,pc,word,k);
    if word != a[pc] {
        assert(expands(a,b,pc,k));
        split_first(a,pc,k);
    }
    assert(same_sites(a,b));
    assert forall |p:int| #[trigger] edge(b,p) implies
        exists |n:nat| #[trigger] expands(a,b,p,n) by {
        if p != pc || word == a[pc] {
            reveal_with_fuel(jump_walk, 2);
            assert(jump_walk(a,p,1)==Some(target_pc(a,p)));
            assert(expands(a,b,p,1));
        }
    }
    assert forall |p:int,q:int| #[trigger] has_exit(a,p,q) == #[trigger] has_exit(b,p,q) by {
        if has_exit(a,p,q) {
            preserve_exit(a,b,p,q,choose |n:nat| exit_in(a,p,q,n),true);
        }
        if has_exit(b,p,q) {
            preserve_exit(a,b,p,q,choose |n:nat| exit_in(b,p,q,n),false);
        }
    }
}

pub(crate) proof fn unchanged_non_jump(a:Seq<u32>, b:Seq<u32>, p:int)
    requires same_jump_exits(a,b),
    ensures a.len()==b.len(), is_jump(a,p)==is_jump(b,p),
        0<=p<a.len() ==> tag(a[p])==tag(b[p]) && (!is_jump(a,p) ==> a[p]==b[p]),
{
}

pub(crate) proof fn corresponding_exit(a:Seq<u32>, b:Seq<u32>, p:int, q:int)
    requires same_jump_exits(a,b),
    ensures has_exit(a,p,q)==has_exit(b,p,q), has_exit(a,p,q) ==> !is_jump(a,q),
{
    if has_exit(a,p,q) {
        exit_is_not_jump(a,p,q,choose |n:nat| exit_in(a,p,q,n));
    }
}

// Tests and comparisons consume their following JMP in the same step.
// The displacement may change, so compare their successors after silent JMPs.
pub(crate) proof fn after_edge(code:Seq<u32>, p:int, q:int)
    requires edge(code,p),
    ensures has_exit(code,p,q) == has_exit(code,target_pc(code,p),q),
{
    if has_exit(code,p,q) {
        let n = choose |n:nat| exit_in(code,p,q,n);
        assert(n>0 && exit_in(code,target_pc(code,p),q,(n-1) as nat));
    }
    if has_exit(code,target_pc(code,p),q) {
        let n = choose |n:nat| exit_in(code,target_pc(code,p),q,n);
        assert(exit_in(code,p,q,n+1));
    }
}

pub(crate) proof fn threaded_successor(a:Seq<u32>,b:Seq<u32>,p:int,q:int)
    requires same_jump_exits(a,b), is_jump(a,p),
    ensures edge(a,p)==edge(b,p), edge(a,p) ==>
        has_exit(a,p+1+delta(a[p]),q)==has_exit(b,p+1+delta(b[p]),q),
{
    if edge(a,p) {
        after_edge(a,p,q);
        after_edge(b,p,q);
        corresponding_exit(a,b,p,q);
    }
}

pub(crate) proof fn register_observation(a:Seq<u32>, b:Seq<u32>, k:Seq<Value>, r:Seq<Value>, p:int, q:int)
    requires same_jump_exits(a,b), 0<=p<a.len(), !is_jump(a,p),
    ensures
        valid(a[p],r,k,p,a) == valid(b[p],r,k,p,b),
        valid(a[p],r,k,p,a) ==> (
            update(a[p],r,k,a,p) == update(b[p],r,k,b,p)
            && has_exit(a,next_pc(a[p],p,r,k,a),q) == has_exit(b,next_pc(b[p],p,r,k,b),q)),
{
    let w = a[p];
    assert(w == b[p]);
    if p+1<a.len() { assert(edge(a,p+1)==edge(b,p+1)); }
    if tag(w)==75 && 0<=p+1+bx_of(w)<a.len() {
        let t = p+1+bx_of(w);
        assert(is_jump(a,t)==is_jump(b,t));
    }
    if valid(w,r,k,p,a) {
        let s = next_pc(w,p,r,k,a);
        let t = next_pc(w,p,r,k,b);
        if s != t {
            assert(s==target_pc(a,p+1) && t==target_pc(b,p+1));
            after_edge(a,p+1,q);
            after_edge(b,p+1,q);
            assert(has_exit(a,p+1,q)==has_exit(b,p+1,q));
        } else {
            assert(has_exit(a,s,q)==has_exit(b,s,q));
        }
    }
}

// A prefix lists every non-JMP position and its pre-state, in order.
// This equivalence does not compare instruction counts or debugger hooks.
pub(crate) closed spec fn observations(code:Seq<u32>, constants:Seq<Value>, regs:Seq<Value>, pc:int,
                     prefix:Seq<(Seq<Value>,int)>) -> bool
    decreases prefix.len(),
{
    if prefix.len() == 0 { true }
    else {
        let (r,p)=prefix[0];
        &&& regs == r
        &&& 0<=p<code.len()
        &&& has_exit(code,pc,p)
        &&& (prefix.len()>1 ==> {
            let w=code[p];
            valid(w,r,constants,p,code) && observations(code,constants,update(w,r,constants,code,p),
                next_pc(w,p,r,constants,code),prefix.drop_first())
        })
    }
}

proof fn exit_is_not_jump(code:Seq<u32>, p:int, q:int, n:nat)
    requires exit_in(code,p,q,n),
    ensures !is_jump(code,q),
    decreases n,
{
    if n>0 { exit_is_not_jump(code,target_pc(code,p),q,(n-1) as nat); }
}

proof fn trace_prefix(a:Seq<u32>, b:Seq<u32>, k:Seq<Value>, r:Seq<Value>, p:int, q:int,
                      prefix:Seq<(Seq<Value>,int)>)
    requires same_jump_exits(a,b),
        prefix.len()>0 ==> has_exit(a,p,prefix[0].1)==has_exit(b,q,prefix[0].1),
    ensures observations(a,k,r,p,prefix) == observations(b,k,r,q,prefix),
    decreases prefix.len(),
{
    if prefix.len()>1 {
        let (regs,at)=prefix[0];
        if 0<=at<a.len() && has_exit(a,p,at) {
            exit_is_not_jump(a,p,at,choose |n:nat| exit_in(a,p,at,n));
            let tail=prefix.drop_first();
            register_observation(a,b,k,regs,at,tail[0].1);
            if valid(a[at],regs,k,at,a) {
                trace_prefix(a,b,k,update(a[at],regs,k,a,at),
                    next_pc(a[at],at,regs,k,a),next_pc(b[at],at,regs,k,b),tail);
            }
        }
    }
}

pub(crate) proof fn threading_preserves_register_trace(a:Seq<u32>, b:Seq<u32>, k:Seq<Value>,
                                                      r:Seq<Value>, p:int, prefix:Seq<(Seq<Value>,int)>)
    requires same_jump_exits(a,b),
    ensures observations(a,k,r,p,prefix)==observations(b,k,r,p,prefix),
{
    trace_prefix(a,b,k,r,p,p,prefix);
}

} // verus!
