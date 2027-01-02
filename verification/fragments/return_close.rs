//! Completion at a reached RETURN k, after the fixed or open window is selected.
use super::*;

verus! {
pub(super) open spec fn return_k(w: u32) -> bool { tag(w) == 70 && w & 32768u32 != 0 }

closed spec fn result_bank(regs:Seq<Value>,top:Option<OpenTop>) -> Seq<Value> {
    regs + if let Some(t)=top { t.spill } else { Seq::empty() }
}

pub(super) closed spec fn close_return_at(l: Layout,d: Snapshot,code: Seq<u32>,top: Option<OpenTop>)
    -> Option<(Option<Value>,Option<Seq<Value>>,Heap)>
{
    let w = code[d.3];
    if 0 <= d.3 < code.len() && return_k(w) && return_at(l,d,code,top).is_some() {
        let (selected,h) = return_at(l,d,code,top).unwrap();
        let regs = d.0.take(l.regs.len() as int);
        match drain_scope(0,regs,h,None) {
            Some((error,after)) => {
                let slots = bind::close_slots(h.log);
                let targets = slots.map_values(|slot: usize| regs[slot as int]);
                let reply = closing::CloseAnswer {
                    slots:closing::newest_first(slots),targets:closing::newest_first(targets),error,
                };
                match closing::leave(slots,targets,0,reply) {
                    Some(event) => Some((error,closing::returned(event,result_bank(regs,top),a_of(w),selected.len() as int),after)),
                    None => None,
                }
            },
            None => None,
        }
    } else { None }
}

pub(super) closed spec fn return_completion(l: Layout,code: Seq<u32>,c: Snapshot,d: Snapshot,
    answer: (Option<Value>,Option<Seq<Value>>,Heap)) -> bool
{
    exists |first: Snapshot, top: Option<OpenTop>, n: nat| #![trigger open_run(l,first,code,None,n), close_return_at(l,d,code,top)]
        reaches(l,code,c,first) && open_run(l,first,code,None,n) == Some((d,top))
            && close_return_at(l,d,code,top) == Some(answer)
}

pub(super) proof fn return_completed(l: Layout,code: Seq<u32>,c: Snapshot,first: Snapshot,d: Snapshot,
    top: Option<OpenTop>,n: nat,answer: (Option<Value>,Option<Seq<Value>>,Heap))
    requires reaches(l,code,c,first), open_run(l,first,code,None,n) == Some((d,top)),
        close_return_at(l,d,code,top) == Some(answer),
    ensures return_completion(l,code,c,d,answer),
{
}

// The caller only observes the reply heap after a successful drain. Window
// values are read then, from the bank detached before the first callback.
#[verifier::spinoff_prover]
pub(super) proof fn close_selected_return(l: Layout,d: Snapshot,code: Seq<u32>,top: Option<OpenTop>,
                                          values: Seq<Value>,locals: Seq<Value>,h: Heap,reply: (Option<Value>,Heap))
    requires 0 <= d.3 < code.len(), return_k(code[d.3]),
        return_at(l,d,code,top) == Some((values,h)),
        locals.len() <= l.regs.len() <= d.0.len(), d.0.take(locals.len() as int) == locals,
        drain_scope(0,locals,h,None) == Some(reply),
    ensures close_return_at(l,d,code,top) == Some((reply.0,if reply.0.is_some() { None } else { Some(values) },reply.1)),
{
    let w = code[d.3];
    let regs = d.0.take(l.regs.len() as int);
    assert(regs.take(locals.len() as int) =~= locals);
    drain_prefix(0,regs,locals,h,None,reply);
    let a = a_of(w);
    let bank=result_bank(regs,top);
    assert(0<=a<=a+values.len()<=bank.len());
    assert(bank.subrange(a,a+values.len()) =~= values);
    let slots = bind::close_slots(h.log);
    let targets = slots.map_values(|r: usize| regs[r as int]);
    let answer = closing::CloseAnswer { slots:closing::newest_first(slots),targets:closing::newest_first(targets),error:reply.0 };
    if slots.len() == 0 {
        detached_heap_view(0,h);
        assert(reply.0.is_none()) by { reveal(drain_scope); }
        assert(closing::cut_at(slots,0,0));
    } else if reply.0.is_none() {
        assert(closing::cut_at(slots,0,0));
        let n = choose |n: int| #[trigger] closing::cut_at(slots,0,n);
        closing::unique_cut(slots,0,0,n);
    }
    assert(slots.skip(0) =~= slots && targets.skip(0) =~= targets);
    assert(closing::leave(slots,targets,0,answer) == Some(closing::CloseEvent::Closed(answer)));
}
}
