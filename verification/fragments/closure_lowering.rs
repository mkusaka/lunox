//! Bindings and instruction effects at a function's entry and creation.
use super::*;
use crate::bindings::{capture,interleave as vm};

#[path = "../../src/kernels/closure_lowering.rs"]
mod kernels;

#[path = "main_lowering.rs"]
mod main_lowering;

verus! {

pub(crate) closed spec fn binds_child_slot(a:Gen,b:Gen,name:Seq<char>) -> bool {
    &&& sane(b) && b.top==a.top+1 && b.code==a.code
    &&& b.scope.locals.drop_last()==a.scope.locals
    &&& b.scope.locals.last().0@==name && b.scope.locals.last().1==a.top
    &&& slot(name,b.scope)==Some(a.top as usize)
}

pub(super) proof fn local_for_child(a:Gen,b:Gen,name:Seq<char>)
    requires sane(a), b.scope.locals.len()==a.scope.locals.len()+1,
        b.scope.locals.drop_last()==a.scope.locals,
        b.scope.locals.last().0@==name, b.scope.locals.last().1==a.top,
        b == (Gen { top: a.top+1, scope: Scope { locals: b.scope.locals, ..a.scope }, ..a }),
    ensures binds_child_slot(a,b,name),
{
    assert forall |i:int| 0<=i<b.scope.locals.len() implies #[trigger] b.scope.locals[i].1<b.top by {
        if i<a.scope.locals.len() { assert(b.scope.locals[i]==b.scope.locals.drop_last()[i]); }
        else { assert(b.scope.locals[i]==b.scope.locals.last()); }
    }
}

pub(crate) closed spec fn installs_child(a:Gen,b:Gen,dest:int,i:int) -> bool {
    let w=b.code.last();
    pushed(a,b,w) && tag(w)==79 && a_of(w)==dest && bx_of(w)==i
}

pub(crate) closed spec fn emits_vararg_prep(a:Gen,b:Gen) -> bool {
    emitted(a,b,83,0,0,0,false)
}

pub(crate) closed spec fn implicit_return(a:Gen,b:Gen,adjustment:int) -> bool {
    emitted(a,b,70,a.top,1,adjustment,true)
}

proof fn nothing_returned(a:Gen,b:Gen,adjustment:int,regs:Seq<Value>,i:int)
    requires implicit_return(a,b,adjustment), i>=0,
    ensures crate::result_at(regs,b.code.last(),i)==Value::Nil,
{
}

// A child that falls through returns no values. Specialization may
// shorten RETURN only when its whole-function closing check allows it;
// jump threading does not change the terminal word at all.
fn finalize_implicit_return(g:&mut Generator<'_>,adjustment:usize,flags:u8,
    children:&[crate::lowering::fixed::sequence::Proto]) -> (out:Result<()>)
    requires sane(old(g)@),
    ensures out.is_ok() ==> ({
        let a=old(g)@;
        let w=final(g)@.code.last();
        &&& final(g)@.code.len()==a.code.len()+1
        &&& a_of(w)==a.top
        &&& (tag(w)==70 && b_of(w)==1 && c_of(w)==adjustment || tag(w)==71 && adjustment==0)
        &&& forall |r:Seq<Value>,i:int| i>=0 ==> #[trigger] crate::result_at(r,w,i)==Value::Nil
    }),
{
    use crate::lowering::fixed::sequence::{specialize_code,eligible};
    use crate::branch::threading::unchanged_non_jump;
    g.emit_implicit_return(adjustment)?;
    let ghost after=g@.code;
    if !specialize_code(flags,children,&mut g.proto.code) { return failure("invalid opcode"); }
    let ghost specialized=g@.code;
    proof {
        if eligible(flags,children@,after) {
            assert(crate::lowering::fixed::sequence::rewritten(after.last(),specialized.last()));
        }
        assert(tag(specialized.last())==70 || tag(specialized.last())==71);
    }
    if crate::branch::thread_jumps(&mut g.proto.code).is_err() { return failure("invalid jump"); }
    proof {
        unchanged_non_jump(specialized,g@.code,specialized.len() as int-1);
    }
    Ok(())
}

// When the executable layout supplies the selected child's descriptors,
// the closure points at their live cells, not at copies of the values.
proof fn installed_closure(a:Gen,b:Gen,dest:int,child:int,l:&Layout,cells:Seq<Value>,log:Seq<Entry>,id:usize)
    requires installs_child(a,b,dest,child), vm::valid(l,cells,log,id,a.code.len() as int,b.code),
    ensures vm::trace(l,cells,log,id,a.code.len() as int,b.code,1)==
        Some((cells.update(dest,Value::Closure(id,child as usize)),log,(id+1) as usize,b.code.len() as int)),
{
    let at=a.code.len() as int;
    let w=b.code.last();
    assert(b.code[at]==w);
    capture::closure_write(cells,id,w);
    reveal_with_fuel(vm::trace,2);
}

// parameter_slots assigns source names to the exact initialized cells
// in the fixed-call entry model. Omitted arguments take the nil arm.
proof fn fixed_parameter_value(params:Seq<String>,locals:Seq<(String,usize)>,caller:Seq<Value>,
                              call:u32,n:nat,i:int)
    requires locals.len()==params.len(), 0<=i<params.len()<=n,
        forall |j:int| 0<=j<locals.len() ==> #[trigger] locals[j].1==j && locals[j].0@==params[j]@,
        0<b_of(call), a_of(call)+b_of(call)<=caller.len(),
    ensures locals[i].0@==params[i]@,
        crate::arguments(caller,call,n)[locals[i].1 as int] ==
            if i<b_of(call)-1 { caller[a_of(call)+1+i] } else { Value::Nil },
{
}

} // verus!
