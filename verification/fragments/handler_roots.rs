//! Live bindings of failed handlers survive nested retry and are
//! discarded at the original protection boundary.
use super::{Slot,active::Roots};
use vstd::prelude::*;

verus! {
impl Roots {
    pub(super) fn slot(&mut self, slot: &Slot) -> (out: ())
        requires old(self).slots.len()<usize::MAX,
        ensures
            final(self).slots@==old(self).slots@.push(*slot),
            final(self).extras@==old(self).extras@,
            final(self).objects@==old(self).objects@,
    {
        // START RUST
        self.slots.push(slot.clone());
        // END RUST
    }
}

// A handler retains zero or more live local identities. Each may
// alias another frame and its value can change while retained.
struct Failed {
    locals:Vec<Slot>,
    extra:Option<u64>,
}

spec fn locals(frames:Seq<Failed>,n:nat) -> Seq<Slot>
    decreases n,
{
    if n==0 {Seq::empty()} else {locals(frames,(n-1) as nat)+frames[n-1].locals@}
}

spec fn extras(frames:Seq<Failed>,n:nat) -> Seq<u64>
    decreases n,
{
    if n==0 {Seq::empty()}
    else {
        let prev=extras(frames,(n-1) as nat);
        match frames[n-1].extra {None=>prev,Some(e)=>prev.push(e)}
    }
}

fn retain(roots:&mut Roots,frame:&Failed)
    requires
        old(roots).slots.len()+frame.locals.len()<=usize::MAX,
        old(roots).extras.len()<usize::MAX,
    ensures
        final(roots).slots@==old(roots).slots@+frame.locals@,
        final(roots).extras@==match frame.extra {
            None=>old(roots).extras@,
            Some(id)=>old(roots).extras@.push(id),
        },
        final(roots).objects@==old(roots).objects@,
{
    let mut j=0;
    while j<frame.locals.len()
        invariant
            j<=frame.locals.len(),
            old(roots).slots.len()+frame.locals.len()<=usize::MAX,
            roots.slots@==old(roots).slots@+frame.locals@.take(j as int),
            roots.extras@==old(roots).extras@,
            roots.objects@==old(roots).objects@,
        decreases frame.locals.len()-j,
    {
        roots.slot(&frame.locals[j]);
        assert(roots.slots@ =~= old(roots).slots@+frame.locals@.take(j+1));
        j+=1;
    }
    assert(frame.locals@.take(j as int) =~= frame.locals@);
    if let Some(extra)=frame.extra { roots.extras.push(extra); }
}

fn recover(roots:&mut Roots,frames:&[Failed],working:&[Slot])
    requires
        old(roots).extras.len()+frames.len()<=usize::MAX,
        forall |n:nat| n<=frames.len() ==>
            old(roots).slots.len()+(#[trigger] locals(frames@,n)).len()+working.len()<=usize::MAX,
    ensures
        final(roots).slots@==old(roots).slots@,
        final(roots).extras@==old(roots).extras@,
        final(roots).objects@==old(roots).objects@,
{
    let mark=roots.mark();
    let mut i=0;
    while i<frames.len()
        invariant
            i<=frames.len(),
            old(roots).extras.len()+frames.len()<=usize::MAX,
            forall |n:nat| n<=frames.len() ==>
                old(roots).slots.len()+(#[trigger] locals(frames@,n)).len()+working.len()<=usize::MAX,
            roots.slots@==old(roots).slots@+locals(frames@,i as nat),
            roots.extras@==old(roots).extras@+extras(frames@,i as nat),
            roots.extras.len()<=old(roots).extras.len()+i,
            roots.objects@==old(roots).objects@,
        decreases frames.len()-i,
    {
        let ghost before=roots.slots@;
        let ghost extra=roots.extras@;
        let ghost objects=roots.objects@;
        // A nested VM call may append working registers to the rooted
        // prefix. Its restore cannot trim a prior failed activation.
        let nested=roots.frame(None,working,&[]);
        assert(roots.slots@.take(nested.slots as int) =~= before);
        roots.restore(nested);
        assert(roots.extras@ =~= extra);
        assert(roots.objects@ =~= objects);
        assert(locals(frames@,(i+1) as nat)==locals(frames@,i as nat)+frames@[i as int].locals@);
        retain(roots,&frames[i]);
        assert(roots.slots@ =~= old(roots).slots@+locals(frames@,(i+1) as nat));
        assert(roots.extras@ =~= old(roots).extras@+extras(frames@,(i+1) as nat));
        i+=1;
    }
    assert(roots.slots@.take(mark.slots as int) =~= old(roots).slots@);
    assert(roots.extras@.take(mark.extras as int) =~= old(roots).extras@);
    assert(roots.objects@.take(mark.objects as int) =~= old(roots).objects@);
    roots.restore(mark);
}
}
