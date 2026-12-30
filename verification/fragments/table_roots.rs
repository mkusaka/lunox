//! Root effects of successful sequence reads and writes. The operation
//! may return any number of temporary objects, including duplicate IDs.
use super::active::Roots;
use vstd::prelude::*;

verus! {
type Result<T> = std::result::Result<T,()>;

#[derive(Clone,Copy)]
pub(super) enum Value {
    Int(i64),
    Object(u64),
}

enum Key { Int(i64) }

pub(super) open spec fn retain(objects:Seq<u64>,v:Value) -> Seq<u64> {
    match v {
        Value::Object(id)=>objects.push(id),
        _=>objects,
    }
}

struct Object;

impl Object {
    fn from_value(value:&Value) -> (out:Option<u64>)
        ensures out==match value { Value::Object(id)=>Some(*id), _=>None },
    {
        match value { Value::Object(id)=>Some(*id), _=>None }
    }
}

impl Roots {
    pub(super) fn value(&mut self, value: &Value) -> (out: ())
        requires old(self).objects@.len()<usize::MAX,
        ensures
            final(self).objects@==retain(old(self).objects@,*value),
            final(self).slots@==old(self).slots@,
            final(self).extras@==old(self).extras@,
    {
        // START RUST
        if let Some(object) = Object::from_value(value) {
            self.objects.push(object);
        }
        // END RUST
    }
}

// A source call's scalar selections and open list have already been
// evaluated. The projection to object IDs drops primitive values.
// Extra roots are allowed, e.g. discarded siblings of a selected result.
proof fn evaluated_call(
    prefix:Seq<u64>, evaluated:Seq<u64>, operands:Seq<u64>, temporary:Seq<u64>, id:u64,
)
    requires
        forall |i:int| 0<=i<operands.len() ==> evaluated.contains(#[trigger] operands[i]),
    ensures
        (prefix+evaluated+operands).contains(id) == (prefix+evaluated).contains(id),
        (prefix+evaluated+temporary).take(prefix.len() as int) == prefix,
        (prefix+evaluated+operands+temporary).take(prefix.len() as int) == prefix,
{
    let live=prefix+evaluated;
    let scanned=live+operands;
    if scanned.contains(id) {
        let i=choose |i:int| 0<=i<scanned.len() && scanned[i]==id;
        if i<live.len() {
            assert(live[i]==id);
        } else {
            assert(operands[i-live.len()]==id);
            assert(evaluated.contains(id));
            let j=choose |j:int| 0<=j<evaluated.len() && evaluated[j]==id;
            assert(live[prefix.len()+j]==id);
        }
        assert(live.contains(id));
    }
    if live.contains(id) {
        let i=choose |i:int| 0<=i<live.len() && live[i]==id;
        assert(scanned[i]==id);
        assert(scanned.contains(id));
    }
    assert((live+temporary).take(prefix.len() as int) =~= prefix);
    assert((scanned+temporary).take(prefix.len() as int) =~= prefix);
}

// After binding, the lexical slots or register cells contain the
// current values. A replacement can remove the last reference to an
// original object. The outer expression's prefix is still an owner.
proof fn bound_parameters(caller:Seq<u64>, operands:Seq<u64>, current:Seq<u64>, id:u64)
    ensures
        ((caller+operands).take(caller.len() as int)+current).contains(id)
            == (caller.contains(id) || current.contains(id)),
{
    assert((caller+operands).take(caller.len() as int) =~= caller);
    let live=caller+current;
    if live.contains(id) {
        let i=choose |i:int| 0<=i<live.len() && live[i]==id;
        if i<caller.len() {
            assert(caller[i]==id);
            assert(caller.contains(id));
        } else {
            assert(current[i-caller.len()]==id);
            assert(current.contains(id));
        }
    }
    if caller.contains(id) {
        let i=choose |i:int| 0<=i<caller.len() && caller[i]==id;
        assert(live[i]==id);
        assert(live.contains(id));
    }
    if current.contains(id) {
        let i=choose |i:int| 0<=i<current.len() && current[i]==id;
        assert(live[caller.len()+i]==id);
        assert(live.contains(id));
    }
}

// A nested argument first drops the old evaluation roots. The debug
// stack owns the editable cells during the nested call. On success,
// evaluation roots the results before draining the edited prefix,
// although dispatch presents that prefix before the open results.
proof fn nested_call_roots(
    caller:Seq<u64>, old_operands:Seq<u64>, edited:Seq<u64>,
    results:Seq<u64>, temporary:Seq<u64>, id:u64,
)
    ensures ({
        let base=(caller+old_operands).take(caller.len() as int);
        let staged=base+edited;
        let returned=base+results+edited;
        let actual=edited+results;
        &&& staged.contains(id)==(caller.contains(id) || edited.contains(id))
        &&& returned.contains(id)==(staged.contains(id) || results.contains(id))
        &&& (returned+actual).contains(id)==returned.contains(id)
        &&& (returned+temporary).take(caller.len() as int)==caller
        &&& (returned+actual+temporary).take(caller.len() as int)==caller
    }),
{
    bound_parameters(caller,old_operands,edited,id);
    let base=(caller+old_operands).take(caller.len() as int);
    assert(base =~= caller);
    let rooted=results+edited;
    let actual=edited+results;
    bound_parameters(results,Seq::empty(),edited,id);
    assert((results+Seq::empty()).take(results.len() as int) =~= results);
    bound_parameters(caller,old_operands,rooted,id);
    assert(caller+rooted =~= base+results+edited);
    assert forall |i:int| 0<=i<actual.len() implies
        rooted.contains(#[trigger] actual[i]) by {
        if i<edited.len() {
            assert(rooted[results.len()+i]==actual[i]);
        } else {
            assert(rooted[i-edited.len()]==actual[i]);
        }
    }
    evaluated_call(caller,rooted,actual,temporary,id);
}

// The active frame owns one reference to each cell. A pointer-equal
// root contributes another. Aliases count all other strong owners,
// including open upvalues and to-be-closed markers.
proof fn retired_register(
    before:Seq<Value>, fixed:Seq<Value>, after:Seq<Value>, spill:Seq<Value>,
    roots:Seq<u64>, base:int, i:int, cell:u64, owners:nat, aliases:nat,
)
    requires
        0<=base, 0<=i<(before+fixed+after).len(),
        base+i<roots.len() && roots[base+i]==cell ==> owners>=2+aliases,
    ensures ({
        let regs=before+fixed+after;
        let args=fixed+spill;
        let retired=before.len()<=i<before.len()+fixed.len()
            && base+i<roots.len() && roots[base+i]==cell && owners==2
            && (regs[i] is Object);
        &&& retired ==> aliases==0
        &&& retired ==> 0<=i-before.len()<args.len()
        &&& retired ==> regs[i]==args[i-before.len()]
        &&& (i<before.len() || before.len()+fixed.len()<=i) ==> !retired
    }),
{
    if before.len()<=i<before.len()+fixed.len() {
        assert((before+fixed+after)[i]==fixed[i-before.len()]);
        assert((fixed+spill)[i-before.len()]==fixed[i-before.len()]);
    }
}

struct Sequence {
    roots:Roots,
    result:Value,
    read:Vec<u64>,
    write:Vec<u64>,
    assignment:Option<(Value,i64,Value,usize)>,
}

impl Sequence {
    fn tick(&self) -> (r:Result<()>)
        ensures r==Ok(()),
    { Ok(()) }

    fn lookup(&mut self,_target:Value,_key:Value) -> (r:Result<Value>)
        requires old(self).roots.objects@.len()+old(self).read@.len()<=usize::MAX,
        ensures
            r==Ok(old(self).result),
            final(self).roots.objects@==old(self).roots.objects@+old(self).read@,
            final(self).roots.slots@==old(self).roots.slots@,
            final(self).roots.extras@==old(self).roots.extras@,
            final(self).write@==old(self).write@,
    {
        self.roots.objects.extend_from_slice(&self.read);
        Ok(self.result)
    }

    fn assign_value(&mut self,dst:Value,key:Key,v:Value) -> (r:Result<()>)
        requires old(self).roots.objects@.len()+old(self).write@.len()<=usize::MAX,
        ensures
            r==Ok(()),
            final(self).roots.objects@==old(self).roots.objects@+old(self).write@,
            final(self).roots.slots@==old(self).roots.slots@,
            final(self).roots.extras@==old(self).roots.extras@,
            final(self).assignment==Some((dst,key->Int_0,v,old(self).roots.objects.len())),
    {
        let Key::Int(i)=key;
        self.assignment=Some((dst,i,v,self.roots.objects.len()));
        self.roots.objects.extend_from_slice(&self.write);
        Ok(())
    }

    fn sequence_read(&mut self, target: &Value, i: i64) -> (r: Result<Value>)
        requires
            old(self).roots.objects@.len()+old(self).read@.len()<=usize::MAX,
            old(self).roots.objects@.len()<usize::MAX,
        ensures
            r==Ok(old(self).result),
            final(self).roots.objects@==retain(old(self).roots.objects@,old(self).result),
            final(self).roots.slots@==old(self).roots.slots@,
            final(self).roots.extras@==old(self).roots.extras@,
            final(self).write@==old(self).write@,
    {
        let ghost objects=self.roots.objects@;
        let ghost slots=self.roots.slots@;
        let ghost extras=self.roots.extras@;
        assert((objects+self.read@).take(objects.len() as int) =~= objects);
        assert(slots.take(slots.len() as int) =~= slots);
        assert(extras.take(extras.len() as int) =~= extras);
        // START RUST
        let mark = self.roots.mark();
        let value = self.lookup(target.clone(), Value::Int(i))?;
        self.roots.restore(mark);
        self.roots.value(&value);
        Ok(value)
        // END RUST
    }

    fn sequence_write(
        &mut self,
        dst: &Value,
        to: i64,
        value: Value,
        _args: &[Value],
        _copied: bool,
    ) -> (r: Result<()>)
        requires old(self).roots.objects@.len()+old(self).write@.len()<=usize::MAX,
        ensures
            r==Ok(()),
            final(self).roots.objects@==old(self).roots.objects@+old(self).write@,
            final(self).roots.slots@==old(self).roots.slots@,
            final(self).roots.extras@==old(self).roots.extras@,
            final(self).assignment==Some((*dst,to,value,old(self).roots.objects.len())),
    {
        // START RUST
        self.assign_value(dst.clone(), Key::Int(to), value)
        // END RUST
    }

    fn copy_index(
        &mut self,
        src: &Value,
        from: i64,
        dst: &Value,
        to: i64,
        args: &[Value],
    ) -> (r: Result<()>)
        requires
            old(self).roots.objects@.len()+old(self).read@.len()<=usize::MAX,
            old(self).roots.objects@.len()+old(self).write@.len()<usize::MAX,
        ensures
            r==Ok(()),
            final(self).roots.objects@==old(self).roots.objects@,
            final(self).roots.slots@==old(self).roots.slots@,
            final(self).roots.extras@==old(self).roots.extras@,
            final(self).assignment==Some((*dst,to,old(self).result,
                retain(old(self).roots.objects@,old(self).result).len() as usize)),
    {
        let ghost objects=self.roots.objects@;
        let ghost slots=self.roots.slots@;
        let ghost extras=self.roots.extras@;
        let ghost kept=retain(objects,self.result);
        assert((kept+self.write@).take(objects.len() as int) =~= objects);
        assert(slots.take(slots.len() as int) =~= slots);
        assert(extras.take(extras.len() as int) =~= extras);
        // START RUST
        self.tick()?;
        let mark = self.roots.mark();
        let value = self.sequence_read(src, from)?;
        self.sequence_write(dst, to, value, args, true)?;
        self.roots.restore(mark);
        Ok(())
        // END RUST
    }
}
}

// A redirect list contains consecutive non-callable handler targets.
// Its terminal response is either a callback or a missing handler.
verus! {
    #[derive(Clone,Copy)]
    enum SetTarget {
        Table(u64),
        Other,
    }

    spec fn terminal_anchor(dst:SetTarget,hops:Seq<SetTarget>,callback:bool) -> Option<Value> {
        if hops.len()>=2000 || callback {None}
        else {
            let target=if hops.len()==0 {dst} else {hops.last()};
            match target {
                SetTarget::Table(id)=>Some(Value::Object(id)),
                SetTarget::Other=>None,
            }
        }
    }

    fn anchor_after(dst:SetTarget,hops:&[SetTarget],callback:bool) -> (out:Option<Value>)
        ensures out==terminal_anchor(dst,hops@,callback),
    {
        let mut target=dst;
        let mut i=0usize;
        while i<2000
            invariant
                i<=2000,i<=hops.len(),
                target==if i==0 {dst} else {hops@[i-1]},
            decreases 2000-i
        {
            if i==hops.len() {
                if callback {return None;}
                return match target {
                    SetTarget::Table(id)=>Some(Value::Object(id)),
                    SetTarget::Other=>None,
                };
            }
            target=hops[i];
            i+=1;
        }
        None
    }

    fn refused_write(args:&[Value],copied:bool,value:Value,anchor:Value)
        -> (row:Vec<Value>)
        requires args.len()+2<=usize::MAX,
        ensures ({
            let operands=if copied {args@.push(value)} else {args@};
            &&& row@==operands.push(anchor)
            &&& row.len()==args.len()+if copied {2int} else {1int}
            &&& row@.take(args.len() as int)==args@
            &&& row@.last()==anchor
            &&& copied ==> row@[args.len() as int]==value
        }),
    {
        let mut row=Vec::new();
        let mut j=0usize;
        while j<args.len()
            invariant j<=args.len(),row@==args@.take(j as int),
            decreases args.len()-j
        {
            assert(row@.push(args@[j as int]) =~= args@.take(j+1));
            row.push(args[j]);
            j+=1;
        }
        assert(row@ =~= args@);
        if copied {row.push(value);}
        row.push(anchor);
        assert(row@.take(args.len() as int) =~= args@);
        row
    }

    fn retained_write(args:&[Value],copied:bool,value:Value,
                      dst:SetTarget,hops:&[SetTarget],callback:bool)
        -> (out:Option<Vec<Value>>)
        requires args.len()+2<=usize::MAX,
        ensures ({
            let anchor=terminal_anchor(dst,hops@,callback);
            let operands=if copied {args@.push(value)} else {args@};
            &&& out.is_some()==anchor.is_some()
            &&& out.is_some() ==> out.unwrap()@==operands.push(anchor.unwrap())
        }),
    {
        let anchor=anchor_after(dst,hops,callback)?;
        Some(refused_write(args,copied,value,anchor))
    }
}
