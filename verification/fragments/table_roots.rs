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

    fn copy_index(&mut self, src: &Value, from: i64, dst: &Value, to: i64) -> (r: Result<()>)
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
        self.assign_value(dst.clone(), Key::Int(to), value)?;
        self.roots.restore(mark);
        Ok(())
        // END RUST
    }
}
}
