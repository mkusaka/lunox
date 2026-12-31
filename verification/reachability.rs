//! One atomic mark of the collector, on the functions the runtime calls.
//! Collectable is the boundary: its contracts say that the implementation
//! in src/gc.rs reads every root lane and every edge of one graph.
#![feature(proc_macro_hygiene)]
use std::collections::{BTreeMap, BTreeSet};
use vstd::laws_cmp::{obeys_cmp, obeys_cmp_concrete_eq};
use vstd::prelude::*;
use vstd::std_specs::btree::{borrowed_key_ordering_matches, btree_map_inv, btree_set_inv};

#[path = "../src/kernels/edges.rs"]
mod edges;
#[path = "../src/kernels/queue.rs"]
mod queue;
#[path = "../src/kernels/reachability.rs"]
mod kernels;
#[path = "../src/kernels/finalization.rs"]
mod finalization;
pub(crate) use edges::*;
pub(crate) use queue::*;
use finalization::pend_finalizer;
use kernels::*;

#[path = "fragments/gc_graph.rs"]
mod gc_graph;
#[path = "fragments/queue_step.rs"]
mod queue_step;
use gc_graph::{reachable, round, Heap};

verus! {
// Only finalizer indices matter to this unit.
#[derive(Clone,Copy)]
struct Value;
type Values = Vec<Value>;

type Pending = Map<Object,Vec<Object>>;

// The derived order of Object is the one BTreeSet and BTreeMap use.
spec fn lawful() -> bool {
    &&& obeys_cmp::<Object>()
    &&& obeys_cmp_concrete_eq::<Object>()
    &&& borrowed_key_ordering_matches::<Object,Object>()
}

spec fn waiting(p:Pending,k:Object,v:Object) -> bool {
    p.contains_key(k) && p[k]@.contains(v)
}

spec fn entry_ephemeron(weak:(bool,bool),key:Option<Object>,value:Option<Object>,
                        k:Object,v:Object) -> bool {
    weak.0 && !weak.1 && key==Some(k) && value==Some(v)
}

spec fn entry_strong(weak:(bool,bool),key:Option<Object>,value:Option<Object>,x:Object) -> bool {
    ||| !weak.0 && key==Some(x)
    ||| !weak.1 && value==Some(x) && (!weak.0 || key.is_none())
}

spec fn entry_ready(weak:(bool,bool),key:Option<Object>,value:Option<Object>,
                    marked:Set<Object>,x:Object) -> bool {
    ||| entry_strong(weak,key,value,x)
    ||| key.is_some() && marked.contains(key.unwrap())
        && entry_ephemeron(weak,key,value,key.unwrap(),x)
}

spec fn present(object:Option<Object>,marked:Set<Object>) -> bool {
    object.is_some() ==> marked.contains(object.unwrap())
}

type Row = (Option<Object>,Option<Object>);

// One of the rows puts x on the work stack, or waits for its key.
spec fn rows_ready(weak:(bool,bool),rows:Seq<Row>,marked:Set<Object>,x:Object) -> bool {
    exists |i:int| 0<=i<rows.len() && entry_ready(weak,(#[trigger] rows[i]).0,rows[i].1,marked,x)
}

spec fn rows_ephemeron(weak:(bool,bool),rows:Seq<Row>,k:Object,v:Object) -> bool {
    exists |i:int| 0<=i<rows.len() && entry_ephemeron(weak,(#[trigger] rows[i]).0,rows[i].1,k,v)
}

trait Rows {
    // The entries not yet yielded.
    spec fn rest(&self) -> Seq<Row>;
    fn next_row(&mut self) -> (out:Option<Row>)
        ensures match out {
            Some(row) => old(self).rest().len()>0 && row==old(self).rest()[0]
                && final(self).rest()==old(self).rest().skip(1),
            None => old(self).rest().len()==0 && final(self).rest()==old(self).rest(),
        };
}

spec fn wraps_table(metatable:Option<usize>,x:Object) -> bool {
    metatable is Some && x==Object::Table(metatable->0)
}

spec fn wraps(wrapper:Option<usize>,x:Object) -> bool {
    wrapper is Some && x==Object::Thread(wrapper->0)
}

trait Cells {
    // The cells not yet yielded.
    spec fn rest(&self) -> Seq<Option<Object>>;
    fn next_cell(&mut self) -> (out:Option<Option<Object>>)
        ensures match out {
            Some(cell) => old(self).rest().len()>0 && cell==old(self).rest()[0]
                && final(self).rest()==old(self).rest().skip(1),
            None => old(self).rest().len()==0 && final(self).rest()==old(self).rest(),
        };
}

proof fn taken_cells(cells:Seq<Option<Object>>,n:int)
    requires 0<=n<cells.len(),
    ensures forall |c:Option<Object>| #[trigger] cells.take(n+1).contains(c)
        == (cells.take(n).contains(c) || c==cells[n]),
{
    let prior=cells.take(n);
    let next=cells.take(n+1);
    assert(next =~= prior.push(cells[n]));
    assert forall |c:Option<Object>| #[trigger] prior.push(cells[n]).contains(c)
        == (prior.contains(c) || c==cells[n]) by {
        let q=prior.push(cells[n]);
        if prior.contains(c) {
            let j=prior.index_of(c);
            assert(q[j]==c);
        }
        assert(q[n]==cells[n]);
        if q.contains(c) && c!=cells[n] {
            let j=q.index_of(c);
            assert(prior[j]==c);
        }
    }
}

trait ThreadParts {
    // Objects reported so far, and those one part of the thread holds.
    spec fn visited(&self) -> ISet<Object>;
    spec fn holds(&self,part:ThreadPart) -> ISet<Object>;
    fn part(&mut self,part:ThreadPart)
        ensures
            forall |p:ThreadPart| final(self).holds(p)==#[trigger] old(self).holds(p),
            forall |x:Object| #[trigger] final(self).visited().contains(x)
                == (old(self).visited().contains(x) || old(self).holds(part).contains(x));
}

trait Sweeping: Sized {
    // The sweep list and the two free lists.
    spec fn waiting(&self) -> Seq<Object>;
    spec fn free_tables(&self) -> Seq<usize>;
    spec fn free_functions(&self) -> Seq<usize>;
    fn next_victim(&mut self) -> (out:Option<Object>)
        ensures
            final(self).free_tables()==old(self).free_tables(),
            final(self).free_functions()==old(self).free_functions(),
            match out {
                Some(x) => old(self).waiting().len()>0 && x==old(self).waiting().last()
                    && final(self).waiting()==old(self).waiting().drop_last(),
                None => old(self).waiting().len()==0 && final(self).waiting()==old(self).waiting(),
            };
    fn release(&mut self,object:Object) -> (fields:usize)
        ensures
            final(self).waiting()==old(self).waiting(),
            final(self).free_tables()==match object {
                Object::Table(id) => old(self).free_tables().push(id),
                _ => old(self).free_tables(),
            },
            final(self).free_functions()==match object {
                Object::Function(id) => old(self).free_functions().push(id),
                _ => old(self).free_functions(),
            };
}

// The free lists after the entries from `from` on left the sweep list.
spec fn tables_after(free:Seq<usize>,work:Seq<Object>,from:int) -> Seq<usize>
    decreases work.len()-from,
{
    if from<0 || from>=work.len() { free }
    else {
        let prior=tables_after(free,work,from+1);
        match work[from] { Object::Table(id) => prior.push(id), _ => prior }
    }
}

spec fn functions_after(free:Seq<usize>,work:Seq<Object>,from:int) -> Seq<usize>
    decreases work.len()-from,
{
    if from<0 || from>=work.len() { free }
    else {
        let prior=functions_after(free,work,from+1);
        match work[from] { Object::Function(id) => prior.push(id), _ => prior }
    }
}

// Exactly the entries from `left` on were released, last first.
spec fn released<H:Sweeping>(before:&H,after:&H,left:int) -> bool {
    &&& after.free_tables()==tables_after(before.free_tables(),before.waiting(),left)
    &&& after.free_functions()==functions_after(before.free_functions(),before.waiting(),left)
}

proof fn nothing_released<H:Sweeping>(h:&H,n:int)
    requires n==h.waiting().len(),
    ensures released(h,h,n),
{
}

proof fn one_released<H:Sweeping>(before:&H,prior:&H,after:&H,object:Object)
    requires
        prior.waiting().len()>0, prior.waiting().len()<=before.waiting().len(),
        prior.waiting()==before.waiting().take(prior.waiting().len() as int),
        released(before,prior,prior.waiting().len() as int),
        object==prior.waiting().last(),
        after.waiting()==prior.waiting().drop_last(),
        after.free_tables()==match object {
            Object::Table(id) => prior.free_tables().push(id),
            _ => prior.free_tables(),
        },
        after.free_functions()==match object {
            Object::Function(id) => prior.free_functions().push(id),
            _ => prior.free_functions(),
        },
    ensures released(before,after,after.waiting().len() as int),
{
    let n=after.waiting().len() as int;
    assert(before.waiting()[n]==object);
}

// No slot is both waiting and free, and none waits twice.
spec fn apart(work:Seq<Object>,tables:Seq<usize>,functions:Seq<usize>) -> bool {
    &&& work.no_duplicates()
    &&& forall |i:int| 0<=i<work.len() ==> match #[trigger] work[i] {
            Object::Table(id) => !tables.contains(id),
            Object::Function(id) => !functions.contains(id),
            _ => true,
        }
}

proof fn pushed_member(s:Seq<usize>,id:usize)
    ensures forall |x:usize| #[trigger] s.push(id).contains(x) == (s.contains(x) || x==id),
{
    assert forall |x:usize| #[trigger] s.push(id).contains(x) == (s.contains(x) || x==id) by {
        let q=s.push(id);
        if s.contains(x) {
            let j=s.index_of(x);
            assert(q[j]==x);
        }
        assert(q[s.len() as int]==id);
        if q.contains(x) && x!=id {
            let j=q.index_of(x);
            assert(s[j]==x);
        }
    }
}

// A slice keeps the two lists apart and releases only what waited.
proof fn sweep_apart(work:Seq<Object>,tables:Seq<usize>,functions:Seq<usize>,left:int)
    requires apart(work,tables,functions), 0<=left<=work.len(),
    ensures
        apart(work.take(left),tables_after(tables,work,left),functions_after(functions,work,left)),
        forall |id:usize| #[trigger] tables_after(tables,work,left).contains(id)
            ==> tables.contains(id) || work.skip(left).contains(Object::Table(id)),
        forall |id:usize| #[trigger] functions_after(functions,work,left).contains(id)
            ==> functions.contains(id) || work.skip(left).contains(Object::Function(id)),
    decreases work.len()-left,
{
    if left==work.len() {
        assert(work.take(left) =~= work);
        return;
    }
    sweep_apart(work,tables,functions,left+1);
    let next=tables_after(tables,work,left+1);
    let other=functions_after(functions,work,left+1);
    let tail=work.skip(left+1);
    assert(tail =~= work.skip(left).skip(1));
    assert forall |x:Object| #[trigger] tail.contains(x) implies work.skip(left).contains(x) by {
        let j=tail.index_of(x);
        assert(work.skip(left)[j+1]==x);
    }
    assert(work.skip(left)[0]==work[left]);
    match work[left] {
        Object::Table(id) => { pushed_member(next,id); }
        Object::Function(id) => { pushed_member(other,id); }
        _ => {}
    }
    let kept=work.take(left);
    assert forall |i:int| 0<=i<kept.len() implies match #[trigger] kept[i] {
        Object::Table(id) => !tables_after(tables,work,left).contains(id),
        Object::Function(id) => !functions_after(functions,work,left).contains(id),
        _ => true,
    } by {
        assert(work.take(left+1)[i]==kept[i]);
        assert(work[i]!=work[left]);
    }
    assert forall |i:int,j:int| 0<=i<kept.len() && 0<=j<kept.len() && i!=j
        implies kept[i]!=kept[j] by { assert(work[i]!=work[j]); }
}

// The slot an allocation takes between two slices, from a free list or by
// growing an arena, does not wait to be swept, and the lists stay apart.
proof fn reused_kept(work:Seq<Object>,tables:Seq<usize>,functions:Seq<usize>)
    requires apart(work,tables,functions),
    ensures
        tables.len()>0 ==> !work.contains(Object::Table(tables.last()))
            && apart(work,tables.drop_last(),functions),
        functions.len()>0 ==> !work.contains(Object::Function(functions.last()))
            && apart(work,tables,functions.drop_last()),
{
    if tables.len()>0 {
        let id=tables.last();
        assert(tables[tables.len()-1]==id);
        if work.contains(Object::Table(id)) {
            let i=work.index_of(Object::Table(id));
            assert(work[i]==Object::Table(id));
        }
        assert forall |x:usize| tables.drop_last().contains(x) implies #[trigger] tables.contains(x) by {
            let j=tables.drop_last().index_of(x);
            assert(tables[j]==x);
        }
    }
    if functions.len()>0 {
        let id=functions.last();
        assert(functions[functions.len()-1]==id);
        if work.contains(Object::Function(id)) {
            let i=work.index_of(Object::Function(id));
            assert(work[i]==Object::Function(id));
        }
        assert forall |x:usize| functions.drop_last().contains(x) implies #[trigger] functions.contains(x) by {
            let j=functions.drop_last().index_of(x);
            assert(functions[j]==x);
        }
    }
}

// Stated on what `sweep_slice` and `take_slot` ensure: the slot taken from a
// free list is not released by any later slice.
proof fn taken_not_released<H:Sweeping>(before:&H,after:&H,left:int,
                                        tables:Seq<usize>,functions:Seq<usize>)
    requires
        apart(before.waiting(),tables,functions),
        0<=left<=before.waiting().len(),
        after.waiting()==before.waiting().take(left),
        released(before,after,left),
    ensures
        tables.len()>0 ==> !before.waiting().skip(left).contains(Object::Table(tables.last()))
            && !after.waiting().contains(Object::Table(tables.last())),
        functions.len()>0 ==>
            !before.waiting().skip(left).contains(Object::Function(functions.last()))
            && !after.waiting().contains(Object::Function(functions.last())),
{
    let work=before.waiting();
    reused_kept(work,tables,functions);
    assert forall |x:Object| #[trigger] work.take(left).contains(x) implies work.contains(x) by {
        let j=work.take(left).index_of(x);
        assert(work[j]==x);
    }
    assert forall |x:Object| #[trigger] work.skip(left).contains(x) implies work.contains(x) by {
        let j=work.skip(left).index_of(x);
        assert(work[left+j]==x);
    }
}

// A slot made by growing an arena lies past every listed one. Growth is a
// std push in the runtime, so this speaks about the list only.
proof fn grown_not_listed(tables:usize,functions:usize,excluded:Set<Object>)
    requires tables+functions<usize::MAX,
    ensures
        !victims(tables,excluded,tables+functions).contains(Object::Table(tables)),
        !victims(tables,excluded,tables+functions).contains(Object::Function(functions)),
{
    victims_exact(tables,excluded,tables+functions);
}

// What `age` leaves in the old set lies in the marks. The list built from a
// superset of them holds none of it, and no slice of that list releases it.
proof fn old_not_swept(tables:usize,arena:usize,free_tables:Seq<usize>,free_functions:Seq<usize>,
                       first:Set<Object>,marks:Set<Object>,old_set:Set<Object>,left:int)
    requires
        tables<=arena,
        old_set==first || old_set==Set::<Object>::empty(),
        first.subset_of(marks),
    ensures ({
        let work=victims(tables,excluded(free_tables,free_functions,Seq::empty()).union(marks),
                         arena as int);
        0<=left<=work.len() ==> forall |x:Object| #[trigger] old_set.contains(x)
            ==> !work.contains(x) && !work.take(left).contains(x) && !work.skip(left).contains(x)
    }),
{
    let out=excluded(free_tables,free_functions,Seq::empty()).union(marks);
    let work=victims(tables,out,arena as int);
    victims_exact(tables,out,arena as int);
    if 0<=left<=work.len() {
        assert forall |x:Object| #[trigger] old_set.contains(x)
            implies !work.contains(x) && !work.take(left).contains(x) && !work.skip(left).contains(x) by {
            assert(first.contains(x));
            assert(marks.contains(x));
            assert(out.contains(x));
            assert(!work.contains(x));
            if work.take(left).contains(x) {
                let j=work.take(left).index_of(x);
                assert(work[j]==x);
            }
            if work.skip(left).contains(x) {
                let j=work.skip(left).index_of(x);
                assert(work[left+j]==x);
            }
        }
    }
}

// A minor mark keeps everything the old set held, so consecutive minor
// cycles only grow it.
proof fn minor_keeps_old<H:Graph>(h:&H,first:Set<Object>)
    requires forall |x:Object| #[trigger] first.contains(x)==reachable(graph(h,roots(h))).contains(x),
    ensures h.lane_roots(Lane::Tenured).subset_of(ISet::new(|x:Object| first.contains(x))),
{
    reachable_least(graph(h,roots(h)));
    assert forall |x:Object| #[trigger] h.lane_roots(Lane::Tenured).contains(x)
        implies first.contains(x) by {
        assert(roots(h).contains(x));
    }
}

// The list that either builder makes on an empty one is apart from the
// free lists.
proof fn listed_apart(tables:usize,arena:usize,free_tables:Seq<usize>,free_functions:Seq<usize>,
                      marks:Set<Object>)
    requires tables<=arena,
    ensures apart(victims(tables,excluded(free_tables,free_functions,Seq::empty()).union(marks),
                          arena as int),
                  free_tables,free_functions),
{
    let out=excluded(free_tables,free_functions,Seq::empty()).union(marks);
    let work=victims(tables,out,arena as int);
    victims_exact(tables,out,arena as int);
    assert forall |i:int| 0<=i<work.len() implies match #[trigger] work[i] {
        Object::Table(id) => !free_tables.contains(id),
        Object::Function(id) => !free_functions.contains(id),
        _ => true,
    } by {
        assert(work.contains(work[i]));
        match work[i] {
            Object::Table(id) => if free_tables.contains(id) {
                assert(free_tables.to_set().contains(id));
                assert(out.contains(work[i]));
            }
            Object::Function(id) => if free_functions.contains(id) {
                assert(free_functions.to_set().contains(id));
                assert(out.contains(work[i]));
            }
            _ => {}
        }
    }
}

proof fn rows_step(weak:(bool,bool),rows:Seq<Row>,marked:Set<Object>,n:int)
    requires 0<=n<rows.len(),
    ensures
        forall |x:Object| #[trigger] rows_ready(weak,rows.take(n+1),marked,x)
            == (rows_ready(weak,rows.take(n),marked,x)
                || entry_ready(weak,rows[n].0,rows[n].1,marked,x)),
        forall |k:Object,v:Object| #[trigger] rows_ephemeron(weak,rows.take(n+1),k,v)
            == (rows_ephemeron(weak,rows.take(n),k,v) || entry_ephemeron(weak,rows[n].0,rows[n].1,k,v)),
{
    let prior=rows.take(n);
    let next=rows.take(n+1);
    assert(next[n]==rows[n]);
    assert forall |x:Object| #[trigger] rows_ready(weak,next,marked,x)
        == (rows_ready(weak,prior,marked,x) || entry_ready(weak,rows[n].0,rows[n].1,marked,x)) by {
        if rows_ready(weak,prior,marked,x) {
            let i=choose |i:int| 0<=i<prior.len() && entry_ready(weak,(#[trigger] prior[i]).0,prior[i].1,marked,x);
            assert(next[i]==prior[i]);
        }
        if rows_ready(weak,next,marked,x) {
            let i=choose |i:int| 0<=i<next.len() && entry_ready(weak,(#[trigger] next[i]).0,next[i].1,marked,x);
            if i<n { assert(prior[i]==next[i]); }
        }
    }
    assert forall |k:Object,v:Object| #[trigger] rows_ephemeron(weak,next,k,v)
        == (rows_ephemeron(weak,prior,k,v) || entry_ephemeron(weak,rows[n].0,rows[n].1,k,v)) by {
        if rows_ephemeron(weak,prior,k,v) {
            let i=choose |i:int| 0<=i<prior.len() && entry_ephemeron(weak,(#[trigger] prior[i]).0,prior[i].1,k,v);
            assert(next[i]==prior[i]);
        }
        if rows_ephemeron(weak,next,k,v) {
            let i=choose |i:int| 0<=i<next.len() && entry_ephemeron(weak,(#[trigger] next[i]).0,next[i].1,k,v);
            if i<n { assert(prior[i]==next[i]); }
        }
    }
}

// What the collector must read, as specification only.
trait Graph: Sized {
    spec fn lane_roots(&self,lane:Lane) -> ISet<Object>;
    spec fn edges(&self) -> ISet<(Object,Object)>;
    // Owner, key and value of an entry whose table has weak keys only.
    spec fn weak_keys(&self) -> ISet<(Object,Object,Object)>;
    // Every allocated object.
    spec fn arena(&self) -> Set<Object>;
    // Objects with a pending finalizer, in registration order.
    spec fn registered(&self) -> Seq<usize>;
    // Tables read so far with a weak mode, and whether their values are weak.
    spec fn weak_list(&self) -> Seq<(usize,bool)>;
    // Table and value of every stored entry whose value is an object.
    spec fn value_rows(&self) -> ISet<(usize,Object)>;
}

trait Collectable: Graph {
    fn lane(&self,lane:Lane,queue:&mut Vec<Object>)
        ensures forall |x:Object| #[trigger] final(queue)@.contains(x) ==
            (old(queue)@.contains(x) || self.lane_roots(lane).contains(x));

    fn scan(&mut self,object:Object,marked:&BTreeSet<Object>,queue:&mut Vec<Object>,
            pending:&mut BTreeMap<Object,Vec<Object>>)
        requires
            lawful(), btree_set_inv(marked), btree_map_inv(old(pending)),
            marked@.contains(object), old(self).arena().contains(object),
        ensures
            same_graph(old(self),final(self)), btree_map_inv(final(pending)),
            forall |x:Object| #[trigger] final(queue)@.contains(x) ==
                (old(queue)@.contains(x) || old(self).edges().contains((object,x))
                 || exists |k:Object| #[trigger] old(self).weak_keys().contains((object,k,x))
                        && marked@.contains(k)),
            forall |k:Object,v:Object| #[trigger] waiting(final(pending)@,k,v) ==
                (waiting(old(pending)@,k,v)
                 || old(self).weak_keys().contains((object,k,v)) && !marked@.contains(k));

    // Ages the marks. A minor cycle replaces the old set with what this
    // mark found.
    fn tenure(&mut self,marked:&BTreeSet<Object>)
        requires lawful(), btree_set_inv(marked), bounded(old(self)),
        ensures
            old(self).edges()==final(self).edges(), old(self).weak_keys()==final(self).weak_keys(),
            old(self).arena()==final(self).arena(), old(self).registered()==final(self).registered(),
            old(self).value_rows()==final(self).value_rows(),
            old(self).weak_list()==final(self).weak_list(),
            forall |x:Object| #[trigger] roots(final(self)).contains(x)
                ==> roots(old(self)).contains(x) || marked@.contains(x);

    // None only when every registration is marked.
    fn take_registrations(&mut self,marked:&BTreeSet<Object>) -> (out:Option<Vec<usize>>)
        requires lawful(), btree_set_inv(marked),
        ensures
            same_heap(old(self),final(self)),
            old(self).weak_list()==final(self).weak_list(),
            match out {
                Some(ids) => ids@==old(self).registered(),
                None => old(self).registered()==final(self).registered()
                    && forall |i:int| 0<=i<old(self).registered().len()
                        ==> marked@.contains(Object::Table(#[trigger] old(self).registered()[i])),
            };

    fn restore_registrations(&mut self,ids:Vec<usize>)
        ensures
            same_heap(old(self),final(self)),
            old(self).weak_list()==final(self).weak_list(),
            final(self).registered()==ids@;

    fn weak_count(&self) -> (out:usize)
        ensures out==self.weak_list().len();

    fn weak_table(&self,index:usize) -> (out:(usize,bool))
        requires index<self.weak_list().len(),
        ensures out==self.weak_list()[index as int];

    // Only rows of one table that was already read can change.
    fn drop_dead_values(&mut self,table:usize,marked:&BTreeSet<Object>)
        requires lawful(), btree_set_inv(marked), bounded(old(self)),
        ensures
            forall |t:usize,v:Object| #[trigger] final(self).value_rows().contains((t,v))
                == (old(self).value_rows().contains((t,v)) && (t!=table || marked@.contains(v))),
            final(self).edges().subset_of(old(self).edges()),
            forall |u:Object,v:Object| old(self).edges().contains((u,v)) && !marked@.contains(u)
                ==> #[trigger] final(self).edges().contains((u,v)),
            old(self).weak_keys()==final(self).weak_keys(),
            old(self).arena()==final(self).arena(), roots(old(self))==roots(final(self)),
            old(self).registered()==final(self).registered(),
            old(self).weak_list()==final(self).weak_list();
}

// Everything but the registrations.
spec fn same_heap<H:Graph>(a:&H,b:&H) -> bool {
    &&& roots(a)==roots(b)
    &&& a.edges()==b.edges() &&& a.weak_keys()==b.weak_keys()
    &&& a.arena()==b.arena() &&& a.value_rows()==b.value_rows()
}

// The rows of the first n listed weak-valued tables hold marked values
// only, and nothing else changed that marking reads.
spec fn cleared_values<H:Graph>(before:&H,after:&H,marked:Set<Object>,n:int) -> bool {
    &&& forall |t:usize,v:Object| #[trigger] after.value_rows().contains((t,v))
            == (before.value_rows().contains((t,v)) && (marked.contains(v)
                || !exists |j:int| 0<=j<n && #[trigger] before.weak_list()[j]==(t,true)))
    &&& after.edges().subset_of(before.edges())
    &&& forall |u:Object,v:Object| before.edges().contains((u,v)) && !marked.contains(u)
            ==> #[trigger] after.edges().contains((u,v))
    &&& before.weak_keys()==after.weak_keys()
    &&& before.arena()==after.arena() &&& roots(before)==roots(after)
    &&& before.registered()==after.registered()
    &&& before.weak_list()==after.weak_list()
}

proof fn dropped<H:Graph>(first:&H,before:&H,after:&H,marked:Set<Object>,i:int,table:usize)
    requires
        cleared_values(first,before,marked,i), 0<=i<first.weak_list().len(),
        first.weak_list()[i]==(table,true),
        forall |t:usize,v:Object| #[trigger] after.value_rows().contains((t,v))
            == (before.value_rows().contains((t,v)) && (t!=table || marked.contains(v))),
        after.edges().subset_of(before.edges()),
        forall |u:Object,v:Object| before.edges().contains((u,v)) && !marked.contains(u)
            ==> #[trigger] after.edges().contains((u,v)),
        before.weak_keys()==after.weak_keys(), before.arena()==after.arena(),
        roots(before)==roots(after), before.registered()==after.registered(),
        before.weak_list()==after.weak_list(),
    ensures cleared_values(first,after,marked,i+1),
{
    assert forall |t:usize,v:Object| #[trigger] after.value_rows().contains((t,v))
        == (first.value_rows().contains((t,v)) && (marked.contains(v)
            || !exists |j:int| 0<=j<i+1 && #[trigger] first.weak_list()[j]==(t,true))) by {
        assert(before.value_rows().contains((t,v)) == (first.value_rows().contains((t,v))
            && (marked.contains(v) || !exists |j:int| 0<=j<i && #[trigger] first.weak_list()[j]==(t,true))));
    }
}

proof fn skipped<H:Graph>(first:&H,after:&H,marked:Set<Object>,i:int)
    requires
        cleared_values(first,after,marked,i), 0<=i<first.weak_list().len(),
        !first.weak_list()[i].1,
    ensures cleared_values(first,after,marked,i+1),
{
    assert forall |t:usize,v:Object| #[trigger] after.value_rows().contains((t,v))
        == (first.value_rows().contains((t,v)) && (marked.contains(v)
            || !exists |j:int| 0<=j<i+1 && #[trigger] first.weak_list()[j]==(t,true))) by {
        if first.weak_list()[i]==(t,true) { assert(false); }
    }
}

// Slots are listed tables first, then functions.
spec fn decode(tables:usize,slot:int) -> Object {
    if slot<tables { Object::Table(slot as usize) } else { Object::Function((slot-tables) as usize) }
}

spec fn victims(tables:usize,excluded:Set<Object>,n:int) -> Seq<Object>
    decreases n,
{
    if n<=0 { Seq::empty() }
    else if excluded.contains(decode(tables,n-1)) { victims(tables,excluded,n-1) }
    else { victims(tables,excluded,n-1).push(decode(tables,n-1)) }
}

spec fn table_of(free:Seq<usize>,x:Object) -> bool {
    match x { Object::Table(id) => free.contains(id), _ => false }
}

spec fn function_of(free:Seq<usize>,x:Object) -> bool {
    match x { Object::Function(id) => free.contains(id), _ => false }
}

// What the sweep list leaves out.
spec fn excluded(free_tables:Seq<usize>,free_functions:Seq<usize>,marks:Seq<Object>) -> Set<Object> {
    free_tables.to_set().map(|id:usize| Object::Table(id))
        .union(free_functions.to_set().map(|id:usize| Object::Function(id)))
        .union(marks.to_set())
}

spec fn in_bounds(limit:usize,ids:Seq<usize>) -> bool {
    forall |i:int| 0<=i<ids.len() ==> #[trigger] ids[i]<limit
}

spec fn in_arena(tables:usize,functions:usize,x:Object) -> bool {
    match x {
        Object::Table(id) => id<tables,
        Object::Function(id) => id<functions,
        Object::Thread(_) => true,
    }
}

trait Marks {
    spec fn rest(&self) -> Seq<Object>;
    fn next_mark(&mut self) -> (out:Option<Object>)
        ensures match out {
            Some(x) => old(self).rest().len()>0 && x==old(self).rest()[0]
                && final(self).rest()==old(self).rest().skip(1),
            None => old(self).rest().len()==0 && final(self).rest()==old(self).rest(),
        };
}

proof fn taken(ids:Seq<usize>,i:int)
    requires 0<=i<ids.len(),
    ensures forall |x:usize| #[trigger] ids.take(i+1).contains(x)
        == (ids.take(i).contains(x) || x==ids[i]),
{
    assert(ids.take(i+1) =~= ids.take(i).push(ids[i]));
    assert forall |x:usize| #[trigger] ids.take(i).push(ids[i]).contains(x)
        == (ids.take(i).contains(x) || x==ids[i]) by {
        let p=ids.take(i);
        let q=p.push(ids[i]);
        if p.contains(x) {
            let j=p.index_of(x);
            assert(q[j]==x);
        }
        assert(q[i]==ids[i]);
        if q.contains(x) && x!=ids[i] {
            let j=q.index_of(x);
            assert(p[j]==x);
        }
    }
}

proof fn excluded_member(a:Seq<usize>,b:Seq<usize>,marks:Seq<Object>,x:Object)
    ensures excluded(a,b,marks).contains(x)
        == (table_of(a,x) || function_of(b,x) || marks.contains(x)),
{
    let t=a.to_set().map(|id:usize| Object::Table(id));
    let f=b.to_set().map(|id:usize| Object::Function(id));
    assert(t.contains(x)==table_of(a,x)) by {
        if let Object::Table(id)=x { if a.contains(id) { assert(a.to_set().contains(id)); } }
    }
    assert(f.contains(x)==function_of(b,x)) by {
        if let Object::Function(id)=x { if b.contains(id) { assert(b.to_set().contains(id)); } }
    }
}

proof fn marked_slots(tables:usize,functions:usize,a:Seq<usize>,b:Seq<usize>)
    requires tables+functions<=usize::MAX, in_bounds(tables,a), in_bounds(functions,b),
    ensures forall |j:int| 0<=j<tables+functions ==>
        #[trigger] excluded(a,b,Seq::empty()).contains(decode(tables,j))
            == (a.contains(j as usize) || (j>=tables && b.contains((j-tables) as usize))),
{
    assert forall |j:int| 0<=j<tables+functions implies
        #[trigger] excluded(a,b,Seq::empty()).contains(decode(tables,j))
            == (a.contains(j as usize) || (j>=tables && b.contains((j-tables) as usize))) by {
        excluded_member(a,b,Seq::empty(),decode(tables,j));
        if a.contains(j as usize) {
            let i=a.index_of(j as usize);
            assert(a[i]<tables);
        }
    }
}

proof fn marked_step(tables:usize,functions:usize,a:Seq<usize>,b:Seq<usize>,all:Seq<Object>,n:int)
    requires tables+functions<=usize::MAX, 0<=n<all.len(),
    ensures forall |x:Object| #[trigger] excluded(a,b,all.take(n+1)).contains(x)
        == (excluded(a,b,all.take(n)).contains(x) || x==all[n]),
{
    assert forall |x:Object| #[trigger] excluded(a,b,all.take(n+1)).contains(x)
        == (excluded(a,b,all.take(n)).contains(x) || x==all[n]) by {
        excluded_member(a,b,all.take(n+1),x);
        excluded_member(a,b,all.take(n),x);
        let p=all.take(n);
        let q=all.take(n+1);
        assert(q =~= p.push(all[n]));
        assert(q[n]==all[n]);
        if p.contains(x) { let j=p.index_of(x); assert(q[j]==x); }
        if q.contains(x) && x!=all[n] { let j=q.index_of(x); assert(p[j]==x); }
    }
}

proof fn victim_step(tables:usize,excluded:Set<Object>,i:int,prior:Seq<Object>)
    requires 0<=i,
    ensures
        excluded.contains(decode(tables,i))
            ==> prior+victims(tables,excluded,i+1)==prior+victims(tables,excluded,i),
        !excluded.contains(decode(tables,i))
            ==> prior+victims(tables,excluded,i+1)
                ==(prior+victims(tables,excluded,i)).push(decode(tables,i)),
{
    assert((prior+victims(tables,excluded,i)).push(decode(tables,i))
        =~= prior+victims(tables,excluded,i).push(decode(tables,i)));
}

// The list holds exactly the slots that are neither marked nor free, once
// each. A slot handed out again between two slices was free or has been
// swept, so it is not on the rest of the list.
proof fn victims_exact(tables:usize,excluded:Set<Object>,n:int)
    requires 0<=n, n<=usize::MAX,
    ensures
        victims(tables,excluded,n).no_duplicates(),
        forall |x:Object| #[trigger] victims(tables,excluded,n).contains(x)
            == (!excluded.contains(x) && exists |j:int| 0<=j<n && #[trigger] decode(tables,j)==x),
    decreases n,
{
    if n>0 {
        victims_exact(tables,excluded,n-1);
        let prior=victims(tables,excluded,n-1);
        let item=decode(tables,n-1);
        assert(!prior.contains(item)) by {
            if prior.contains(item) {
                let j=choose |j:int| 0<=j<n-1 && #[trigger] decode(tables,j)==item;
                assert(j==n-1);
            }
        }
        assert forall |x:Object| #[trigger] victims(tables,excluded,n).contains(x)
            == (!excluded.contains(x) && exists |j:int| 0<=j<n && #[trigger] decode(tables,j)==x) by {
            if !excluded.contains(item) {
                let next=prior.push(item);
                if prior.contains(x) { let k=prior.index_of(x); assert(next[k]==x); }
                assert(next[prior.len() as int]==item);
                if next.contains(x) && x!=item { let k=next.index_of(x); assert(prior[k]==x); }
            }
            if exists |j:int| 0<=j<n && #[trigger] decode(tables,j)==x {
                let j=choose |j:int| 0<=j<n && #[trigger] decode(tables,j)==x;
                if j<n-1 { assert(prior.contains(x)==!excluded.contains(x)); }
            }
        }
    }
}

trait Finalizing {
    // Registrations whose finalizer was started, oldest first.
    spec fn calls(&self) -> Seq<usize>;
    // The deferred batches. The next batch is taken from the back.
    spec fn waiting(&self) -> Seq<usize>;
    spec fn exiting(&self) -> bool;
    // A collection inside the handler can only add newer batches in front.
    fn run_finalizer(&mut self,id:usize) -> (stop:bool)
        ensures
            final(self).calls()==old(self).calls().push(id),
            exists |added:Seq<usize>| final(self).waiting()==added+old(self).waiting(),
            stop ==> final(self).exiting();
    fn interrupted(&self) -> bool;
    fn defer_batch(&mut self,rest:&mut Vec<usize>)
        ensures
            final(self).calls()==old(self).calls(),
            final(self).waiting()==old(self).waiting()+old(rest)@,
            final(rest)@.len()==0;
}

// pending[n..] ran once each, from the back. pending[..n] is returned or
// sits at the back of the deferred batches, where it runs next.
spec fn batch_ran<F:Finalizing>(before:&F,after:&F,pending:Seq<usize>,rest:Seq<usize>,
                                n:int,added:Seq<usize>) -> bool {
    &&& 0<=n<=pending.len()
    &&& after.calls()==before.calls()+pending.skip(n).reverse()
    &&& (rest==pending.take(n) && after.waiting()==added+before.waiting())
        || (rest.len()==0 && after.waiting()==added+before.waiting()+pending.take(n))
}

proof fn batch_start<F:Finalizing>(first:&F,all:Seq<usize>)
    ensures
        first.calls()+all.skip(all.len() as int).reverse()==first.calls(),
        all.take(all.len() as int)==all,
        Seq::<usize>::empty()+first.waiting()==first.waiting(),
{
    assert(all.skip(all.len() as int).reverse() =~= Seq::<usize>::empty());
    assert(first.calls()+Seq::<usize>::empty() =~= first.calls());
    assert(all.take(all.len() as int) =~= all);
    assert(Seq::<usize>::empty()+first.waiting() =~= first.waiting());
}

proof fn batch_step<F:Finalizing>(first:&F,before:&F,after:&F,all:Seq<usize>,n:int,id:usize)
    requires
        0<n<=all.len(), id==all[n-1],
        before.calls()==first.calls()+all.skip(n).reverse(),
        after.calls()==before.calls().push(id),
    ensures
        after.calls()==first.calls()+all.skip(n-1).reverse(),
        all.take(n).drop_last()==all.take(n-1),
{
    assert(all.skip(n-1).reverse() =~= all.skip(n).reverse().push(id));
    assert((first.calls()+all.skip(n).reverse()).push(id)
        =~= first.calls()+all.skip(n).reverse().push(id));
    assert(all.take(n).drop_last() =~= all.take(n-1));
}

proof fn split_start(ids:Seq<usize>,marked:Set<Object>)
    ensures
        split(ids.take(0),marked,true)==Seq::<usize>::empty(),
        split(ids.take(0),marked,false)==Seq::<usize>::empty(),
{
    reveal(Seq::filter);
    assert(ids.take(0) =~= Seq::<usize>::empty());
}

proof fn split_step(ids:Seq<usize>,marked:Set<Object>,i:int)
    requires 0<=i<ids.len(),
    ensures
        forall |keep:bool| #[trigger] split(ids.take(i+1),marked,keep)
            == if marked.contains(Object::Table(ids[i]))==keep {
                split(ids.take(i),marked,keep).push(ids[i])
            } else { split(ids.take(i),marked,keep) },
{
    reveal(Seq::filter);
    assert(ids.take(i+1).drop_last() =~= ids.take(i));
}

proof fn split_marked(ids:Seq<usize>,marked:Set<Object>)
    requires forall |i:int| 0<=i<ids.len() ==> marked.contains(Object::Table(#[trigger] ids[i])),
    ensures split(ids,marked,true)==ids, split(ids,marked,false)==Seq::<usize>::empty(),
    decreases ids.len(),
{
    reveal(Seq::filter);
    if ids.len()>0 {
        let prior=ids.drop_last();
        split_marked(prior,marked);
        assert(prior.push(ids.last()) =~= ids);
    }
}

// No root, edge or registration leaves the arena.
spec fn bounded<H:Graph>(h:&H) -> bool {
    &&& forall |x:Object| #[trigger] roots(h).contains(x) ==> h.arena().contains(x)
    &&& forall |u:Object,v:Object| #[trigger] h.edges().contains((u,v)) ==> h.arena().contains(v)
    &&& forall |u:Object,k:Object,v:Object| #[trigger] h.weak_keys().contains((u,k,v))
            ==> h.arena().contains(v)
    &&& forall |i:int| 0<=i<h.registered().len()
            ==> h.arena().contains(Object::Table(#[trigger] h.registered()[i]))
}

spec fn roots<H:Graph>(h:&H) -> ISet<Object> {
    ISet::new(|x:Object| exists |lane:Lane| #[trigger] h.lane_roots(lane).contains(x))
}

spec fn same_graph<H:Graph>(a:&H,b:&H) -> bool {
    &&& roots(a)==roots(b)
    &&& a.edges()==b.edges() &&& a.weak_keys()==b.weak_keys()
    &&& a.arena()==b.arena() &&& a.registered()==b.registered()
    &&& a.value_rows()==b.value_rows()
}

spec fn graph<H:Graph>(h:&H,from:ISet<Object>) -> Heap<Object> {
    Heap{roots:from,edges:h.edges(),weak_keys:h.weak_keys()}
}

spec fn started<H:Graph>(h:&H,marked:Set<Object>,queue:Seq<Object>) -> Heap<Object> {
    graph(h,ISet::new(|x:Object| marked.contains(x) || queue.contains(x)))
}

spec fn marked_as(marked:Set<Object>,keep:bool) -> spec_fn(usize) -> bool {
    |id:usize| marked.contains(Object::Table(id))==keep
}

spec fn split(ids:Seq<usize>,marked:Set<Object>,keep:bool) -> Seq<usize> {
    ids.filter(marked_as(marked,keep))
}

proof fn split_member(ids:Seq<usize>,marked:Set<Object>,keep:bool,id:usize)
    ensures split(ids,marked,keep).contains(id)
        ==(ids.contains(id) && marked.contains(Object::Table(id))==keep),
{
    let p=marked_as(marked,keep);
    let out=split(ids,marked,keep);
    if out.contains(id) {
        ids.lemma_filter_contains_rev(p,id);
        let i=out.lemma_contains_to_index(id);
        ids.lemma_filter_pred(p,i);
    }
    if ids.contains(id) && p(id) {
        let j=ids.lemma_contains_to_index(id);
        ids.lemma_filter_contains(p,j);
    }
}

spec fn closed(h:Heap<Object>,m:ISet<Object>) -> bool {
    &&& forall |x:Object| #[trigger] h.roots.contains(x) ==> m.contains(x)
    &&& forall |u:Object,v:Object| #[trigger] h.edges.contains((u,v)) && m.contains(u) ==> m.contains(v)
    &&& forall |u:Object,k:Object,v:Object| #[trigger] h.weak_keys.contains((u,k,v))
        && m.contains(u) && m.contains(k) ==> m.contains(v)
}

proof fn closed_round(h:Heap<Object>,m:ISet<Object>)
    ensures closed(h,m)==(h.roots.subset_of(m) && round(h,m)==m),
{
    if closed(h,m) { assert(round(h,m) =~= m); }
    if h.roots.subset_of(m) && round(h,m)==m {
        assert forall |u:Object,v:Object| #[trigger] h.edges.contains((u,v)) && m.contains(u)
            implies m.contains(v) by { assert(round(h,m).contains(v)); }
        assert forall |u:Object,k:Object,v:Object| #[trigger] h.weak_keys.contains((u,k,v))
            && m.contains(u) && m.contains(k) implies m.contains(v) by { assert(round(h,m).contains(v)); }
    }
}

// The definition in gc_graph.rs is the least closed set.
proof fn reachable_least(h:Heap<Object>)
    ensures
        closed(h,reachable(h)),
        forall |c:ISet<Object>| #[trigger] closed(h,c) ==> reachable(h).subset_of(c),
{
    assert forall |c:ISet<Object>| #[trigger] closed(h,c) implies reachable(h).subset_of(c) by {
        closed_round(h,c);
    }
    let r=reachable(h);
    assert forall |u:Object,v:Object| #[trigger] h.edges.contains((u,v)) && r.contains(u)
        implies r.contains(v) by {
        assert forall |c:ISet<Object>| h.roots.subset_of(c) && #[trigger] round(h,c)==c
            implies c.contains(v) by { closed_round(h,c); assert(c.contains(u)); }
    }
    assert forall |u:Object,k:Object,v:Object| #[trigger] h.weak_keys.contains((u,k,v))
        && r.contains(u) && r.contains(k) implies r.contains(v) by {
        assert forall |c:ISet<Object>| h.roots.subset_of(c) && #[trigger] round(h,c)==c
            implies c.contains(v) by { closed_round(h,c); assert(c.contains(u) && c.contains(k)); }
    }
}

// Everything a marked object leads to is marked, queued or waits for
// exactly the key that would make it reachable.
spec fn settled<H:Graph>(h:&H,m:Set<Object>,q:Seq<Object>,p:Pending) -> bool {
    &&& forall |u:Object,v:Object| #[trigger] h.edges().contains((u,v)) && m.contains(u)
            ==> m.contains(v) || q.contains(v)
    &&& forall |u:Object,k:Object,v:Object| #[trigger] h.weak_keys().contains((u,k,v)) && m.contains(u)
            ==> if m.contains(k) { m.contains(v) || q.contains(v) } else { waiting(p,k,v) }
    &&& forall |k:Object,v:Object| #[trigger] waiting(p,k,v)
            ==> exists |t:Object| m.contains(t) && #[trigger] h.weak_keys().contains((t,k,v))
}

proof fn start<H:Graph>(h:&H,m:Set<Object>,q:Seq<Object>)
    requires bounded(h),
        forall |x:Object| #[trigger] m.contains(x) ==> h.arena().contains(x),
        forall |x:Object| #[trigger] q.contains(x) ==> h.arena().contains(x),
    ensures ({
        let g=started(h,m,q);
        &&& forall |x:Object| #[trigger] reachable(g).contains(x) ==> h.arena().contains(x)
        &&& forall |x:Object| #[trigger] m.contains(x) ==> reachable(g).contains(x)
        &&& forall |x:Object| #[trigger] q.contains(x) ==> reachable(g).contains(x)
    }),
{
    let g=started(h,m,q);
    reachable_least(g);
    let all=ISet::new(|x:Object| h.arena().contains(x));
    assert(closed(g,all));
    assert forall |x:Object| m.contains(x) || q.contains(x) implies reachable(g).contains(x) by {
        assert(g.roots.contains(x));
    }
}

proof fn pushed()
    ensures forall |s:Seq<Object>,x:Object,y:Object|
        #[trigger] s.push(x).contains(y) == (s.contains(y) || x==y),
{
    broadcast use vstd::seq_lib::group_seq_properties;
}

// One pop, and the scan of a first visit, keep every invariant of the loop.
proof fn step<H:Graph>(g:Heap<Object>,h:&H,m:Set<Object>,q:Seq<Object>,p:Pending,
    object:Object,fresh:bool,q1:Seq<Object>,m1:Set<Object>,p1:Pending,q2:Seq<Object>,p2:Pending)
    requires
        settled(h,m,q,p), g.edges==h.edges(), g.weak_keys==h.weak_keys(),
        forall |x:Object| #[trigger] reachable(g).contains(x) ==> h.arena().contains(x),
        forall |x:Object| g.roots.contains(x) ==> #[trigger] m.contains(x) || q.contains(x),
        forall |x:Object| #[trigger] m.contains(x) ==> reachable(g).contains(x),
        forall |x:Object| #[trigger] q.contains(x) ==> reachable(g).contains(x),
        q.len()>0,
        queue_step::popped(q,m,p,Some((object,fresh)),q1,m1,p1),
        !fresh ==> q2==q1 && p2==p1,
        fresh ==> (forall |x:Object| #[trigger] q2.contains(x) ==
            (q1.contains(x) || h.edges().contains((object,x))
             || exists |k:Object| #[trigger] h.weak_keys().contains((object,k,x)) && m1.contains(k))),
        fresh ==> (forall |k:Object,v:Object| #[trigger] waiting(p2,k,v) ==
            (waiting(p1,k,v) || h.weak_keys().contains((object,k,v)) && !m1.contains(k))),
    ensures
        h.arena().contains(object),
        m1==m.insert(object),
        settled(h,m1,q2,p2),
        forall |x:Object| g.roots.contains(x) ==> #[trigger] m1.contains(x) || q2.contains(x),
        forall |x:Object| #[trigger] m1.contains(x) ==> reachable(g).contains(x),
        forall |x:Object| #[trigger] q2.contains(x) ==> reachable(g).contains(x),
        fresh ==> h.arena().difference(m1).len()<h.arena().difference(m).len(),
        !fresh ==> m1==m && q2.len()<q.len(),
{
    broadcast use vstd::seq_lib::group_seq_properties;
    reachable_least(g);
    let rest=q.drop_last();
    assert(q =~= rest.push(object));
    assert forall |x:Object| q.contains(x) == (rest.contains(x) || x==object) by {
        if rest.contains(x) { let i=rest.lemma_contains_to_index(x); assert(q[i]==x); }
    }
    assert(q.contains(object));
    assert(m1==m.insert(object));
    assert forall |x:Object| #[trigger] rest.contains(x) implies q1.contains(x) by {
        if fresh && p.contains_key(object) {
            let i=rest.lemma_contains_to_index(x);
            assert(q1[i]==x);
        }
    }
    // Values woken by this first visit.
    assert forall |x:Object| #[trigger] q1.contains(x)
        == (rest.contains(x) || fresh && waiting(p,object,x)) by {}
    assert forall |x:Object| #[trigger] q1.contains(x) implies reachable(g).contains(x) by {
        if !rest.contains(x) {
            let t=choose |t:Object| m.contains(t) && #[trigger] h.weak_keys().contains((t,object,x));
            assert(g.weak_keys.contains((t,object,x)));
        }
    }
    if !fresh {
        assert(m1 =~= m);
        assert(q1 =~= rest);
    } else {
        assert(h.arena().difference(m1) =~= h.arena().difference(m).remove(object));
        assert forall |x:Object| #[trigger] q2.contains(x) implies reachable(g).contains(x) by {
            if !q1.contains(x) {
                if h.edges().contains((object,x)) {
                    assert(g.edges.contains((object,x)));
                } else {
                    let k=choose |k:Object| #[trigger] h.weak_keys().contains((object,k,x)) && m1.contains(k);
                    assert(g.weak_keys.contains((object,k,x)));
                }
            }
        }
    }
    assert forall |u:Object,v:Object| #[trigger] h.edges().contains((u,v)) && m1.contains(u)
        implies m1.contains(v) || q2.contains(v) by {
        if m.contains(u) { if !m.contains(v) { assert(q.contains(v)); } }
    }
    assert forall |u:Object,k:Object,v:Object| #[trigger] h.weak_keys().contains((u,k,v)) && m1.contains(u)
        implies (if m1.contains(k) { m1.contains(v) || q2.contains(v) } else { waiting(p2,k,v) }) by {
        if m.contains(u) {
            if m.contains(k) {
                if !m.contains(v) { assert(q.contains(v)); }
            } else {
                assert(waiting(p,k,v));
                if k!=object { assert(waiting(p1,k,v)); }
            }
        }
    }
    assert forall |k:Object,v:Object| #[trigger] waiting(p2,k,v)
        implies exists |t:Object| m1.contains(t) && #[trigger] h.weak_keys().contains((t,k,v)) by {
        if waiting(p1,k,v) {
            assert(waiting(p,k,v));
            let t=choose |t:Object| m.contains(t) && #[trigger] h.weak_keys().contains((t,k,v));
            assert(m1.contains(t));
        } else {
            assert(m1.contains(object));
        }
    }
}

proof fn finished<H:Graph>(g:Heap<Object>,h:&H,m:Set<Object>,q:Seq<Object>,p:Pending)
    requires
        q.len()==0, settled(h,m,q,p), g.edges==h.edges(), g.weak_keys==h.weak_keys(),
        forall |x:Object| g.roots.contains(x) ==> #[trigger] m.contains(x) || q.contains(x),
        forall |x:Object| #[trigger] m.contains(x) ==> reachable(g).contains(x),
    ensures forall |x:Object| #[trigger] m.contains(x)==reachable(g).contains(x),
{
    reachable_least(g);
    let c=ISet::new(|x:Object| m.contains(x));
    assert(closed(g,c));
    assert(reachable(g).subset_of(c));
}

// What one atomic mark establishes. The first reachable set decides which
// objects are finalized. The second also covers what they reach.
spec fn collected<H:Graph>(before:&H,after:&H,marked:Set<Object>,dead:Seq<usize>) -> bool {
    let live=reachable(graph(before,roots(before)));
    let kept=ISet::new(|x:Object| roots(before).contains(x)
        || exists |id:usize| dead.contains(id) && x==Object::Table(id));
    &&& dead==before.registered().filter(|id:usize| !live.contains(Object::Table(id)))
    &&& after.registered()==before.registered().filter(|id:usize| live.contains(Object::Table(id)))
    &&& forall |x:Object| #[trigger] marked.contains(x) == reachable(graph(before,kept)).contains(x)
    &&& forall |x:Object| #[trigger] live.contains(x) ==> marked.contains(x)
    &&& after.arena()==before.arena()
    // No surviving edge leads to an object the sweep may free.
    &&& forall |u:Object,v:Object| #[trigger] after.edges().contains((u,v)) && marked.contains(u)
            ==> marked.contains(v)
}

proof fn seeded<H:Graph>(h:&H,q:Seq<Object>)
    requires bounded(h), forall |x:Object| #[trigger] q.contains(x)==roots(h).contains(x),
    ensures
        started(h,Set::empty(),q)==graph(h,roots(h)),
        forall |x:Object| #[trigger] q.contains(x) ==> h.arena().contains(x),
{
    assert(ISet::new(|x:Object| Set::<Object>::empty().contains(x) || q.contains(x)) =~= roots(h));
}

// Dropping registrations keeps every root, edge and registration allocated.
proof fn shrunk<H:Graph>(before:&H,after:&H,first:Set<Object>)
    requires
        bounded(before), after.edges()==before.edges(),
        forall |x:Object| #[trigger] first.contains(x)
            ==reachable(graph(before,roots(before))).contains(x),
        forall |x:Object| #[trigger] roots(after).contains(x)
            ==> roots(before).contains(x) || first.contains(x),
        after.weak_keys()==before.weak_keys(), after.arena()==before.arena(),
        after.registered()==split(before.registered(),first,true),
    ensures bounded(after),
{
    confined(before,roots(before));
    assert forall |i:int| 0<=i<after.registered().len()
        implies after.arena().contains(Object::Table(#[trigger] after.registered()[i])) by {
        let id=after.registered()[i];
        assert(after.registered().contains(id));
        split_member(before.registered(),first,true,id);
        let j=before.registered().lemma_contains_to_index(id);
        assert(before.arena().contains(Object::Table(before.registered()[j])));
    }
}

// The state right after the first pass and the partition.
spec fn partitioned<H:Graph>(before:&H,after:&H,first:Set<Object>,dead:Seq<usize>) -> bool {
    &&& bounded(before)
    &&& forall |x:Object| #[trigger] first.contains(x)==reachable(graph(before,roots(before))).contains(x)
    &&& dead==split(before.registered(),first,false)
    &&& after.registered()==split(before.registered(),first,true)
    &&& after.arena()==before.arena() &&& after.weak_keys()==before.weak_keys()
    &&& after.edges().subset_of(before.edges())
    &&& forall |u:Object,v:Object| before.edges().contains((u,v)) && !first.contains(u)
            ==> #[trigger] after.edges().contains((u,v))
}

proof fn separated<H:Graph>(before:&H,after:&H,first:Set<Object>,dead:Seq<usize>)
    requires partitioned(before,after,first,dead),
    ensures
        dead.len()==0 ==> collected(before,after,first,dead),
        ({
            let live=reachable(graph(before,roots(before)));
            &&& dead==before.registered().filter(|id:usize| !live.contains(Object::Table(id)))
            &&& after.registered()==before.registered().filter(|id:usize| live.contains(Object::Table(id)))
        }),
{
    let g=graph(before,roots(before));
    let live=reachable(g);
    reachable_least(g);
    assert(before.registered().filter(|id:usize| !live.contains(Object::Table(id)))
        =~= split(before.registered(),first,false)) by {
        assert((|id:usize| !live.contains(Object::Table(id)))
            =~= (|id:usize| first.contains(Object::Table(id))==false));
    }
    assert((|id:usize| live.contains(Object::Table(id)))
        =~= (|id:usize| first.contains(Object::Table(id))==true));
    if dead.len()==0 {
        let kept=ISet::new(|x:Object| roots(before).contains(x)
            || exists |id:usize| dead.contains(id) && x==Object::Table(id));
        assert(kept =~= roots(before));
    }
}

proof fn confined<H:Graph>(h:&H,from:ISet<Object>)
    requires bounded(h), forall |x:Object| #[trigger] from.contains(x) ==> h.arena().contains(x),
    ensures forall |x:Object| #[trigger] reachable(graph(h,from)).contains(x) ==> h.arena().contains(x),
{
    reachable_least(graph(h,from));
    let all=ISet::new(|x:Object| h.arena().contains(x));
    assert(closed(graph(h,from),all));
}

proof fn dead_registered<H:Graph>(h:&H,first:Set<Object>,dead:Seq<usize>,id:usize)
    requires bounded(h), dead==split(h.registered(),first,false), dead.contains(id),
    ensures h.arena().contains(Object::Table(id)), !first.contains(Object::Table(id)),
{
    split_member(h.registered(),first,false,id);
    let i=choose |i:int| 0<=i<h.registered().len() && h.registered()[i]==id;
    assert(h.arena().contains(Object::Table(h.registered()[i])));
}

proof fn restartable<H:Graph>(before:&H,after:&H,first:Set<Object>,dead:Seq<usize>,
                              stack:Seq<Object>,p:Pending)
    requires
        partitioned(before,after,first,dead), settled(before,first,Seq::empty(),p),
        stack.len()==dead.len(),
        forall |j:int| 0<=j<dead.len() ==> stack[j]==Object::Table(#[trigger] dead[j]),
    ensures
        settled(after,first,stack,p),
        forall |x:Object| #[trigger] stack.contains(x) ==> before.arena().contains(x),
        forall |x:Object| #[trigger] first.contains(x) ==> before.arena().contains(x),
{
    confined(before,roots(before));
    assert forall |x:Object| #[trigger] stack.contains(x) implies before.arena().contains(x) by {
        let j=choose |j:int| 0<=j<stack.len() && stack[j]==x;
        dead_registered(before,first,dead,dead[j]);
    }
}

// Clearing removed only edges of rows that the first pass had read, whose
// targets are marked. The second pass therefore reaches the same objects
// as a fresh mark of the original graph with the dead objects as roots.
proof fn resurrected<H:Graph>(before:&H,after:&H,first:Set<Object>,dead:Seq<usize>,
                              stack:Seq<Object>,marked:Set<Object>)
    requires
        partitioned(before,after,first,dead), stack.len()==dead.len(),
        forall |j:int| 0<=j<dead.len() ==> stack[j]==Object::Table(#[trigger] dead[j]),
        forall |x:Object| #[trigger] marked.contains(x)
            ==reachable(started(after,first,stack)).contains(x),
    ensures collected(before,after,marked,dead),
{
    let live=reachable(graph(before,roots(before)));
    let kept=ISet::new(|x:Object| roots(before).contains(x)
        || exists |id:usize| dead.contains(id) && x==Object::Table(id));
    let full=graph(before,kept);
    let rest=started(after,first,stack);
    separated(before,after,first,dead);
    reachable_least(graph(before,roots(before)));
    reachable_least(full);
    reachable_least(rest);
    assert(closed(graph(before,roots(before)),reachable(full)));
    assert forall |x:Object| #[trigger] rest.roots.contains(x) implies reachable(full).contains(x) by {
        if !first.contains(x) {
            let j=choose |j:int| 0<=j<stack.len() && stack[j]==x;
            assert(dead.contains(dead[j]));
            assert(full.roots.contains(x));
        }
    }
    assert(closed(rest,reachable(full)));
    assert forall |x:Object| #[trigger] full.roots.contains(x) implies reachable(rest).contains(x) by {
        if roots(before).contains(x) {
            assert(live.contains(x));
            assert(rest.roots.contains(x));
        } else {
            let id=choose |id:usize| dead.contains(id) && x==Object::Table(id);
            let j=choose |j:int| 0<=j<dead.len() && dead[j]==id;
            assert(stack[j]==x);
            assert(rest.roots.contains(x));
        }
    }
    assert forall |u:Object,v:Object| #[trigger] full.edges.contains((u,v)) && reachable(rest).contains(u)
        implies reachable(rest).contains(v) by {
        if first.contains(u) {
            assert(live.contains(v));
            assert(rest.roots.contains(v));
        } else {
            assert(after.edges().contains((u,v)));
        }
    }
    assert(closed(full,reachable(rest)));
    assert(reachable(full) =~= reachable(rest));
}

// Consequences of the contract of collect.

// The second set of a cycle is closed. For an entry of a marked table,
// survives() drops it exactly when a weak key or a weak value is unmarked,
// which the set above makes the same as unreachable.
proof fn weak_exact(g:Heap<Object>,marked:Set<Object>,table:Object,weak:(bool,bool),
                    key:Option<Object>,value:Option<Object>)
    requires
        forall |x:Object| #[trigger] marked.contains(x)==reachable(g).contains(x),
        marked.contains(table),
        forall |x:Object| entry_strong(weak,key,value,x) ==> #[trigger] g.edges.contains((table,x)),
        forall |k:Object,v:Object| entry_ephemeron(weak,key,value,k,v)
            ==> #[trigger] g.weak_keys.contains((table,k,v)),
    ensures
        (present(key,marked) && present(value,marked))
            == !(weak.0 && !present(key,marked) || weak.1 && !present(value,marked)),
{
    reachable_least(g);
    if !weak.0 && key.is_some() {
        assert(g.edges.contains((table,key.unwrap())));
    }
    if !weak.1 && value.is_some() && present(key,marked) {
        let v=value.unwrap();
        if weak.0 && key.is_some() {
            assert(g.weak_keys.contains((table,key.unwrap(),v)));
        } else {
            assert(g.edges.contains((table,v)));
        }
        assert(marked.contains(v));
    }
}

// A separated object has no registration left, so a later cycle cannot
// separate it again, and the list keeps registration order.
proof fn separated_once<H:Graph>(before:&H,after:&H,marked:Set<Object>,dead:Seq<usize>,id:usize)
    requires collected(before,after,marked,dead), dead.contains(id),
    ensures !after.registered().contains(id), before.registered().contains(id),
        marked.contains(Object::Table(id)),
{
    let live=reachable(graph(before,roots(before)));
    let gone=|id:usize| !live.contains(Object::Table(id));
    let kept=|id:usize| live.contains(Object::Table(id));
    before.registered().lemma_filter_contains_rev(gone,id);
    let i=dead.lemma_contains_to_index(id);
    before.registered().lemma_filter_pred(gone,i);
    if after.registered().contains(id) {
        let j=after.registered().lemma_contains_to_index(id);
        before.registered().lemma_filter_pred(kept,j);
    }
    let roots_and_dead=ISet::new(|x:Object| roots(before).contains(x)
        || exists |id:usize| dead.contains(id) && x==Object::Table(id));
    reachable_least(graph(before,roots_and_dead));
    assert(roots_and_dead.contains(Object::Table(id)));
}

// The sweep frees unmarked objects only, and marking is one atomic step
// between mutator steps. While sweep slices run, the mutator can only
// link what it could already reach or has allocated since. Under that
// assumption about writes, nothing on the sweep list becomes reachable.
proof fn stays_dead(before:Heap<Object>,after:Heap<Object>,fresh:ISet<Object>,x:Object)
    requires
        forall |r:Object| #[trigger] after.roots.contains(r)
            ==> reachable(before).contains(r) || fresh.contains(r),
        forall |u:Object,v:Object| #[trigger] after.edges.contains((u,v))
            && (reachable(before).contains(u) || fresh.contains(u))
            ==> reachable(before).contains(v) || fresh.contains(v),
        forall |u:Object,k:Object,v:Object| #[trigger] after.weak_keys.contains((u,k,v))
            && (reachable(before).contains(u) || fresh.contains(u))
            && (reachable(before).contains(k) || fresh.contains(k))
            ==> reachable(before).contains(v) || fresh.contains(v),
        !reachable(before).contains(x), !fresh.contains(x),
    ensures !reachable(after).contains(x),
{
    let old=ISet::new(|y:Object| reachable(before).contains(y) || fresh.contains(y));
    assert(closed(after,old));
    reachable_least(after);
}

// A minor cycle adds the old set as one more lane, so it keeps at least
// what a full mark from the same heap keeps.
proof fn more_roots(small:Heap<Object>,big:Heap<Object>)
    requires
        small.roots.subset_of(big.roots), small.edges==big.edges,
        small.weak_keys==big.weak_keys,
    ensures reachable(small).subset_of(reachable(big)),
{
    reachable_least(big);
    reachable_least(small);
    assert(closed(small,reachable(big)));
}

// A refused finalizer attempt returns its batch to the deferred lane. Every
// later mark keeps those objects until an attempt succeeds.
proof fn deferred_survive<H:Graph>(before:&H,after:&H,marked:Set<Object>,dead:Seq<usize>,x:Object)
    requires collected(before,after,marked,dead), before.lane_roots(Lane::Deferred).contains(x),
    ensures marked.contains(x),
{
    assert(roots(before).contains(x));
    reachable_least(graph(before,roots(before)));
}
}
