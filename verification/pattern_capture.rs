//! Lua capture selection and the prefix visible before a failed read.
use vstd::prelude::*;

verus! {
    #[derive(Clone, Copy)]
    enum Capture {
        Open(usize),
        Position(usize),
        Span(usize, usize),
    }

    struct Hit {
        start: usize,
        end: usize,
        captures: Vec<Capture>,
    }

    enum Backref {
        Invalid,
        Retry,
        Compare(usize, usize),
    }

    spec fn selected(hit:&Hit,index:int) -> Option<Capture> {
        if index==0 || (index==1 && hit.captures.len()==0) {
            Some(Capture::Span(hit.start,hit.end))
        } else if 1<=index<=hit.captures.len() {
            Some(hit.captures@[index-1])
        } else { None }
    }

    fn capture_at(hit: &Hit, index: usize) -> (out: Option<Capture>)
        ensures out==selected(hit,index as int),
    {
        // START RUST
        if index == 0 || (index == 1 && hit.captures.is_empty()) {
            Some(Capture::Span(hit.start, hit.end))
        } else if index <= hit.captures.len() {
            Some(hit.captures[index - 1])
        } else {
            None
        }
        // END RUST
    }

    fn unchanged_subject_slot(discarded: Option<usize>) -> (slot: Option<usize>)
        ensures slot.is_some() == discarded.is_some(),
            slot.is_some() ==> slot.unwrap() == 0,
    {
        // START RUST
        if discarded.is_some() { Some(0) } else { None }
        // END RUST
    }

    spec fn requested(n:int,find:bool,first:bool) -> int {
        if first { 1 } else if n==0 && !find { 1 } else { n }
    }

    fn capture_count(len: usize, find: bool, first_only: bool) -> (count: usize)
        ensures count==requested(len as int,find,first_only),
    {
        // START RUST
        if first_only || (len == 0 && !find) {
            1
        } else {
            len
        }
        // END RUST
    }

    fn pattern_position(at: usize) -> (position: i64)
        requires at<i64::MAX,
        ensures position==at+1,
    {
        // START RUST
        at as i64 + 1
        // END RUST
    }

    fn capture_remaining(remaining: usize, start: usize, end: usize) -> (out: Option<usize>)
        requires start<=end,
        ensures
            out.is_some()==(end-start<=remaining),
            out.is_some() ==> out.unwrap()==remaining-(end-start),
    {
        // START RUST
        remaining.checked_sub(end - start)
        // END RUST
    }

    spec fn valid(c:Capture,size:int) -> bool {
        match c {
            Capture::Open(a) => a<=size,
            Capture::Position(at) => at<=size,
            Capture::Span(a,b) => a<=b<=size,
        }
    }

    // Active match depth includes the current call. A failed optional
    // branch has one alternative and returns to its parent; the other
    // quantifiers try the suffix again at the same depth.
    fn retry_level(depth: usize, optional: bool) -> (next: usize)
        requires 2 <= depth <= 201,
        ensures next == if optional { depth-1 } else { depth as int },
    {
        // START RUST
        if optional { depth - 1 } else { depth }
        // END RUST
    }

    // Each saved pair stores (retry depth, optional flag). The first
    // i choices predate the frame at i. A retained choice must leave
    // space for itself as well as all earlier choices on resumption.
    spec fn choices(stack: Seq<(int,bool)>) -> bool {
        forall |i:int| 0 <= i < stack.len() ==> (
            i + (if stack[i].1 { 1int } else { 2int }) <= (#[trigger] stack[i].0) <= 201
        )
    }

    proof fn push_choice(stack: Seq<(int,bool)>, depth:int, optional:bool)
        requires choices(stack), stack.len() < depth <= 200,
        ensures ({
            let saved = if optional { depth } else { depth+1 };
            let next = stack.push((saved,optional));
            &&& choices(next)
            &&& next.len() < depth+1 <= 201
            &&& next.len() <= 200
        }),
    {
        let saved = if optional { depth } else { depth+1 };
        let next = stack.push((saved,optional));
        assert forall |i:int| 0 <= i < next.len() implies
            i + (if next[i].1 { 1int } else { 2int }) <= (#[trigger] next[i].0) <= 201 by {
            if i < stack.len() {
                assert(next[i] == stack[i]);
                assert(i + (if stack[i].1 { 1int } else { 2int }) <= stack[i].0 <= 201);
            } else {
                assert(next[i] == (saved,optional));
            }
        }
    }

    // An optional atom consumes exactly one byte on its successful
    // branch. Decrementing its retry cursor always removes that frame.
    proof fn optional_exhausted(begin:usize, at:usize)
        requires at == begin + 1,
        ensures 0 < at, at-1 == begin,
    {}

    // Arbitrarily many exhausted inner choices may have been popped.
    proof fn resume_choice(stack: Seq<(int,bool)>, i:int, remove:bool)
        requires choices(stack), 0 <= i < stack.len(), stack.len() <= 200,
                 stack[i].1 ==> remove,
        ensures ({
            let next = stack.take(if remove { i } else { i+1 });
            &&& choices(next)
            &&& next.len() < stack[i].0 <= 201
            &&& next.len() <= 200
        }),
    {
        let next = stack.take(if remove { i } else { i+1 });
        assert(i + (if stack[i].1 { 1int } else { 2int }) <= stack[i].0 <= 201);
        assert forall |j:int| 0 <= j < next.len() implies
            j + (if next[j].1 { 1int } else { 2int }) <= (#[trigger] next[j].0) <= 201 by {
            assert(next[j] == stack[j]);
            assert(j + (if stack[j].1 { 1int } else { 2int }) <= stack[j].0 <= 201);
        }
    }

    spec fn reference(captures: Seq<Capture>, n: int) -> Backref {
        if 1 <= n <= captures.len() {
            match captures[n-1] {
                Capture::Span(a,b) => Backref::Compare(a,b),
                Capture::Open(_) => Backref::Invalid,
                Capture::Position(_) => Backref::Retry,
            }
        } else { Backref::Invalid }
    }

    fn backreference(captures: &[Capture], number: usize) -> (out: Backref)
        ensures out == reference(captures@, number as int),
    {
        // START RUST
        if number == 0 || number > captures.len() {
            return Backref::Invalid;
        }
        match captures[number - 1] {
            Capture::Open(_) => Backref::Invalid,
            Capture::Position(_) => Backref::Retry,
            Capture::Span(a, b) => Backref::Compare(a, b),
        }
        // END RUST
    }

    proof fn comparison_range(captures: Seq<Capture>, n: int, size: nat, a: usize, b: usize)
        requires
            reference(captures,n) == Backref::Compare(a,b),
            forall |i:int| 0 <= i < captures.len() ==> #[trigger] valid(captures[i],size as int),
        ensures 1 <= n <= captures.len(), a <= b <= size, b-a <= size,
    {
        if 1 <= n <= captures.len() {
            assert(valid(captures[n-1],size as int));
            match captures[n-1] {
                Capture::Span(_,_) => {},
                Capture::Open(_) => {},
                Capture::Position(_) => {},
            }
        }
    }

    // A position is an integer result, so it consumes no string budget.
    spec fn charge(previous:Option<int>,c:Option<Capture>) -> Option<int> {
        match (previous,c) {
            (Some(n),Some(Capture::Position(_))) => Some(n),
            (Some(n),Some(Capture::Span(a,b))) => Some(n+(b-a)),
            _ => None,
        }
    }

    spec fn cost(hit:&Hit,n:int) -> Option<int>
        decreases n
    {
        if n<=0 { Some(0) }
        else { charge(cost(hit,n-1),selected(hit,n)) }
    }

    proof fn table_key(hit:&Hit)
        ensures
            requested(hit.captures.len() as int,false,true)==1,
            cost(hit,1)==charge(Some(0),if hit.captures.len()==0 {
                Some(Capture::Span(hit.start,hit.end))
            } else { Some(hit.captures@[0]) }),
            selected(hit,0)==Some(Capture::Span(hit.start,hit.end)),
            forall |i:int| i>1 && i>hit.captures.len() ==> #[trigger] selected(hit,i)==None,
    {
        reveal_with_fuel(cost,2);
    }

    // Counts only the captures; find publishes two offsets first. The
    // caller retains every earlier value if a later read or charge fails.
    fn published(hit:&Hit,size:usize,find:bool,first:bool,budget:usize)
        -> (out:(usize,usize))
        requires
            hit.start<=hit.end<=size<i64::MAX,
            forall |i:int| 0<=i<hit.captures.len() ==>
                valid(#[trigger] hit.captures@[i],size as int),
        ensures ({
            let n=out.0 as int;
            let next=cost(hit,n+1);
            &&& n<=requested(hit.captures.len() as int,find,first)
            &&& out.1<=budget
            &&& cost(hit,n)==Some(budget-out.1)
            &&& n<requested(hit.captures.len() as int,find,first) ==>
                (next.is_none() || next.unwrap()>budget)
        }),
    {
        let count=capture_count(hit.captures.len(),find,first);
        let mut n=0usize;
        let mut remaining=budget;
        while n<count
            invariant
                n<=count,
                count==requested(hit.captures.len() as int,find,first),
                remaining<=budget,
                cost(hit,n as int)==Some(budget-remaining),
                hit.start<=hit.end<=size<i64::MAX,
                forall |i:int| 0<=i<hit.captures.len() ==>
                    valid(#[trigger] hit.captures@[i],size as int),
            decreases count-n,
        {
            let i=n+1;
            let item=capture_at(hit,i);
            assert(item.is_some());
            let c=item.unwrap();
            assert(valid(c,size as int)) by {
                if i<=hit.captures.len() {
                    assert(valid(hit.captures@[i-1],size as int));
                }
            }
            assert(cost(hit,i as int)==charge(Some(budget-remaining),item));
            match c {
                Capture::Position(at) => {
                    let position=pattern_position(at);
                    assert(1<=position<=size+1);
                }
                Capture::Open(_) => return (n,remaining),
                Capture::Span(a,b) => {
                    let left=capture_remaining(remaining,a,b);
                    if left.is_none() { return (n,remaining); }
                    remaining=left.unwrap();
                }
            }
            n=i;
        }
        (n,remaining)
    }
}
