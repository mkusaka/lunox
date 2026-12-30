//! Lua stack levels count from the newest frame. The host stores
//! one-based tokens from the opposite end so nested calls preserve them.
use vstd::prelude::*;

mod lookup {
use super::*;
verus! {
    pub(super) fn frame_index(depth: usize, level: i64) -> (out: Option<usize>)
        ensures
            out.is_some() == (0<=level<depth),
            match out {
                Some(i)=>i<depth && i+level+1==depth,
                None=>true,
            },
    {
        // START RUST
        if level < 0 || level as u64 >= depth as u64 {
            None
        } else {
            Some(depth - 1 - level as usize)
        }
        // END RUST
    }

    fn frame_level(depth: usize, token: usize) -> (out: Option<usize>)
        ensures
            out.is_some() == (0<token<=depth),
            match out {
                Some(n)=>n<depth && token+n==depth,
                None=>true,
            },
    {
        // START RUST
        if token == 0 || token > depth {
            None
        } else {
            Some(depth - token)
        }
        // END RUST
    }

    // The same activation can be inspected from a deeper callback.
    fn rebound(depth:usize,level:i64,now:usize) -> (out:Option<usize>)
        requires 0<=level<depth, now<=i32::MAX,
        ensures
            out.is_some() == (depth-level<=now),
            match out {
                Some(i)=>i+level+1==depth,
                None=>true,
            },
    {
        let i=frame_index(depth,level).unwrap();
        let token=i+1;
        match frame_level(now,token) {
            Some(n)=>frame_index(now,n as i64),
            None=>None,
        }
    }
}
}

verus! {
    enum TraceRow {
        Gap(usize),
        Host,
        Failed(usize),
        Live(usize),
    }

    // host? ++ live[..start] ++ reverse(failed) ++ live[start..]
    // is the bottom-up sequence before the caller drops leading levels.
    spec fn denotes(row:TraceRow,index:int,host:usize,start:usize,failed:usize) -> bool {
        match row {
            TraceRow::Host=>index<host,
            TraceRow::Failed(i)=>i<failed && index+i+1==host+start+failed,
            TraceRow::Live(i)=>index==host+i+(if i<start {0int} else {failed as int}),
            TraceRow::Gap(_)=>false,
        }
    }

    fn trace_row(count: usize, n: usize, host: usize, start: usize, failed: usize) -> (out: TraceRow)
        requires n<count, start+failed<=usize::MAX,
        ensures
            match out {
                TraceRow::Gap(skip)=> count>22 && n==10 && skip>0
                    && n+1+skip==count-11,
                _=> !(count>22 && n==10) && denotes(out,count-1-n,host,start,failed),
            },
    {
        // START RUST
        if count > 22 && n == 10 {
            return TraceRow::Gap(count - 22);
        }
        let index = count - 1 - n;
        if index < host {
            return TraceRow::Host;
        }
        let i = index - host;
        if i < start {
            TraceRow::Live(i)
        } else if i < start + failed {
            TraceRow::Failed(start + failed - i - 1)
        } else {
            TraceRow::Live(i - failed)
        }
        // END RUST
    }

    // For every iteration, the result is an in-range row or precisely
    // the C skip marker. The next iteration stays in range and advances.
    proof fn projection(row:TraceRow,host:usize,start:usize,failed:usize,live:usize,
                        level:usize,n:usize,count:usize)
        requires
            host<=1, start<=live, host+failed+live<=usize::MAX,
            count+level==host+failed+live, n<count,
            match row {
                TraceRow::Gap(skip)=> count>22 && n==10 && skip>0
                    && n+1+skip==count-11,
                _=> !(count>22 && n==10) && denotes(row,count-1-n,host,start,failed),
            },
            count<=22 || n<=10 || n>=count-11,
        ensures ({
            let next=n+1+match row { TraceRow::Gap(skip)=>skip as int,_=>0int };
            &&& n<next<=count
            &&& count<=22 || next<=10 || next>=count-11
            &&& match row {
                TraceRow::Host=>host==1 && n+1==count,
                TraceRow::Failed(i)=>i<failed,
                TraceRow::Live(i)=>i<live,
                TraceRow::Gap(skip)=>skip==count-22 && next==count-11,
            }
        }),
    {
        match row {
            TraceRow::Live(_) | TraceRow::Failed(_) | TraceRow::Host=>{},
            TraceRow::Gap(_)=>{},
        }
    }
    spec fn row_at(r:TraceRow,j:int,count:usize,host:usize,start:usize,failed:usize) -> bool {
        if count>22 && j==10 {
            r==TraceRow::Gap((count-22) as usize)
        } else {
            let n=if count>22 && j>10 {j+count-22} else {j};
            denotes(r,count-1-n,host,start,failed)
        }
    }

    // Project each emitted line to its originating frame. The renderer
    // writes bytes instead of allocating this proof-only list.
    fn project(host:usize,live:usize,start:usize,failed:usize,level:usize) -> (out:Vec<TraceRow>)
        requires host<=1, start<=live, host+failed+live<=usize::MAX,
        ensures ({
            let count=if level>=host+failed+live {0int} else {host+failed+live-level};
            &&& out.len()==if count>22 {22int} else {count}
            &&& forall |j:int| 0<=j<out.len() ==>
                row_at(#[trigger] out@[j],j,count as usize,host,start,failed)
        }),
    {
        let count=(host+failed+live).saturating_sub(level);
        let mut out=Vec::<TraceRow>::new();
        let mut n=0usize;
        while n<count
            invariant
                host<=1, start<=live, host+failed+live<=usize::MAX,
                count==if level>=host+failed+live {0int} else {host+failed+live-level},
                n<=count, count<=22 || n<=10 || n>=count-11,
                out.len()==if count>22 && n>10 {n+22-count} else {n as int},
                forall |j:int| 0<=j<out.len() ==>
                    row_at(#[trigger] out@[j],j,count,host,start,failed),
            decreases count-n,
        {
            let row=trace_row(count,n,host,start,failed);
            proof { projection(row,host,start,failed,live,level,n,count); }
            let ghost j=out.len() as int;
            if let TraceRow::Gap(skip)=row {
                n+=skip;
            }
            assert(row_at(row,j,count,host,start,failed));
            out.push(row);
            n+=1;
        }
        out
    }
}
