//! Quicksort consumes indices below INT_MAX as required by Lua 5.5.
use vstd::prelude::*;

verus! {
    fn sort_pivot(lo: u32, hi: u32, seed: u32) -> (p: u32)
        requires 1<=lo,lo+2<=hi,hi<i32::MAX,
        ensures
            lo<p<hi,
            hi-lo<100 || seed==0 ==> p==lo+(hi-lo)/2,
            hi-lo>=100 && seed!=0 ==> lo+(hi-lo)/4<=p<=hi-(hi-lo)/4,
    {
        // START RUST
        if hi - lo < 100 || seed == 0 {
            lo + (hi - lo) / 2
        } else {
            let quarter = (hi - lo) / 4;
            lo + quarter + (seed ^ lo ^ hi) % (quarter * 2)
        }
        // END RUST
    }

    spec fn count(r:(u32,u32)) -> int { r.1-r.0+1 }

    fn sort_halves(lo: u32, pivot: u32, hi: u32) -> (out: ((u32, u32), (u32, u32)))
        requires 1<=lo<pivot<hi<i32::MAX,
        ensures
            ({
                let (small,large)=out;
                let left=(lo,(pivot-1) as u32);
                let right=((pivot+1) as u32,hi);
                (if pivot-lo<hi-pivot { small==left && large==right }
                 else { small==right && large==left }) &&
                1<=count(small)<=count(large)<hi-lo+1 &&
                2*count(small)<=hi-lo &&
                count(small)+count(large)==hi-lo &&
                small.1+1<=u32::MAX
            }),
    {
        // START RUST
        let left = (lo, pivot - 1);
        let right = (pivot + 1, hi);
        if pivot - lo < hi - pivot {
            (left, right)
        } else {
            (right, left)
        }
        // END RUST
    }

    // Independently of comparator answers or table mutations, the
    // uncrossed scans strictly reduce the distance on a swap.
    proof fn paired_scans(lo:u32,hi:u32,i:u32,j:u32,a:u32,b:u32)
        requires
            1<=lo<=i<=j<hi<i32::MAX, i<=hi-2, lo<j,
            i<a<hi,
            lo<=b<j,
        ensures
            lo<a<hi,
            b>=a ==> b-a<j-i && lo<=a<=b<=hi-2,
            b==a ==> lo<=b-1<a+1<hi,
            b>a ==> lo<=a<b<hi,
    {}

    // Model a fixed sequence of (rank, payload identity) pairs. Distinct
    // payloads may have equal ranks. The comparator and all other callbacks
    // leave the sequence and order unchanged.
    type Item = (int,int);

    spec fn hit(x:Item,key:Item) -> int { if x==key { 1 } else { 0 } }

    spec fn occurrences(a:Seq<Item>,n:int,key:Item) -> int
        decreases n,
    {
        if n<=0 { 0 } else { occurrences(a,n-1,key)+hit(a[n-1],key) }
    }

    spec fn same(a:Seq<Item>,b:Seq<Item>) -> bool {
        a.len()==b.len() && forall|k:Item| occurrences(a,a.len() as int,k)==occurrences(b,b.len() as int,k)
    }

    spec fn sorted(a:Seq<Item>) -> bool {
        forall|i:int,j:int| 0<=i<j<a.len() ==> a[i].0<=a[j].0
    }

    proof fn changed(a:Seq<Item>,i:int,x:Item,n:int,k:Item)
        requires 0<=i<a.len(),0<=n<=a.len(),
        ensures occurrences(a.update(i,x),n,k)==occurrences(a,n,k)+
            if i<n { hit(x,k)-hit(a[i],k) } else { 0 },
        decreases n,
    {
        if n>0 { changed(a,i,x,n-1,k); }
    }

    proof fn swap(a:Seq<Item>,i:int,j:int) -> (b:Seq<Item>)
        requires 0<=i<a.len(),0<=j<a.len(),
        ensures same(a,b), b==a.update(i,a[j]).update(j,a[i]),
    {
        let mid=a.update(i,a[j]);
        let b=mid.update(j,a[i]);
        assert forall|k:Item| occurrences(a,a.len() as int,k)==occurrences(b,b.len() as int,k) by {
            changed(a,i,a[j],a.len() as int,k);
            changed(mid,j,a[i],a.len() as int,k);
        }
        b
    }

    spec fn below(a:Seq<Item>,i:int,p:Item) -> bool {
        forall|x:int| 0<=x<i ==> a[x].0<=p.0
    }

    spec fn above(a:Seq<Item>,j:int,p:Item) -> bool {
        forall|x:int| j<x<a.len() ==> p.0<=a[x].0
    }

    // A recursive scan step either advances a strict comparison, swaps
    // the blocked pair and advances both, or installs the pivot. Rechecking
    // a blocked left comparison is inert under the fixed-order assumption.
    proof fn scan(a:Seq<Item>,i:int,j:int,p:Item) -> (out:(Seq<Item>,int))
        requires
            a.len()>=4, 1<=i<=a.len()-2, 0<=j<a.len()-2,
            a[a.len()-2]==p, below(a,i,p), above(a,j,p),
        ensures
            same(a,out.0), 1<=out.1<=a.len()-2,
            out.0[out.1]==p, below(out.0,out.1,p), above(out.0,out.1,p),
        decreases a.len()-i+j,
    {
        let last=a.len()-2;
        if a[i].0<p.0 {
            assert(below(a,i+1,p));
            scan(a,i+1,j,p)
        } else if p.0<a[j].0 {
            assert(above(a,j-1,p));
            scan(a,i,j-1,p)
        } else if j<i {
            let b=swap(a,i,last);
            assert(below(b,i,p));
            assert(above(b,i,p));
            (b,i)
        } else {
            let b=swap(a,i,j);
            assert(below(b,i+1,p));
            assert(above(b,j-1,p));
            let out=scan(b,i+1,j-1,p);
            assert(same(a,out.0));
            out
        }
    }

    proof fn member(a:Seq<Item>,n:int,k:Item)
        requires 0<=n<=a.len(),
        ensures
            occurrences(a,n,k)>=0,
            (occurrences(a,n,k)>0)==(exists|i:int| 0<=i<n && a[i]==k),
        decreases n,
    {
        if n>0 {
            member(a,n-1,k);
            if a[n-1]==k { assert(exists|i:int| 0<=i<n && a[i]==k); }
        }
    }

    proof fn origin(a:Seq<Item>,b:Seq<Item>,i:int) -> (j:int)
        requires same(a,b),0<=i<b.len(),
        ensures 0<=j<a.len(),a[j]==b[i],
    {
        let k=b[i];
        member(a,a.len() as int,k);
        member(b,b.len() as int,k);
        assert(exists|z:int| 0<=z<b.len() && b[z]==k);
        choose|z:int| 0<=z<a.len() && a[z]==k
    }

    proof fn region(a:Seq<Item>,start:int,end:int,k:Item)
        requires 0<=start<=end<=a.len(),
        ensures
            occurrences(a.subrange(start,end),end-start,k)==
                occurrences(a,end,k)-occurrences(a,start,k),
        decreases end-start,
    {
        if end>start {
            region(a,start,end-1,k);
            let shorter=a.subrange(start,end-1);
            let longer=a.subrange(start,end);
            prefix_equal(shorter,longer,end-start-1,k);
        }
    }

    proof fn prefix_equal(a:Seq<Item>,b:Seq<Item>,n:int,k:Item)
        requires 0<=n<=a.len(),n<=b.len(),forall|i:int| 0<=i<n ==> a[i]==b[i],
        ensures occurrences(a,n,k)==occurrences(b,n,k),
        decreases n,
    {
        if n>0 { prefix_equal(a,b,n-1,k); }
    }

    proof fn cut(a:Seq<Item>,i:int,k:Item)
        requires 0<=i<a.len(),
        ensures occurrences(a,a.len() as int,k)==occurrences(a.subrange(0,i),i,k)+hit(a[i],k)+
            occurrences(a.subrange(i+1,a.len() as int),a.len()-i-1,k),
    {
        region(a,0,i,k);
        region(a,i+1,a.len() as int,k);
        assert(occurrences(a,i+1,k)==occurrences(a,i,k)+hit(a[i],k));
    }

    proof fn combine(a:Seq<Item>,i:int,l:Seq<Item>,r:Seq<Item>) -> (b:Seq<Item>)
        requires
            0<=i<a.len(), below(a,i,a[i]), above(a,i,a[i]),
            same(a.subrange(0,i),l), same(a.subrange(i+1,a.len() as int),r),
            sorted(l), sorted(r),
        ensures
            same(a,b), sorted(b), b==l+seq![a[i]]+r,
    {
        let n=a.len() as int;
        let b=l+seq![a[i]]+r;
        assert(l =~= b.subrange(0,i));
        assert(r =~= b.subrange(i+1,n));
        assert(b[i]==a[i]);
        assert forall|k:Item| occurrences(a,n,k)==occurrences(b,n,k) by {
            cut(a,i,k);
            cut(b,i,k);
        }
        assert forall|x:int| 0<=x<i implies b[x].0<=a[i].0 by {
            let j=origin(a.subrange(0,i),l,x);
            assert(a[j]==l[x]);
        }
        assert forall|x:int| i<x<n implies b[x].0>=a[i].0 by {
            let j=origin(a.subrange(i+1,n),r,x-i-1);
            assert(a[i+1+j]==r[x-i-1]);
        }
        assert forall|x:int,y:int| 0<=x<y<n implies b[x].0<=b[y].0 by {
            if y<i { assert(l[x].0<=l[y].0); }
            else if i<x { assert(r[x-i-1].0<=r[y-i-1].0); }
        }
        b
    }

    // This pure model permits any interior pivot at every call. The
    // runtime's selection theorem above provides exactly this condition.
    proof fn quicksort(a:Seq<Item>,pick:spec_fn(Seq<Item>)->int) -> (b:Seq<Item>)
        requires forall|s:Seq<Item>| s.len()>=3 ==> 0<pick(s)<s.len()-1,
        ensures sorted(b), same(a,b),
        decreases a.len(),
    {
        let n=a.len() as int;
        if n<2 { return a; }
        let z=if a[n-1].0<a[0].0 { swap(a,0,n-1) } else { a };
        assert(z[0].0<=z[n-1].0);
        if n==2 { return z; }
        let p=pick(z);
        let w=if z[p].0<z[0].0 { swap(z,p,0) }
            else if z[n-1].0<z[p].0 { swap(z,p,n-1) } else { z };
        assert(w[0].0<=w[p].0<=w[n-1].0);
        assert(same(a,w));
        if n==3 {
            assert forall|x:int,y:int| 0<=x<y<3 implies w[x].0<=w[y].0 by {
                if x==0 && y==1 {} else if x==0 && y==2 {} else {}
            }
            return w;
        }
        let v=swap(w,p,n-2);
        assert(below(v,1,w[p]));
        assert(above(v,n-3,w[p]));
        let (s,i)=scan(v,1,n-3,w[p]);
        assert(same(a,s));
        let l=quicksort(s.subrange(0,i),pick);
        let r=quicksort(s.subrange(i+1,n),pick);
        let b=combine(s,i,l,r);
        assert(same(a,b));
        b
    }

    // Frame sizes need not stay fixed during a tail iteration. They can
    // only shrink, so recording the size at entry is an upper bound.
    spec fn required(frames:nat) -> int
        decreases frames,
    {
        if frames==0 { 0 } else { 1+2*required((frames-1) as nat) }
    }

    spec fn nested(s:Seq<int>) -> bool {
        (forall|i:int| 0<=i<s.len() ==> 1<=(#[trigger] s[i])<i32::MAX) &&
        (forall|i:int| 0<=i<s.len()-1 ==> 2*s[i+1]<(#[trigger] s[i]))
    }

    proof fn frame_lower_bound(s:Seq<int>,start:int,n:nat)
        requires nested(s),n>0,0<=start,start+n<=s.len(),
        ensures required(n)<=s[start],
        decreases n,
    {
        if n>1 {
            frame_lower_bound(s,start+1,(n-1) as nat);
            assert(2*s[start+1]<s[start]);
        } else {
            assert(required(0)==0);
        }
    }

    // The recursive call always chooses the shorter half. Even at the
    // largest accepted length, a 31st nested sort_range is impossible.
    proof fn bounded_depth(s:Seq<int>)
        requires nested(s),
        ensures s.len()<=30,
    {
        if s.len()>30 {
            frame_lower_bound(s,0,31);
            assert(required(31)==2147483647) by(compute);
            assert(s[0]<i32::MAX);
        }
    }
}

#[path = "fragments/table_scans.rs"]
mod table_scans;
