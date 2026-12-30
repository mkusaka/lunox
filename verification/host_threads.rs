//! Result count in lua_resume. An entry refusal leaves *nresults
//! untouched. Once entered, yields expose a suffix, all other stops
//! count the entire visible frame.
use vstd::prelude::*;

verus! {
    fn resume_count(entered: bool, yielded: bool, top: usize, n: usize) -> (out: Option<i64>)
        ensures
            !entered ==> out == Some(-1i64),
            entered && yielded ==> (out.is_some() == (n <= top && n <= i32::MAX)),
            entered && !yielded ==> (out.is_some() == (top <= i32::MAX)),
            entered && out.is_some() ==> 0 <= out.unwrap() <= i32::MAX,
            entered && out.is_some() ==> out.unwrap() <= top,
            entered && out.is_some() && yielded ==> out.unwrap() == n,
            entered && out.is_some() && !yielded ==> out.unwrap() == top,
    {
        // START RUST
        if !entered {
            return Some(-1);
        }
        let count = if yielded { n } else { top };
        if count > i32::MAX as usize || count > top {
            None
        } else {
            Some(count as i64)
        }
        // END RUST
    }

    // This model treats slots as opaque values. A yield publishes the
    // callback's frame and result suffix. The caller prefix is hidden.
    struct Suspended<T> {
        prefix: Seq<T>,
        visible: Seq<T>,
    }

    spec fn expose<T>(prefix: Seq<T>, frame: Seq<T>, yielded: Seq<T>) -> Suspended<T> {
        Suspended { prefix, visible: frame + yielded }
    }

    spec fn resume<T>(s: Suspended<T>, nargs: nat) -> (Seq<T>, Seq<T>, Seq<T>)
        recommends nargs <= s.visible.len(),
    {
        let i = s.visible.len() - nargs;
        (s.prefix, s.visible.take(i), s.visible.skip(i))
    }

    proof fn resume_after_edit<T>(prefix: Seq<T>, frame: Seq<T>, yielded: Seq<T>,
                                  edited: Seq<T>, args: Seq<T>)
        ensures
            expose(prefix, frame, yielded).visible.take(frame.len() as int) == frame,
            expose(prefix, frame, yielded).visible.skip(frame.len() as int) == yielded,
            forall|v:T| #[trigger] (prefix + frame + yielded).contains(v) ==
                (prefix.contains(v) || (frame + yielded).contains(v)),
            resume(Suspended {prefix: expose(prefix, frame, yielded).prefix,
                visible: edited + args}, args.len()) == (prefix, edited, args),
    {
        assert((frame + yielded).take(frame.len() as int) =~= frame);
        assert((frame + yielded).skip(frame.len() as int) =~= yielded);
        assert((edited + args).take(edited.len() as int) =~= edited);
        assert((edited + args).skip(edited.len() as int) =~= args);
        assert(prefix + frame + yielded =~= prefix + (frame + yielded));
        assert forall|v:T| #[trigger] (prefix + frame + yielded).contains(v) ==
            (prefix.contains(v) || (frame + yielded).contains(v)) by {
            if (prefix + frame + yielded).contains(v) {
                let i = choose|i:int| 0 <= i < (prefix + frame + yielded).len()
                    && (prefix + frame + yielded)[i] == v;
                if i < prefix.len() { assert(prefix[i] == v); }
                else { assert((frame + yielded)[i - prefix.len()] == v); }
            } else if prefix.contains(v) {
                let i = choose|i:int| 0 <= i < prefix.len() && prefix[i] == v;
                assert((prefix + frame + yielded)[i] == v);
            } else if (frame + yielded).contains(v) {
                let i = choose|i:int| 0 <= i < (frame + yielded).len()
                    && (frame + yielded)[i] == v;
                assert((prefix + frame + yielded)[i + prefix.len()] == v);
            }
        }
    }
}
