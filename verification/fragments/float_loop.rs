//! Induction over the binary64 answers consumed by the production FORLOOP
//! continuation kernel. No monotonicity or exact-real addition is assumed.
use super::*;

verus! {

// The entry test has admitted `initial`. Each answer is the candidate's
// bits and whether it is in range (unordered answers are false).
#[verifier::spinoff_prover]
fn float_visits(initial: u64, answers: &[(u64, bool)]) -> (out: (Vec<u64>, u64, bool))
    requires answers.len() < usize::MAX,
    ensures ({
        let (visits, index, stopped) = out;
        let n = visits.len() - 1;
        &&& 0 <= n <= answers.len()
        &&& visits@[0] == initial && index == visits@.last()
        &&& forall |j: int| 0 <= j < n ==> #[trigger] answers@[j] == (visits@[j+1], true)
        &&& stopped == (n < answers.len())
        &&& stopped ==> !answers@[n].1
    }),
{
    let mut visits = vec![initial];
    let mut index = initial;
    let mut i = 0;
    while i < answers.len()
        invariant i <= answers.len() < usize::MAX,
            visits.len() == i + 1, visits@[0] == initial, index == visits@.last(),
            forall |j: int| 0 <= j < i ==> #[trigger] answers@[j] == (visits@[j+1], true),
        decreases answers.len()-i,
    {
        let (candidate, within) = answers[i];
        let Some(next) = float_next(candidate, within) else { return (visits, index, true); };
        index = next;
        let ghost prior = visits@;
        visits.push(next);
        assert forall |j: int| 0 <= j <= i implies #[trigger] answers@[j] == (visits@[j+1], true) by {
            if j < i {
                assert(answers@[j] == (prior[j+1], true));
            }
        }
        i += 1;
    }
    (visits, index, false)
}

} // verus!
