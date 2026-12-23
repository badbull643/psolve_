# The step prover: mixed quantifiers, and learned witness templates

Frozen before the seed was drawn. The fingerprint (`generalize.fingerprint`) covers this file,
`harness/bench/generalize.py`, `engine/prover.py`, `engine/stepwrite.py`, `engine/steplang.py` and `boundary/steps.py`.
`mixed.py` and `families.py` are run with the same seed and recorded beside it.

## Questions

The step prover ([`engine/prover.py`](../../engine/prover.py)) proves claims in the step language by goals and
tactics, including claims that mix for-all and there-exists, which no route of the engine could state before. A
there-exists goal needs a witness: the prover guesses one from small cases and from small polynomials, checks it on a
grid with large values, and refits on a counterexample. Solved goals teach a library of witness templates: each
coefficient of a witness fitted as a simple function of the goal's numbers.

1. **Mixed claims.** On a fresh draw of 3 claims from each of the 10 families of `families.py` (30 claims, true and
   false), how many does the prover prove, each proof checked by `boundary/steps.py`? None may be wrong.
2. **Generalisation.** On 6 test claims from each of 5 families of `generalize.py` with large numbers (30 claims), does
   the prover with the library learned on 6 small-number training claims per family prove more than the prover with
   no library? Two families (`square_floor`, `dominate`) need witnesses whose numbers lie outside the prover's own
   search; two are within reach of its data fit; `cancel` is a control the equation solver handles at any size.
3. **Soundness.** Is no proof in either arm wrong or rejected?

## Procedure

Training claims are attempted in order with one library that learns as it goes. The library is then frozen, and each
test claim is attempted with a fresh copy of it, so test claims teach nothing. Each attempt has 10⁶ units of the
prover's own work. Each proof is checked by `boundary.steps.check`, and every expected answer is worked out in the
harness.

## Pilot

A pilot with seed 101 ran both parts. It found two learning biases, both fixed before this freeze. A constant witness
was predicted from a single instance, so non-minimal witnesses (x = 9 where 4 suffices) reinforced themselves. Library
predictions were also tried before the prover's own data fit, so the witnesses recorded were not the smallest. A
constant fit now needs one more instance than it has parameters, as every other fit does, and predictions come after
the data fit and before the enumeration. After the fixes the pilot proved 30 of 30 test claims with the library and
18 of 30 without. The ten mixed families were developed on seed 1.
