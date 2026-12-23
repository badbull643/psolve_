# Protocol: lemmas learned on some shapes, used on others

Frozen before the seed is drawn. The fingerprint of the files listed in `transfer.py` (`FILES`) is recorded in the
results; the seed is drawn from the operating system's random source after this file is written.

## What is tested

The engine keeps, from its own checked proofs, the steps that prove an inequality with no hypotheses that its cheap
methods could not give, as closed lemmas (for all x: p(x) >= 0), together with smaller forms that set a variable to
0 ([`engine/lemmas.py`](../../engine/lemmas.py)). The prover then closes inequalities by subtracting positive
multiples of lemma instances (at a variable, its negative, its square, or 0) until what is left is evidently
nonnegative or a sum of squares. The question is whether lemmas learned on one set of shapes carry over to claims of
shapes the engine has not seen.

## Claims

Training: the seven families of the repair benchmark with small numbers, 6 each (`repair.draw`). Only checked
proofs are harvested, and each lemma's own proof is checked as a claim before the test; a lemma that fails is
dropped. Test: seven families whose shapes appear nowhere in training, 6 claims each (fewer where a family has fewer
distinct claims), shuffled. Each has its reason written beside it in `transfer.py`:

- sum_squares (2 to 6 variables), signed_sum (2 to 6), quartic (1 to 3), sextic (1 to 3), two_sided: claims that
  rest on facts such as x² ≥ x or x⁴ ≥ x² for integers;
- pair_bound and tilted: controls, where no learned lemma fits or none is needed.

## Arms, on the same test claims

- **search**: the prover's search with no lemmas.
- **lemmas**: with the lemmas harvested from training, frozen.
- **online**: as lemmas, and each checked test proof is harvested as the stream goes on.

Each claim has 10⁶ units of work and 60 seconds; running out of either counts as a failure.

## Questions, and the rule for each answer

1. **Reach.** Does the lemmas arm verify more test claims than search? Yes if its count is higher.
2. **Cost where both succeed.** On the claims both search and lemmas verify, is the lemmas arm's total work lower?
   Yes if lower.
3. **No harm where lemmas do not fit.** On the controls (pair_bound, tilted), does the lemmas arm verify as many as
   search with at most 1.1 times its total work? Yes if both hold.
4. **Learning on the way.** Does online verify at least as many as lemmas overall, and more on sextic, the family
   that no training lemma reaches? Each yes or no.
5. **Soundness.** No wrong answer in any arm. Every answer is the boundary's verdict on a checked proof.

## Pilot notes (seeds 1 to 4, before freezing)

- A five-variable claim made the prover's counterexample check read 81⁵ points, with no work charged. The check now
  reads at most about 8,000 points when three or more unbounded quantifiers are nested (`prover.approx_truth`).
- The pilot's first families were mostly easy for the search; the numbers of variables and the families were widened
  (sum_squares and signed_sum up to 6 variables, quartic up to 3) after seed 1.
- Terms with an odd exponent stop a remainder from being evident just as negative ones do; lemma chains now remove
  both, and may be one longer than the number of such terms (up to 8).
- Harvested lemmas with a positive constant (d⁴ − d² + 2 ≥ 0) led the search into sums with a negative constant,
  which no instance can raise; such sums are now pruned.
- The sextic family was added after seed 3, as the one family that no training lemma reaches, to test learning
  during the stream.

Pilot totals, verified (seed 3, 33 claims / seed 4, 39 claims): search 24 / 33, lemmas 33 / 37, online 33 / 39;
none wrong, none rejected.
