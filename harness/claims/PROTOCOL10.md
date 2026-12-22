# Tenth comparison: can the engine rebuild its sums-of-squares test by growing its vocabulary?

Frozen before the seed was drawn. The fingerprint covers this file, `compare10.py`, `claim_settle.py`, the ninth
comparison's harness and everything it covers.

## Question

The [ninth comparison](RESULTS9.md) rebuilt the termwise bound, but that bound was one of the 25 tests in the
supplied vocabulary. The engine's sums-of-squares test is not: no single evaluation of kept terms at a point decides
whether a quadratic is a sum of squares. Can the engine rebuild it by growing its vocabulary?

## The engine's step

With its two sums-of-squares copies switched off (`squares` and `even squares`), and its termwise copy kept, the engine
practises on 44 claims: 2 from each of 8 quadratic families and 1 from each of the 28 families of comparisons 1 to 4.

1. **Ask.** Where the copies would have been used, it asks `boundary.box.settles`, paying for each question.
2. **Learn** from the 25 base tests, as in the ninth comparison.
3. **Grow.** For answers no chosen test covers, [`claim_settle.grow`](../../engine/claim_settle.py) tries composite
   tests. A composite splits the cell into cases with the engine's own order substitution, either both orders of one
   pair of coordinates or every sorted order, requires a base test in every case, and may be guarded by degree 2 or 3.
   That makes 200 composites. They obey the same rule: no wrong "yes" on any recorded answer.
4. **Audit.** It practises again with the grown test, asks about every "yes" it gives, and learns and grows again.

A control repeats steps 2 and 3 on the first answers with their labels shuffled. All practice work is setup cost. No
answer key is used in these steps.

## Families

`quad3` and `quad4` from the eighth comparison, and six written for this one, all checked by brute force:
`cauchy2`, `cauchy3`, `quadk`, `quadlin`, `quadmix3`, `quad2lin`.

## Test

4 claims from each quadratic family (32) and 1 from each of the 28 older families (28), disjoint from practice, at
200,000 units with the default deep engine. Arms:

- **supplied:** the engine's own sums-of-squares copies;
- **removed:** neither copy and nothing in their place;
- **base only:** the test learned from the 25 base tests, without growth;
- **grown:** the audited test with growth;
- **shuffled:** the grown test learned from shuffled answers;
- **asking:** a paid question to the boundary every time instead.

Every certificate goes to `boundary.certificate.prove`, and every verdict is compared with the known answer.

## Pilots

Two pilots with seed 17 ran every arm. The first showed two problems that were fixed before this protocol was written:

- A composite was charged for every case even when its degree guard turned the polynomial away at once. Charges now
  cover only the evaluation actually done. This also changes the ninth comparison's code, but not its charges, because
  its learned test was a single base test.
- A soundness test checked composites built on unsound base tests. It now checks composites built on the two base
  tests that are sound on any cell.

The second pilot learned "degree at most 2, in every sorted order, the negative terms at the middle point are
nonnegative", and proved 57 claims against 58 with the copies and 46 without them, with all 32 quadratic claims. The run
below confirms that on fresh claims. The learned composite rests on a base test that is not sound in general (the middle
point), so rejected certificates are a possible outcome here, not a bug.

## Questions

1. Does the grown test prove more claims than the engine without the copies?
2. Does it win back at least three quarters of what removing them lost?
3. Is no certificate in the grown arm rejected?
4. Does growth matter: does the grown test prove more than the base tests alone?
5. Does it prove more than the shuffled control?

Wrong verdicts are bugs to report.
