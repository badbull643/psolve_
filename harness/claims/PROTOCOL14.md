# Fourteenth comparison: rebuilding supplied pieces from a generic elementary language (H3)

Frozen before the seed was drawn. The fingerprint covers this file, `compare14.py`, `engine/elementary.py`,
`engine/recover.py`, `engine/claims.py`, `boundary/box.py` and everything the ninth comparison's fingerprint covers.

## Question

Hypothesis 3 says a machine starting from elementary construction, checking and memory can discover its own methods.
In the [seventh comparison](RESULTS7.md) the engine's copies of two boundary arguments were among its most
load-bearing supplied pieces: **termwise** (bound each negative term by the cell's far corner; 35 claims lost without
it) and **gcd** (an equation whose constant is not divisible by the gcd of its other coefficients has no solution; 16
lost). The [ninth comparison](RESULTS9.md) rebuilt termwise, but only by choosing among 25 tests a person wrote.

Here nothing names a bound, a point or a divisibility argument. The engine searches a generic language
([`engine/elementary.py`](../../engine/elementary.py)): the coefficient c, the exponent e and size n of an axis, a small
integer k from 2 to 31, the constants 0, 1, 2; add, sub, mul, min, max, pow, mod, div; lt, le, eq, and, or, not; and
sum, product, min, max, all and any over the axes of a term, the terms of a polynomial or the integers k, each with an
optional filter. The questions are whether it can rebuild either piece from the boundary's answers, and which search
methods make that affordable.

## The engine's step

For each piece, with the engine's copy switched off, the engine practises on 56 claims (2 from each of the 28 families
of comparisons 1 to 4) at 200,000 units each. Wherever the copy would have been used, it asks the boundary and records
the answer: for termwise whether the polynomial is nonnegative on the cell (`box.settles`), for gcd whether it is
never zero on the cell (`box.never_zero`, new: the boundary's own equation argument, asked as a question). Then five
search methods each try to rebuild a test from those answers. Each has a budget of 2·10¹⁰ work units (one unit per
row an array operation produces) and runs with 3 seeds drawn from the comparison seed.

1. **enumerate:** every program in order of size, with no pruning, inside counterexample-guided refinement (search
   on 40 answers, check on all, add up to 10 that the winner gets wrong, up to 8 rounds). At most 8,000 programs are
   kept.
2. **bottom-up:** the same, keeping one program per distinct behaviour on the answers searched.
3. **guided:** fitness-guided stochastic search over well-typed programs (population 300; subtree mutation and
   crossover; fitness = yes answers covered − 8 per wrong yes − 0.02 per node), on all answers.
4. **guided + made:** the same, after adding up to 1,000 counterexamples the engine makes itself: variants of its
   questions (scaled coefficients for termwise, a constant set to give a zero for gcd) that come with a point of the
   cell where the polynomial is negative, or zero. These are certified "no" answers and cost no boundary question.
5. **levels + made:** the made counterexamples, then refinement around a search that builds small term-level tests
   bottom-up (axis values enter only as their sums, products, minima and maxima), folds them into tests about the
   question or about one k, and learns a conjunction of such tests (a beam of width 24, at most 3 tests), or "for some
   k" of one, as a disjunction of up to 3 clauses.

Every method must say no on every answer it learned from that was no; among such programs it prefers the one covering
the most yes answers, then the smaller. As a control, method 5 runs once per piece on the same answers with their labels
shuffled. Search work is setup cost, reported separately from solving.

## Test

3 claims from each of the 28 practised families and the 8 families of the eighth comparison (108), drawn with the seed
and disjoint from practice, at 200,000 units, with the default deep engine and no library. Arms, for each piece:

- **supplied:** the engine's copies (shared by both pieces);
- **removed:** that piece switched off with nothing in its place;
- **asking:** switched off, with a paid question to the boundary every time instead; its answers are also the test-time
  questions on which every recovered test is compared with the boundary and with the engine's copy;
- **each recovered program** (5 methods × 3 seeds), used in the piece's place with no questions. Each use is charged
  1 + one unit per 8 parts the program evaluates, where a part is computed once for each value of the terms, axes and
  k it depends on. For the termwise program that is about 1 + the number of terms, the charge the ninth comparison used
  for its learned test; the gcd program, which tries every k, costs about 14 times as much. A use that would evaluate
  more than 2,048 parts per term stops and answers no, which is safe;
- **shuffled:** the control's program, if any.

Every certificate goes to `boundary.certificate.prove`, and every verdict is compared with the known answer.

## Pilot

A pilot on seed 11, with one search seed and a tenth of the budget, ran every arm. It found that refinement could
return a program that was sound on every answer but covered none of them on the full set, which then lost claims; the
rule above (prefer coverage on all answers, never return a program covering none) was added after the pilot. The
search methods themselves were designed in exploratory runs on another throwaway seed (7), so this run confirms those
observations on fresh claims rather than testing unseen ideas. In those runs, guided search on the answers alone
found tests that were sound on what it saw and wrong on held-out questions, and method 5 rebuilt the gcd argument.

A first frozen run (fingerprint `46172a09…`, seed 476279119274884407) stopped with an error before producing any
result: a practice question whose polynomial had no terms reached the variant builder, which tried to pick a term from
an empty list. The builder now skips such questions. A second run (fingerprint `b0ac430a…`, seed 332130153242215609) completed every
search and all but one engine arm, then stalled: one guided program nested folds over terms five deep, so a single use
took minutes of real time while being charged 1 + the number of terms. Nothing from that run was recorded. The charge
above, which counts what a program actually evaluates, and its cap replace that flat charge, and the harness now saves
after every stage. The fingerprint and seed of the run reported are new.

## Questions

1. **Recovery.** For each piece, does some method's recovered program prove more claims than the piece removed, and
   win back at least three quarters of what removing it lost (median over its 3 seeds)?
2. **Soundness.** Is no certificate rejected in the arms of methods 4 and 5?
3. **Cost of soundness.** Do the programs of method 4 make fewer wrong yes answers on the test-time questions than
   those of method 3 (summed over pieces and seeds)?
4. **Efficiency.** For gcd, does method 5 cover more of the test-time yes answers than methods 1 to 4 (median over
   seeds)?
5. **Control.** Does every real recovered program of method 5 prove at least as many claims as the shuffled control?

Wrong verdicts are bugs to report. A rejected certificate in a recovered arm is a possible outcome: a recovered test
said yes where the boundary does not agree.
