# Where the whole engine fails

`survey.py` runs the default solver (`solve.run`, 1,000,000 units, one submission) on 92 problems and keeps every
route's record. [Results](results.json).

- the mixed probe of 32 problems from the claims work (number theory, combinatorics, optimisation, claims, sums, sets);
- 6 tasks from each of the 5 stage 1 families (`tasks/generator.py`, seed 20261222);
- 30 problems written for this survey: colourings, tilings, digits, divisors, primes, modular arithmetic, Diophantine
  counts, permutations, lattice points, optimisation, universal and false claims, set answers.

Every reference is computed by plain Python in `survey.py`, independently of the engine.

## Result

**74 of 92 solved, none wrong.** Probe 23 of 32, stage 1 28 of 30, new 23 of 30.

| Cause of failure | Count | Problems |
| --- | ---: | --- |
| No route accepts the outermost operation | 6 | `(7^999)%1000`, `(3^2026)%100`, two `card(image(...))`, two `setof(...)` |
| A quantifier or aggregate inside a fold's body | 5 | primes to 1000, largest prime factor, Σ⌊√i⌋, the odd-numbers claim, BMO 2023 Q4 |
| Within reach of direct evaluation, budget spent elsewhere | 3 | Pythagorean triples to 60, BMO 2023 Q5 at n = 14, best product of three parts summing to 31 |
| Needs structure | 4 | BMO 2023 Q5 at n = 1000, adjacency-free permutations of 12 (twice), Pell x² − 61y² = 1 |

## The engine already has what most failures need

The engine's own metered evaluator (`own_cases.evaluate`) on each failure, at the stated constants:

| Budget | Solved | Problems |
| --- | ---: | --- |
| 1,000,000 | 9 | both `mod` powers (81 units each), all four `card` and `setof` problems, largest prime factor, primes to 1000, best product |
| 10,000,000 | 4 more | Pythagorean triples, Σ⌊√i⌋, BMO Q5 at n = 14, the odd-numbers claim |
| neither | 5 | BMO Q4, BMO Q5 at n = 1000, Pell, adjacency-free permutations (twice) |

It is not reached for three reasons, all in routing:

- `term/mod`, `term/card` and `term/setof` have no route at all.
- The portfolio runs a structural fold (allowance 950,000) before direct evaluation (750,000) inside a share of about
  700,000, so evaluation rarely gets budget.
- The portfolio accepts only integer or Boolean answers, so a set answer is discarded even when computed.

## Reading

- Half of the failures are routing and scheduling, not missing mathematics.
- The five that no budget reaches need a different representation: a transfer system for BMO Q5 at n = 1000,
  inclusion-exclusion or a recurrence for the permutations, continued fractions for Pell, a residue argument for BMO Q4.
- The survey leans towards small constants. Contest problems usually state large ones, where direct evaluation fails
  and representation decides. The routing fix is cheap; the representation work is where the long-term gain is.

## After the router

[`engine/router.py`](../../engine/router.py) gives the engine's own evaluator a first look at every problem that is
not a claim, with 5,000 units, before any other route; claims stay with the routes that prove them. A failed first look
is kept apart from the routes in `report['first_look']` and charged as `route/evaluate-first`. The router runs only in
campaign runs (the default solver and the hub), not in the controls or in explicit experiments.
[Results](results_router.json).

**80 of 92 solved, none wrong, none lost.** Probe 26 of 32, stage 1 28 of 30, new 26 of 30. The six gains are all
answered on the first look for at most 1,300 units: the last digits of 7^999 and 3^2026, the number of distinct squares
mod 97, the distinct values of x³ mod 19, and the two set answers.

A last turn with whatever budget was left was tried and dropped. At 1,000,000 units the other routes leave too little
for the costly evaluations (146,647 to 9.5 million units), and running it before routes the campaign adds later lost one
problem. Those seven, and the five structural ones, need representations that make them cheap, not routing.

