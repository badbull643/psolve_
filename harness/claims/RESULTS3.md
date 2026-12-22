# Third comparison: stabilised search and a searched practice generator

Seed 8809694393580715096, drawn after the engine and [protocol](PROTOCOL3.md) were frozen at
`0f9d2bb42a5041edaad93dac5ef9e4063df16f75aeef7f70799434d28ac449c7`. [Full receipts](results/third.json).

```sh
python3 harness/claims/compare3.py --seed 8809694393580715096 --out scratch/third.json
```

After the run, `engine/campaign.py` lost the study hook described under Decision, so a replay reports a different source
label. The comparison does not call that hook.

## New families, 60 claims

| Arm | 200,000 per claim, five draws | Mean | 50,000, mean |
| --- | --- | ---: | ---: |
| cold | 40 | 40.0 | 28.0 |
| first-move | 40, 40, 40, 40, 40 | 40.0 | 28.0 |
| previous (unguarded search) | 43, 40, 43, 40, 40 | 41.2 | 28.0 |
| stable | 40, 40, 40, 40, 40 | 40.0 | 27.0 |
| generator | 40, 40, 40, 40, 43 | 40.6 | 27.0 |
| random generator | 40, 40, 40, 40, 43 | 40.6 | 27.0 |

No verdict was wrong and no proof was rejected, in any arm or set. `schur` was solved by nothing, and `quartic3` only in
the draws marked 43.

## Verdicts by the frozen rules

- **Question 1 fails.** `stable` never beat cold, and every draw lost one `divides3` claim at 50,000 units.
- **Question 2 is not read**, as the protocol requires. Descriptively, the searched generator and the coin-flip control gave
  identical results in every draw.
- `previous` met the stability criteria this time, unlike in the second comparison.

## Why the safeguards removed the gains

- **Agreement filtered out the rare useful rule.** Gains in both comparisons came from a bold rule that one search found and
  others did not. Members agreed on about 14% of stuck cells in a replay, mostly on moves the default order already favoured.
- **The bounded share has a price.** The lost `divides3` claim needed 28,259 units under one order. A third of 50,000 was not
  enough, and the fallback started again from scratch.
- **The guard was not what limited it.** No stable member regressed on practice, but none found the quartic rules either.

## Previous set (secondary)

At 200,000 units: cold 47, first-move 47 with 16% less work, previous 51.0 (57, 47, 57, 47, 47), stable 47, generator and
random generator 49.0. No arm regressed on `divides2` this time.

## Decision

Strategy search no longer runs in the hub's default study. It remains available through `claim_strategy.study` and these
harnesses. Three comparisons have not shown a dependable gain from it. The first-move learner stays on: it never lost a claim
against cold and saved work on familiar claims.
