# Coverage of the step checker

How much of what the engine already proves can be checked step by step by [`boundary/steps.py`](../../boundary/steps.py)?
For each of the 36 families of the claims comparisons, 3 claims were drawn (seed 6). The default engine found a
`box_cover/v1` certificate, [`harness/steps/chains.py`](chains.py) converted it into a `steps/v1` proof, and the
step checker checked that proof alone. [Receipts](results.json).

```sh
python3 harness/steps/coverage.py --seed 6 --per-family 3 --out harness/steps/results.json
```

| Outcome | Claims |
| --- | ---: |
| checked step by step, with the right answer | **95** |
| not converted | 0 |
| converted but failed | 0 |
| the engine found no certificate | 13 |

Every certificate the engine produced, in all 36 families, now has a proof checked one step at a time. Proofs run from 6
steps to 3,930, with a median of 40.

What each part of a certificate became:

| Certificate part | Steps |
| --- | --- |
| a variable's range | `define` a coordinate t ≥ 0, `substitute` it for the variable |
| two-sided range | `split` at −1, a coordinate on each side |
| cut at k | `split` at k − 1; the upper side gets a new coordinate |
| stride k | `residues`; `divide` gives the new coordinate's bounds |
| order of two coordinates | `split` on their difference; a new coordinate; `combine` gives the bounds |
| termwise bound | `combine` with multipliers on the hypotheses n − 1 − t ≥ 0 |
| sum of squares | `combine` with weighted squares from an exact LDL factorisation |
| gcd argument | `congruence` |
| weighted AM-GM | `amgm` facts, then `combine` |
| range hypothesis subtracted | `combine` with multiplier 1 on it |
| exchange of a range hypothesis | `define`, `substitute` |
| one-position axis | `equal`, `substitute` 0 |
| `p % k`, `p // k` in the claim | translated as: for all q, and r from 0 to k − 1, if p = kq + r then … |
| a division inside a cell | the cell's quotient Q and remainder R; `combine` and `divide` show Q − q and q − Q are ≥ 0, so q = Q and r = R; `equal`, `substitute` |
| counterexample or witness | `instance` or `witness`, `compute` (or the cell steps, when a division is involved) |
| no solution (there-exists false) | the cover proves for-all not P; `choose`, `instance`, `absurd`, `not_intro` |

The tests in [`tests/test_steps.py`](../../tests/test_steps.py) include 3,000 random corruptions of converted proofs
(changed statements, rules, premises, arguments, dropped hypotheses and steps). The checker never accepted one with a
wrong answer.
