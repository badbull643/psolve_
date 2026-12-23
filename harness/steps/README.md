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

## AM-GM learned in the hub, proved through steps

[`hub_amgm.py`](hub_amgm.py) runs streams of 12 claims from six AM-GM-heavy families through the hub, with the AM-GM
state ([`engine/claim_amgm.py`](../../engine/claim_amgm.py)) off, or on and starting empty. With it on, the claims
route fills the slot AM-GM would need with learned patterns. Where they fail, it asks the boundary to `explain` the
cell, but only if the polynomial is nonnegative at the cell's corners, within 8,000 units of probing and asking per job.
It writes every allocation into the step proof as `amgm` steps, and once it has patterns it first tries a direct
proof in the claim's own variables (`stepwrite.direct`), with the patterns at one, two and three times their offsets.
[Receipts](hub_amgm.json).

| Seed | Right, learning off | Right, learning on | Direct proofs | Questions | Solve work, off | Solve work, on |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 10 / 12 | 11 / 12 | 3 | 56 | 1,017,152 | 675,301 |
| 5 | 10 / 12 | **12 / 12** | 5 | 33 | 1,017,983 | 425,615 |
| 6 | 10 / 12 | 11 / 12 | 4 | 58 | 1,012,136 | 638,607 |
| 7 | 10 / 12 | 11 / 12 | 3 | 57 | 1,021,498 | 667,859 |

Every claim learning added is an `amgm3z` claim such as a⁶ + b⁶ + c⁶ + 2 ≥ 3a²b²c² over all integers. No box cover
proves these even with 1,000,000 units: the cover must split each variable by sign, and in the negative boxes AM-GM no
longer applies to the expanded polynomial. The direct proof needs no cover. A pattern learned on cubes, at twice its
offsets, gives a⁶ + b⁶ + c⁶ ≥ 3a²b²c² as one `amgm` step. That step is valid for any signs because every weighted term
has even exponents, so the rule allows it. The whole proof is five steps. The one claim left unsolved in seeds 4, 6 and
7 is the first `amgm3z` claim of the stream, met before any pattern was learned.

