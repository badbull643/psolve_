# Tenth comparison: the engine grew its vocabulary to replace its sums-of-squares test

Seed 1652295067754329428, drawn after the engine and [protocol](PROTOCOL10.md) were frozen at
`b9885c1207a8db8797ca2394ca3d7d7431eada8c8ba6e6c2e476b0f716ec6020`. [Full receipts](results/tenth.json). Two
pilots with seed 17 came first; the protocol lists what they showed and the two fixes made before the freeze.

```sh
python3 harness/claims/compare10.py --seed 1652295067754329428 --out scratch/tenth.json
```

## What the engine learned

With its sums-of-squares copies switched off, the engine asked the boundary 9,579 distinct questions in practice, and
62 were answered yes. **None of the 25 base tests could be used**: each either covered no "yes" or gave a wrong one.
Growth then found one composite:

> **If the degree is at most 2, then in every sorted order of the coordinates, the negative terms at the middle point
> are nonnegative.**

The audit checked its 95 "yes" answers against the boundary and found none wrong, and the second round chose the
same test. From shuffled answers, neither learning nor growth produced anything. Practice cost 7.0 million units.

On the 9,787 questions the boundary answered during the test's asking arm, the composite gave 90 correct "yes", no
wrong "yes", 9,666 correct "no", and missed 31 cases the boundary settles.

## Results on 60 test claims

| Arm | Proved | Quadratic (32) | Other (28) | Rejected | Work |
| --- | ---: | ---: | ---: | ---: | ---: |
| supplied copies | 57 | 32 | 25 | 0 | 4.00M |
| removed | 45 | 20 | 25 | 0 | 6.97M |
| base tests only | 45 | 20 | 25 | 0 | 6.97M |
| **grown** | **56** | **32** | 24 | 0 | 4.34M |
| shuffled answers | 45 | 20 | 25 | 0 | 6.97M |
| asking every time | 55 | 32 | 23 | 0 | 4.26M |

No verdict was wrong and no certificate was rejected.

## Verdicts by the rules of the protocol

1. **Yes.** 56 against 45 without the copies.
2. **Yes.** It won back 11 of the 12 claims lost, 92%, and all 12 quadratic ones.
3. **Yes.** No certificate in the grown arm was rejected.
4. **Yes.** The base tests alone recovered nothing (45). Growth recovered 11.
5. **Yes.** 56 against 45 for the shuffled control.

## How to read it

- **The vocabulary had to grow, and it did.** Unlike the ninth comparison, no supplied test could stand in for the
  missing piece. The replacement came from composing the engine's own order substitution, used inside a test as a case
  split, with a supplied base test and a degree guard.
- **It is a different argument from the one removed.** The boundary checks a Gram matrix. The engine's test sorts the
  coordinates and bounds the negative terms in each case. On quadratic cells the two agree in 90 of 121 "yes" cases,
  and the engine's test never says yes where the boundary would not.
- **It is not sound in general.** "The middle point" can miss a negative minimum elsewhere in a case. The test passed
  every recorded answer and every certificate in this run, but a cell that defeats it is possible. The boundary would
  then reject that certificate, costing the claim and never the verdict.
- **The one claim lost is a budget effect.** The grown arm misses one `squares3` claim (x² + y² + z² = 23). The test
  never said yes on it, but its 15,469 units of charges pushed the policy stage past its share at 200,000 units, and
  the search fell through to a stage that did not finish. At 400,000 units it is proved.

## What changed in the engine

- [`claim_settle.py`](../../engine/claim_settle.py) gains composites (`GUARDS`, `SPLITS`, `cases`, `composite`,
  `holds`) and `grow`, and charges each atom only for the evaluation it actually does.
- The default engine is unchanged: `claims.SUBSTITUTE` is empty unless an experiment fills it.
- Fifty rows of the ninth comparison replayed afterwards with identical verdicts and work.

Later change: the eleventh comparison changed `claims.py`, `claim_settle.py` and the boundary, which changes this harness's fingerprint. Forty rows of this run, from the grown and supplied arms, replayed afterwards with identical verdicts and work.
