# Can PSolver construct an operation after it fails?

On the twelve previous misses, PSolver with synthesis answered nine correctly and abstained on three. The run used the previously adapted state and the original one-million-unit limit per task. Two independent runs of the protocol agreed on all predictions. The second run followed a change that lets the reindexing search try observed feature sizes when literal values prove insufficient. A separate two-by-five rectangle test had exposed that limitation.

**These are development results.** I inspected the statements, previous attempts and references when building the new search spaces. The engine saw the formal input and received no grading feedback during prediction. A fresh evaluation should use problems selected after the code freeze.

| Arm | Correct | Wrong | Abstained |
|---|---:|---:|---:|
| Previously adapted engine | 0 | 0 | 12 |
| Search and check, withhold the resulting operation | 0 | 0 | 12 |
| Search, check and execute | 9 | 0 | 3 |

## What was constructed

| ID | Problem | Result | Candidates checked | Work on graded replay | Generated operation or remaining obstacle |
|---|---|---:|---:|---:|---|
| 04 | Prescribed descents | 30,098,784,753,112,329 | 6 | 72,797 | Count remaining values greater than the last choice |
| 05 | Noncrossing arches | Abstained | 0 | 819,723 | Reciprocal reads also have crossing and global count constraints |
| 06 | Queens with blocked diagonals | 760 | 4 | 650,343 | Detect collisions using column, column plus row, column minus row |
| 07 | Progression-free set | 13 | 7 | 202,917 | Generate forbidden triples by computing the midpoint of two choices |
| 08 | Weighted exclusions | 287 | 8 | 64,876 | Compare two scores and keep the greater one when all remaining constraints agree |
| 09 | Widely separated parts | 1,662,894 | 5 | 277,741 | Subtract the value times its multiplicity from the remaining sum |
| 10 | Visible lattice points | Abstained | 0 | 829,483 | No representation for the quantified common-divisor constraint |
| 12 | Coupled floors | 2,459,156,240,366,372,096,089 | 10 | 661,864 | Infer an exact sum along each stride from three samples |
| 13 | Punctured rectangle | 471,780 | 76 | 258,384 | Reindex by row plus four times column, reducing peak open neighbours from 14 to 4 |
| 14 | Parking preferences | 2,173,741,616,046 | 5 | 87,943 | The same operation as 09, derived independently |
| 15 | Eight representations | 27,625 | 4 | 695,204 | Bound future values by one plus the square of the next shell index |
| 16 | Binary necklaces | Abstained | 0 | 820,642 | No reduction for lexicographic rotation representatives |

The nine successes use eight distinct program hashes. A candidate can be an entire expression with multiple terms. The three misses failed before a supported synthesis problem could be formulated.

## Who supplied what

The previous engine could choose from a fixed procedure list. The new route gives a short, metered attempt to that portfolio, then uses the actual failure reason to choose which repairs to try. An unsuccessful short attempt alone does not establish a hard problem, so the baseline also gets the entire budget. Each applicable repair derives a local obligation from the input. The search builds B expression trees, runs them with the existing interpreter and records failed examples, the accepted tree, its digest and the verification argument. The first twelve rejected examples per operation are retained.

The human-written code supplies the repair types, mathematical representations, grammars, verifiers and execution strategies. These include order symmetry, dynamic programming, branch and bound, exact linear fitting, monotone shell enumeration and finite graph search. The engine constructs the expressions used inside those strategies. Scalar formulas use elementary arithmetic and comparisons. Some programs also use the existing B fold, tuple or conditional syntax, or features read from the input. This is bounded operation synthesis. It does not establish autonomous discovery of the surrounding algorithms or original mathematics.

The withholding control stops the repair after verifying the operation and gives leftover work to the old routes. It tests whether those routes recover the answer when the repair cannot execute. It cannot separate the contribution of a generated expression from that of its supplied execution strategy. Work is charged in engine units including domain-specific costs for the new procedures. It is an implementation measure, not elapsed time or an instruction-by-instruction hardware comparison.

## A concrete discovery

For the coupled floors the original translation search could not prove a constant increment. The repair established a degree bound of two along stride 8,927. For samples y0, y1, y2 at consecutive points on such a progression, the accepted program is equivalent to

```text
F(n) = n*y0 + n*(n-1)/2*(y1-y0) + n*(n-1)*(n-2)/6*(y2-2*y1+y0)
```

The search started with zero, used each failed first-difference check to add a linear constraint and solved for coefficients over exact rationals. The actual stored tree is expanded. The grammar ensures linearity in the samples, zero initial value and degree at most three in n. On each of the three monomial input sequences the first difference has degree at most two. Agreement at three distinct inputs proves that identity for every n. Linearity extends it to all quadratic sequences. The engine evaluated the resulting operator on pooled samples for the two possible progression lengths.

On the separate sum of (2x+5)(3x−1) from −77 through 21,037, an empty search checked ten candidates. Loading the previous operation required one verification and reduced work from 36,250 to 29,528. Both gave 18,624,279,815,405. On the cubic x³+x over the same range, the quadratic basis did not apply. Both runs checked 17 candidates and obtained 48,968,468,999,236,400. On problem 14 the saved operation from 09 reduced five checks to one. These five additional runs cover three inputs and are excluded from the headline score.

## Reproduce from the repository root

The [runtime commit](https://github.com/badbull643/psolve_/commit/66ce884c73d9ef9998f95b3493986267b5eb79ca) preceded the final replay. The old integrated records retain their original fingerprint. Their auditor separately pins the new runtime.

```sh
sh tests/run_all.sh
python3 harness/integrated/verify.py
python3 harness/invention/audit.py
python3 harness/invention/run_trial.py --out my-new-run
```

Use a new directory for each run. The [input hashes](inputs.sha256) pin the twelve original JSON missions and the previously practised [state](adapted.json). The runner first records the first candidate with zero submissions and no experiment service. It saves all predictions and transfer attempts before importing the [reference calculations](references.py). It then replays each case through the strict boundary with a single allowed submission. The runner requires the same first prediction in both passes. Raw runs can use more work because a refused submission lets later routes continue.

- [Scores and operation IDs](results/scores.json)
- [Raw predictions with counterexamples, work ledgers and portable B programs](results/predictions.json)
- [Transfer records](results/transfer.json)
- [Strict graded replays](results/replay.json)
- [Result digests](results/receipts.json)

To save an operation and try it elsewhere, use a previous report as an explicit prior. No permanent change is made to the default policy. For polynomial fits the engine rebuilds coefficients in a local grammar. For enumerated programs it can prioritise matching hashes. Every reused expression must pass the current verifier.

```sh
python3 solve.py harness/invention/missions/12.json --state harness/invention/adapted.json --invent --budget 1000000 --max-submissions 1 --reference 2459156240366372096089 --out sum.json
python3 solve.py harness/invention/results/quadratic.json --state harness/invention/adapted.json --operations sum.json --budget 1000000 --max-submissions 1 --reference 18624279815405
```
