# Learning how to investigate a finite problem

**The new worker transferred a research program to eight previously withheld problem families. It solved 60/80 versus 10/80 for the current research engine. A supplied greedy rule also solved 60/80 and used less work.** The evidence supports a new solver capability and a bounded ability to construct and test research procedures. It does not establish an advantage for adaptive research over a good fixed planner.

The experiment uses [b410b8d](https://github.com/badbull643/psolve_/commit/b410b8d42558fe8c6d0c20d9a5aa84b3dbd83d9f) as its control. The original research, RC1, V2, V1 and minimal-foundation workers remain available. The new worker is opt-in. No changes to the grading boundary or to existing inquiry programs were required.

## How a research program is acquired

1. The [exact executor](../engine/meta/check.py) reads a finite tuple or sequence of integer coordinates. It separates conjunctions, multiplicative terms of totals and additive terms of extrema. For planning, only the domain sizes and sets of variables read by each local term are visible. The planner receives neither the term values nor the reference.
2. The [inducer](../engine/meta/induce.py) constructs observational questions as B expression trees. Starting from a variable it can find terms touching it, take unions of the coordinates they read, change the observation site, measure the resulting set and combine measurements. Questions inducing the same initial ranking share one representative within that search. This is a search heuristic and can discard useful questions.
3. Each candidate implies an experiment. Eliminate the proposed coordinate in a structural model, recompute dependencies and repeat. Reorder coordinates or change domain sizes to stress a conjecture. Search for a measurement of these interventions that predicts which question to use. A joint change is withheld from fitting and used to challenge the proposed procedure. These are simulated structural costs, not calls to a mathematical oracle.
4. The [program interpreter](../engine/meta/program.py) can compare proposals, edit another question, or construct new hypotheses at their first disagreement. A refinement can fit coefficients from the measured gaps or use either score to break ties. The next lesson can use previous programs as operands. The last eight structural lessons and the current procedure persist through the original transactional worker.
5. The [session](../meta_worker.py) can learn from an unsuccessful solve. Passing an empirical challenge only installs a planner. On every application the executor checks that the order is a permutation and computes exact values from the original local terms. It retains every still-referenced coordinate. The proposed order affects the sizes of intermediate tables. It cannot specify a result. The original independent checker receives the candidate. The normal research worker gets the remaining allowance if the new route has no candidate.

The correctness argument is finite distributivity. Sum over an eliminated coordinate after multiplying all factors that read it. The other factors are constant in that coordinate. Predicate indicators handle counting and feasibility. For a minimum or maximum, add local costs and take the extremum only over valid entries. An impossible entry remains impossible. Unused coordinates contribute their multiplicity in sums. A missing global extremum is declined. The test suite checks every elimination order on small examples against direct enumeration.

**Developer supplied** the finite factor representation, distributivity, exact executor, grammar primitives, program interpreter, counterfactual simulator, edit and refinement operators, selection criterion and resource limits. The experiments ask how to compute the problem economically. The worker cannot invent a new proof kernel, a new domain of mathematics or unrestricted kinds of questions. This is a bounded attempt at method invention.

**Engine constructed** the particular question expressions, experimental comparisons, measurement and procedure trees, plus task-specific priorities and elimination orders. Across ten training jobs it evaluated 210 question proposals including repeats, tested two structural edits and changed the installed program three times. It settled on the following executable program.

```text
refine(
  hypothesis(volume(omit(cover(touch(here())), here()))),
  hypothesis(occurrences(touch(here()))),
  reads()
)
```

One question asks how many assignments the remaining neighbours of a coordinate can take. The other asks how often the coordinate occurs. The procedure compares their simulated read costs, tries a synthesis at the first disagreement and selects the lowest estimated cost. The refinement operator was supplied. The worker chose which expressions to compose and what to measure.

On **curvature-5** the initial orders diverged at step two. Their simulated read scores were 11,132 and 16,776. A new weighted combination, neighbour volume plus 12 times occurrence count, scored 8,932 and won a tie. The worker passed the exact answer check. The score is an estimate of table reads. It excludes the cost of inventing the rule.

## Family separation

The [engine and comparison protocol](https://github.com/badbull643/psolve_/commit/de61b42973d5031700b5f23a3436bd4ea2e74f22) were frozen first. We trained on ten counts with pairwise disequalities and sealed four [databases](../harness/meta/results/training.json). Only then were the [eight other generators](../harness/meta/draw.py) constructed and the [input hash](../harness/meta/results/draw.json) recorded before scoring. The initial draw script needed an import correction and a window indexing correction before it could complete. No engine was run on either incomplete draw. The evaluation harness reads the memory-only snapshot in frozen mode to prevent updates.

These are newly authored families from this investigation, not an independent third-party benchmark. Training and testing differ by mathematical rule, dependency structure or objective. Six families share the new engine's finite-product interface. Two test its limits. No generated task matched any of 1,717 available earlier task hashes including practice. There were zero exclusions. This cannot exclude mathematical equivalents in unrecorded history. Results measure these eight families and should not be extrapolated to all mathematics.

The answer functions use direct arrays, a matrix product, a subset assignment recurrence or explicit lattice enumeration. All 60 returned answers matched exactly, including type. For the remaining 20 problems an additional permutation search with cost pruning and a parity-preserving change of coordinates independently confirmed the reference values.

## Results

All arms ran separate database copies with knowledge frozen after training. Each paid for local computation within one million units per task. There was at most one checker submission per input. Neither training nor held-out references are passed into procedure synthesis.

| New family | Current research | Fixed input order | Learned procedure |
|---|---:|---:|---:|
| Weighted tree partition sums | 0 | 10 | 10 |
| Two-row terrace smoothing | 0 | 10 | 10 |
| Weighted majority rewards | 0 | 8 | 10 |
| Cyclic second-difference limits | 0 | 10 | 10 |
| Signed transfer products | 0 | 10 | 10 |
| Parity windows with a boundary constraint | 10 | 8 | 10 |
| Squared-cost permutation assignment | 0 | 0 | 0 |
| Oblique annulus lattice points | 0 | 0 | 0 |
| **Total** | **10** | **56** | **60** |

The learned worker gained 50 solves with zero losses or wrong submissions. A fixed input order gained 48 and lost two. The new exact executor accounts for most of the change. All 20 shared misses were outside its envelope. The inherited worker also exhausted its available approaches on those tasks. The static and greedy controls matched the learned worker on every primary question.

| Arm | 100k | 250k | 1M | Work at 1M |
|---|---:|---:|---:|---:|
| Current research, locked | 6 | 8 | 10 | 71,383,489 |
| Current research, fresh synthesis | 5 | 8 | 10 | 71,401,371 |
| Empty frozen / memory-only / fixed order, each | 46 | 51 | 56 | 28,329,354 |
| Rebuild locally | 40 | 47 | 57 | 41,590,430 |
| Supplied greedy table size | 59 | 60 | 60 | 21,349,960 |
| Learned static priority | 59 | 60 | 60 | 21,323,642 |
| Learned research procedure | 59 | 60 | 60 | 21,836,825 |

[Primary results](../harness/meta/results/unseen.json) · [100k follow-up](../harness/meta/results/pressure100000.json) · [250k follow-up](../harness/meta/results/pressure250000.json) · [Acquisition](../harness/meta/results/practice.json)

The worker generated alternatives beyond its two initial hypotheses in all 60 applications. It selected a new expression 31 times, including two numerical blends and 29 tie-breaking rules. The final order differed from the static rule 44 times. The contraction itself was cheaper 43 times, falling from 713,623 to 674,136 units in total. **No application saved work overall versus the static rule.** Including planning, it spent 513,183 more units for identical coverage. The read-cost objective omits search costs. A useful next experiment would give the learner the option of stopping before refining and measure the value of that decision on a new draw.

The ten acquisition jobs cost the new worker 5,733,639 units, including 5,456,795 for research. The control spent 9,659,045 including 17,584 on research. Those totals include unsuccessful solves. Training plus the main test cost 27,570,464 and 81,042,534 units respectively. The strongest controls use the same inherited state as the learned worker. Metered work excludes process launch, storage and external grading. The evidence archive contains elapsed times including restarts. Parallel execution makes speed comparisons noisy.

After scoring, a separate retention check loaded the same prior research knowledge in each worker and appended only the new planning namespace to the candidate. Both retained [36/36 on algebra](../harness/meta/results/meta-algebra.json) and [191/192 on the prior external draw](../harness/meta/results/meta-external.json). Candidate charges increased by 5,346 and 105,291 respectively. These are exposed regression cases.

## Replay

Use Python 3.12. The worker needs only the standard library. The draw used NumPy 2.3.5. Run from the repository root with new output folders. The archive's prior.txt contains the historical exclusion hashes before adding the ten practice jobs. An empty prior file also reproduces the same inputs in this draw because there were no exclusions. It does not reproduce the overlap audit.

```sh
git worktree add --detach ../research_control b410b8d42558fe8c6d0c20d9a5aa84b3dbd83d9f
sh tests/run_all.sh
H=harness/meta
mkdir -p scratch
python3 "$H/run.py" --control ../research_control --out scratch/practice --train 4216337279739926475
python3 "$H/draw.py" --practice scratch/practice --prior prior.txt --out scratch/draw --seed 8298254240206331169
python3 "$H/run.py" --practice scratch/practice --control ../research_control --test scratch/draw/cases.json --out scratch/unseen
python3 "$H/audit.py" --practice scratch/practice --results scratch/unseen --out scratch/paired.json
diff -u "$H/results/unseen.json" scratch/paired.json
```

The optional stress runs pass `--cap 100000` and `--cap 250000` with separate output directories. For ordinary use run `python3 solve.py meta --help`. The queue accepts the same JSON Lines records as research. Set `--mode full` and provide spare research allowance during acquisition. Use the same database with `--mode frozen` for local experiments without learning across jobs or `--mode static` to use the acquired priority alone. The worker reserves up to 80% of a solve for the new route and leaves the remainder for the previous research worker. A costly unsuccessful attempt can therefore cause a regression on other workloads.
