# PSolver full engine RC1

Run `python3 solve.py full --help` from the checkout root. The full engine is opt-in. The one-problem, V1 and V2 commands retain their previous behaviour. Python 3.12 and the standard library suffice. The [quick start](../README.md#full-engine-release-candidate) runs 14 graded problems with one persistent database.

## Running an investigation

Use the [V1 mission and queue format](V1.md). Each line carries a mission and optionally an ID and reference. References go to the independent boundary. For an unknown answer the checker can return `undecided`. Only a clean pass may teach a new definition. To inspect the local obligations and calls, use a fresh database and request detailed receipts.

```sh
mkdir -p scratch
python3 harness/release/demo.py > scratch/demo.jsonl
python3 solve.py full --db scratch/experiment.db --queue scratch/demo.jsonl \
  --budget 16000000 --research-budget 2000000 --horizon 64 --details > scratch/receipts.jsonl
python3 solve.py full --db scratch/experiment.db --status --history 4
```

Each status includes the V2 vocabulary and the new `inventory.obligations`. The latter holds candidate and promoted programs, constraint schedules and deferred failures. The journal records `research.obligations.events` and work. The last route in a detailed receipt shows a bounded sample of calls, verification matches and work by operation. The session transaction covers both kinds of knowledge. A restart reuses the database. `--rollback` restores one previous state and preserves the work ledger. Use separate databases for controlled comparisons.

| Full worker mode | Behaviour with a fresh database |
|---|---|
| `full` | V2 full plus support discovery, checked reuse, composition and schedule learning. |
| `fixed` | V2 full plus the same new mathematical routes. Solve cut requests with exponential bracketing and binary search. No new cut learning. |
| `direct` | V2 full plus the same mathematical routes with a supplied arithmetic cut formula. The most effective option tested for tight affine workloads. |
| `flat` | Allow one-step cut programs on raw fields. Exclude learned calls from the cut learner's proposal language. The V2 vocabulary still runs normally. |
| `memory` | V1 memory with checked recipes and the new routes. Skip controller and vocabulary research. |
| `frozen` | Read existing V2 and support state without changing knowledge. On an empty database this measures the supplied engine. |

## How a failure becomes a new subtask

The [full session](../full.py) first runs the unchanged V2 portfolio, invention engine, proof mechanisms, small cases and vocabulary. If V2 produced no candidate and no route reported an error, the worker can spend the **remaining** solve budget in [obligations.py](../engine/obligations.py). There is no new checker allowance or restart with a larger cap. The extension only receives a statement, work allowance, mode, task identity and local books. The worker submits the final answer against the original statement. Laboratory search cannot alter the grading process.

### Mathematics supplied to the engine

- **Finite support.** The archive's [V114 narrowing](https://github.com/badbull643/Psolverproj/blob/31ec44742191dd2f849f8eac611193df8e04c201/versions/V114/psolve/narrow.py) and [V194 obligations](https://github.com/badbull643/Psolverproj/blob/31ec44742191dd2f849f8eac611193df8e04c201/v194_development/psolve/obligation_engine.py) motivate a new exact-integer implementation on B objects. It extracts affine necessary conditions, projects them onto each coordinate and asks for checked endpoints. For a disjunction, all feasible arms must be bounded. The evaluator checks the original predicate over one enclosing box, so overlaps count once. An unresolved arm blocks that restriction. The worker does not import the hidden V114 evaluator.
- **Counting.** For a conjunction made entirely of translated affine inequalities, partial tuples with the same row sums have the same possible completions. The engine merges their multiplicities and solves the last axis by intersecting checked intervals. Opaque conjuncts disable this shortcut. [Prefix projection](../engine/prefix_fold.py) similarly merges sequence histories with identical running counts or totals. Each update can read only the current symbol, its index and constants. The grammar rejects inconsistent prefix lengths within a single test and unsupported reads.
- **Nested search.** A positive power on nonnegative integers is strictly increasing. The solver can bracket and invert that equality and re-evaluate the complete guard on the only possible candidate. For an integer polynomial P and a positive divisor x+b, divisibility implies x+b divides P(−b). A nonzero value at −b gives a finite upper bound. A zero value supplies no bound. The parent fold interpreter retains its normal minimum or maximum semantics.
- **Inherited capabilities.** The [CP70/CP84 foundation](PROVENANCE.md), existing generators, V2 definitions and controller still run. A promoted unary V2 operation can run in a new inversion request if its expansion exactly reconstructs the local expression. A regression test learns a square in inverse fitting and reuses it inside a nested existential search. The archive contributed designs and existing source via V2. No wholesale import of checkpoint runtimes or offline model training is required.

### What the worker constructed

A B `task/cut` contains three integers. It requests the largest y satisfying `scale*y + rest <= limit`, with positive scale. The new [learner](../engine/bound_methods.py) observes locally checked endpoints on externally accepted tasks. It searches selections of fields and arithmetic operations. After two distinct source tasks it can nominate a definition. A successful match on another distinct task promotes it. Each invocation checks the inequality at y and its failure at y+1. Bad guesses fall back to search. A clean alternative can cause withdrawal and refitting.

The demo first acquires `limit - rest`. A later search can take that named program as an operand, divide its output by the scale and round down. The resulting program runs on new three-coordinate counts after restart. Its output is checked on every application. Each job compiles the selected definition once in its own B arena. A count of composed uses records scope-level events per job, not every individual scalar invocation.

The engine also records the order of constraint and axis requests that actually narrowed a domain. It can replay that schedule on a new problem with the same signed incidence structure. Every step uses the new coefficients. Unsolved affine cases can leave a deferred request with open axes to prioritise. These supply no training answers. The search continues to consider all other steps. The experiment does not isolate the benefit of this scheduling heuristic.

The coordinate representation, verifier, arithmetic grammar, training thresholds, controller and research limits remain supplied or inherited. The cut learner can enlarge its operand library. It cannot invent arbitrary new proof rules, rewrite this entire interpreter or solve arbitrary mathematics. A checked computed answer and a replayable formal proof remain different evidence.

## Paired results

The [first engine freeze](https://github.com/badbull643/psolve_/commit/90c3e5cf7288a65b3c7f612a03f50cbf89fa559f) solved [268 of 272](../harness/release/results/first.json). Four unresolved cases required disjunctive support. After inspecting them I added branch coverage and compilation of named methods once per job. The [revised engine](https://github.com/badbull643/psolve_/commit/bb2357841c2d7385686118512d325d784f7054e2) was run on the same inputs. This is an exposed development comparison. The new suites deliberately exercise the added capabilities. They do not estimate success rates on general mathematics.

The [paired ledger](../harness/release/results/paired.json) uses seed 2106460521 and separate databases per arm and queue. The control was a pristine checkout of [V2](https://github.com/badbull643/psolve_/tree/b8cf99ed4abc4fb41d94ef593fc8643d4d49e7c3). All 201 tests passed under Python 3.12.16. A second run using this branch’s V2 command reproduced the 40 detailed JSON files and the summary byte for byte. Every job had the same one-million-unit solve ceiling, one submission, horizon 64 and external reference. A block shares one million units per job including research, which has a separate ceiling of one eighth of that total. Restart every 8 jobs on support and transfer, every 32 elsewhere. The journal and counters survive restarts. [Observed seconds](../harness/release/results/paired-seconds.json) include CLI startup, storage, grading and status reads. Workers ran concurrently, so timing comparisons are noisy.

| Queue | Jobs | V2 full solved | RC1 full solved | V2 paid | RC1 paid |
|---|---:|---:|---:|---:|---:|
| Step 1 and invention replay | 28 | 24 | 28 | 8,240,102 | 8,276,537 |
| Support and sequence diagnostics | 28 | 0 | 28 | 3,332,503 | 3,446,605 |
| Cut practice and transfer | 24 | 0 | 24 | 84,209 | 282,764 |
| V2 mixed | 64 | 64 | 64 | 3,060,667 | 3,060,667 |
| V2 reversal | 128 | 128 | 128 | 3,620,265 | 3,620,265 |
| **Total** | **272** | **216** | **272** | **18,337,746** | **18,686,838** |

No wrong answers, rejected jobs or paired losses. The 56 additional answers cost about 1.9% extra metered work in total. The four historical gains were A03 (prefix projection), A09 (tuple restriction), A11 (polynomial divisibility) and A15 (nested inverse). A07 remains a reference-checked conjecture. All 192 mixed and reversal receipts matched V2. On a separate [512-job changing stream](../harness/release/results/shift.json) both solved all 512, paid 16,036,017 and had identical per-job receipts and final state digests. The status objects differ only by RC1's empty obligations inventory. The new routes never ran on that stream.

### What learning contributed

All six RC1 modes reached 272/272 at the standard ceiling. The supplied mathematical routes explain the coverage gain. RC1 memory was cheapest over the combined suite at 17,485,938 units. It skips controller research and does not study new definitions.

| Cut strategy | Work on all 24 transfer jobs | Solved after practice at 25,000 units, repeat | Solved after practice at 25,000 units, fresh |
|---|---:|---:|---:|
| Fixed bracket search | 532,419 | 4/16 | 4/16 |
| Flat learner | 544,096 | 4/16 | 4/16 |
| Full learner | 282,764 | 13/16 | 12/16 |
| Supplied direct formula | 253,015 | 16/16 | 16/16 |

The learner spent 25,225 units on eight practice jobs and 257,539 on sixteen transfer jobs at the standard budget. It recorded 15 later uses of composed operations across the 24 jobs. Total work was 46.9% below fixed search. The direct arithmetic implementation still won. For work primarily on these affine counts, use `--mode direct` when solving takes priority.

The tighter budget is exploratory. I chose it after seeing the standard run. Before caching the compiled B expression the learner solved [5/16](../harness/release/results/tight.json) after practice. With compilation, the [repeat](../harness/release/results/tight-repeat.json) and [fresh draw](../harness/release/results/tight-new.json) gained nine and eight solves over flat search, with no losses to flat. Both use the same generator and eight practice tasks. V2 solved none of the 24 in either draw. This shows a learned composition helping under a specific cost model. It leaves open whether an acquired operation can beat strong supplied mathematics on an independently chosen family.

## Reproduce

Use new output directories. The V2 command in this branch can run the control. To use a separate checkout, append `--control-root /path/to/pristine/checkout` to the comparison commands. All trials keep detailed receipts locally under the chosen output directory.

```sh
sh tests/run_all.sh
python3 harness/release/evaluate.py --out scratch/paired --workers 5 --verify harness/release/results/paired.json
python3 harness/release/endurance.py --seed 2106460521 --out scratch/long
python3 harness/release/limits.py --seed 3851967188 --out scratch/tight-repeat
python3 harness/release/limits.py --seed 3837055878 --out scratch/tight-new
```

Omit `--verify` and the file following it for a new main draw. The summary compares deterministic ledgers, state digests and task changes. The earlier first and tight results belong to the earlier engine and remain for comparison. The timing file is excluded from deterministic checks.

The next useful challenge is a separately authored set of unseen problem structures with the direct solver included. Count gains, regressions, unverified attempts and acquisition costs. Separate the utility of learned schedules from that of named definitions. Keep the boundary fixed and retain V2 as a control.
