# PSolver

PSolver is a mathematical problem solver built on B objects. The [hub](docs/HUB.md)
coordinates specialists and the combined portfolio by default. The independent
checker grades answers. The original Stage 1 seed remains available for comparisons.

This repository starts fresh from the useful parts of [the old project](https://github.com/badbull643/Psolverproj). Everything here is traceable to its source (`docs/PROVENANCE.md`).

## Solve a problem

Run from the repository root with Python 3.12. This example lets the solver
[discover a method and retry the same problem](docs/GOALS.md) in memory.

```sh
python3 solve.py harness/questions/same-job.json --budget 20000 --reference 12406779
```

For learning across jobs, give the worker a database. The second command
uses the saved method on a new problem with learning frozen.

```sh
mkdir -p scratch
python3 solve.py rc --db scratch/hub.db --budget 20000 --reference 12406779 harness/questions/same-job.json
python3 solve.py rc --db scratch/hub.db --mode hub-frozen --budget 20000 --reference 43057616 harness/questions/later-job.json
python3 solve.py rc --db scratch/hub.db --workspace
```

For the previous single-job solver use `--no-hub`. For the previous RC2
worker use `rc --mode full`. See [the controls and comparison](docs/HUB.md#default-and-controls)
for the remaining options. The [research notes](docs/HUB_RESEARCH.md) cover
guarded clocks, minimum-price repairs, graph pruning and their experiments.

See [nested and unbounded claims](docs/CLAIMS.md) for proofs over all integers
that need no reference answer.

See [finite representations](docs/ABSTRACTION.md) for automatic subset
certificates, grouping larger alphabets, learning labels through OpenLab
and a comparison separating label reuse from route history.

## PSolver 1.01 release candidate

The [question worker](docs/QUESTIONS.md) can ask about arbitrary supplied
data, its own programs and previous questions. It shares subquestions,
learns where to look first and can investigate between jobs. In the
[RC2 comparison](docs/QUESTIONS.md#measured-results) full and recursive
each solved 24/24 later instances. Recursive used less total work.

```sh
mkdir -p scratch
python3 solve.py rc --db scratch/q.db --ask harness/questions/decision.json --budget 10000
python3 solve.py rc --db scratch/q.db --study --rounds 4 --budget 50000
python3 solve.py rc --db scratch/q.db --questions
```

## PSolver 1.0 release candidate

The [integrated CPU worker](docs/RC.md) investigates why a calculation
failed, builds executable partition strategies and tests changes to the
program that proposes them. It supports independent study and named snapshots.
The [paired results](docs/RC.md#measured-results) show when the change helped
and when a supplied preference matched it.

```sh
mkdir -p scratch
python3 harness/rc/demo.py | python3 solve.py rc10 --db scratch/rc.db --stream --per-task 100000 --budget 1500000 --research-budget 1000000
python3 solve.py rc10 --db scratch/rc.db --status --history 2
```

## Open-ended invention experiment

The opt-in `python3 solve.py open --help` worker can rewrite its research program and test successors. It extrapolates from experiments and can make wrong submissions. Keep an independent answer checker. See [the two prospective comparisons](docs/OPEN.md) for the program it invented, the failure that affected selection, and the difference between adding a solver and improving how it learns.

## Research program synthesis

The opt-in `python3 solve.py meta --help` worker constructs structural questions, runs counterfactual experiments and synthesises programs that propose other programs. Read the [family transfer results and replay guide](docs/META.md) for the boundary between supplied mathematics and acquired procedures. The existing `research` worker remains the independent control.

## Autonomous discovery experiment

Run `python3 solve.py research --help` for the opt-in worker. It queues unresolved statements, synthesises B programs from measurements on small examples and checks the resulting methods on later jobs. The [experiment report and replay guide](docs/AUTONOMOUS.md) separates the supplied mathematics from the programs constructed by the worker. The [RC1 command](docs/FULL.md) remains the control.

## Full engine release candidate

The [full worker](docs/FULL.md) continues unresolved V2 jobs inside the same budget and checker. It derives finite bounds, solves nested search obligations, counts constrained sequences using running summaries and learns named B programs that can help construct later programs. It runs on CPU with Python 3.12 and the standard library. The original V2 command remains available as a control.

```sh
mkdir -p scratch
python3 harness/release/demo.py | python3 solve.py full --db scratch/rc1.db --stream --budget 16000000 --horizon 64 --research-budget 2000000 > scratch/rc1.jsonl
python3 solve.py full --db scratch/rc1.db --status --history 2
```

Use a new database to see the learning sequence from the beginning. Read the [paired comparison](docs/FULL.md#paired-results) for the contribution of supplied mathematics, learned methods and the direct arithmetic control.

## PSolver V2

The [V2 worker](docs/V2.md) turns checked numerical subtasks into named B operations. It learns which inputs vary, tests the proposed operation on a fresh task and can use earlier names inside later definitions. The existing solver and recursive controller stay in the same worker.

```sh
mkdir -p scratch
python3 harness/v2/demo.py | python3 solve.py v2 --db scratch/demo-v2.db --stream --horizon 64 --budget 12000000 --research-budget 2000000
python3 solve.py v2 --db scratch/demo-v2.db --status | python3 harness/v2/catalog.py
```

## PSolver V1

Use the persistent CPU engine to solve a queue, reuse checked methods and investigate changes to the learner. The same database carries knowledge between runs. Python 3.12 and the standard library are sufficient.

```sh
python3 harness/v1/demo.py | python3 solve.py v1 --db scratch/demo.db --stream --budget 5000000
python3 solve.py v1 --db scratch/demo.db --status --history 4
```

The [V1 guide](docs/V1.md) covers mission files, streaming, budgets, rollback and the end-to-end comparison. Use `--mode memory` for checked reuse without research. The original one-problem interface remains available.

V1 can also [rewrite its own proposal generator](docs/RECURSIVE.md) with `--mode recursive`. The CPU demo shows an adopted generator creating its own replacement. Compare it with `--mode fixed-search` to measure the cost of changing the search procedure.

Use [selective search](docs/RECURSIVE.md#choosing-how-much-to-investigate) to let V1 estimate the cost and benefit of investigating a checked pair. It can skip, try a few rule edits, search more broadly or let the generator propose its own replacement.

With [revisit mode](docs/RECURSIVE.md#reconsidering-a-skipped-search), V1 can give an earlier failure another chance on a fresh pair. The schedule adapts to the estimated return on earlier retries.

The [editable research controller](docs/CONTROLLER.md) lets that same generator rewrite the B expressions that rank investigations and decide when to retry. Use `--mode controller` to learn these expressions and `--mode controller-fixed` to hold them at their starting values.

[Delayed feedback](docs/VALUE.md) lets the controller measure what it missed by skipping a search. Use `--mode value` to learn from isolated comparisons and `--mode value-use` to reuse that evidence without running more comparisons.

The [sustained study](docs/SUSTAIN.md) follows cumulative costs over 512 jobs. Use `--mode sustain` to let V1 pace its own comparisons and the offline chart to inspect when each worker pulls ahead.

## Start here for research

**Give PSolver useful starting knowledge and test whether it can go beyond it.** We want the engine to inspect, extend and eventually replace the methods it inherits, including its own improvement procedures. The original minimal-foundation experiment remains a separate control.

Read the [research direction](docs/RESEARCH.md), [audit of supplied and acquired mathematics](docs/FRAMEWORK_AUDIT.md) and [reproducible comparisons](harness/framework/README.md). The [baseline](docs/BASELINE.md) preserves the original Stage 1 criteria.

## Choosing what to improve

The [target selection experiment](harness/targets/README.md) lets PSolver compare the cost of fitting equations and checking failed candidates across four mathematical methods. It chooses where to investigate and whether to retain a change. The comparison includes all possible choices of two targets and charges for the search.

## Changing how PSolver learns

The [cross-method experiment](harness/feedback/README.md) lets PSolver edit how many counterexamples it collects before retrying a fit. It learns on sums and inverse problems, then uses the frozen edit on sequence and symmetry problems. The gains on familiar methods did not carry over reliably. Ordinary solving retains the original rule.

## Learning when to challenge a rule

The [probing experiment](docs/PROBING.md) lets PSolver choose whether to test a newly learned rule, which edits to try and how many checks to run. A saved controller can train a new observation on another problem. The [paired comparison](harness/probing/README.md) includes the original fixed policy, separate adoption checks and the cost of training.

The [storage experiment](harness/efficiency/README.md) checks whether repairing safe but wasteful rules pays for itself in both counters. The [research decision](docs/PROBING.md#decision-on-excess-storage) explains why the supplied methods remain in use.

## Learning what to observe

The [observation experiment](docs/OBSERVATIONS.md) asks whether PSolver can identify missing information and construct a feature from raw constraints. It can save the resulting program and recheck it in both the finite fold and the quotient counter. The [protocol](harness/observations/README.md) includes an experiment on repairing rules that fail on new read patterns.

```sh
python3 harness/observations/trial.py --out scratch/observations
python3 harness/observations/trial.py --out scratch/observations --verify
python3 solve.py harness/invention/missions/16.json --budget 1000000 --discover --observation scratch/observations/observation.json --max-submissions 0
```

## Counting with equality constraints

With `--discover`, PSolver can [construct a counting representation](docs/REPRESENTATIONS.md) by grouping positions that must agree. It checks which combinations of groups are needed and builds an expression for the original count. The [comparison](harness/representations/PROTOCOL.md) tests this against fixed averaging and a search restricted to the original comparisons.

```sh
python3 solve.py harness/invention/missions/16.json --budget 1000000 --discover --max-submissions 0
python3 harness/representations/run_trial_partitions.py --out scratch/partitions
python3 harness/representations/run_trial_partitions.py --out scratch/partitions --verify
```

## Reusable set operations

The optional [discovery experiment](docs/DISCOVERY.md) compiles quantified relations into programs that operate on whole sets of assignments. It can carry a checked Boolean program from a permutation problem into a later search on integer pairs. The [paired protocol](harness/discovery/PROTOCOL.md) includes direct execution to measure the contribution of synthesis separately from the supplied counting algorithms.

```sh
python3 solve.py harness/invention/missions/05.json --budget 1000000 --discover
python3 harness/discovery/campaign.py --out scratch/campaign
python3 harness/discovery/verify.py scratch/campaign
python3 harness/discovery/return_trial.py --out scratch/return
```

The default solver, `--invent` and original foundation comparisons remain available. Use `--memory FILE` to enable discovery with persistent set operations and counting expressions. A single writer updates that file automatically after a successful construction. Unknown answers can still be undecided at the external checker.

## Failure-driven operation synthesis

[The twelve-problem replay](harness/invention/README.md) records nine correct answers, three abstentions and no wrong answers on previously seen development tasks. Use `--invent` to enable the experimental route. The hub can also coordinate this route. A saved report can guide a later search with `--operations`.

```sh
python3 solve.py harness/invention/missions/12.json --budget 1000000 --invent --reference 2459156240366372096089 --out first.json
python3 solve.py harness/invention/results/quadratic.json --budget 1000000 --operations first.json --reference 18624279815405
python3 harness/invention/audit.py
```

## Integrated engine

The [integrated experiment](docs/INTEGRATED.md) brings the older research into the single entry point. The combined state tries learned procedures first and keeps supplied fallbacks available. It uses additional mathematical machinery, so its results are reported separately from the original Stage 1 claim. Python 3.12 and the standard library suffice for solver-only runs.

```sh
python3 solve.py harness/step1/enc_v188/A01.json --budget 1000000 --reference 313679521
python3 harness/integrated/run.py --out my-run --rounds 4
python3 harness/integrated/verify.py
```

The first command grades a known example. Omit `--reference` for an unknown answer. Without a feasible independent check the boundary can return `undecided`. `solve.py` and `solve.run()` use the [combined state](harness/integrated/results/combined.json) with hub coordination by default. Use `--no-hub` for that state alone, `--legacy` for the original seed, `--integrated` for the supplied policy alone, or `--state FILE` to load a saved state. Research campaigns still select their starting states explicitly.

On five new draws the combined and supplied policies each solved 224/225 with no wrong answers. The learned agenda transferred to permutations. Freezing the controller gave the same results. The [report and replay commands](docs/INTEGRATED.md) explain what was supplied, what was learned and what remains open.

## Layout

| Path | Contents |
|---|---|
| `engine/` | The engine: CP70 (the most complete B-based engine in the old archive) merged with CP84's discovery modules. standard library only |
| `boundary/` | Fixed parts the engine can't change: experiment service, checker, no-oracle rule, meter, hash-chained log. Runs in its own process |
| `tasks/` | Stage 1 task generator (frozen) and its protocol |
| `harness/step1/` | The step 1 comparison of old engines (problems, reference answers, encodings, runners, raw results) |
| `tests/` | Regression gate |
| `docs/` | Start with `RESEARCH.md` and `FRAMEWORK_AUDIT.md`, then `BASELINE.md`, `ENGINES.md`, `TESTING.md`, `STEP1_RESULTS.md`, `AUDIT.md`, `PROVENANCE.md` |

## Run

Python 3.12 or later.

```sh
./tests/run_all.sh                                          # regression gate (about 55 s)
python3 solve.py harness/entry/E1.json --budget 300000      # solve one problem (strict arm by default)
python3 harness/entry/run_entry.py                          # sanity problems + the 16 step 1 problems
```

`solve.py` is the single entry point. It starts the problem's boundary process, hands the engine a handle to it (`engine/entry.py`), and prints a report: the task's root, every route tried with its cost and evidence, the answer, the checker's verdict and the boundary log digest.

## Earlier Stage 1 work

- **Done:**
  - The engine is assembled and passes the gate. CP84's learner gets 9/12 on fresh sequences, where CP103 got 4/12.
  - The boundary is built (`boundary/README.md`).
  - Whole problems go in through one entry point. Starting point (`harness/entry/runs/entry_v1.json`):
    - 2 of 3 existential sanity problems solved, checked and with replayed proofs. The third is a false claim, left unsolved rather than answered.
    - The 16 step 1 problems all enter as B tasks and come back "unsolved: no route accepts term/count" (or total, minimum, maximum). That's expected: the only route so far is CP70's, for "there exists" claims.
  - The stage 1 task generator is frozen (`tasks/PROTOCOL.md`). **Generation 0** (`harness/stage1/runs/gen0_6346ccfecdfb2345.json`): 0/40 training and 0/5 held-out. Every task reached the engine and came back "no route accepts" count, minimum or total. This is the baseline later generations are measured against.
  - **Small-cases route** (`engine/small_cases.py`). It varies a constant downward through the experiment service, describes the sequence with CP84's learner, checks the description against 2 held-back points and extrapolates. Baselines on fresh batches (`harness/stage1/runs/`):

    | Label | Training solved | Wrong | Held-out |
    |---|---:|---:|---:|
    | `seed-small-cases` | 7/40 | **4** | 0/5 |
    | `seed-small-cases-v2` (V114's ≥4 non-zero terms rule recovered) | 6/40 | 0 | 0/5 |

    Remaining misses: the description search runs out of budget (subsets, smallest), small cases get too costly (permutations, smallest), and arithmetic small cases are all zero. These are the obvious targets for the engine's own improvement.
  - **Two arms.** The experiment service only gave the engine a supplied evaluator to extrapolate from, so it's now a labelled control. The stage 1 headline is the **strict arm**: no experiment service, with small cases computed by the engine's own metered B programs (`engine/own_cases.py`). Every answer is labelled `proved` or `conjecture`. First paired measurement (`seed-two-arms`, salt `53f0609917bc0149`, the same 45 tasks in both arms):

    | Arm | Training solved | Wrong | Held-out |
    |---|---:|---:|---:|
    | **strict** (headline) | **4/40** | 0 | 0/5 |
    | experiments (control) | 6/40 | 0 | 0/5 |

    The gap is all in `strings`: 2 tasks where the engine's own counting couldn't afford enough small cases. This is the stage 1 starting line.
  - **Engine state, B9 part 1** (`engine/state.py`). Every choice the engine makes is now a versioned B expression with a digest and a parent chain: route order, the small-cases policy, the counter's evaluation order. Every run records which state it used. Reproducing the paired baseline with its recorded salt gave identical results on all 90 task runs.
  - **Self-modification, B9 part 2** (`engine/improve.py`, `harness/stage1/improve_generation.py`). Between generations, the engine samples 12 single edits to its state, replays its own records of the previous generation's training problems under each (seeing only pass/fail), and adopts an edit only if it solves strictly more with no more wrong answers. First series, `b9s1` (strict arm, 40 training tasks per generation):

    | Step | Result |
    |---|---|
    | Generation 0 (seed state) | 6/40 |
    | Round 1 | nothing adopted. Best edit: same 6 solved, 3.6% less work. 8 of 12 edits changed nothing; 2 made it worse |
    | Generation 1 (state unchanged) | 4/40 |
    | Round 2 | nothing adopted. Best edit: same 4 solved, 5.6% less work. 5 of 12 made it worse |

    The loop works end to end. But single-number edits can't reach the real bottlenecks: the learner's description search needs more budget than it gets, and the engine's own counting is too slow for strings. With the same state, two fresh measurements differ by 2 solves.
  - **Knowledge and work savings.** The engine state can now carry knowledge: the learner's library of programs, plus how well each strategy has worked. The engine learns it from its own small-case sequences and tests it out of sample (learn on one training batch, score on the other). Adoption now follows BASELINE A6: more solved, *or the same solved with less work*, never more wrong answers. Series `b9s2`, strict arm:

    | Generation | State | Solved | Work on 40 tasks | Adopted for the next generation |
    |---|---|---:|---:|---|
    | 0 | seed | 6/40 | 18.3M | knowledge (out of sample: same solved, 0.8% less work) |
    | 1 | + knowledge | 5/40 | 19.4M | `sc_eligible` 3 → 2 (same solved, 11.7% less work) |
    | 2 | + eligible ≥ 2 | 7/40 | 15.6M | — |

    The engine made two changes to itself, and the edit that would have produced wrong answers was rejected. Work fell about 15% by generation 2. Solves are still within the noise (±2), so this isn't a stage 1 pass.
  - **Program edits.** The counter can now *grow* objects part by part, abandoning a branch once the condition is definitely false on the partial object. It uses three-valued checking recovered from V112, and gives identical answers. The engine chooses it through the state switch `oc_enumeration`. The proposer now tries edits it hasn't tried in the series first. Series `b9s3` started from the engine's own `b9s2` state, strict arm:

    | Generation | Solved | Wrong | Work | Adopted for the next generation |
    |---|---:|---:|---:|---|
    | 0 | 4/40 | 0 | 16.7M | small-case share 1/4 → 1/8 (same solved, 27.5% less work). Knowledge rejected: 3 wrong out of sample |
    | 1 | 6/40 | 0 | 12.5M | each small case may use all of the remaining small-case budget (7 vs 6 solved on replay). `grow` tried: same solved, 0.6% less work |
    | 2 | 5/40 | **1** | 14.4M | — |

    The generation 2 wrong answer was Σ (x mod 47) up to 32,351. Its small cases (N ≤ 12) are just triangular numbers, which never reach the period 47. Both arms gave the same wrong answer. It's the all-zero failure in a more general form.
  - **Coverage guard** (`sc_coverage`, `sc_covers`). A sequence is extrapolated only if its small cases reach past the problem's other constants. On the exposed batch with the wrong answer, it removed the wrong answer, kept all 5 correct solves and cut work by 18%. Series `b9s4`, strict arm:

    | Generation | Solved | Wrong | Work | Adopted for the next generation |
    |---|---:|---:|---:|---|
    | 0 | 6/40 | 0 | 11.7M | hold back 1 point instead of 2 (7 vs 6 solved on replay). Knowledge rejected: 3 wrong |
    | 1 | **8/40** | 0 | 11.6M | evaluate the right side of `and` first (same solved, 2.7% less work). `grow` tried: lost a solve, rejected |
    | 2 | **8/40** | 0 | 11.9M | — |

    No wrong answers in any generation, and the first arithmetic solve. 8/40 is the best so far. The two generation-0 batches split 4 + 2 and the later ones 3 + 5 and 4 + 4, so the rise from 6 to 8 is still within the noise. The engine's own changes in this series traded a weaker hold-out check (1 point) for more solves, with the guard keeping answers right.
- **Original B9 plan before the integrated experiment**
  1. Part 3: make the proposing and adopting rules part of the state, so the engine can rewrite them too.
  2. Longer series (3–5 generations) on your machine, then the ablation: rerun the final state's tasks with the seed state.
