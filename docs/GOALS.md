# Discovery during a solve

The default hub can ask the question graph for help while it still has
time to retry a mission. It uses the existing RC session and independent
grader. For a single job, the same discovery runs in memory. The
[controls](HUB.md#default-and-controls) reproduce the earlier defaults.

## Try a discovery and a frozen replay

Run from the repository root with Python 3.12 and a fresh database.

```sh
mkdir -p scratch
python3 solve.py rc --db scratch/goals.db --budget 38000 \
  --per-task 20000 --research-budget 18000 --reference 12406779 harness/questions/same-job.json
python3 solve.py rc --db scratch/goals.db --mode hub-frozen \
  --budget 20000 --reference 43057616 harness/questions/later-job.json
python3 solve.py rc --db scratch/goals.db --workspace
```

The first job should report a failed stride, a cover question, a replay
and a passing grade in `hub.goals`. The checker alone receives the reference.
The run spent 702 solve units and 1,294 research units, 1,996 in total.
The replay used 512 of the 702 solve units. Event costs can be nested.
Use `paid` for the total. The second job uses the saved method on different
parameters and costs 981 solve units with zero research. The revision
stays at 1. Inspect `methods` and `recent_goals` to connect the method ID
to its source. Recent goals come from the last 32 events. Restoring a
snapshot changes the active catalogue while preserving the audit log.

The CLI automatically shares the budget with research. The example uses
an explicit `--per-task` below `--budget` to reserve solve credit first. The Python session takes separate ceilings.
Discovery uses part of the existing research allowance and reduces the
amount available for later review. It cannot borrow solve credit for a
second submission.

## Which engines cooperate

- **Shape and Questions** use a concrete modulo or floor obstruction to
  request an integer cover. The scheduler works on that question and its
  dependencies. A constructed policy goes back through the Shape kernel on
  the original task. A later call can continue unfinished work. For graph
  questions the worker can checkpoint completed layers with up to 4,096 rows.
- **Meta and the representation specialist** build local tables from
  ordinary count, minimum and maximum tasks over binary tuples or sequences.
  Count factors of width at most five are tested for affine parity equations
  on every row, including excluded assignments. Nonlinear factors can trigger
  up to 48 splits. The count combines disconnected components and free bits.
  The store holds up to 64 verified local programs keyed by arity and ordered
  truth table. Each use checks equivalence again.
- **Extrema and Questions** turn unary scores and guards on at most two
  variables into weighted independent-set questions. Conflicting orientations
  split into both possible assignments with a 31-node search limit.
  A separate include/exclude calculation checks optimality, then the original
  factors check feasibility and score. On unsupported inputs or exhaustion
  the remaining routes can still run within their allowances.
- **The shared method index** exposes the owning checker and contract for
  Shape, Inquiry, Projection, relations, numeric definitions, Meta orders and
  bounds. A lookup checks that the program is active and compatible. Owners
  keep their own search routines. Methods are proposals for replay.

The exchange stages graph and Shape changes separately. A failed check,
route error or undecided grade discards staged changes. An integer cover can be graded
without a reference through a [boundary certificate](../boundary/README.md#certificates). Safe incomplete
work can persist. Local relation programs are published only on an accepted
representation result. Frozen jobs may compute temporary proposals and log
events while leaving the learned state unchanged.

## Reproduce the transfer run

Choose an unused output directory. The source fingerprint is the SHA-256 of
the concatenated `sha256sum` lines for the patch's tracked Python files
outside tests, in Git path order. The runner records the supplied label.
The archived receipts retain their earlier label. Recalculate the label
when changing the sources.

```sh
python3 harness/questions/compare.py --transfer --seed 8971699250282578075 \
  --freeze e932ee35e2052be4691cc8372036e118085ac468d397434504066122b2e09904 --out scratch/transfer
python3 -m unittest tests.test_goals
```

The [protocol](../harness/questions/TRANSFER.md) restarts the session after
each job. The later set includes mixed orientations and nonlinear count
constraints absent from training. Each solve has 20,000 units. Learning can
spend up to 18,000 additional research units per training job. The cold hub
runs frozen throughout. All four arms freeze for the final 24 jobs.

| Worker | Training solved | Later solved | Training work incl. research | Later work | Total work |
| --- | ---: | ---: | ---: | ---: | ---: |
| Memory | 4/8 | 16/24 | 97,933 | 259,125 | 357,058 |
| Cold hub | 4/8 | 16/24 | 87,551 | 215,325 | 302,876 |
| Recursive | 6/8 | 24/24 | 136,348 | 113,539 | 249,887 |
| Learning hub | 8/8 | 24/24 | 17,474 | 71,951 | 89,425 |

The [receipts](../harness/questions/results/transfer.json) show no incorrect
answers. The learning hub used 3,580 research units during training and
64.2% less total metered work than recursive search. Both solved every
later job. The difference in solves arose during training.

This is a small comparison on structured inputs using supplied generators
and checker families. It measures charged operations and excludes process
startup, interpreter overhead and independent grading. It cannot separate
the effects of learning, route selection and new representations. A test of
fixed search, ranking, construction and shuffled controls on independently
selected families with full cost accounting remains open. See the
[RC2 replay](HUB.md#replay-the-existing-benchmark) for the earlier draw.
