# PSolver 1.01-rc.2

This CPU candidate adds persistent recursive questions to the
[1.0 engine](RC.md). Python 3.12 and the standard library suffice.
Use `solve.py rc` for 1.01 and `solve.py rc10` for 1.0. The [hub](HUB.md)
now coordinates jobs, questions and study by default. Use `--mode full`
for the earlier RC2 behavior. Use a fresh database per comparison. Back up existing databases
before experimenting. The database contains statements and question subjects.

## Try a question

```sh
mkdir -p scratch
python3 solve.py rc --db scratch/q.db --ask harness/questions/decision.json --budget 10000
python3 solve.py rc --db scratch/q.db --ask harness/questions/recursive.json --budget 10000
python3 solve.py rc --db scratch/q.db --study --rounds 4 --budget 50000
python3 solve.py rc --db scratch/q.db --questions
python3 solve.py rc --db scratch/q.db --question KEY
```

Replace KEY with a key from the list. The first [example](../harness/questions/decision.json)
asks whether two sensors disagree. The worker builds a program using equality
and verifies it against each row. With `--mode no-elementary` it reads the
coordinates separately, taking two levels. The [second example](../harness/questions/recursive.json)
asks the same program to investigate smaller pieces of its own input. The
shared [3,4] branch runs once. The result is 16. With no external jobs,
study hides each sensor in turn and asks whether a correct program is
still possible. Both are necessary on these rows.

### Public question language

Subjects may be JSON records, lists, strings, integers, Booleans or null.
There is no requirement to supply a solver problem. Instead of subject, set
`subject_from` to `controller`, `generator`, `history` or a question key to
capture a snapshot. A question needs an operational definition of an answer.
There is no natural-language interpreter or external information source.

* **decision** takes 1–128 rows of the form
  `{"x":[0,1],"allow":["wait","go"]}`. A row gives up to 16 integer
  observations and acceptable integer or string replies. All rows have
  the same width. Any shared reply suffices. Otherwise the engine deletes
  rows while preserving conflict, producing a group with no common reply.
  For example, {A,B}, {B,C}, {A,C} agree in every pair but fail together.
  At least one observation must distinguish members of this group. The
  particular split chosen need not be unique or optimal. The engine tries
  coordinates and pairwise sums, differences, products, comparisons and
  equality. It partitions by thresholds and recursively asks about both
  subsets. Identical observations with incompatible replies prove impossibility
  for the given table. Every composed program runs against all its rows.
  The table alone gives no guarantee on new data.
* **compute** accepts elementary expressions such as
  `{"kind":"compute","subject":{"n":9},"expr":["div",["get","n"],2]}`.
  Exact fractions return as [numerator,denominator]. Arithmetic and logical
  operations use the [existing typed primitives](../engine/psolve/elementary.py).
  Use `["answer",KEY]` to depend on an existing scalar reply. A decisive
  Boolean operand skips the other branch. Failed computations block their
  dependants.
* **inspect** runs a bounded [list program](../engine/openlab/machine.py)
  with `$subject` and `$self`. Records become sorted lists of key/value pairs,
  Booleans become 0 or 1 and null becomes an empty list. Use explicit tags
  when type distinctions matter. A request can emit `["compute",expr]`,
  `["inspect",data,program]` or `["decision",data,[[x,allow],...]]`.
  The last returns a program or an empty list for impossibility. Programs can
  choose the next question using the previous reply. Public requests cannot
  install methods or issue grades.

## Watch the engine change

```sh
python3 harness/questions/demo.py | python3 solve.py rc --db scratch/live.db --stream --per-task 100000 --budget 1400000 --research-budget 500000
python3 solve.py rc --db scratch/live.db --status --history 2
python3 solve.py rc --db scratch/live.db --snapshot learned
python3 solve.py rc --db scratch/live.db --study --budget 100000 --rounds 6
python3 solve.py rc --db scratch/live.db --restore learned
```

This [exposed demonstration](../harness/questions/demo.py) produces two
changes in the question policy. For squares starting at −1 the first two
equal readings are misleading. A continuation refutes that proposed shift.
The engine learns to try position 1 first. Cubes starting at −2 lead to a
conditional policy choosing position 2 for the new structure. Each policy
wins a comparison on a distinct task, constructs a new method on a third
task and that method passes the independent checker on a fourth.
Inspect `inventory.questions.history` for costs, and follow the job's
`research.question` and `shape_verified_use` for the method lineage.

### How solving and research connect

The [worker](../questions_worker.py) keeps the 1.0 solver, one independent
submission and the inherited research fallback. After a job, a residual
with a constant divisor can trigger a cover question. Successful uses also
supply opportunities to improve the measurement policy. The generated
questions never receive reference answers.

The [experimenter](../engine/questions/scientist.py) asks which shift
preserves a polynomial remainder in a cell. One matching pair proposes a
shift. The difference P(t+k) − P(t) has degree at most degree(P) − 1.
Testing degree(P) consecutive positions suffices by finite differences,
or all overlapping positions if fewer. An observed difference supplies
an exact counterexample site to the next experiment. The compiled program
tries those positions first and searches for the shift afresh. Starting
with RC2, any apparent match has to pass the remaining difference checks
on the new interval before it can trigger a partition. An erroneous
proposal can still fail. The original partition kernel has to prove a complete
cover before a method enters the library, and checks it again on every job.
Failed external checks quarantine the method during live learning.

A separate reflection question measures alternative starting sites. Up to
24 recent examples give the admissible cheapest sites and structural inputs
(degree, zero origin, zero constant and linear coefficients). A decision
program becomes a nominee. Adoption requires a new task and residual outside
its training set. Both policies pay for a measurement simulation plus a
complete application on that same statement. The challenger must close the
cover and either beat a failure or achieve the same shift with less work.
These paired costs exclude queue orchestration. The full run receipts include
it. A promoted policy controls the first observation in later designs.
Methods from later generations get priority on their matching operation and
degree. A single win can overfit. Independent use and total cost are separate
tests.

### Persistence, controls and limits

The [graph](../engine/questions/graph.py) shares identical requests by content,
rejects cycles and rechecks edges on load. The scheduler considers age,
waiting parents and, in adaptive modes, earlier completions and releases
per unit of work. Every eighth choice uses insertion order. Study drains
pending work and, when idle, can invent one investigation per round. It
masks observations or shifts a learned method's interval up to four times.
Failed audits open new cover questions. Audits are internal tests only.

Completed children survive restarts. An unfinished atomic computation can
restart and pay again, so increase the allowance if a node keeps pausing.
There are 2,048 nodes per database, a 32,000-character public request limit,
bounded VM sizes, a shift cap of 128 and a 50,000-unit cover replay limit.
Full graphs preserve evidence and decline additional questions. Use a fresh
database for a new campaign. Metered work is a proxy. Parsing public inputs,
root registration, storage, validation, interpreter overhead and independent
grading are outside it. Snapshots include the graph. Rollbacks preserve the
journal. Use separate databases for different learning modes.

The supplied parts include the graph, research triggers, measurement language,
feature constructors, compiler, selection criterion, exact kernel and checker.
The engine constructs question instances, counterexamples, dependent programs,
partitions and the first-measurement policy. It cannot replace the entire
research procedure. The general question language is broader than the
automatic solver integration, which currently focuses on modular and floor
expressions. See the [comparison protocol](../harness/questions/PROTOCOL.md).

## Measured results

The [protocol](../harness/questions/PROTOCOL.md) and revised worker were
frozen at [5abd0e4](https://github.com/badbull643/psolve_/commit/5abd0e4c6f84d95c3cc12765518ee9db13b65c16)
before seed 1742103991467237418 was drawn. Each arm received the same
[fresh instances](../harness/questions/results/fresh-cases.json). There
were 12 learning jobs and 24 later jobs with all learning frozen. These
are locally designed, related structures with new parameters. Five of
the six groups exercise modular or floor expressions. This measures
transfer within that setting. It cannot establish general self-improvement.

| Worker | Learning solved /12 | Frozen solved /24 | Research work | Frozen work | Total work |
|---|---:|---:|---:|---:|---:|
| 1.0 | 1 | 12 | 198,000 | 355,155 | 774,033 |
| 1.0 with larger study cap | 6 | 19 | 617,790 | 163,465 | 909,180 |
| Memory | 1 | 12 | 0 | 355,155 | 576,033 |
| Fixed questions | 1 | 15 | 181,730 | 296,027 | 698,635 |
| Recursive | 7 | 24 | 11,755 | 45,560 | 170,927 |
| Adaptive queue | 7 | 24 | 11,755 | 45,560 | 170,927 |
| Full without composed features | 7 | 24 | 72,569 | 44,754 | 229,639 |
| Full 1.01 RC2 | 7 | 24 | 77,607 | 44,754 | 234,677 |

[All job outcomes and costs](../harness/questions/results/fresh.json)
include the initial misses. No wrong submissions were recorded. Total
work includes solving the learning jobs. The large-budget arm allowed
240,000 study units per learning job versus 18,000 elsewhere.

**Recursive questioning made the clearest difference.** The recursive
worker gained nine frozen solves over fixed questions. Queue adaptation
had no measurable effect here. The full worker saved 806 units (1.8%)
on later jobs versus recursive but cost 63,750 more overall (37.3%).
Composed elementary features saved a level in the sensor example, yet
cost 5,038 extra units for the same solver outcome in this draw.

The [policy and method trace](../harness/questions/results/lineage.json)
shows six prospective comparisons, four rejections and two promotions.
The first successful policy chose position 1 below degree 3 and position 2
otherwise. The next added position 3 at degree 4 and higher. The resulting
methods were used on 12 independently checked frozen jobs. This count
attributes a method to its generator. It does not mean that 12 jobs
required that policy, since the recursive control solved all of them too.
When minimising work on similar short runs, use `--mode recursive`.
Keep `full` for experiments on learning how to ask.

### Earlier misses and regression checks

The [first draw](../harness/questions/results/first.json) at 1c88f93
gave full 22/24 and recursive 24/24. Two apparently good measurements
failed when the interval origin moved. In RC2 the developer added the
remaining difference checks before committing to a partition. Replaying
[those exposed inputs](../harness/questions/results/first-cases.json)
gave [24/24](../harness/questions/results/replay.json) for both. This
replay is separate from the fresh draw.

The complete suite passed 243 tests, including 12 new ones. The 1.01
worker also passed [64/64 earlier jobs](../harness/questions/results/regression.json)
in frozen mode. Reproduce the regression from the repository root.

```sh
sh tests/run_all.sh
python3 - <<'PY'
import runpy, rc_worker, questions_worker
rc_worker.Session = questions_worker.Session
runpy.run_path('harness/rc/replay.py')
PY
```
