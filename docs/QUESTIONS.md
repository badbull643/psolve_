# PSolver 1.01-rc.2

This CPU candidate adds persistent recursive questions to the
[1.0 engine](RC.md). Python 3.12 and the standard library suffice.
Use `solve.py rc` for 1.01 and `solve.py rc10` for 1.0. The ordinary solver
is unchanged. Use a fresh database per comparison. Back up existing databases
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
