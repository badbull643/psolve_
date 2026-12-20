# PSolver 1.0.0-rc.1

A CPU research candidate for Python 3.12 with no third-party dependencies.
Use a fresh database. On the 1.01 branch use rc10 for this worker. The default solver is preserved.

```sh
mkdir -p scratch
python3 harness/rc/demo.py | python3 solve.py rc10 --db scratch/rc.db --stream --per-task 100000 --budget 1500000 --research-budget 1000000
python3 solve.py rc10 --db scratch/rc.db --status --history 2
python3 solve.py rc10 --db scratch/rc.db --snapshot first
python3 solve.py rc10 --db scratch/rc.db --study --budget 250000
python3 solve.py rc10 --db scratch/rc.db --restore first
python3 solve.py rc10 --db scratch/rc.db --rollback
```

Follow the [V1 formats](V1.md) for missions, queues and streams. Training
spends spare budget after the solve reservation. Use --details to inspect
the original question, proposed cuts, rejected strategies and cost ledger.
Supply a reference when independent evaluation is too expensive. An undecided
submission earns no checked use. Keep databases private since pending work
can include user statements. Snapshots are named and immutable. Restore
replaces live knowledge and preserves one undo slot and the work journal.
Use separate databases for comparisons. The ledger counts metered operations,
including rejected trials. Startup, database I/O, Python overhead and grading
are outside this proxy.

## What runs

The [worker](../rc_worker.py) offers a third of the solve allowance to the
[new kernel](../engine/shape/kernel.py). The rest and all unused work pass to
the inherited [meta](META.md), [inquiry](AUTONOMOUS.md), [full](FULL.md),
[V2](V2.md) and [V1](V1.md) stack when it declines. Successful covers submit
once to the original independent checker. A failed check disables the named
method during learning. The independent checker and problem semantics stay fixed.

For a finite integer total, count, extremum or quantifier, write each cell as
i = start + step × t. The kernel constructs integer polynomials in t, proving
uniform predicate values by bounding each term over the full cell. It handles
integer arithmetic, comparisons, conditional expressions, positive divisors,
absolute values and bounded powers. Remainders and floor division simplify
when varying coefficients are divisible by a constant denominator, or when a
whole interval has a single quotient. [Inner counts](../engine/shape/projection.py) with conjunctions of affine
integer inequalities are projected onto the outer cell. The kernel rounds
integer endpoints in the direction required by the original inequalities
and checks empty intersections. Mixed signs may require more cuts.
An extremum is taken at an endpoint only when coefficient signs justify it.
Sums use exact forward differences of a known polynomial. Empty extrema,
unsupported syntax, excessive degree, oversized integers, unresolved regions
and exhausted searches decline. No sampling assumption can authorise a leaf.

The [researcher](../engine/shape/learn.py) sees the blocking operation, cell
and an executable observation of the residual. It can query individual sites.
A cut or a partition by residue must cover every index exactly once. The
kernel rechecks every leaf, even if a program guessed the wrong boundary.
The supplied baseline bisects or splits by the denominator. Study starts
with an empty plan and builds branches responding to actual failures. It
can insert previously named policies into later plans. Only completed covers
are named. A method's source, donor, generating program digest and generation
are recorded. A checker pass on another statement earns a verified use.

The [seed](../engine/shape/programs.py) emits conditional programs. Its
rewrite rule splices a successful question into its own proposal sequence.
On another statement the nominee and incumbent receive identical libraries
and equal trial allowances. A complete cheaper search or new coverage earns
deployment. Rejected experiments and both sides of the comparison are billed.
The adopted source can be rewritten again. This is bounded search over
supplied operations, observation types, generator edits and verification
rules. The system learns which code to emit and in which order. A single
comparison cannot establish broad generalisation.

## Controls and independent study

| Mode | Behaviour |
|---|---|
| full | Default. Learn methods and change the proposal generator. |
| fixed | Learn methods with the starting shape generator held fixed. |
| frozen | Use existing knowledge without changing it. Journalling continues. |
| memory | Reuse shape methods, allow inherited memory, skip new research. |
| direct | Supplied partition strategy and frozen inherited portfolio. |
| off | Frozen inherited meta stack, no shape route. |
| explore | Full plus the open experiment before meta on misses. Can submit incorrect conjectures. |

Explore mode uses the [open interpreter](OPEN.md). Each replay survivor must
also pass the other researchers' actual probe observations for the same
statement. Conflicts, extra checks and work appear in the tournament receipt.
This reduces selection errors. It cannot prove an extrapolation. The original
open command retains the old contest for comparisons.

Use --study on a previously populated database between jobs. It works through
queued structural questions until a deferral, exhaustion or no eligible job,
then offers remaining work to one inherited inquiry slice. A larger budget
or changed generation can reopen deferred work. Study cannot submit an answer.
It does not generate an independent curriculum from an empty database.
The working set holds up to 32 pending shape statements, 32 methods and
32 lineage entries. Generator source and VM fuel are bounded. The full
journal and named snapshots live in SQLite.

Run `sh tests/run_all.sh` for regressions. See the [comparison plan](../harness/rc/PROTOCOL.md).

## Measured results

**The worker changed the order in which it generates research proposals.
It then constructed two further methods under a tight study budget and used
them successfully on later inputs.** The effect depended on the starting
order and the budget. A fixed researcher given the acquired preference in
advance matched transfer coverage and spent less overall.

The [first freeze](https://github.com/badbull643/psolve_/commit/4935b2178e9efb1b64eb9c2d63719e4a1d9a4ec2)
preceded the first random draw. The [second freeze](https://github.com/badbull643/psolve_/commit/0a66f54e23f2119a8d48c98e42bf3b28ff7d57ab)
added the nested count projection and the stronger controls before the second
draw. The revised candidate reproduced the complete first summary byte for
byte. Each draw uses the same two practice statements, six adaptation jobs
and 18 transfer jobs with learning disabled. All arms restart on every job.
The draws test new parameters within six locally designed structures.
They are neither independent benchmarks nor demonstrations of unrestricted
improvement. Practice was deliberately chosen to expose periodic structure.

| Research policy | First transfer | Whole first run | Second transfer | Whole second run |
|---|---:|---:|---:|---:|
| Full learner | 18/18 | 347,989 | 17/18 | 543,892 |
| Fixed generator | 15/18 | 810,786 | 13/18 | 973,311 |
| Memory | 15/18 | 890,869 | 13/18 | 1,057,022 |
| Direct partitions | 15/18 | 911,080 | 13/18 | 1,077,233 |
| Prior meta stack | 12/18 | 1,301,151 | 10/18 | 1,467,694 |
| Fixed with the learned preference supplied | — | — | 17/18 | 429,634 |
| Fixed with six times the adaptation budget | — | — | 17/18 | 621,437 |

Whole-run units include all 26 jobs, failed solves, research and comparisons.
No arm submitted a wrong answer on these draws. Unsolved jobs remain in the
denominator. Full solved 5/6 then 4/6 during adaptation. The full and fixed
workers solved both practice statements through inherited invention. Compare
the [first](../harness/rc/results/first.json) and
[second](../harness/rc/results/second.json) per-job receipts. Each job lists
status, route, solve units and research units.

### What changed inside the learner

1. The seed failed to partition a remainder with divisor 215 because that
   stride exceeded the supplied limit. Search built a dispatch rule that
   probes for a repeated remainder and uses the distance as a proposed
   stride. The polynomial checker proved all resulting cells. The successful
   rule prompted a change to the generator itself.
2. On a division problem with divisor 259 the original generator used 55,471
   units to construct a strategy. Its proposed successor used 1,677 under
   the same ceiling. The worker paid both bills and adopted the successor.
   The strategy for detecting a repeat, the VM and the rewrite operation
   were supplied. The worker chose and installed the preference.
3. During adaptation, the new generator reused the named division method as
   a subtree inside a new remainder method. It also built a conditional
   method combining cuts and residue classes. The latter arose after a
   failed solve. Both were used on later statements. The first draw gained
   three windowed totals over fixed. The second gained two windowed totals
   and two nested totals. Other tasks sometimes cost more with extra methods
   to try. The worker retained one adopted generation in both runs.
4. The remaining miss on the second draw was transfer-window-2. On a
   [separate continuation](../harness/rc/results/revisit.json) the worker
   queued that failure, studied two pending tasks for 184,998 units and
   proposed another split using the divisor divided by the slope. It
   rechecked the whole domain and solved the same task in 3,138 units.
   Including the repeated 100,000-unit miss this cost 288,136. This is a
   recovery on exposed input. The frozen score remains 17/18.

### Regression and selector checks

The [original replay](../harness/rc/results/first_replay.json) got 16/16
Step 1 and 40/48 on the previous open confirmation, missing the eight
middle-strip counts. After adding the supplied projection the
[replay](../harness/rc/results/replay.json) got all 64 with an empty frozen
database and one million units per job. The supplied kernel handled all
48 confirmation problems including both sides of the earlier coverage gap.
This is evidence of solver capability. There was no training in this replay.

The [selector diagnostic](../harness/rc/results/contest.json) injects a
handwritten two-region challenger into eight overlapping pairs of exposed
statements. The original contest selected it zero times. Sharing observations
selected it eight times and all eight current statements were correct, at
5,824 additional metered units across the contests. This isolates selection
with a good proposal supplied. Open conjectures can still fail.

### Reproduce from the repository root

Use new output directories. The scripts save full JSONL receipts and SQLite
snapshots locally. The committed summaries omit machine-specific overhead.

```sh
sh tests/run_all.sh
python3 harness/rc/compare.py --out scratch/first --seed 1086173640177847190
python3 harness/rc/compare.py --out scratch/second --seed 165341043342980585 --challenge
diff -u harness/rc/results/first.json scratch/first/summary.json
diff -u harness/rc/results/second.json scratch/second/summary.json
python3 harness/rc/revisit.py scratch/second
python3 harness/rc/replay.py
python3 harness/rc/contest.py
```
