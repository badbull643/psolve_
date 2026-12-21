# Finite representations in the default hub

The worker now handles two further types of structured mission. A single
call uses the exact methods in memory. An RC session can also learn an
OpenLab program for grouping values, then replay it after restart.

## Subset maxima

```sh
python3 solve.py harness/step1/enc_v188/A07.json --budget 200000 --reference 15
```

On this mission the former default spent 200,000 units without a candidate.
The new route used 14,041 units, including entry. Inspect `selected` and
`cliques` in the first route's evidence. The 15 numbers from 16 through 30
can coexist. Each of the 15 disjoint groups contains mutually conflicting
numbers, so any feasible subset contains at most one element per group.
Together those facts prove the maximum.

The supplied compiler accepts maximum cardinality over unrestricted subsets
of an integer interval of up to 128 elements with two universal quantifiers
over the same subset. Only predicates local to those two elements are
eligible. It evaluates ordered pairs in both directions, excludes vertices
that fail on the diagonal and builds the conflict graph. It tries three
orders to construct lower and upper bounds. If the bounds disagree, the
worker asks a metered independent-set question and independently verifies
the optimum by include/exclude recursion. An incomplete check cannot win.

The [graph comparison](HUB_RESEARCH.md#exact-pruning) measures the optional
cost governor. It limits how much a layer can spend checking replacements.
All replacement decisions still need the exact inequality. Ordinary
standalone graph questions continue to default to mask merging.

## What OpenLab learns

For tuples and sequences with a literal alphabet of 4 to 32 integers, the
worker can group values separately for each argument. At least one axis
must meet the size trigger. Meta still enforces the finite-domain limits
and at most 64 axes. Each local table is limited to 4,096 rows. The
supported objectives are count, total, existence and both extrema.

The initial grouping compares every local output for fixed values of the
other arguments. The signature preserves the factor and argument position.
The checker then replays every row and rejects a merged cell whose outputs
disagree. A count or sum gets an extra factor for each class multiplicity.
Extrema retain the original score and forbidden cells. Meta contracts the
checked tables in a greedy order based on their reduced sizes.

After an exact calculation the live worker can ask OpenLab to fit labels
for one argument. Its training data are class indices derived from the
factors. The OpenLab VM and fitter receive no reference, answer or checker.
The supplied bank has a constant, identity, remainder and floor operations
and can include the previous label program. A fitted program must reproduce
the grouping for every axis before nomination. A passing independent grade
permits storage. Failed or undecided checks discard proposals.

There is one active program per objective and domain type. Every reuse
checks all local rows again. A collision supplies the offending inputs
and their argument positions to the job's witness store. Unnecessarily
fine proposals are also discarded. The worker can always reconstruct the
classes directly within its remaining allowance. A program describes
values on one axis. It cannot submit an answer.

The worker compares the last eight observed proposal and fitting costs
with the work avoided by skipping the original profile and its replay.
After three samples with no net savings it defers three eligible jobs,
then tries again. It reserves the known full factor replay cost separately
and caps optional work at a quarter of the surplus or the profile cost,
whichever is smaller. The policy and feature bank are supplied. The
learned expression, observed costs and attempts are recorded in the RC
state and job log. Use `--workspace` for method IDs and recent goals.
A frozen evaluation leaves this state unchanged.

## Fresh comparison

Run the [protocol](../harness/questions/ABSTRACTION.md) with an unused
directory. The source label covers tracked Python files outside tests.

```sh
python3 harness/questions/compare.py --abstraction --seed 242262233045920667 \
  --freeze e932ee35e2052be4691cc8372036e118085ac468d397434504066122b2e09904 \
  --out scratch/abstraction
python3 -m unittest tests.test_abstraction tests.test_repairs
```

The [receipts](../harness/questions/results/abstraction.json) include one
row per job. Each solve had a 200,000-unit ceiling. The six training jobs
allowed up to 18,000 extra research units apiece. All later jobs were
frozen. No worker submitted a wrong answer.

| Worker | Training solved | Frozen solved | Research in total | Total metered work |
| --- | ---: | ---: | ---: | ---: |
| Memory | 4/6 | 6/18 | 0 | 4,076,976 |
| Recursive | 4/6 | 6/18 | 15,421 | 4,092,404 |
| Cold hub | 6/6 | 15/18 | 0 | 1,209,035 |
| Learning hub | 6/6 | 18/18 | 591 | 743,842 |

OpenLab produced `["%", "$n", 2]` on a six-value alphabet. The worker
reused it on three more training jobs and six later jobs. Eight later
jobs refuted that grouping. The direct grouping resolved all eight.
Four later cycle problems needed the graph question after the two
greedy bounds disagreed.

An [initial run](../harness/questions/results/abstraction-initial.json)
used seed 695295621416751359. It solved 23/24 with the live hub. An
allowance of 6,205 units interrupted a mandatory 8,820-unit replay, then
the worker rebuilt the grouping and ran out of budget. After separating
mandatory and optional costs, the [same draw](../harness/questions/results/abstraction-replay.json)
reached 24/24 at 744,992 units. The table above uses a second seed.
Both draws use the same generator and problem sizes. This is an engineering
test on selected finite families. It does not measure general problem
solving, discovery from prose or independent invention of the search policy.

## Which change helped?

In a [follow-up replay](../harness/questions/results/abstraction-controls.json),
each control started from a copy of the same trained database and ran
only the 18 frozen jobs. The database had no projection rules or stored
read examples in this experiment, so removing its hub workspace removed
the specialist history. Removing the quotient catalogue removed the
learned label and its cost history. Other learned state was kept.

| Retained state | Frozen solved | Frozen work |
| --- | ---: | ---: |
| Route history and labels | 18/18 | 674,993 |
| Route history only | 18/18 | 710,208 |
| Labels only | 16/18 | 994,643 |
| Neither | 15/18 | 1,137,011 |

Route history alone was enough to reach 18 solves. Adding labels there
saved 5.0% of frozen work. Labels without route history recovered one
additional solve. The choice of specialist budgets therefore matters
when interpreting the larger difference between the two hubs. The
controls were selected after the first comparison. These operation
counts exclude wall-clock overhead. Timings in the original receipts
include process and database work and can vary with machine load.

To reproduce the diagnostic after the main run, execute this from the
repository root. It opens only temporary copies of the trained database.

```sh
python3 - scratch/abstraction <<'PY'
"""Diagnostic control. Read a finished --abstraction directory without editing it."""
import json,sys,tempfile,shutil
from pathlib import Path
import questions_worker as worker

root = Path(sys.argv[1])
tasks = json.loads((root/'cases.json').read_text())
summary = json.loads((root/'summary.json').read_text())
original = summary['arms']['hub']
assert original['digest']
out = {}
for drop in ((),('quotients',),('hub',),('quotients','hub')):
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/'job.json'
        db = Path(tmp)/'trial.db'
        shutil.copyfile(root/'hub.db',db)
        with worker.Session(db) as s,s.db:
            revision,state,key = s.read()
            assert key==original['digest']
            for k in drop:
                del state[k]
            s.save_live(revision,state,key)
        for task in tasks:
            if task['phase']!='frozen':
                continue
            path.write_text(json.dumps(task['mission']))
            with worker.Session(db) as s:
                before = s.status()['digest']
                r = s.process(path,summary['solve'],mode='hub-frozen',record=task['id'],
                              reference=task['reference'],details=True,remaining=64)
                assert before==s.status()['digest']
            assert r['research']['work']==0 and r['paid']==sum(r['report']['ledger'].values())
            assert r['status'] in ('solved','unsolved') and r['boundary']['submissions']<=1
            assert not any(t['status']=='error' for t in r['report']['routes'])
            rows.append([task['id'],r['status'],r['paid']])
    out['drop_'+'_'.join(drop or ('none',))] = dict(paid=sum(row[-1] for row in rows),
                       solved=sum(row[1]=='solved' for row in rows),rows=rows)
assert out['drop_none']['paid']==original['frozen']['paid']
print(json.dumps(out,indent=2))
PY
```
