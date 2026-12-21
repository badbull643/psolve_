# Coordinated solving and research

Run from the repository root with Python 3.12. The hub is the default
for both ordinary missions and the RC question worker.
The integration uses the existing RC database, grading boundary and rollback
mechanism. The same worker can process a sequence of missions, investigate
between jobs and run a frozen evaluation.

See [finite representations](ABSTRACTION.md) for subset proofs and learned alphabet groupings.
See [discovery during a solve](GOALS.md) for automatic cover requests,
binary representations, the shared method index and a frozen transfer run.
See [coordinated research](HUB_RESEARCH.md) for guarded clocks, four
finite repair contracts, exact graph pruning and the four-arm results.
The hub now divides standalone study time among pending question, Shape
and Inquiry queues.

## Default and controls

| Request | Command or Python option |
| --- | --- |
| Solve in memory | `python3 solve.py MISSION.json --budget N` or `solve.run(path, N)` |
| Learn across jobs | `python3 solve.py rc --db FILE --budget N MISSION.json` |
| Reuse the database without updating learned state | Add `--mode hub-frozen` to the RC command |
| Previous combined policy | `--no-hub` or `use_hub=False` |
| Original Stage 1 seed | `--legacy` |
| Previous RC2 policy and its frozen control | `rc --mode full` and `rc --mode frozen` |
| Original one-pass plugin comparison | `--hub-trial` or `hub_trial=True` |

`--hub` and `--mode hub` explicitly request the new defaults. An explicit
`--integrated`, `--state FILE` or Python `state=` selects the corresponding
policy alone unless the caller also requests the hub. The CLI keeps
`--legacy` isolated. All other worker commands keep their own defaults.
Existing RC databases remain usable. Pin `--mode full` when repeating an
older experiment. For a fresh comparison give each worker its own database.

Single jobs share the RC scheduler, scoped evidence, representation search
and exact fallback. A temporary workspace lasts one call. Discovery comes
out of the specialist share of the same budget. The `discovery` receipt is a
breakdown of work already included in `paid`. Single jobs write no learning
database. Explicit output, book and memory options still work. Persistent RC
jobs additionally support post-job review and reuse across restarts.

### Single-job replay

Use the existing entry harness with and without `--no-hub`. The table
covers only the 16 Step 1 problems (IDs beginning with A). The harness
also runs three separate existential checks. Each run starts from the same
book with one submission per mission.

```sh
for cap in 200000 1000000; do
  python3 harness/entry/run_entry.py --budget "$cap" --max-submissions 1 --out "scratch/hub-$cap.json"
  python3 harness/entry/run_entry.py --budget "$cap" --max-submissions 1 --no-hub --out "scratch/combined-$cap.json"
done
```

| Per-job cap | Combined solved | Hub solved | Combined work | Hub work |
| --- | ---: | ---: | ---: | ---: |
| 200,000 | 9/16 | 14/16 | 1,175,462 | 1,092,365 |
| 1,000,000 | 12/16 | 16/16 | 3,679,298 | 2,942,580 |

Neither worker submitted a wrong answer on this draw. The RC obligations
fallback recovered A03, A09, A11 and A15 at both caps. The subset proof also
recovered A07 at the lower cap. At the higher cap it replaced an expensive
search with a checked certificate. These are familiar tasks. This comparison measures the
availability of an existing solver route and charged work. It does not
demonstrate learning across problems or a wall-clock speedup.

## Start here

```sh
mkdir -p scratch
python3 solve.py rc --db scratch/hub.db --budget 300000 --reference true harness/entry/E1.json
python3 solve.py rc --db scratch/hub.db --snapshot trained
python3 solve.py rc --db scratch/hub.db --mode hub-frozen --budget 300000 --reference true harness/entry/E1.json
python3 solve.py rc --db scratch/hub.db --ask harness/questions/stability.json --budget 30000
python3 solve.py rc --db scratch/hub.db --ask harness/questions/challenge.json --budget 600000
python3 solve.py rc --db scratch/hub.db --workspace
python3 solve.py rc --db scratch/hub.db --study --budget 30000 --rounds 2
```

The example reference goes directly to the checker. For a stream of
independently graded jobs use the existing `--queue` or `--stream` interface.
Without an explicit `--per-task`, the live RC CLI sets aside a share of
the remaining research allowance for each known job. The default ceiling
is 10% of the total invocation budget. At least half the fair share stays
available to solve, up to the one-million-unit default solve cap. A stream
knows only the current job. An explicit `--per-task` reserves solve shares
first, so an invocation with no surplus has no discovery allowance.
`--research-budget 0` disables extra research spending. Use `hub-frozen`
to prevent learned-state changes. The Python `Session.process` API has
separate solve and research ceilings. It defaults to zero research. Count both
when comparing runs. Frozen evaluation logs the event and keeps the learned
state digest unchanged. Use `--restore trained` to return to the snapshot.

`--workspace` lists projection witnesses, native methods, numeric definitions,
root questions and links to certificates. Use `--question KEY` to inspect
the owning node and its dependencies. Use `--details` on a solve to see the
route evidence. The `hub` receipt includes specialist allowances, replayed
examples and early rejections. Compare `supplied` and `reused` in each
fold. The standard book already includes the last-read rule.

## What runs on a job

1. Entry reads the statement and freezes the parameters once. Shape and
   Meta accept this tree and its digest, and Projection uses the same arena.
   CP70, invention, the portfolio and the obligations extension keep their
   established checkers. Only the boundary grades a submission.
2. The worker reserves up to 1,024 units or 2.5% of the solve cap, whichever
   is smaller, for workspace access. It offers at most half of the remaining
   route budget in total to applicable specialists. Integer folds can try
   Shape, binary products can try a checked representation, and Meta and
   learned Inquiry methods can compete.
   A supplied scheduling rule orders specialists by recent passes divided by
   one plus their work for this root and domain. A new specialist gets up
   to one third, a recent winner up to half, and a route with three or more
   attempts and no wins in the last eight up to one sixth. The fallback can
   still lose work to unsuccessful attempts.
3. A Meta order and last-read examples can help the existing portfolio fold,
   including a fold called by invention. Each example is rechecked against
   the actual read schedule. A candidate rule still has to pass full
   verification on the new problem. Earlier orders are never imposed on a
   different task. History stores up to 64 normalized tasks, the latest
   order and 32 examples per task, 16 rule proposals and 128 route histories.
4. A rejected or broken route prevents a workspace update. A solve cutoff can
   leave useful observations for a later attempt. Only a checked successful
   fold can promote its rule. A storage cutoff leaves the prior record intact.
   Frozen jobs can read the same hints. No answer key is stored in this index.
5. The ordinary review cycle learns from the named routes. Hub uses the
   recursive question policy. A question can construct a Shape method for
   immediate replay or later use. A wrong grade can quarantine a method. The scheduler,
   starting rule book and initial question policies are developer supplied.
   The controller for V1 depth and retry decisions remains available.

## Research through the same worker

- **Stability.** The finite deletion procedure from Theorem 23 accepts
  feature columns, total successor maps and mandatory column indices.
  Each deletion records a pair of states, an action and a feature. Deletions
  are simultaneous within a round. A fixed point missing a mandatory feature
  rules out that catalogue. An optional `repairs` limit of 0 to 32 allows
  the worker to add a column by composing a feature with an action and
  restart. It checks every transition in the final update tables. The
  first-witness repair heuristic has no minimum-size guarantee.
  With `allow`, a second question asks for a decision on the surviving
  codes and replays its program against all rows. The example needs one
  new observation. Inspect the first dependency to see its construction.
  Limits are 128 states, 64 input features, 16 actions and 16 surviving
  coordinates for the decision interface.
- **Promoted operations.** Ask for `kind="apply"` with a numeric `name`
  from the workspace, a `subject` and a list of `args` expressions. Each
  argument becomes a reusable compute question. The V2 compiler expands
  available definitions only. The integration test trains on four checked
  jobs and calls a promoted operation after reopening the database.
- **OpenLab.** A `challenge` supplies an evaluation and smaller probe sites.
  The founding agent can generate a program, or the request can supply an
  explicit OpenLab `program`. Both consume the same cached probes for that
  mission and site. A mismatch records the site, prediction and observed
  value. For example, adding `"program": "$n"` to the challenge fixture
  produces `[65, 65, 2145]`. The outcome `survived_probes` is empirical.
  This path cannot submit a conjecture or install it as an exact method.
  Site substitution follows OpenLab's largest-constant convention.

These are explicit finite or structured inputs. Selecting a representation
from arbitrary prose and automatically choosing when to ask these new
questions remain open. The native engines retain their internal search
loops. Witnesses are shared only where the consuming checker understands
their contract.

## Replay the existing benchmark

```sh
python3 harness/questions/compare.py --include-hub --out scratch/hub-replay \
  --seed 1742103991467237418 --freeze e932ee35e2052be4691cc8372036e118085ac468d397434504066122b2e09904
python3 -m unittest -v tests.test_hub tests.test_campaign tests.test_stability
sh tests/run_all.sh
```

Choose an unused output directory. This is a local replay of the published
RC2 draw with one added arm. All eight original arms reproduce the archived
per-job results. The freeze label above identifies the updated Python
sources. The archived receipts retain their original source labels.
The [current hub](../harness/questions/results/coordinated.json)
and [earlier hub](../harness/questions/results/hub.json) are separate runs of
the same additional arm. See the [original protocol](../harness/questions/PROTOCOL.md).

| Mode | Learning solves | Frozen solves | Research included | Frozen work | Total work |
| --- | ---: | ---: | ---: | ---: | ---: |
| Recursive | 7/12 | 24/24 | 11,755 | 45,560 | 170,927 |
| Earlier hub | 7/12 | 24/24 | 11,755 | 40,124 | 160,924 |
| Current hub | 12/12 | 24/24 | 10,874 | 40,124 | 69,852 |

The current hub solved five more learning jobs and used 56.6% less total
work than the earlier hub. Frozen costs stayed the same. Each of these
three runs used a verified method on 20 frozen jobs. This familiar draw
measures metered operations and excludes process startup and independent
grading. See the [transfer run](GOALS.md#reproduce-the-transfer-run) for
different inputs and limitations.

The finite stability test separately checks every one of 16,384
four-state catalogues against exhaustive subset enumeration. It finds
15,232 initially stable cases, 96 solved by deletion and 1,056 infeasible
with the supplied columns.

## Historical single-problem trial

```sh
python3 solve.py harness/entry/E1.json --hub-trial --budget 300000
```

In this control, new trials get at most half the remaining single-job budget, for one pass.
CP70 keeps its existing slot and allowance for existential claims with
bounded proof replay. Shape handles integer folds. Sequence and tuple folds
try meta and projection. Other domains keep the ordinary portfolio because
meta cannot supply a compatible order there. Unused work stays
available to the ordinary routes. A candidate still goes to the existing
independent checker and uses its submission allowance. A failed trial can
cost work that would otherwise have gone to the fallback. The half-budget
setting is a supplied experimental choice.

### Reproduce a handoff

```python
import solve  # configure engine imports
from hub import MissionPlugin, ProjectionPlugin, UnifiedCoordinator

mission = dict(schema='psolver-v185', kind='evaluate', parameters={'n': 8},
               term='count(x,sequences(integers(1,3),n),' +
                    ' and '.join(f'x[0]!=x[{i}]' for i in range(1, 8)) + ')')
hub = UnifiedCoordinator([MissionPlugin('meta'), ProjectionPlugin('meta')])
report = hub.solve(mission, 4000, max_rounds=1)
assert report['value'] == 3 * 2**7
assert report['work'] == sum(report['ledger'].values())
print(report['log'])
```

Meta proposes an order but cannot afford the corresponding contraction.
For counts it can also emit two examples around the last use of a
coordinate. Projection checks the permutation, reconstructs the read
schedule and validates each example before testing predicates. Every
surviving predicate must pass the complete original check. On this fixture
the two examples reject 14 candidates early. This demonstrates transfer.
It does not establish a speedup.

### Plugin contracts

- The coordinator accepts a mission dictionary or a frozen B term. It
  creates a fresh store, object list and arena by default. The RC worker
  explicitly passes the same `Job` to attempts on one statement. Inspect
  `hub.witnesses` and `hub.objects` until the next solve. The coordinator's
  projection library retains rules as proposals. They are rechecked every time.
- A projection witness has contract `minimal_live_set/v1`, assignment order
  as scope and payload `(step, position, coordinate, must_retain)`. This
  concerns minimum storage. A conservative read schedule can be safe even
  if it retains extra values. Frozen observations use their own checker.
  The store deduplicates typed payloads within kind, contract and scope.
  New plugins must validate the assumptions of a witness before pruning.
- Return a PluginResult and use the provided meter for work. Arena operations
  charge that same slice. A reported work total is inclusive. Native workers
  retain their private meters and the adapter debits their reported work
  once. The ledger counts metered operations. Python overhead, store copying
  and independent grading are outside that proxy. Exhaustion gives no proof.
- A new witness or object can justify another round. Duplicates alone stop
  the loop. Optional `controller_gate(program, frames)` takes a V1 program
  and a callback returning depth options and retry signals. The caller
  supplies those signals. Focus, broad and full spend up to one quarter,
  one half and all of the current share, including the gate cost when possible.
- `MissionPlugin('shape')` and `MissionPlugin('meta')` accept optional
  native states. `MissionPlugin('psolve', book)` requires a CP70 book.
  `MissionPlugin('openlab')` powers the challenge question. It shares
  probe failures and unverified conjectures. Neither can win an exact
  solve. Plugin results
  from the Python API are local computations. Use the entry point for grading.
