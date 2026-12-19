# What did PSolver lose by stopping?

The [editable controller](CONTROLLER.md) sees the bill for every search it orders. Skipping leaves a gap in that evidence. A search could have found a cheaper way to learn, or a replacement that never helped again. This experiment measures the difference over the next four eligible research pairs.

See the [sustained study](SUSTAIN.md) for automatic pacing, cumulative costs and the longer follow-up.

## Use it on a queue

Run these commands from the repository root with a fresh database. The second invocation continues the first on different problems.

```sh
mkdir -p scratch
python3 - <<'PY'
import json
from pathlib import Path
from harness.v1.recursive import recurring
jobs = [json.dumps(dict(id=i, mission=m, reference=y))+'\n'
        for i, (_, m, y) in enumerate(recurring(988521534))]
Path('scratch/train.jsonl').write_text(''.join(jobs[:32]))
Path('scratch/later.jsonl').write_text(''.join(jobs[32:]))
PY
python3 solve.py v1 --db scratch/value.db --queue scratch/train.jsonl --mode value \
    --budget 32000000 --research-budget 4000000 --horizon 64
python3 solve.py v1 --db scratch/value.db --queue scratch/later.jsonl --mode value-use \
    --budget 32000000 --research-budget 4000000 --horizon 64
python3 solve.py v1 --db scratch/value.db --status --history 2
```

The default V1 mode stays unchanged. The three experimental modes share the ordinary controller, learned prices, retry schedule and proposal generator in a database. Use separate databases for independent comparisons.

| Mode | What changes |
|---|---|
| `value` | Run comparisons and apply completed returns to later rankings. |
| `value-observe` | Pay for the same measurement procedure. Store results separately and leave them out of the controller's ranking. Decisions can diverge, so the actual measurements and bills can differ too. |
| `value-use` | Use the database's completed `value` results without starting new comparisons. Ordinary controller learning continues. Direct failures can still correct a forecast. |

## What counts as a gain

Only clean, checked inventions enter the existing pairing procedure. The independent checker receives the reference. The [comparison code](../engine/opportunity.py) receives checked operation identities and practice statements. It cannot submit answers. No acquired program or rule moves from a comparison copy into the live learner.

* **A skipped search.** On an eligible skip, try a full search in a separate copy with at most 250,000 remaining research units. A verified rejection produces zero gross savings and a loss equal to its cost. A discovery opens a comparison against the live learner that skipped. After losses, visits to the same method spread out to every fourth, eighth and sixteenth eligible skip. A profitable result resets the interval to two.
* **A paid discovery.** Keep the actual discovery in the live learner. Make a copy with the prior rule and generator, preserving the current price and controller updates. This asks what keeping the discovery contributes after the search.
* **Later use.** Follow one open comparison at a time. Both learners get the same next four eligible pairs, even across methods. Each chooses its own subsequent investigations with the same ceiling. A change in generator matters only through later work. When ordinary rules differ, compare cold fit work on fresh operations that both versions reproduce exactly. An example already waiting before the discovery earns no retroactive fit credit.

Gross savings are the research and verified fit work without the discovery minus the corresponding work with it. Subtract the acquisition bill once to obtain the estimated net return. An idle replacement therefore loses its entire acquisition cost. That estimate answers a narrower question than total solver performance. The two sides share the live stream of checked operations. The experiment cannot observe different future problem choices, different answers or benefits beyond the window.

The actual bill is `research.work = value.live_work + value.measurement` on measured pairs. The second term covers extra searches, alternate continuations, fit checks and bookkeeping. The live term includes prediction work. Never add a hypothetical saving to the real ledger. As elsewhere in V1 the work meter excludes host orchestration, storage and grading.

## What PSolver can change

The generator can rewrite itself, the ordinary learning rules and the B controller. The controller sees a revised forecast for each affordable depth with evidence. The supplied estimator retains the latest four completed observations per method and uses only matching depths. It scales each net return by the new price divided by the historical cost, caps the result at one price in either direction, then averages those estimates with one prior forecast. The difference enters the controller's search benefit input. Its B expression still determines the action.

Compare `research.controller.unadjusted` with `research.plan.action` to see a local change in ranking. A later retry can affect the final decision. If feedback orders a different paid search and it fails to find a change, `research.value_loss` records the direct loss. This prevents a single early win from repeatedly justifying fruitless searches. A comparison already in progress uses its original evidence until closure.

The window, acquisition test, sampling schedule, accounting and estimator are supplied. The engine has no unrestricted ability to rewrite its evaluator. Evidence about a productive search is also evidence about a particular workload. It can age badly.

An estimated horizon below eight jobs prevents new comparisons. Partial, over-budget and unverifiable continuations supply no return. A pending comparison survives restart in the same mode. Changing learning modes or quarantining a policy abandons the open comparison. The usual single rollback slot restores the previous state, including the copy and the evidence history. Work already spent remains charged.

## Reproduce the comparisons

```sh
python3 harness/v1/value.py --seed 988521534 --out scratch/value-study
python3 harness/v1/value.py --out scratch/value-study --verify
python3 harness/v1/missed.py --out scratch/skips
python3 harness/v1/missed.py --out scratch/skips --verify
sh tests/run_all.sh
```

The [paired study](../harness/v1/value.py) runs the real CLI on the same 64 mixed jobs in two orders and a recurring inverse family at planning horizons 64 and 96. It includes frozen, memory, live and controller controls. Every arm restarts after 32 jobs. On the recurring stream the reuse and ignore arms must reproduce exactly the same training records. Compare their second blocks to estimate the benefit of applying the evidence. Compare the full bills against the ordinary controller to judge whether obtaining it was worthwhile. Check solving work independently. A cheaper research procedure can leave the answers and solving work unchanged.

The [offline audit](../harness/v1/missed.py) reconstructs the ordinary controller's decisions and bills before testing every skipped full search on five recurring streams at both horizons. A late discovery may have too little follow-up and stays unknown. Windows overlap, so their hypothetical returns cannot be added together. The audit also compares distinct missed generators with their parents on separate fresh fits. Compare search cost and cost per use separately. For example, a rule saving one unit per use has to run more than a hundred times to cover a hundred extra units of search.

For a sensitivity check, rerun the paired study with seeds 650148054 through 650148057 in new output directories. Seed 650148057 at horizon 64 exercises the correction for repeated unsuccessful searches. These are development cases. Draw another seed by omitting `--seed` for an independent check. Keep the detailed attempt records and databases local.

## How to interpret the first runs

Reusing completed measurements helped on most recurring second blocks. The gains came from avoiding research. Solving work stayed the same on the main recurring comparison. Measuring continuously cost more overall than running the ordinary controller. Even switching to reuse after training left a higher combined bill across the recurring comparisons. Keep measurement opt-in and test longer deployments before assuming it pays for itself.

The exhaustive audit found several opportunities to acquire the same replacement. Some arrived too late to judge. None of the completed comparisons recovered the acquisition cost inside the window. On separate fits the replacement spent more on search and produced cheaper rules. That leaves an open question about actual rule use over longer queues. The present evidence supports learning when to avoid work. It does not establish that PSolver reliably identifies valuable missed discoveries or compounds its gains.
