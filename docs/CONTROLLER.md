# Editing the research controller in V1

In `--mode controller`, the current [B proposal generator](RECURSIVE.md) can rewrite the procedure that decides whether to run it. The generator and controller are separate programs. A generator replacement changes the proposals available to the worker. A controller replacement changes which investigations the worker pays for.

See [delayed feedback](VALUE.md) for the follow-up on missed discoveries, their later use and the cost of measuring them.

## Watch both kinds of replacement

Run from the repository root with a new database for each horizon. The development stream uses seed 71 and deliberately sets two different estimates of future work. Both workers receive the same problems.

```sh
mkdir -p scratch
python3 - <<'PY' > scratch/controller-jobs.jsonl
import json
from harness.v1.recursive import recurring
for i, (_, mission, answer) in enumerate(recurring(71), 1):
    if i > 32:
        break
    print(json.dumps(dict(id=i, mission=mission, reference=answer)))
PY

for h in 96 32
do
  python3 solve.py v1 --db "scratch/controller-$h.db" --mode controller --queue scratch/controller-jobs.jsonl --horizon "$h" --budget 32000000 --research-budget 4000000 > "scratch/controller-$h.jsonl"
  python3 solve.py v1 --db "scratch/controller-$h.db" --status
done
```

In the 96-job forecast, look at jobs 6, 8 and 10. The generator installed on job 2 proposes a ranking expression on job 6. Its candidate would skip a second unsuccessful investigation on job 8. The worker adopts it and on job 10 declines a full search that the starting controller would have run. With a 32-job forecast, look at jobs 8, 16 and 32 for a change in retry timing.

| Journal field | What to check |
|---|---|
| `research.controller.active` | B expressions and controller generation at the start of this decision |
| `research.controller.proposer` | Digest of the generator available to edit those expressions |
| `research.controller.original` | Depth the supplied price rule recommends on the same information |
| `research.controller.rank` and `delay` | Inputs, active decision and any nominee, prospective vote or replacement |
| `research.controller.study_work` | Work on controller candidates after a paid investigation, already included in `research.work` |
| `inventory.controller` and `inventory.improver` | Current controller and generator after commit |

A job can reject a proposed learning rule and still provide evidence for a better controller. Look for `adopted` inside the controller decision as well as the outer research decision. The new expressions take effect on the next eligible pair. The [V1 restart and rollback rules](V1.md#inspect-and-undo) apply. The fixed control always executes the seed and does not create a learned controller in a fresh database.

## What is editable

The [interpreter](../engine/controller.py) compiles each expression into the existing B arena. The active [rewriter](../engine/rewriter.py) acts directly on those trees. It can prune, swap, replace, grow and compose edits, subject to the controller's input names and maximum arithmetic depth of three. Each dispatch, expression evaluation and edit search spends work.

- **Rank** starts at `rule + search − price`. The inputs are projected savings on ordinary fits, projected savings on later research, estimated investigation cost and practice fit work. The controller scores the affordable choices of focus, broad and full. The highest positive score wins, with ties resolved in that order. Otherwise the worker skips.
- **Delay** starts at `waited + 1 − interval`. A nonnegative result means retry. This expression runs on qualifying opportunities from the [retry planner](RECURSIVE.md#reconsidering-a-skipped-search). A direct veto of an ordinary paid search stands for the current pair. It cannot trigger a second investigation on the same evidence.

Python still supplies the price estimates, available depths, eligibility for a retry, interval updates, the arithmetic vocabulary, proposal limits and admission rules. The controller receives integer signals. It cannot inspect answers, call the checker, write Python, extend its allowance or approve a change. The worker still learns ordinary rules and proposal generators in both controller modes.

## How a candidate earns a replacement

1. A completed investigation installs no generator or ordinary rule. The generator active at the start of the pair can propose an expression that would have skipped this search. Untried alternative searches have unknown costs and earn no credit.
2. Keep candidates that retain the relevant decisions in the last four stored successful decision records. Reject a rank expression that spends on the zero-benefit probe or skips the high-benefit probe. A timing expression must allow a retry by the 32nd qualifying opportunity. These probes cannot guarantee generalisation.
3. Nominate the shortest qualifying serialised expression, breaking ties by proposal order. Candidate search has a 12,000-unit sublimit within the remaining allowance. A partial search cannot install a controller.
4. On a later disjoint pair the nominee votes before the outcome is visible. The incumbent still controls the search. Install the nominee only if it predicted a skip and the paid investigation again finished without an adopted rule or generator. Exhaustion supplies no validation win. There is at most one pending candidate per expression. Replacing either expression clears both pending slots.

The worker learns mostly from avoidable costs. The tests cannot tell it what a skipped search might have discovered. Even an actual shift in timing can simply move a bill to a later pair. Use a separate fixed worker and compare downstream learning before attributing value to an edit.

## Run the comparison

```sh
python3 harness/v1/recursive.py --controller --seed 650148053 --out scratch/controller-comparison
python3 harness/v1/recursive.py --controller --out scratch/controller-comparison --verify
sh tests/run_all.sh
```

The [harness](../harness/v1/recursive.py) runs six workers on the same jobs per condition. They are frozen, memory, live, revisit, controller-fixed and controller. The mixed queue runs in two orders with a finite horizon and a rolling forecast of 64. A recurring inverse stream runs with forecasts of 32, 64 and 96. These are seven conditions on two sets of 64 problems. Each worker restarts halfway through. Each half has 32 million units, including at most four million for research. The audit rebuilds controller decisions, proposer lineage, nominations, admission, retry timing and work from the seed. Verification regenerates the comparison and checks local records byte for byte.

The final cold learning test measures the distinct **proposal generators** on new checked fits. It does not rerun the controller. The primary measure of controller value is total worker cost against controller-fixed, including the costs of unsuccessful proposals and the effect of changed decisions on later jobs.

### What changed in the first runs

The editable controller spent slightly less in aggregate on the main comparison. The saving came from a single long-horizon condition. There it dropped the estimated return on future research from its ranking, retaining the estimated saving on ordinary fits and the price of the search. The other six conditions cost more than their fixed counterparts. Both workers solved the same jobs and finished with the same proposal generator in each condition. Memory alone remained cheaper overall. Keep controller mode experimental.

Four extra recurring streams at two horizons showed similar variability. On one stream the editable worker kept a generator that was cheaper at search. The fixed controller went on to find a generator whose selected rules cost less per use. Both generators completed every fresh test. How often the resulting rule will be used matters to the choice. The current training rule has evidence about avoiding work and much less evidence about the value of discovering a later replacement.

To reproduce the additional comparison and the follow-up where the generators differed, run the following from the repository root.

```sh
python3 - <<'PY'
from harness.v1 import recursive as trial
for seed in range(650148054, 650148058):
    cases = list(trial.recurring(seed))
    for horizon in (64, 96):
        programs, spent = {}, set()
        for mode in trial.C.MODES:
            data = trial.V.run((mode, cases), trial.RESEARCH, horizon)
            trace = trial.audit(data)
            trial.audit_prices(data, True, horizon, mode)
            for (_, _, answer), row in zip(cases, data['rows'], strict=True):
                assert row['status'] == 'solved' and not row['rejected']
                assert type(answer) is type(row['answer']) and answer == row['answer']
                spent.add(row['task'])
            programs[mode] = trace['forms'][-1]
            print(seed, horizon, mode, data['status']['paid'])
        if programs['controller'] != programs['controller-fixed']:
            fresh = trial.held_out(650148058, spent)
            print(trial.summarize({m: trial.test_generator(p, fresh) for m, p in programs.items()}))
PY
```
