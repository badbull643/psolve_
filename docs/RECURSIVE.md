# Letting V1 change how it searches

The editable part is the procedure that proposes changes to a learning rule. In recursive mode it can also take its own instruction tree as input and propose replacements for itself. A replacement that passes both checks becomes the procedure used on the next pair of problems. This runs on the CPU inside the [V1 worker](V1.md).

[Controller mode](CONTROLLER.md) extends the same generator to the expressions that choose a research depth and time the next retry. The modes below remain available as controls.

## Watch the replacement run

Start with a fresh database. The [demo](../harness/v1/generations.py) generates inverse problems with separate reference answers. Its seeds were chosen during development to make the transitions easy to inspect.

```sh
python3 harness/v1/generations.py | python3 solve.py v1 --db scratch/generations.db --stream --mode recursive --budget 16000000 --research-budget 6000000
python3 solve.py v1 --db scratch/generations.db --status --history 16
```

On jobs 2 and 6, compare `research.source` with the parent of `research.adopted_program`. On job 10, check that the second replacement is now the source of the proposed edits. The generation in a job identifies the program that *started* the search. The new program appears under `inventory.improver` after the transaction commits. Reopen the same database with `--mode recursive` to continue. The usual one-step rollback restores the preceding learning state and retains the bill. A later state change uses up that undo slot.

## What changes

The [interpreter](../engine/rewriter.py) builds B trees in the engine's existing arena. A program can replace leaves, prune a tree, swap children or grow a larger expression. It can interleave two streams, select alternating results or feed results of one procedure into another. The supplied seed interleaves the four basic edits.

- On a learning rule, the program proposes changes to feedback batch size or to the decision to reuse equation reductions. The starting rules collect one counterexample and rebuild equations each time. An installed rule supplies the starting point at its site.
- On its own B tree, **the same program** proposes new ways to generate those edits. For instance, it can compose its current search with a second pass that prunes or swaps the results. The saved expression is executable after a restart.
- The developer supplies the interpreter, typed edits, seed, handling of each input type, target sites, data selection, pricing and acceptance. Programs have at most 15 nodes and depth 5. Each step emits at most 16 distinct alternatives, and the learner examines at most four proposals per site. The program cannot rewrite Python, access reference grades, change budgets or approve itself.

## How an update earns its place

The [online procedure](../engine/evolution.py) pairs distinct, independently checked, unrecalled fits for the same mathematical operation family. Spent task digests stay out of later pairs in that mode. An exhausted search consumes its pair and keeps the current generator and policies.

1. Rebuild the incumbent and candidate fits from the practice statement without cached recipes. Each successful replay must reproduce the checked operation digest through its mathematical verifier. Empty proposals or a failed replay disqualify a search.
2. Compare the active program with the successors it generates. Each challenger must change the set of proposals, preserve or lower the cost of the best verified fit, and lower the score of search work plus eight times that fit cost. Eight uses is a supplied planning assumption. A challenger must also be able to generate a successor other than its parent.
3. Pick one qualifying finalist by practice score. Require the same improvements on the second statement. A failure ends the challenge. No other finalist gets to try that validation example.
4. Separately, the current program can install an ordinary rule. The same practice winner must save work on both fits, with projected savings greater than the current program's two search costs. Changing the generator alone can leave the solver's operating rules unchanged.

Shared replays within one statement are charged once in the real ledger. Each program's comparison price includes the full standalone replay cost. The research bill also includes self-application, rejected candidates and interrupted searches. The work meter excludes host orchestration, database I/O and independent grading. A lower selection score cannot establish that the full run saved work.

## Reproduce the comparison

```sh
python3 harness/v1/recursive.py --seed 1483668908 --out scratch/recursive-comparison
python3 harness/v1/recursive.py --out scratch/recursive-comparison --verify
sh tests/run_all.sh
```

Omit the seed for a new draw. The [comparison](../harness/v1/recursive.py) runs the same 64 missions through five fresh workers in each of two orders. One begins with increasing polynomial degrees. The other shuffles all the missions. Each worker restarts halfway through. Each half has 32 million total work units, including up to four million for research. Each solve has a one-million-unit ceiling. The fixed-search worker can learn ordinary rules with the same seed and admission procedure. The other controls are live, memory-only and frozen V1. The audit reconstructs the proposal chain from the seed and checks it against the persisted program. Verification repeats the runs and compares local records byte for byte.

After both orders, the harness freezes every distinct generator and tests each separately on three new checked operations per eligible family. The examples come from familiar families and exclude campaign task digests. There is no learning between these tests. Count all search work, including budget failures. Compare the selected fits and eight-use scores only on tasks completed by every generator. Keep these records local.

## What the first draw established

In the increasing-degree order, a replacement proposed and installed its own successor. That successor ran after the restart. The shuffled order reached the same final program directly from the seed. This shows recursive execution, with no evidence that the intermediate program was necessary to reach the final one.

The descendants completed a cold search that exceeded the seed's allowance. They spent less on search across shared completions, while their selected fits cost more in aggregate. The intermediate program had the lowest eight-use score there. Neither order produced an installed ordinary rule in recursive mode. The combined cost exceeded fixed-search, and ordinary V1 remained cheaper. Keep recursive mode experimental.

The next useful test is whether the generator can retain broader search when skipping proposals would lose an expensive fit, while spending less on cheap opportunities. Use fresh data, charge the cost of making that choice and compare against the fixed seed and the first replacement.

## Choosing how much to investigate

Run the same [inverse problem stream](../harness/v1/generations.py) in separate, new databases. The horizon assumes another 64 jobs could arrive. The demonstration itself contains 16 jobs.

```sh
for mode in selective selective-static
do
  python3 harness/v1/generations.py | python3 solve.py v1 --mode "$mode" --db "scratch/$mode.db" --stream --horizon 64 --budget 16000000 --research-budget 6000000
  python3 solve.py v1 --db "scratch/$mode.db" --status --history 16
done
```

Inspect `research.plan` at job 16. The two workers have used the same replacements. One has learned how much the preceding searches cost and skips the last investigation. The worker with fixed estimates runs it. The actual cost is in `research.work`. The option prices are forecasts.

### How V1 decides

Both modes retain the first eligible checked fit even when the queue has reserved the entire current budget for solving. They spend nothing on research until they have another checked fit and an allowance. They share the existing generator, pair consumption rules and one-step rollback with recursive mode.

| Choice | Work performed |
|---|---|
| Skip | Pay for planning and retire this pair. |
| Focus | Use the current program's first proposal per active site. |
| Broad | Try the current program's whole bounded proposal set on practice. |
| Full | Also let the B program propose and test successors under the recursive admission rules. |

Focus and broad stop if even the practice improvement cannot cover the bill so far. Otherwise they validate only the practice winner against the incumbent. In all three paid searches an ordinary rule requires projected savings above the entire investigation bill and a cheaper verified fit on both examples. A generator update still uses the separate two-example acceptance test. The planner cannot relax verification.

The [planner](../engine/search_budget.py) estimates each action's total cost, savings per future rule use and savings per future search. Each method retains its last eight paid outcomes across actions. The estimate for each action averages its own observations in that window with one supplied starting estimate. Costs and savings are recorded in thousandths of the original practice operation's work, so an expensive example and a cheap example receive equal weight. Prices can be inaccurate when the validation fit is much larger than the practice fit.

The developer supplies the following starting assumptions in units of one practice fit.

| Choice | Cost | Saving per rule use | Saving per future search |
|---|---:|---:|---:|
| Focus | 5 | 0.25 | 0 |
| Broad | 11 | 0.50 | 0 |
| Full | 26 | 0.50 | 3 |

The rule-use forecast is twice the horizon divided by the number of checked invention jobs so far, with a minimum denominator of two. The search forecast multiplies the horizon by the number of prior pairs plus one, divided by the invention count plus four. Both round down. These are optimistic heuristics. They can overestimate reuse when most incoming jobs take another route. V1 picks the affordable option with the highest positive expected savings after costs. Ties favour the cheaper starting option. The actual meter enforces the hard ceiling.

A rejected or interrupted search records the work spent and zero benefit. An adopted rule receives the smaller verified saving across the pair. An adopted generator receives credit only for positive search savings on both statements. These are estimates of future value from replay. The end-to-end comparison separately counts actual work. A skip pays the planner and supplies no observation, so a pessimistic estimate can persist. See `inventory.search_returns` after reopening the database. The planner and its initial estimates are supplied Python. The B program controls which edits are available within the chosen depth.

### Check the return on learning

```sh
python3 harness/v1/recursive.py --selective --seed 516370152 --out scratch/search-prices
python3 harness/v1/recursive.py --selective --out scratch/search-prices --verify
```

The [comparison](../harness/v1/recursive.py) adds both selective modes to the five original workers. It repeats both problem orders with the actual remaining queue length and a rolling forecast of 64 future jobs. All four conditions use the same 64 missions, budgets and halfway restart. The rolling forecast changes planning only. No future jobs are credited to the work ledger. The audit rebuilds the decision history from earlier jobs and compares it with the saved state. It also calculates what the starting estimates would have recommended at each decision. The separate static worker measures what happens when those decisions affect subsequent learning.

On this draw, all seven workers solved the workload in every condition. Both selective workers reached the same program within each condition. In the rolling runs, learned estimates avoided investigations that the static worker ran and rejected. In the finite queues the choices were identical. Compare against ordinary recursive mode to measure the whole change, and against selective-static to isolate the effect of updating estimates.

The finite queues kept the seed. On fresh learning tasks the seed exhausted its allowance on one fit that the rolling runs' replacement completed. The harness also tests the first replacement from the preceding experiment as a frozen benchmark. It never supplies that program to a running worker. Reuse alone remained cheapest overall on this draw. Keep selective search opt-in. The next comparison tests whether an occasional retry earns back the extra work.

## Reconsidering a skipped search

Use `--mode revisit` to let the worker try a search again on a **new pair of checked problems**. It never resubmits the previous pair. The regular selective planner gets the first decision. If it chooses a paid search, that choice stands. A skip can qualify for review only when the supplied starting estimates would still fund a search at a depth that has paid history for this method.

The [schedule](../engine/search_budget.py) counts qualifying pairs separately by method and depth. Initially the worker waits for the second opportunity. If a retry fails to cover its cost in projected savings, the interval doubles up to 16. If savings exceed the bill, the interval halves down to one. The fixed control keeps the interval at two. A regular paid search at the same depth resets the wait counter for its context.

A candidate can improve the practice fit and fail the independent validation fit. In that case the adaptive worker remembers the approximate size of the practice problem for that method. It groups equation reduction costs by powers of two, falling back to feedback cost when necessary. Full searches of that size get a separate counter so that misses on other sizes cannot postpone them. The worker retains one such class per method and clears the classes when it installs a different generator. The fixed control uses a single counter per method and depth.

Each retry has a hard ceiling equal to the smaller of available research credit and the starting estimate of gross benefit, including the planning charge in the bill. Exhaustion retains the incumbent and charges the attempt. The admission rules, independent checker and one-step rollback still apply. The engine learns intervals and promising problem sizes. The developer supplies the grouping, interval update rule, initial prices and ceiling.

### Inspect an actual retry

Use the development stream to see how a learned skip can lead to a later replacement. Run this from the repository root with a fresh database.

```sh
mkdir -p scratch
python3 - <<'PY' > scratch/retry-demo.jsonl
import json
from harness.v1.recursive import recurring
for i, (_, mission, reference) in enumerate(recurring(71), 1):
    print(json.dumps(dict(id=i, mission=mission, reference=reference)))
PY
python3 solve.py v1 --db scratch/retry-demo.db --queue scratch/retry-demo.jsonl --mode revisit --budget 64000000 --research-budget 8000000 --horizon 64
python3 solve.py v1 --db scratch/retry-demo.db --status --history 24
```

On job 44 inspect `research.plan.action`, `research.retry.due` and `research.adopted_program`. The plan records what selective search would do at this point. The retry record shows why the worker proceeded. The current counters live in `inventory.retry_schedules`. A restart retains both the counters and the learned prices.

The schedule uses `research.retry_credit` as a forecast. An installed rule earns its projected saving. A replacement generator earns the smaller improvement in eight-use score across the two fits times the estimated number of future searches. If both change, use the larger estimate to avoid counting a common benefit twice. A failed retry gets zero. The worker never deducts projected savings from the actual bill.

### Compare three retry policies

```sh
python3 harness/v1/recursive.py --revisit --seed 1273588196 --out scratch/revisit
python3 harness/v1/recursive.py --revisit --out scratch/revisit --verify
sh tests/run_all.sh
```

The harness compares `selective`, `revisit-fixed` and `revisit` alongside live, memory and frozen V1. It repeats the four order and horizon combinations above, then runs a fifth queue of 64 inverse problems with varying coefficients. This gives the same method repeated chances to learn. Each worker starts empty, restarts halfway through and pays for reviews, failed searches and retries. The audit reconstructs the prices, schedules and generator lineage. The final learning test excludes task digests from all five runs.

The development stream demonstrated that a retry could install a successor. In the fresh comparison, the adaptive worker spent less than fixed retries but more than ordinary selective search. Both retry policies ended each condition with the same generator as selective search. Keeping retries off remains a useful control and the default V1 mode stays unchanged.

### Check sensitivity to the problem draw

I repeated just the recurring stream on the next four seeds. Both retry policies found a replacement that selective search missed on one draw. The adaptive schedule spent less work across the four streams than fixed retries, but neither beat leaving retries off. The forecasts are useful for choosing experiments. They overstate the realised benefit when the new generator gets few opportunities to run. The separate practice-size counter did not trigger a paid retry on these four streams, so its added value remains open.

To rerun those additional comparisons without the mixed queues, use the same worker and audits.

```sh
python3 - <<'PY'
from harness.v1 import recursive as trial
for seed in range(1273588197, 1273588201):
    cases = list(trial.recurring(seed))
    for mode in ('selective', 'revisit-fixed', 'revisit'):
        data = trial.V.run((mode, cases), trial.RESEARCH, 64)
        trial.audit(data)
        trial.audit_prices(data, True, 64, mode)
        rows = data['rows']
        for (_, _, answer), row in zip(cases, rows, strict=True):
            assert row['status'] == 'solved' and not row['rejected']
            assert type(answer) is type(row['answer']) and answer == row['answer']
        retries = [r['research'] for r in rows if r['research'].get('retry', {}).get('due')]
        print(seed, mode, data['status']['paid'], len(retries),
              sum(r['decision'] == 'adopt' for r in retries))
PY
```
