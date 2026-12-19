# Does research pay for itself over a longer run?

The earlier [delayed feedback experiment](VALUE.md) found a benefit from reusing evidence after identical training. A worker starting from scratch also has to pay for that training. The sustained experiment follows the actual bill from the first job, including failures and later comparisons.

## Run a worker

```sh
python3 solve.py v1 --db scratch/sustain.db --queue jobs.jsonl --mode sustain \
    --budget 32000000 --research-budget 4000000 --horizon 64
python3 solve.py v1 --db scratch/sustain.db --status --history 4
```

Use the [V1 queue format](V1.md). The example budgets match a 32-job block. Continue with a different queue and the same database to retain learning. The horizon is a rolling forecast of future demand. The worker receives no notification when a new family of problems starts.

The supplied pacing rule keeps one signed balance for the worker in `inventory.value.sustain.balance`. It starts at zero. After each research pair, add actual live research work and subtract measurement work. Live work includes planning, ranking and rejected searches. Measurement includes the comparison copy, any extra operation replays and seven bookkeeping units. Solving costs and estimates of future benefits do not enter this balance.

When the incoming balance is negative, the worker pauses new comparisons. An open comparison can finish. The editable controller keeps using prior results and deciding whether to search. Further live work can restore a nonnegative balance, allowing new comparisons on later pairs. A positive balance never increases the research ceiling. One expensive investigation can take the balance below zero. Use the paired totals below to measure actual payback.

The [implementation](../engine/opportunity.py) records both balances, the status of the comparison and each side of the bill under `research.value`. The measurement history is specific to this mode. Normal SQLite persistence and rollback cover the balance and any open comparison. Use a separate database for each independent worker. The default worker is unchanged.

## Repeat the study

Use Python 3.12 from the repository root. The study uses the standard library and runs on CPU. Pick a fresh output directory for each run.

```sh
python3 harness/v1/streams.py --seed 13587564 --out scratch/sustained --workers 8
python3 harness/v1/payback.py --out scratch/sustained
python3 harness/v1/streams.py --out scratch/sustained --workers 8 --verify
python3 harness/v1/payback.py --out scratch/sustained --verify
sh tests/run_all.sh
```

Open `scratch/sustained/PSolver-payback.html` locally. Select a queue, worker and baseline, then move the slider to inspect cumulative work at any job. The offline chart contains numerical costs and coverage counts. Detailed local records include the evidence used by the learner. Keep them private.

Omit the seed for a new draw. Use fewer workers to reduce CPU demand. Adding `--only sustain` to the streams verification command repeats just the paced arm. Full verification reruns every CLI invocation against fresh databases and requires byte-for-byte agreement. The [analysis](../harness/v1/payback.py) also checks answer types and values, task pairing, restart accounting, generator lineage and comparison histories before calculating the curves.

The [workload](../harness/v1/streams.py) contains three 512-job queues. Inverse A and B are separately drawn instances of the same family. Each varies coefficients, degree and threshold. The changing queue alternates 128 inverse jobs and 128 sums twice. All jobs within each queue are distinct. The three queues use one disclosed seed with separate random streams. They sample two mathematical families and do not measure general problem-solving ability.

Each arm processes 16 consecutive blocks with one persistent database. The CLI restarts between blocks. Each invocation gets 32 million work units including at most four million for research. Every arm uses the same 64-job forecast. Only the two explicit switch controls change mode after the first block.

| Arm | Purpose |
|---|---|
| Frozen | Run the original portfolio with no persistent learning. |
| Memory | Carry verified methods and skip research. |
| Live | Use V1's default learning procedure. |
| Controller | Let the generator rewrite its own ranking and retry decisions. |
| Continuous | Run the existing `value` procedure with its normal sampling schedule. |
| Paced | Allow the new spending rule to pause and resume measurement. |
| Reuse | Switch from `value` to `value-use` after 32 jobs. |
| Ignore | Switch from identical training to `controller` after 32 jobs. |

For each prefix, subtract the worker's actual paid units from the comparison worker's total. Equivalently, subtract additional research from solving work saved. A positive number means the worker has pulled ahead. A tie breaks a lead. The report records both the first lead and the beginning of the final uninterrupted lead. It withholds break-even claims on incomplete or rejected runs. All metered costs survive process restarts. Storage, interpreter startup and external grading are outside the V1 work meter.

## What the first run established

Pacing recovered the cost of measurement relative to the ordinary controller on the first recurring queue. The gain came from avoiding investigations. The second recurring queue and the changing queue did not reproduce it. In both, the feedback left the ranking decisions unchanged. Across the queues, the paced worker spent exactly as much on solving each individual task as memory alone, then incurred its research bill. This provides no evidence of compounding gains in solving ability.

Inspect `methods` in each payback report. The inverse streams repeatedly tested old recipes without successful reuse. Sums frequently reused verified operations. A useful next comparison would let the learner decide when to try a remembered recipe before fitting a fresh one. Preserve the independent verifier and compare against both unconditional recall and no recall. Charge for deciding as well as testing. A solution that disables memory everywhere can look attractive on the inverse queues while losing most of the benefit on sums.
