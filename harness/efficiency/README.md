# Does repairing excess storage pay for itself?

A correct counter can still run out of work. Every value kept after its final use can distinguish partial assignments that could have been combined. The experiment asks whether a little extra work while learning a rule saves more work over two subsequent uses.

## What changes

Freeze the [previous controller](../probing/README.md), including when it stops, how it orders edits and how many it may try. The original procedure responds only to a missing read. [The experimental procedure](repair.py) also checks a safe plan for unnecessary values. It scans cuts backwards, tracking the inputs of clauses that run later. A retained position absent from that set is a witness of excess storage.

At the first failing edit, the existing fitter searches again on the original practice pattern, its first distinguishing variation and this edit. For excess storage, keep the parent unless the candidate passes preflight and reduces total retained positions on that edit. Deleting a required value still triggers the original safety repair. Every new use has its own safety check. A smaller schedule on one edit guarantees neither transfer nor a cheaper solve.

**Supplied knowledge matters here.** The reverse scan uses the known order of clause evaluation. This is enough information to reconstruct the minimum schedule. The developer provided that test, the trigger for refitting, the grammar and the selection criterion. PSolver previously constructed the controller and now fits the observation expression. The experiment tests the value of the supplied feedback. It cannot show that PSolver invented the feedback or improved its own learning algorithm.

## Paired evaluation

- Replay the 160 previously examined starts for each controller. Check every original prediction against its saved record. Use the existing small and large schedule checks, taking the worse grade per start. Treat this as a diagnostic because these failures motivated the intervention.
- Separately fit both procedures on 64 new starts per seed. Use two pairs on eight positions for 24 starts, two pairs on ten for 24, and four triples on nine for 16. Freeze the fitted programs before generating evaluation questions.
- For each seed, draw eight strings tasks from the existing generator and eight cyclic constraint tasks from the observation experiment. Assign one of each per start in round-robin order. The finite fold and quotient counter each run with their supplied direct method, the previous fit and the repaired fit. No fallback is allowed on a failed fit. Check answers against independent string recurrences and binary enumeration respectively.
- Count repeated inputs as repeated uses. This tests fresh draws from known families. It gives no estimate of accuracy on arbitrary mathematics. Check paired transitions, incorrect answers, refusals and budget exhaustion. Check solver work separately on attempts answered correctly by all three methods.
- Start with compiled read scopes for fitting and a parsed task for counting. Allow one million engine units per fit and per counter invocation. Charge each fit once for both uses, all attempts including failures, and one original policy acquisition per learned arm per seed. The direct methods have no acquisition or fitting cost. Cached identical invocations incur their full standalone charge. Report deterministic work units, excluding external reference computation, orchestration and unmetered Python overhead.

Keep the supplied methods unless the learned replacement matches their coverage without increasing errors or total work. The decision and broader research question are in [the research notes](../../docs/PROBING.md).

## Reproduce

Run from the repository root with Python 3.12 or later. Use new output directories. The columns below pair the original training seed and the fresh evaluation seed. Seed 71 was used for development.

```sh
while read -r previous fresh
do
    prior="scratch/probe-$previous"
    out="scratch/efficiency-$fresh"
    python3 harness/probing/trial.py --seed "$previous" --out "$prior" || exit 1
    python3 harness/efficiency/trial.py --prior "$prior" --seed "$fresh" --out "$out" || exit 1
    python3 harness/efficiency/trial.py --prior "$prior" --out "$out" --verify || exit 1
done <<'SEEDS'
1578630190 1230712791
3100179769 1824837049
686621785 4176751398
SEEDS
```

Verification recomputes both sets of fits, the two counters and independent grades, then checks the files byte for byte. The original controller training can be verified separately with the probing script's `--verify` option. Keep generated records local. Use `results.json` for per-seed totals and `predictions.json` for paired outcomes.

To learn a single observation and use it with the ordinary solver, run the following after reproducing the first seed.

```sh
python3 harness/efficiency/repair.py harness/step1/enc_v188/A14.json --policy scratch/probe-1578630190/policy.json --out scratch/repaired.json
python3 solve.py harness/step1/enc_v188/A14.json --observation scratch/repaired.json --reference 1026 --max-submissions 1 --budget 1000000
```
