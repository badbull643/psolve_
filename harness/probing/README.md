# Can PSolver learn when and how to challenge a rule?

The [previous experiment](../observations/README.md) uses the first eight available edits in order and stops on the first missing read. The controller here can decide to stop immediately, choose an ordering and change the number of probes. It must still use the same independent preflight and the same fitter.

## Run

Use Python 3.12 or later from the repository root and a fresh directory for each run.

```sh
python3 harness/probing/trial.py --out scratch/probing
python3 harness/probing/trial.py --out scratch/probing --verify
python3 harness/probing/apply.py harness/step1/enc_v188/A14.json --policy scratch/probing/policy.json --out scratch/new-observation.json
python3 solve.py harness/step1/enc_v188/A14.json --budget 1000000 --observation scratch/new-observation.json --max-submissions 0
```

The first command draws a seed unless you pass `--seed INTEGER`. Verification repeats training and testing, checks the code fingerprints and compares every saved file. The third command uses the frozen controller to train a new observation on a finite fold. The fourth uses the ordinary solver, with zero checker submissions. Look for the observation identifier in the first successful fold trace. Policy and observation files have different formats. Use new paths for both. Roll back the controller by using `controller.FIXED` or omit `--observation` for ordinary solving.

## Frozen comparison

Use three independently seeded runs after development on seed 71. Count repeated inputs as repeated starts. This is a controlled study on disclosed schedule families. It measures the production of useful observations, with no claim about whole-problem accuracy.

1. Each episode starts with the standard discovery procedure on a read schedule. Keep the original and its first distinguishing edit as practice. All arms start with that same fit. Additional probes never change the real task.
2. Search on 60 five-position starts, then check adoption on 60 six-position starts. Each batch contains 48 starts with two pair constraints and 12 with four triples. The internal critic grades a fitted rule on 16 other patterns per batch. It uses no final test patterns or external answers.
3. Minimise the number of starts with a missing rule or an unsafe transfer, then the number retaining unnecessary values, then the total work of the procedure. Keep the best overall candidate, the best gate with the original order and allowance, and the best full-pool candidate per allowance. Consider adoption only on a strict lexicographic improvement over the incumbent on **both** batches. Of those eligible take the best validation score. Otherwise save the incumbent. The best fit without operator identities is a separate diagnostic.
4. Reload the saved policy before measuring it. Evaluate 64 starts on seven positions and 64 on nine positions, each with two pairs, plus 32 starts on eight positions with four triples. Store all output programs before the independent checks. For each distinct program use the [existing stress tests](../observations/refine.py) on 105 small and 200 larger schedules. Count each start once at its worst outcome. Refusal means a bad deletion plan was blocked. Extra retention is safe. Each accepted plan must contain the independently calculated required set.
5. Report the paired changes from the fixed policy and the total cost including policy training. Separate the cost of constructing observations from the cost of running the final solver. The fitness comparison uses operating work. The net saving in the report additionally subtracts training.

## What the controller can express

[Controller code](controller.py) supplies a grammar of 18,901 alternatives. The first decision is a constant, a comparison of two numeric diagnostics, a test against zero or an equality or inequality between the observation's inner and outer operator names. Numeric inputs are counts of rows, shared positions, unused positions, initial conflicts, initial edit attempts and screened features.

An active policy can take the original order or score edits on their original position, new position, frequency of the new position, span, edit distance, negations or differences of these inputs. The score with the largest value goes first, with stable ties. A separate supplied operation can rank by disagreement. It finds rival observation expressions differing in one feature slot that match the first fit on every practice decision, then scores how many decisions change on each prospective edit. It sees no correctness feedback while ranking. The candidate pool is the original prefix of up to eight edits or all legal one-coordinate edits excluding the initial probe. Allow one, two, four or eight checks. Refit once on the first unsafe probe. There is no automatic repair for excess storage.

The engine selects and composes the gate, scoring expression, pool and allowance. Numeric expressions run in the existing B interpreter. Mutation, disagreement generation, safety verification, search grammar, selection and adoption logic remain developer supplied. The policy file carries the parent identifier and is checked against the grammar. This prototype is isolated from the default controller.

## Controls and costs

Compare stopping, one check, the incumbent eight checks, rival ranking on the prefix with one or eight checks, the best training fit, the syntax-free fit and the gate-only fit. For the adopted policy also force probing on, restrict its pool to the prefix, or restore input order with its chosen allowance. A control can coincide with the adopted policy. Only the adopted policy represents the result of the full training and validation procedure.

Each observation episode has a cap of one million engine units starting at the read scopes. Policy training has a separate cap of 50 million units. It pays for fitting observations, evaluating policy fragments, grading training transfers, combining scores and replaying finalists. Share identical calculations only within a start, and reuse a local grade for an identical program within a batch. A policy's standalone cost includes its own path in full. The replay test checks that factoring the scores into a gate and a continuation gives the same cost as isolated execution. Work is a deterministic proxy. Parsing, orchestration, storage, some Python overhead and external grading are outside the campaign meter. No runtime speedup follows from a reduction in this metric alone.

## Reproduce the paired runs and order check

The three campaign seeds are `1578630190`, `3100179769` and `686621785`. The first policy can be inspected on a new mixture of constraints without fitting another controller.

```sh
for seed in 1578630190 3100179769 686621785
do
    python3 harness/probing/trial.py --out "scratch/probing-$seed" --seed "$seed"
    python3 harness/probing/trial.py --out "scratch/probing-$seed" --verify
done
python3 harness/probing/order_check.py --policy scratch/probing-1578630190/policy.json --seed 3758597973
```

The [order check](order_check.py) was designed after inspecting the original comparisons. It holds the policy fixed and creates 128 schedules of ten positions with two to four rows. Within a schedule the rows have distinct sizes starting at one. Test each in drawn and reversed order. Treat these as paired variants. Reversing the rows can change the first distinguishing example as well as the order of tied edits.

Inspect `training.json` for the selected expressions and the costs of learning them. The two score vectors for each candidate contain the number of missing or refused programs, the number retaining excess values and the work, in that order. In `grades.json`, compare the paired changes, the number of distinct observations, and the work with and without policy training. All generated files stay local.
