# Can PSolver improve its own research process?

**The worker wrote and deployed its own research programs. Changing the researcher lost 14 answers in the first comparison and gained none in the second.** The new solver capability is useful. The evidence does not support replacing the previous engine or claiming recursive improvement.

The experiment is on a separate branch. Run `python3 solve.py open --help`. The default solver and the [previous meta worker](https://github.com/badbull643/psolve_/commit/2e2f4843cfdca033e5e40e65bcb15b3a4b7c6577) are intact. There is no automatic promotion to the default. A model that survives experiments earns a single submission to the existing independent checker. It can be wrong. A rejection never becomes a solved answer. Treat any unchecked prediction as a conjecture.

## What changed

The prior research worker produced priority rules for a particular mathematical executor. Here the experimenter itself is an executable tree. It can read its own source and the problem tree, build data or code, call it, run loops, ask for experiments and nominate a completely different successor. The [interpreter](../engine/openlab/machine.py) handles integers, lists, control flow, quotation, substitution and application. It has no host code evaluation or file access. It uses portable list data compatible with B literals. The [world](../engine/openlab/world.py) reads B terms and the previous strict evaluator runs the experiments locally. No labels, filenames, answer keys or original checker handle enter the researcher.

The [seed](../engine/openlab/seed.py) is deliberately useful starting knowledge. It takes the largest positive integer as a size, varies equal occurrences together and starts at sizes 1 through 14. It asks whether generated signals can explain the measured values. It forms products up to four rounds and uses [exact rational elimination](../engine/openlab/fit.py) to synthesize an executable integer expression. A failed challenge can provoke a new experiment at the disagreement and another fit. The researcher can also request independent literal changes, invent intermediate targets, test programs without the fitter and generate other programs by splicing its own source. The latter options exist in the interpreter. Their availability alone says nothing about whether evolution used them.

The [selection loop](../engine/openlab/evolve.py) competes emitted successors with general tree edits and archived alternatives. Any subtree can change, including the code that generates future researchers. Competition replays the latest two statements with cold method libraries. Selection uses experimental survival and work. It does not see a reference. Independently successful methods and coordinates can enter a separate short library. A failed open submission quarantines the open namespace in full mode. Transactions, restarts, the journal and rollback use the previous worker. The [integration](../open_worker.py) reserves at least 40% of a solve for the previous engine when there is no candidate. A wrong candidate spends the submission.

**What is still supplied.** The outer objective, interface, initial search, variation, replay selection, VM semantics, resource limits and grading are fixed. The experimental route presently accepts integer-valued evaluations with an integer size of at least 64, integer domains and a limited set of scalar terms. The fallback still accepts the previous inputs. The researcher cannot change the meaning of the user's problem, enlarge the trusted evaluator or certify a theorem by fitting samples. The code space is much broader than the search that has actually succeeded in it. This is a full-solver experiment with substantial supplied mathematics, separate from the [minimal-foundation claim](BASELINE.md).

## Prospective evidence

The [first engine and protocol](https://github.com/badbull643/psolve_/commit/ff304a0e12a2751f5daad07417c7521f3c9834df) were locked before acquisition. Eight training jobs were sums of scaled rounded linear functions, seed 4813738500778543090. Each had one million solve units and up to 1.8 million study units. We restarted after each. [The first draw](https://github.com/badbull643/psolve_/commit/465e98a5511722ff5eae99bb85d264bc04327706) was authored after sealing the databases. One repeated walk was skipped before scoring. There were 1,813 historical and practice hashes in the exclusion set. The [follow-up freeze](https://github.com/badbull643/psolve_/commit/c06e27809c5a844f03f537eb15e53ccf43d3aade) preceded reacquisition, then a [separate confirmation draw](https://github.com/badbull643/psolve_/commit/8f3e4033daff0697a726ef67da3ad3783e1ca15a) used six more families and 1,893 exclusion hashes. No confirmation input was skipped. Input and snapshot hashes were committed before scoring.

These are prospective, locally authored tests. They use different rules from training and share mathematical structures with it and previous experiments. There is no guarantee that equivalent mathematics has never been seen. They are not an independently curated benchmark. All 128 references passed a [second calculation](../harness/openlab/verify.py). Each worker had one submission and a million work units per problem. Knowledge stayed frozen across scored jobs. A restart occurred after every five jobs. All failures and rejected searches count. The meter is a work proxy. VM primitives, experiment execution, fitting and replay are charged. Interpreter startup, ordinary host overhead, database I/O and external grading are outside the meter. Wall times in the archive include restarts and concurrent execution.

| Arm | First 80 correct / wrong | Work | New 48 correct / wrong | Work |
|---|---:|---:|---:|---:|
| Previous meta engine | 24 / 0 | 62,562,371 | 16 / 0 | 32,605,861 |
| Same snapshot, new route disabled | 24 / 0 | 62,562,371 | 16 / 0 | 32,605,861 |
| Plain univariate interpolation | 24 / 8 | 54,730,314 | 16 / 8 | 24,363,707 |
| Fresh seed or memory-only, each | 59 / 8 | 26,615,510 | 29 / 8 | 13,448,078 |
| Original researcher with the same acquired methods | 59 / 8 | 26,190,955 | 29 / 8 | 13,368,601 |
| Acquired researcher | 45 / 8 | 36,262,708 | 29 / 8 | 17,326,047 |

Each remaining case was unsolved. The original researcher with acquired methods is the main comparison for the benefit of self-modification. Fresh uses no open knowledge. Memory-only acquisition enabled inherited memory without open study. Plain interpolation uses the same experiment and grading machinery. Off and the original control agreed. Acquisition cost the first candidate 2,807,317 units including 1,923,849 for study. The revised candidate spent 3,380,038 including 2,761,351 for study. The previous engine spent just 2,979 on the eight training problems. It already had an efficient solution to that family.

| Family, eight cases each | Previous | Fixed researcher | Acquired |
|---|---:|---:|---:|
| Reflected distances | 0 | 8 | 8 |
| Quadratic weights on multiples | 0 | 8 | 2 |
| Unordered pairs below a diagonal | 0 | 8 | 8 |
| Discrete concave peak | 0 | 3 | 3 |
| Alternating signed weights | 0 | 8 | 0 |
| Square threshold | 0 | 0 | 0 |
| Delayed linear ramp | 0 | 0 | 0 |
| Integer intercepts | 8 | 8 | 8 |
| Coincident clocks | 8 | 8 | 8 |
| Constrained walks | 8 | 8 | 8 |
| **First draw** | **24** | **59** | **45** |
| Weighted intervals | 8 | 8 | 8 |
| Squared residue wave | 8 | 8 | 8 |
| Minimum excess capacity | 0 | 5 | 5 |
| Divisor staircase | 0 | 0 | 0 |
| Computed change point | 0 | 0 | 0 |
| Middle strip lattice count | 0 | 8 | 8 |
| **Confirmation** | **16** | **29** | **29** |

## Where invention helped and hurt

The first selection evaluated 81 researcher entries, including incumbents and repeats across lessons, and changed the investigator three times. A substitution edit collapsed many different questions to the same coordinate. A later mutation passed one replay but faulted on the other at 30,501 units. The incumbent survived one replay and exhausted 140,000 on the other. Equal coverage and lower apparent cost rewarded the crash. The previous solver recovered the final five training cases. Counting only the eight training successes would have hidden that failure.

The [second protocol](../harness/openlab/FOLLOWUP.md) vetoed faulty challengers and replay losses, compared work only on successful fits and preserved the original investigator as a competing fallback. The first investigator gets up to one third of the open allowance. The second gets all unused work. Both are charged. The researcher now also faces a challenge beyond the other literal scales when possible. These decisions were informed by the first draw. On the **exposed replay** performance rose to 59/80 with six wrong. The fixed version also got 59 with six wrong. The new challenge caught some failures, but fitting the challenge site itself allowed spurious fits to return.

The second selection evaluated 86 entries and adopted four changes. The deployed procedure used 11 initial probes. It wrote a generator that maps over the next task's ideas, substituting each expression for the input of the learned floor-division-by-three coordinate. This program fragment is actual source from the learned state.

```json
["map","$ideas",["subst",["quote",["//","$n",3]],["quote","$n"],"$it"]]
```

On exposed clocks-1, it built floor(floor(n/4)/3) for n = 125,585 and submitted 10,465 correctly. Work was 169,383 versus 600,628 for fixed, which reached the same answer by falling back. On clocks-2 the corresponding costs were 45,040 versus 564,962. This is a concrete transfer of a composition procedure. The developer supplied the substitution mechanism. The worker selected the transform, wrote the generator and constructed its applications.

On **fresh confirmation**, the acquired researcher got ten correct submissions directly. The starting researcher supplied another nineteen after fallback. Of 29 shared successes only packages-0 and ripple-5 were cheaper overall than fixed. Total solve work increased by 3,957,446 units, roughly 30%. There were zero additional correct answers. A positive result for the solver does not establish more effective self-improvement.

The first eight errors came from a delayed ramp. All eight confirmation errors had a computed change point. In one problem, the summand was 1 while i squared was below 19 to the fourth power, then 2. Small experiments through 47 supported the program n. The actual change was at 361. At n = 102,571 the checker rejected 102,571 against 204,782. This illustrates why a longer list of sample sites cannot substitute for a proof. The decisive research target is whether a researcher can discover and demonstrate the conditions under which its own model fails before committing an answer.

On the prior 80 exposed finite problems, both workers got 56 with only the new acquisition curriculum. Restoring the prior specialist's saved meta knowledge to both and adding the open namespace to the new one preserved 60/80 with zero wrong in each. The extra route increased work from 21,836,825 to 22,131,845. Preserve the existing default.

## Reproduction

Use Python 3.12 and a clean checkout of the control. Run `sh tests/run_all.sh`. The original experiment passed 220 tests and the follow-up passed 222. The following commands reproduce the second experiment. Supply the evidence directory as E. Use new output folders.

```sh
git worktree add --detach ../meta_control 2e2f4843cfdca033e5e40e65bcb15b3a4b7c6577
H=harness/openlab
mkdir -p scratch
python3 "$H/run.py" --control ../meta_control --out scratch/train --train 4813738500778543090
python3 "$H/confirm.py" --out scratch/new --practice scratch/train --prior "$E/oprior.txt" --first "$E/odraw/cases.json" --seed 3831914955662643555
python3 "$H/run.py" --control ../meta_control --practice scratch/train --test scratch/new/cases.json --out scratch/confirm
python3 "$H/audit.py" --practice scratch/train --results scratch/confirm --out scratch/paired.json
diff -u "$H/results/oconfirm.json" scratch/paired.json
```

For the first run use the solver and harness at 465e98a, the same training seed and `draw.py --seed 7126239108245459743` with the same prior file and no first-draw argument. Use the current audit script on those receipts. Restoring the archive's training databases is another option. The retention script takes the previous meta experiment's practice directory, its cases, and the second training state. The [first paired report](../harness/openlab/results/ounseen.json), [exposed rerun](../harness/openlab/results/oreplay.json) and [confirmation](../harness/openlab/results/oconfirm.json) include all family counts and paired gains and losses.
