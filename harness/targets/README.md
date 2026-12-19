# Can PSolver choose what to improve?

The [previous comparison](../feedback/README.md) chose a single learning decision in advance. Here PSolver measures its own work, selects two places to investigate and can adopt one change or keep the original learner. Two workloads start independently from the same original state. The ordinary solver does not install these policies.

## Reproduce

Use Python 3.12 or later from the repository root. Supply a fresh output directory for a new run. Development used seed 71. The paired evaluation used the seed below, drawn after freezing the comparison.

```sh
python3 harness/targets/trial.py --seed 3946286854 --out scratch/targets
python3 harness/targets/trial.py --out scratch/targets --verify
```

Omit the seed for another draw. Verification repeats selection, all controls, prediction and independent grading and compares the saved files byte for byte. Keep generated records local. The search log shows the measured costs, shortlisted targets, proposals, validation decision and ledger. The policy contains only the parent settings, chosen edit, format and digest. The controls file identifies programs shared across comparisons. The scores file gives individual operating and training bills for each pair. Use the earlier commit to verify older records whose engine fingerprint predates the shared fitting interface.

## What the engine can change

[The experimental learner](search.py) identifies methods by the operation being fitted. Its inputs contain no generator labels or reference grades. It measures two disjoint portions of the work on successful practice problems for each of four methods.

| Measured work | Available edit |
|---|---|
| Solving equations as the set of failures grows | Enable reuse of an earlier row reduction, always or under a B condition comparing two with the row count, width or attempt number |
| Checking candidates that subsequently fail | Collect two failures, all failures, the attempt count, or an expression adding or subtracting one from the attempt count or number of known failures |

Reuse requires the same width and an exact prefix of earlier equations including right-hand sides. Recompute after any mismatch or inconsistent system. A basis never survives the current problem. Snapshot, comparison, policy execution and subsequent reduction are charged. Feedback retains the original first failure and all success obligations. The standard learner starts each reduction from scratch and stops at the first violation.

The developer supplied both mechanisms, the cost categories, ranking rule, edit language, and acceptance criterion. The engine ranks observed method and decision pairs by accumulated work, takes the two largest and constructs seven candidates per decision. The two targets can belong to the same method. Work in parsing, successful checks and final execution contributes to cost but cannot itself be selected. A high cost need not be avoidable.

For each edit, rerun the affected fits and charge for matching the method on unaffected problems. Select the largest positive saving that preserves verified answers. Run that one finalist and the parent on a separate validation batch. Keep the parent if either fails, any answer differs, the total operating cost does not fall, or the search budget runs out. The acceptance rule considers future operating work. The external comparison separately charges the cost of finding the edit.

## Evaluation and controls

[The campaign](trial.py) uses the existing [generators and independent references](../feedback/problems.py). Each workload has one practice batch, one validation batch and twelve evaluation batches. Identical missions are excluded across these three phases within a workload. Repeated evaluation inputs count as repeated uses.

- The balanced batch has two sums, two inverse queries, two sequence problems and two partition problems. Practice sums have degrees two and three. Validation uses three and four. Evaluation draws degrees two through four.
- The counting batch has one quadratic sum, one inverse query, eight sequence problems and eight partition problems. The distributions differ in both frequency and sum difficulty.

Freeze all policies before generating evaluation cases for that workload. Check direct integer sums, inverse images by bounded enumeration, sequence counts by enumeration and partition counts on the original objects. This compares fitting inside existing methods selected by term structure. It does not measure the entire solving portfolio.

Compare the frozen learner, the supplied collect-all strategy, the chosen edit scoped to its method, and that same edit applied everywhere. For the uniform control, force each of the 28 possible pairs of targets in turn. Keep the same ranking overhead, proposal counts, tie order, adoption criterion and budget. Check that forcing the measured pair reproduces the original selection. Share identical computations only to reduce runtime. Charge each hypothetical choice its own full bill. Average all 28 totals for the expected cost of selecting two targets uniformly without replacement.

Use ten million units per search and one million per attempted problem. Charge diagnosis, proposal generation, search and validation once per learned policy per workload. Include execution on all attempts. The independent controls do not contribute to the learner's training bill. Engine units exclude external grading, logging, orchestration and some Python overhead. They are not elapsed time.

## Decision

Keep the original default. Both workloads led to changes in summation. The balanced workload favoured collecting more failures on later attempts. The counting workload favoured reusing equation reductions. Both edits passed validation. Only the balanced search repaid its acquisition cost, and collecting all failures without a search was cheaper there. Applying the chosen edit everywhere also slightly undercut restricting it to the selected method in both workloads.

The engine varied its choice of intervention. It has yet to demonstrate that it can determine when investigation is worth starting. A useful next comparison would let it decline a search before committing the budget, using an estimate of remaining uses and likely savings. Include the cost of making that estimate.
