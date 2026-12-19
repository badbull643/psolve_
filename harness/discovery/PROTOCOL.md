# Does an acquired set operation help build another?

Freeze the solver, generator and comparison before drawing a random salt. This is a developer-designed experiment on known templates. All earlier misses and references were visible during development. Neither the representations nor the practice sequence are autonomous discoveries.

Use the invention replay's adapted state, no experiments, zero allowed submissions and 1,000,000 work units per task. Record first predictions before invoking any reference. Keep abstentions, errors and costs. Each arm starts with the same inherited knowledge.

* Incumbent runs the earlier invention route.
* Literal adds the new set representations and evaluates the original Boolean logic directly.
* Cold also synthesizes circuits, with no memory and a direct fallback.
* Carried synthesizes with a persistent library acquired on two ungraded practice questions. Save and reload after each. Freeze this library before measurement.

Practice uses two comparisons on a reciprocal permutation followed by three residue tests on a Cartesian product. Draw six four-input even-parity predicates presented as truth-table clauses and six four-input mixed predicates. Vary parameters and ordering. These are related synthetic problems. Replay the twelve historical development problems separately. Report first answers, correctness, circuit dependencies, synthesis effort and work spent on the invention route. Also retain entire raw solver work including fallbacks after the boundary refuses all submissions. Neither is CPU time. A smaller search alone does not imply the solver needs synthesis. Compare against literal execution and include practice cost.

Run from the repository root with Python 3.12. Use a new output directory.

```sh
python3 harness/discovery/campaign.py --out scratch/campaign
```

## Follow-up on negative transfer

The first campaign identified excess search on unrelated Boolean goals. The next version screens historical operations for lossless substitution before enumeration. Run the same salt once to measure remediation on exposed data, then a new salt for replication. Compare all four arms again with the same budget and report negative results. This follow-up is informed by the initial run. It tests new instances of familiar templates.

## Transfer back to permutations

Use the screened solver unchanged. Run the same two practice problems, freeze their memory and compare the same four arms at **every even size from 12 to 36 inclusive**. This follow-up was chosen to stress repeated evaluation of the same predicates. The four-input logic is familiar. The input representation changes from Cartesian products back to permutations. Use all grid points and the same work cap. Save raw predictions before calling the independent reference. This is a structured development experiment.

The new problem counts involutions. For each ordered pair of indices i < j, an even number of the following must hold. The image of i precedes j, i precedes the image of j, i lies in the first half, and the image of i lies in the first half.

For an independent reference, taking j to be the larger partner in a transposition makes the first two comparisons false, so both endpoints must lie in the same half. The last two comparisons now agree at every i. Thus the first two must also agree. A transposition from i to k greater than i+1 forces the partner of i+1 to be strictly below i, by testing j = i+1. That would give an even earlier nonadjacent transposition, impossible for the leftmost such i. Conversely every tiling of each half by singletons and adjacent swaps satisfies all comparisons. Count each half by splitting on the first tile and multiply. Check this derivation by literal permutation enumeration for sizes 2 through 8.

```sh
python3 harness/discovery/return_trial.py --out scratch/return
```
