# PSolver integrated research run

19 December 2026 · [Frozen engine and protocol](https://github.com/badbull643/psolve_/commit/1898da2116be43edecea6a0877d3be3b31156b43) · [Raw results](../harness/integrated/results/)

**The [combined state](../harness/integrated/results/combined.json) is the default for solving.** Pass `--legacy` for the original seed or `--integrated` for the supplied policy alone. Use [state4](../harness/integrated/results/adaptive/state4.json) to study what the engine acquired. The combined state preserves the priorities learned during the campaign and appends the supplied fallbacks. No external model is required.

The engine learned to choose reusable methods across problem families. Changing how it chose edits gave no measurable improvement. The supplied policy already matched its coverage. These results support a claim about learning a procedure schedule within a supplied grammar. They leave open the stronger goals of discovering the underlying mathematics, improving the learning algorithm and amplifying a local reasoner.

## What ran

The [protocol](../harness/integrated/PROTOCOL.md) was committed before drawing the campaign salt. Python 3.12.16 ran both arms with the frozen task generator, one million units per problem, the separate reference checker and the experiment service disabled. All generations used the same training template families and a separate permutation family. The engine trained on the two training batches only. We knew the templates during development and used exposed tests. Across draws, individual instances can recur.

The starting state inherits b9s4 generation 2, including its prior knowledge and coverage guard. Its new decision list and projection library are empty. CP70 and CP84 remain available. The proposer can access all new operations. The fully supplied comparison starts with all three scheduled. This is an enriched experiment under strict input access. Supplied counting and translation algorithms put it outside the original no-supplied-mathematics Stage 1 claim.

| Generation | Training batches | Solved / 40 | Permutations / 5 | Training measurement work | Edit adopted afterwards |
|---|---|---:|---:|---:|---|
| 0 | 2 + 1 | 3 | 0 | 14,417,382 | Project and group finite counts across domains |
| 1 | 10 + 10 | 20 | 4 | 6,315,689 | Try the original input for integer minima |
| 2 | 15 + 15 | 30 | 4 | 2,684,568 | Search for translations across integer folds |
| 3 | 19 + 19 | 38 | 5 | 2,450,965 | Move direct evaluation first and increase its requested allowance |
| 4 | 20 + 20 | 40 | 4 | 552,749 | Frozen for comparison |

Every generation recorded zero wrong final answers. The last permutation miss reached the finite counting budget on a 12-coordinate problem. The solver abstained. Replaying the starting and fully supplied states on those same 45 final questions gave 8/40 and 0/5 for the start, and 40/40 and 4/5 for the supplied policy. The observed increase survives a paired comparison with the starting state.

The [adaptive arm](../harness/integrated/results/adaptive/run.json) evaluated changes to its ranking and admission expressions. It kept the original expressions all four times. The [fixed arm](../harness/integrated/results/fixed/run.json) made identical procedure edits. All measured rows, including costs, match between these arms. The verified final digest starts with `f812da279f78`. This experiment provides no evidence that editing the controller helped.

## Confirmation on fresh draws

After training we froze each policy and sampled five further groups of 45 tasks using a second salt. No editing occurred during this check. The [confirmation data](../harness/integrated/results/confirm.json) include each outcome, cost and evidence type. The combined policy was assembled afterwards and replayed on these same exposed draws.

| Policy | Training families / 200 | Permutations / 25 | Wrong | Work across 225 |
|---|---:|---:|---:|---:|
| Starting state | 36 | 0 | 0 | 63,331,025 |
| Learned state | 200 | 24 | 0 | 7,088,256 |
| Supplied policy | 200 | 24 | 0 | 7,175,035 |
| Combined replay | 200 | 24 | 0 | 7,088,256 |

Both leading policies missed the same permutation. All 224 correct learned results were computed and independently graded. None has a kernel-replayed proof. The seed's 36 successes came from checked conjectures. The learned policy used 1.21% less measured solving work than the supplied one. Its adaptive training probes, controller evaluations and replays cost another 56,396,057 units. The small saving has not repaid that cost. Units are deterministic proxies, excluding some interpreter, orchestration and I/O costs. The inherited meter charges some problem operators, including powers, as single steps.

## Exposed old suite

[Original comparison](../harness/integrated/results/history.json) and [combined replay](../harness/integrated/results/combined_history.json) use the 16 literal encodings under the same work cap. In the second report the field `learned` denotes the combined input state. Its digest identifies the policy.

| State | Correct | Wrong | Computed | Checked conjecture |
|---|---:|---:|---:|---:|
| Starting | 2 | 0 | 0 | 2 |
| Learned | 9 | 0 | 8 | 1 |
| Supplied | 12 | 0 | 11 | 1 |
| Combined | 12 | 0 | 11 | 1 |

The learned agenda restricted direct evaluation to integer minima. Restoring it as a fallback recovered A05, A06 and A13. A03, A09, A11 and A15 remained unresolved. The original V114 comparison used a different time limit and evidence standard. This run cannot claim to outperform it.

## Where the capabilities came from

Daniel's necessary-information, elementary-operation and self-application ideas from the [archive charter](https://github.com/badbull643/Psolverproj/blob/main/CHARTER.md) motivated the design. The new code translates selected findings into one working path. It does not import every historical engine.

- [Portfolio](../engine/portfolio.py) interprets ordered B expressions with structural guards and work limits. The full policy tries projection, translation and direct evaluation. CP84's small-case learner can run when these fail. The existential proof route keeps priority. A portion of the budget is reserved for fallback. Original states remain compatible.
- [Finite interfaces](../engine/interfaces.py) expand independent local obligations and additive totals. Following the N-series and V188, equal summaries share continuation counts. The engine searches a finite grammar of B predicates and records counterexamples to proposed deletions. It must check every coordinate at every cut, even for a learned predicate. The acquired rule was `step < last`. Here `last` is the last step that reads the coordinate. Computing read dependencies and checking sufficiency are supplied. The rule is selected by bounded synthesis. A cited counterexample refutes that particular retention rule under the compiler's contract. It does not prove a global lower bound on information.
- [Translation search](../engine/translations.py) tries displacements built from literals and products. Structural checks must establish an invariant predicate and a constant change in the summand. Each residue then contributes an arithmetic progression. A short numerical fit cannot justify a shift. This algebra and the underlying problem operators are supplied.
- [Reflection](../engine/reflection.py) uses failed attempts and expensive successes to select probes. It generalises common guards by replacing differing root or domain symbols with a wildcard. It composes a new decision list, retains verified projection programs and tests alternative B scoring and acceptance expressions. Selection and validation use separate training batches. Each saved state has a parent for rollback. The outer checks on measured gains, errors and budget remain fixed. Probes receive pass or fail only.
- The fixed grammar, cost caps, controller mutation rules, fallback order and verifier are engineering choices. Internal changes in this run were confined to the declared B programs. A synthetic regression test exercises controller replacement. That test is separate from the mathematical results.

## Run and reproduce

From the repository root with Python 3.12, choose fresh output paths. Omit the salt for a new run. The primary script refuses a changed generator and existing output directory. Use `--start` with a saved integrated state for a new series.

```sh
sh tests/run_all.sh
python3 harness/integrated/verify.py
python3 solve.py harness/step1/enc_v188/A01.json --budget 1000000 --reference 313679521
python3 harness/integrated/run.py --out adaptive --rounds 4 --salt cf80bb9f6329f564
python3 harness/integrated/run.py --out fixed --rounds 4 --salt cf80bb9f6329f564 --fixed-controller
python3 harness/integrated/confirm.py --state adaptive/state4.json --salt 75dc8771965df7af --out check.json
python3 harness/integrated/history.py --state adaptive/state4.json --out old.json
python3 harness/integrated/combine.py --state adaptive/state4.json --out combined.json
python3 harness/integrated/history.py --state combined.json --out combined-old.json
python3 harness/integrated/confirm.py --state combined.json --salt 75dc8771965df7af --out combined-check.json
```

The verifier checks stored records, budgets, code fingerprints and lineage. The original results retain the frozen code fingerprint. The verifier recognises the combined-default release separately. This release also avoids submitting the same rejected answer twice. Re-running the campaigns checks the actual execution. In the compact confirmation file the 45 rows per draw are the two training batches in generator order followed by five permutations. Each row stores status, work and evidence type.

## Optional local reasoner

[partner.py](../harness/integrated/partner.py) compares an installed Ollama model alone and assisted on plain-text questions with integer answers. Both arms have the same wall deadline. The assisted model produces a literal mission, then sees ungraded solver candidates before answering. The grader reads the original reference after predictions. Keep the question file local. Use an array such as `[{"question":"How many positive odd integers are at most nine?","answer":5}]`. Substitute the tag of a locally installed model.

```sh
python3 harness/integrated/partner.py --state harness/integrated/results/combined.json --questions questions.json --model YOUR_LOCAL_TAG --out comparison.json
```

The worker and paired protocol were smoke-tested with a scripted stand-in. Ollama was unavailable here. No Qwen performance result is claimed. Model token accounting, model digest capture, reliable general natural-language translation, unrestricted self-rewriting, full archived capability parity, general proofs of new computed answers and sustained improvement of the learning rule remain open.
