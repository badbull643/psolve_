# What does the supplied last-read feature buy?

This is a diagnostic for the finite counting procedure in [interfaces.py](../../engine/interfaces.py). It isolates one component of the [framework audit](../../docs/FRAMEWORK_AUDIT.md). The production solver is unchanged.

## Protocol

Use Python 3.12 or later in the repository root. Supply any integer seed to reproduce a particular draw.

```sh
python3 -m unittest -v tests.test_framework
python3 harness/framework/trial.py --seed 177
```

Freeze the procedure and templates before choosing the evaluation seed. The script prints the actual state digest, the number of editable entries and alternatives from the two proposers, the practice expression and aggregated evaluation results. The example seed above is for convenience. The script never writes a book, state, prediction or grade to the repository.

- Construct one ungraded practice sequence with an irregular pattern of pairwise exclusions. Run relational search once, then freeze its selected expression. Report this work separately.
- Generate five problems each on binary sequences, binary functions, subsets and three-colour assignments. The first three domains range from 11 to 19 coordinates, the last from 8 to 12. Functions use triple exclusions, sequences and subsets use pair exclusions, and colours use unequal pairs. All share local constraints. Their scopes are sampled within a window of two to four positions. The test probes transfer across syntax and arity within this structure.
- Run the same forward fold on each instance under each condition. Use the existing compiler, variable order, value interpreter, state merging, arithmetic and work meter. Allow one million units per invocation, starting with the parsed task. Exclude input parsing, state loading, orchestration and independent grading. There is no portfolio fallback, reference input, checker submission or feedback during selection. This is a component cost comparison. It gives no end-to-end solve rate.
- After all predictions, check the answers by enumerating the original assignments. Print refusals, budget overruns and wrong answers separately when present. Count work on every attempt. Fail on any wrong answer. Compare transfer with repeated search both before and after paying for practice. Compare both against direct use of the supplied rule.
- Treat the templates as exposed. A change of seed samples related problems. The controls are supplied by the researcher. Only the selected predicate comes from the experimental search.

## Conditions

| Mode | Intervention |
|---|---|
| retain | Keep every assigned value. This uses the existing fold without projection. |
| direct | Use the handwritten comparison with the last step reading a coordinate. |
| book | Use the existing solver with its combined state's learned predicate tried first and rechecked. |
| cold | Run the existing synthesis procedure with an empty predicate library. |
| hidden | Withhold the last-read input from the scalar grammar. Require the exact decisions of the original contract, reconstructed from clause scopes. |
| safe | Use the same reduced grammar and permit any plan that supplies all inputs when read. Minimise total stored coordinates over cuts. |
| relations | Keep the safety check and objective. Add comparisons quantified over positions that share a clause with the coordinate. |
| transfer | Use only the expression selected on the practice sequence. Recheck every scheduled read, with no refit or fallback. |

The scalar grammar tries a constant-false comparison followed by equality, less-than and less-than-or-equal on ordered pairs of distinct inputs among step, position and frequency. There are 19 forms. The extension adds 36 forms using either quantifier, either operand order and one comparison between a scalar and a peer position. Ties favour earlier programs. All candidates run through the existing B interpreter.

The shared compiler still calculates its usual last-read table. The four experimental conditions omit it from the search and from the execution environment of the candidate programs. The hidden critic tests exact labels at every assigned position even after a simulated deletion. The safety critic instead simulates the chosen deletions irreversibly. It checks each clause when its final coordinate is assigned, before that step's deletion. Thus a safe rule can retain extra values. Only the relational and transfer conditions expose peer lists. Constructing these lists and simulating candidates incur work charges. The meter is a proxy, with different interpreter costs for Python and B.

See [projection.py](projection.py) for the intervention and [trial.py](trial.py) for the draw, state inventory and independent grading.

## Does the choice of partitions matter?

Run the [partition comparison](partitions.py) separately with the same Python environment.

```sh
python3 harness/framework/partitions.py --salt example
```

Use the same salt as a prior representation trial to revisit its exposed inputs, or choose another value for related cases. The [original templates](../representations/draw.py) generate 16 instances. The exposed necklace case is reported separately. This comparison starts directly at the representation procedure with an empty library. All four conditions receive the same million units after parsing. They share the compiler, group reasoning, full closure, identity checks, rational arithmetic and subproblem counter. Grade predictions after all runs, using the [independent references](../representations/reference.py) and the earlier necklace reference. The arithmetic audit runs outside the solver meter.

- `average` uses the supplied average over a group.
- `single` fits only on the identity and original tests.
- `search` can activate additional joined tests on failure. It records a separating witness for each extension.
- `all` exposes every distinct column to the original iterative fit immediately. A scoped experimental override changes only eligibility metadata before the fit. The original partitions, their order in the matrix and all equations are retained. With all columns eligible, the existing sorting rule gives priority to fewer free coordinates. This control retains counterexample fitting and omits the separate step of extending the basis with witnesses.

Compare coverage and work. A gain over `single` establishes an advantage from having access to joins on that draw. Compare against `all` before crediting the strategy that chooses joins. The latter comparison also includes differences in elimination cost and tie ordering. It cannot establish that a particular selection rule is necessary.
