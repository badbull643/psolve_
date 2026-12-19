# Which parts of PSolver can it change?

Scope is the [solver at bbc3df0](https://github.com/badbull643/psolve_/tree/bbc3df07f261e32fdc506b179704c7a142ea87b7), its opt-in invention and discovery routes, and the training procedures that can change state. The [research direction](RESEARCH.md) explains why we care. The older [lineage audit](AUDIT.md) covers the archive.

**The biggest restriction is who gets to define the next search problem.** The engine can edit an agenda, fit a polynomial or compose a Boolean program. The developer still decides which observations exist, which failures trigger which constructions and what counts as a satisfactory replacement. A useful starting point is to expose one of those decisions to the engine while keeping its independent safety check.

## What the engine can actually edit

The combined [state](../harness/integrated/results/combined.json) has 22 named entries. Running [the inventory](../harness/framework/trial.py) distinguishes two separate training paths.

- [Single edits](../engine/improve.py) produce 75 neighbours targeting 20 entries in this state. Many change a numeric constant. The symbols inside the projection book are outside those edit operators. The route permutation covers the legacy registry. [Entry](../engine/entry.py) inserts the portfolio and invention routes separately.
- [Reflection](../engine/reflection.py) constructs schedules from nine procedure forms. It can retain a checked projection predicate from a successful probe. It compares 13 ranking and admission pairs including the incumbent when controller editing is enabled. The grammar, probing strategy, validation criterion and final choice among controllers are supplied Python. The [integrated comparison](INTEGRATED.md) found no benefit from controller editing there.
- [State derivation](../engine/state.py) records a parent digest. A harness can reload a saved parent. Ordinary solving does not run these training loops. Passing `--memory` updates a separate operation library. It does not edit the procedure grammar or the code that proposes edits.

These counts describe available edits at one state. They say little about the usefulness of those edits. The typed agenda accepts evaluation, translation and finite folds. It cannot schedule an arbitrary new procedure from a discovery report.

## Inventory of the active mathematics

“Visible” means available as data to the relevant engine procedure. A developer being able to read the Python source is a different capability. Each row separates a supplied dependency from what the engine can construct and where the evidence stops. Unless specified, necessity of the supplied algorithm remains untested.

| Component and supplied dependency | Visible or constructed | Replacement and generalisation |
|---|---|---|
| [B objects](../engine/psolve/base_objects.py) and [input evaluation](../engine/own_cases.py). Interning, binding, finite domains, arithmetic and partial evaluation | Task trees, programs, values and selected evaluation options | The engine can change some enumeration and operand orders. The interpreter implements their meanings. Keep external task semantics fixed. |
| [Existential proofs](../engine/psolve/hypersection_discovery.py). Hypergraph construction, search operators and [proof replay](../engine/psolve/scoped_proof.py) | Witnesses, sections, cross projections, credit and a reusable book | Search can add and reuse programs for related existential claims. Proof acceptance remains independent of those proposals. |
| [Small cases](../engine/small_cases.py) and [sequence learning](../engine/knowledge.py). Parameter sweeps, [stream strategies](../engine/psolve/b_streams.py), coverage and holdout logic | Observed sequences, abstracted B programs, wins, expenses, thresholds and scheduling values | Training can change the library and several guards. Predictions remain conjectures. A short matching prefix can hide a later change. |
| [Portfolio](../engine/portfolio.py). Guard grammar, procedure meanings and work reservations | Guards, order, limits, projection book, ranking and admission expressions | Reflection can compose a schedule and propose controller edits. The [transfer comparison](INTEGRATED.md) tests schedule reuse on permutations. |
| [Finite projection](../engine/interfaces.py). Clause scopes, last reads, additive summaries and merging equal states | Comparisons over step, position, frequency and last read | The predicate can be synthesised and saved. The production grammar cannot quantify over a list of reads. See the first diagnostic below. |
| [Translation](../engine/translations.py). Displacement candidates, structural invariance and arithmetic progression summation | A displacement and increment on a particular input | The agenda can vary search depth. There is no proposal to replace the invariance argument. |
| [Repair dispatch](../engine/invention.py). Failure strings, recognised input shapes, repair queue and work split | Failure evidence, candidate trees, accepted expressions and counterexamples | Later runs can prioritise expressions by digest or rebuild coefficients. There is no learned dispatch rule for a new kind of failure. |
| [Finite repairs](../engine/invent_finite.py). Adjacent order symmetry and dominance under common continuations | A rank summary or comparison selecting the better score | The local expression varies. The order proof and method of merging states are supplied. |
| [Conflicts](../engine/invent_conflicts.py). Binary conflict tables, forbidden triples and branch search | Collision signatures or a generator of forbidden choices | A candidate is tested against the compiled conflicts. This does not establish transfer of the graph construction. |
| [Reciprocal maps](../engine/invent_pairs.py). Involution recognition, graph extraction and a search for a narrow elimination order | A coordinate expression built from local features and multipliers | The order can change with the input. The graph representation and solver stay fixed. |
| [Runs](../engine/invent_runs.py). Grouping repeated symbols, residual state and induction conditions | A polynomial for debiting a run | A verified expression can be tried on a different sequence constraint. See the [09 to 14 comparison](../harness/invention/README.md). |
| [Summation](../engine/invent_sum.py). Stride search, polynomial degree, sample basis, rational fitting and difference checks | A polynomial summation operator with exact coefficients | Compatible coefficients can transfer. A change in degree can require a new fit. The engine inherits the algebra used to justify the fit. |
| [Inverse images](../engine/invent_image.py). Shell enumeration and a coefficientwise lower envelope | A polynomial cutoff | The supplied verifier already computes the target envelope. Compare with using that envelope directly before crediting synthesis. |
| [Set programs](../engine/mask_programs.py). Boolean gates, truth tables, screening and size limits | Executable B circuits, dependencies, origin and cost | Earlier circuits can be substituted into new ones and checked. Compare with direct predicate execution and include practice work in [transfer trials](DISCOVERY.md). |
| [Integer pairs](../engine/mask_relations.py) and [reciprocal assignments](../engine/mask_cover.py). Affine clipping, residue masks, exact covers and graph splitting | Assignment masks and conflict relations derived from the input | The two interpreters can share a circuit. No corresponding edit replaces either counting algorithm. |
| [Partition input](../engine/partition_input.py). Equality extraction, lexicographic syntax, group checks and side-condition invariance | Coordinate identifications, permutations and local tables | Different maps can instantiate the same verified argument. The engine has no grammar for proposing a different group argument. |
| [Partition fitting](../engine/partition_search.py). Closure, orbit equations, rational elimination and ranking | Selected joins, separating witnesses and a weighted B expression | Coefficient recipes can be rechecked on another task. The finite space of possible joins is already built before selection. See the second diagnostic. |
| [Quotient counting](../engine/partition_count.py). Substitution, local tables, boundary states and additive totals | Reduced counts and their dimensions | The counter uses a handwritten last-read test independently of the projection book. Replacing one predicate in the portfolio will not change this counter. |

## Diagnostic 1. Is the learned retention rule doing the mathematical work?

The production compiler computes the last step that can read a coordinate. Its verifier requires exactly `last[i] > k`. The combined book contains `step < last`. Selecting that expression is real bounded search. The supplied feature and the verifier already express the crucial insight.

Consider two problems with just one pairwise constraint. In one it reads positions 0 and 1. In the other it reads 0 and 2. Immediately after step 1, position 0 has frequency one in both. The inputs (step, position, frequency) are identical. The first problem can discard position 0. The second still needs it. **No function of those three scalars can reproduce the exact decision in both cases.** Extra search time cannot fix this collision. Keeping an extra value is safe, though potentially expensive.

The [experimental alternative](../harness/framework/projection.py) exposes the positions sharing a constraint and allows quantification over them. Its critic simulates deletions and checks that every scheduled read is available. It permits extra retention and minimises the total number of retained coordinates. A rule that keeps a value while any peer lies ahead has the same effect as the last-read test. Every future clause through that value has a later peer, and every such peer witnesses a future clause.

This establishes an alternative way to express the decision. The developer still supplied clause extraction, the peer relation, the grammar, the safety criterion and the objective. The ordinary proposer cannot yet introduce those features. The unchanged compiler also still builds its last-read table, even when the experimental candidate cannot access it. The intervention tests information available to the program.

## Diagnostic 2. Does the solver need guided selection of joins?

The [partition comparison](../harness/framework/partitions.py) separates three contributions. The input compiler supplies the group and counting argument. The closure supplies possible combined groupings. The selector decides which groupings to activate. A comparison with single tests alone changes both access and selection.

The additional control makes every distinct column available to the existing fitter immediately. Compare it with guided search for both coverage and cost. If they tie on coverage, gains over single tests support making joins available. An efficiency advantage or an explanation of why the former columns failed is a separate benefit. The supplied average is also a useful control for ordinary weak symmetry. Strict comparisons and block matches test different obligations.

## Reproduce and continue

The [protocol](../harness/framework/README.md) explains the controls and work accounting. These commands print the comparisons locally. Each projection draw repeats the same practice problem. Count that expense once per run. Related draws can repeat individual inputs. The first partition salt revisits the earlier development draw.

```sh
for seed in 3125912994 2010601219 693799814
do
  python3 harness/framework/trial.py --seed "$seed"
done
python3 harness/framework/partitions.py --salt ac47d474a1b50fa8
python3 harness/framework/partitions.py --salt framework-repeat-1
```

**Follow-up. [Can the engine choose the missing observation?](OBSERVATIONS.md)** Give a proposer a pair of conflicting decisions and access to the original clause scopes. Let it construct a distinguishing observation using general operations such as filtering, collecting and comparing. Keep the read-safety check independent. Compare with the supplied last-read feature, the supplied peer list and equal-budget search without collision guidance. Freeze the resulting expression and try it in the separate quotient counter. Include unsuccessful proposals, training and execution costs. An improvement in feature construction would still leave open whether the engine can improve the proposer itself.
