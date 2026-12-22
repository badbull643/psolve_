# Can the engine search for whole strategies and transfer them to new kinds of claim?

Written and frozen with the engine before the seed was drawn. `compare2.py` records the fingerprint.

**Question.** After practice on the same four families as the [first comparison](PROTOCOL.md), does a strategy found by
search help on six families nothing has been run on? A strategy is a list of rules from features of a stuck polynomial to
moves. Search scores strategies by the covers they finish, never by an answer key. When the practice claims are all solved,
the engine makes harder ones by changing variables and keeps those it cannot finish. Every result in the test is proved
again by the boundary.

**What the developer knew.** The first comparison showed that three-variable claims were the hardest and that a rule
switching moves on a power of 1 helped. The variable changes, features and rule grammar were designed after that. The six
new families were fixed in the same freeze, and no arm was run on them. Their expected verdicts were checked by brute force
only.

**Training.** Three draws of 24 claims from `quartic`, `squares`, `residues` and `cubic`, as before, through the hub worker
with 400,000 solve and 200,000 research units per job. Then, from each trained state, three strategy searches of
40,000,000 units each.

| Arm | Change from the trained state |
| --- | --- |
| cold | Nothing learned |
| first-move | The previous learner alone |
| **strategy** | Search with proposals from failures and selection by finished covers |
| blind proposals | Rules drawn at random, same selection |
| random selection | Proposals from failures, children accepted by coin flip after full evaluation |
| exposed rule | The rule found by inspection last time, written by hand. A ceiling, not a competitor |

**Test.** Learning frozen. **New**: 60 claims, ten each from `fourth3`, `amgm`, `falsewide`, `squares3`, `divides2` and
`nested3`. **Exposed**: 60 new draws from the six held-out families of the first comparison, whose results were inspected.
**Familiar**: 16 new draws from the training families.

**Measures.** Primary: verified claims on the new set at 200,000 units per claim, averaged over draws. This cap was chosen
because the default order already saturated at 50,000 in the first run. Secondary: 50,000 units, the exposed and familiar
sets, results by family, training cost and break-even.

**Reading.** Strategy search helps if `strategy` beats `cold`, `first-move` and `random selection` on the primary measure. If
`blind proposals` does as well, guidance from failures adds nothing. Any wrong verdict invalidates the run.
