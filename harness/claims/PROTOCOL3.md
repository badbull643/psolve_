# Is strategy search stable, and can the engine improve its own practice generator?

Written and frozen with the engine before the seed was drawn. `compare3.py` records the fingerprint.

**Background.** In the [second comparison](RESULTS2.md) strategy search raised the mean on new families, but one draw of
three fell below no learning and two draws regressed on remainder problems. Self-made practice produced the only new
capability. Three changes were made after seeing those results:

1. **Guard.** A child must finish every practice claim its parent finished. Rules that never fired on practice are dropped.
2. **Agreement.** Three members search on different two-thirds of the practice pool. The solver follows a learned first
   move only when at least two members choose it.
3. **Bounded share.** At solve time the learned order gets a third of the allowance, then the learned first-move order
   without the strategy gets the next share, then lookahead. The previous arm keeps its old half-and-half schedule.

A fourth change lets the engine change how it learns: the generator of harder practice is searched. A candidate generator
trains a guarded strategy on half the pool and is scored on the other half plus variants of it made by a fixed reference
generator. This reference is supplied knowledge about what "harder" means. No answer key or test claim is used.

**Training.** Five draws of 24 claims from `quartic`, `squares`, `residues` and `cubic`, through the hub worker with
400,000 solve and 200,000 research units per job. From each trained state, each learning arm gets 30,000,000 units of
search.

| Arm | What the 30 million units buy |
| --- | --- |
| cold | Nothing learned |
| first-move | Nothing more: the learner from the first comparison |
| previous | One unguarded search, as in the second comparison, without the bounded share |
| **stable** | Three guarded members, 10 million each, with agreement and the bounded share |
| **generator** | 15 million to choose a generator, then three guarded members with it, 5 million each |
| random generator | The same 15 million spent on generator candidates, but each one accepted by coin flip |

**Test.** Learning frozen. **New**: 60 claims, ten each from `schur`, `quartic3`, `cubes3`, `divides3`, `nestmix` and
`quartic1`, families that no arm has been run on. Their expected verdicts were checked only by brute force. **Previous**:
60 fresh draws from the six families of the second comparison, whose results were inspected. **Familiar**: 16 fresh draws
from the training families. Caps of 50,000 and 200,000 units per claim.

**Question 1, stability.** `stable` passes if, on the new set, (a) its mean at 200,000 exceeds cold, (b) no draw is below
cold at either cap, and (c) no family's mean is more than one claim below cold at either cap. The same test is reported for
`previous`.

**Question 2, learning how to learn.** Read only if `stable` passes. `generator` helps if its mean on the new set at
200,000 exceeds both `stable` and `random generator`, and it passes (b) and (c) itself.

Any wrong verdict invalidates the run.
