# Can the engine build new moves out of moves it invented?

Written and frozen with the engine before the seed was drawn. `compare5.py` records the fingerprint.

**Background.** In the [fourth comparison](RESULTS4.md) invented moves only reordered deep search. Here a stored move can
also be applied as a single step of the search, with its ranks rotated over the cell's live axes. The cells it leaves open
are searched with one less level, and the whole proof is stored as a new move. A move found this way contains earlier ones.
The boundary did not change.

**Development.** The mechanism was tried on one claim, four-variable AM-GM, after learning on three exposed three-variable
claims. Composition proved it in 787,736 units. Without composition the search ran out at 5,000,000. AM-GM is excluded below.

**Streams.** Each learning arm first meets a *curriculum*: 30 fresh draws from the exposed three-variable families `schur`,
`quartic3`, `schur2`, `cyclic4`, `muirhead5` and `falsesym`, at 400,000 units per claim. It then meets the *new* set at
2,000,000 units per claim, keeping its library. Three random orders of each set. No answer key is used.

| Arm | Library | Composition | Curriculum |
| --- | --- | --- | --- |
| cold | none | no | no |
| deep | none | no | no |
| invent | own templates | no | yes |
| **compose** | own templates | yes | yes |
| compose scrambled | same shapes, steps replaced at random | yes | yes |
| compose alone | own templates | yes | no, starts empty on the new set |

**New set.** Ten claims each from `muir4`, `maclaurin4`, `pairs4`, `power4`, `false4` (four variables) and `muir3`
(three variables). No arm was run on these. Their expected verdicts were checked by brute force only.

**Questions**, on the new set:

1. *Composition.* `compose` helps if its mean exceeds both `invent` and `compose scrambled`, and no order is below `invent`.
2. *Bootstrapping.* Without a curriculum, does `compose alone` exceed `deep`?

Any wrong verdict invalidates the run.
