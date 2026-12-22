# Can the engine invent composite moves and reuse them on later claims?

Written and frozen with the engine before the seed was drawn. `compare4.py` records the fingerprint.

**Background.** After the [third comparison](RESULTS3.md) the developer guessed the menu of moves was the bottleneck. A
probe on two exposed families (`schur`, `quartic3`) showed otherwise: three nested orderings, already a primitive split,
prove both. The greedy search never chose them. Two changes follow, and neither touches the boundary:

1. **Deep search (supplied).** At a stuck cell, try every ordering, cut at 1 and stride by 2 (plus the supplied residue
   moves on remainders and equations), depth first to depth 3, until every cell below settles. It runs after the greedy
   stage with half of what remains.
2. **Invented moves (learned).** A proof found by deep search, written with axes as ranks among each cell's live axes, is
   stored as a template keyed by the outline of the obstruction it solved. On later claims, a matching template's step is
   tried first at each node, and if one matches the first obstruction, deep search runs before the greedy stage with a
   third of the allowance.

A template only reorders the search. The boundary proves every result again from the claim.

**Stream.** Each arm meets the 60 claims of a set one after another, at a fixed cap per claim, in five random orders. No
answer key is used.

| Arm | What it keeps between claims |
| --- | --- |
| cold | Nothing. The greedy search of the earlier comparisons |
| deep | Nothing. Deep search added |
| **invent** | Templates from its own earlier proofs in this stream |
| scrambled | Templates of the same shape whose every step was replaced at random, used the same way |
| invent after exposed | The library left by its stream through the exposed set, same order index |

**Sets.** **New**: ten claims each from `schur2`, `cyclic4`, `muirhead5`, `amgm3z`, `falsesym` and `divides4`. No arm was run
on these. Their expected verdicts were checked by brute force only. **Exposed**: 60 fresh draws from the families of the
third comparison, including the two probed. **Familiar**: 16 fresh draws from the training families. Caps of 50,000 and
200,000 units per claim.

**Questions**, on the new set at 200,000 units:

1. *Supplied search.* Does `deep` verify more than `cold`? This is not learning.
2. *Invention.* `invent` helps if its mean exceeds both `deep` and `scrambled`, and no order falls below `deep`.
3. *Transfer.* Do templates from the exposed families help: does `invent after exposed` exceed `invent`?

Any wrong verdict invalidates the run.
