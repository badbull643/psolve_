# Does learning which move to try first help on new kinds of claim?

Written and frozen, with the engine, before the seed was drawn. `compare.py` records the fingerprint.

**Question.** After practice on four families of claims, does the learned order of moves help on six families it has never
seen? The learner may only reorder supplied moves. Every success is proved again by the boundary from the statement.

**Training.** 24 claims, six from each of `quartic`, `squares`, `residues` and `cubic`, in random order, through the ordinary
hub worker with no reference answers. Each job has 400,000 solve units and up to 200,000 research units. Three
independent training draws give three learned states. All research counts, including failed runs.

**Test.** Learning is frozen. 60 claims, ten from each held-out family: `three` (symmetric inequalities in three variables),
`powers` (two variables, degree 5 to 8), `cubes` (equations in cubes), `forms` (three-variable congruences), `nested` (ranges
that depend on another variable) and `both` (an inequality joined to a divisibility). Another 16 are fresh draws from the
training families. The families, sizes and both caps were chosen by the developer, who knew how the engine works. Held-out
results were not inspected before the freeze.

**Arms.** The same route, caps, moves, sampling and lookahead fallback everywhere. Only the first-stage order differs.

| Arm | First stage |
| --- | --- |
| cold | Supplied default order |
| learned | Learned order, three training draws |
| moves shuffled | The same records with the move names permuted within each kind, three permutations per draw |
| outlines shuffled | The same records reassigned to other outlines of the same kind and level, three per draw |
| lookahead | No first stage |
| hand | An order written by the developer who knows the moves |

**Measures.** Primary: verified claims on the 60 held-out jobs at 50,000 units per claim. Secondary: the same at 200,000 units,
total work including failures, results by family, and the number of later jobs needed to repay training. Repeated training
draws and shuffles are averaged. A wrong verdict is reported separately and would invalidate the run.

**Reading.** Learning helps if the learned arm beats cold and both shuffled controls on the primary measure. If it only ties on
solves but uses less work, say that. If shuffled outlines do as well as learned, the benefit is a favourite move and not
knowledge about obstructions. If `hand` matches or beats it, the learner has recovered what a person could have supplied.
