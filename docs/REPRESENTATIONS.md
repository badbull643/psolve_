# Searching for a counting representation

Suppose three comparisons ask whether adjacent blocks match. Knowing the count for each comparison in isolation can leave the question “how many objects satisfy exactly one comparison?” unresolved. Objects can satisfy several comparisons at once. PSolver can introduce counts for simultaneous matches, justify why it needs them and build an exact expression for the answer.

This is part of the discovery experiment. The standard solver and the earlier `--invent` mode keep their defaults.

## Try it

From the repository root, compare the earlier discovery solver with the new search on a known development mission.

```sh
python3 solve.py harness/invention/missions/16.json --representation off --budget 1000000 --max-submissions 0
python3 solve.py harness/invention/missions/16.json --discover --budget 1000000 --max-submissions 0
```

With zero submissions, look at the first candidate in `routes`. The boundary does not grade it. Use the [paired experiment](../harness/representations/PROTOCOL.md) for independent grading and the averaging, single-test and transfer controls.

Use `--memory FILE` to carry a library across calls. The CLI adds checked coefficient recipes after computing a candidate. Each recipe contains an origin digest, a program identifier, the goal and rational coefficients. A later problem supplies its own partitions and counts. Each proposed expression must reproduce its identifier and pass the new equations. The order and number of columns matter, so even a mathematically related problem can miss reuse.

In Python, call `solve.run` with a dictionary from `mask_programs.memory()` as the `memory` argument to opt in. The optional `representation` argument selects `off`, `average`, `single` or `search`. To update a library explicitly, use `mask_programs.learn(book, report)` after prediction.

## Where the representation comes from

1. The [input compiler](../engine/partition_input.py) extracts equality tests on coordinates of a sequence, function or colouring. Each test identifies positions that must have the same value. A whole block match can identify several pairs. The compiler also handles certain lexicographic comparisons with rearrangements, local conditions and sums.
2. The [search](../engine/partition_search.py) forms the finite set of partitions obtained by combining those tests, including the empty combination. A partition defines a new counting problem with one variable per block. Its indicator is one precisely when all positions in each block agree. Different blocks may still have equal values.
3. The solver first tries to write the desired result as a linear combination of the original indicators and the constant one. It runs candidate B expressions against exact equations and refits on failed rows. When those columns are insufficient, elimination finds a weighted combination of rows where every active column vanishes and the required result is nonzero. This rules out every linear expression in those columns on the recorded system. The solver adds a combined test with a nonzero value on that same witness and repeats.
4. The [counter](../engine/partition_count.py) evaluates only subproblems with nonzero coefficients. It substitutes one coordinate per block into local truth tables. At each assignment it keeps the partial sums and the values needed by later constraints, merging states that agree on both. The verified B expression combines the resulting counts.

The search builds the entire finite space of possible joins up front. Only the choice of which columns to use in the fit is driven by failures. The supplied ranking favours shorter combinations and then fewer free coordinates. The ranking makes no guarantee of the cheapest representation.

## Why the equations are sufficient

For a particular word, combine all the original equality tests it satisfies. The resulting partition forces exactly those original tests. Any additional test it forced would also have been true of the word. This determines every joined test too. Checking all such symbolic rows therefore covers every word, including words with extra coincidences. Some rows may be impossible over a small alphabet or under the side conditions. Checking them can rule out shortcuts valid only on a particular input.

For lexicographic selection, the input must give comparisons against a complete group of coordinate permutations after adding the identity. The compiler checks the comparison order and prefix, bijectivity, closure, and invariance of local tables and sums. The search checks closure of the partition space and invariance of the equality filters.

Each equation now sums a row over all relabellings. With ties allowed, a minimum occurs once for each permutation fixing the word. With strict comparison it occurs once if only the identity fixes the word, and zero times otherwise. Failed filters contribute zero. Summing these equations over all permitted words counts each word equally often because each relabelling is a bijection. Cancelling that common multiplicity gives the requested count.

## What is supplied

The parser, group argument, equality partitions, linear search space, elimination, ranking, dynamic program and validation rules were written by the developer. PSolver chooses partitions within this family, constructs a return expression and can reuse that expression. It does not create the interpreter or change the learning algorithm. This experiment belongs to the discovery track in [the baseline](BASELINE.md).

The limits include zero-based coordinates, at most 96 positions, 16 symbols, 96 distinct permutations and 128 partitions. The work budget can bind earlier. The route declines unsupported syntax, incomplete actions and side conditions whose invariance it cannot establish. Work units are implementation estimates.

Inspect `evidence.details.partition_system` for the rows, primary columns and witnesses, `evidence.operations` for candidate failures and coefficients, and `evidence.details.quotients` for subproblem dimensions and counts. The [audit](../harness/representations/audit.py) checks joins, witnesses, coefficients and arithmetic conditional on the recorded system. Independent enumeration checks generated final answers. These are computed answers. A proof covering the whole compiler and counter remains open.
