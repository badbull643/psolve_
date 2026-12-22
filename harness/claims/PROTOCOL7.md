# Seventh comparison: which supplied pieces matter, and can practice stand in for them?

Frozen before the seed was drawn. The harness fingerprint covers this file, `ablate.py`, the earlier
comparison harnesses it imports, the claims engine, the registry and the boundary.

## Question

The claims route was built from pieces a developer supplied: stages, split-proposing moves, primitive steps
of the deep search, the engine's own copies of the cell arguments, and the outline that files invented moves.
[`engine/supplied.py`](../../engine/supplied.py) lists them as B records. For each removable piece:

1. How many claims does the default engine lose without it?
2. Are those losses about cost, or about capability? The same engine runs again with five times the budget.
3. Does practice with invented moves (the fourth comparison's mechanism) win the lost claims back?

The checker's own arguments, the certificate language and the term semantics are never removed.

## Design

- **Families:** the 28 families of comparisons 1 to 4. The four-variable families of comparison 5 are left
  out, because no arm proves them within this budget.
- **Test set:** 4 claims per family (112), drawn with the seed, in one shuffled order.
- **Practice set:** 2 further claims per family (56), disjoint from the test set, in 3 shuffled orders.
- **Arms,** for the full engine and for each of the 21 removable pieces taken out alone:
  - *cold:* the default deep engine, 200,000 units per claim, no library;
  - *large:* the same at 1,000,000 units per claim;
  - *practice:* in each of the 3 orders, the practice set at 400,000 units with an empty library that keeps
    invented moves, then the test set at 200,000 units with that library, still learning.
  Without the deep search there is nothing to invent from, so that piece has no practice arms.
- **Checks:** every certificate goes to `boundary.certificate.prove` on the original claim, and every verdict
  is compared with the family's known answer. Wrong verdicts and rejected certificates are counted
  separately in every arm.

## Measures

For each piece, against the full engine's cold arm:

- **lost:** test claims the full engine proves and the cold arm without the piece does not;
- **gained:** the reverse;
- **lost at 5×:** lost claims that the large arm without the piece still does not prove;
- **recovered:** lost claims that a practice arm without the piece proves, for each order, and in all three;
- **practice change:** the mean of the three practice arms without the piece, minus the same mean for the full
  engine. This catches pieces that matter only to learning, such as the outline that files invented moves;
- **fired:** how often the piece succeeded in the full engine's cold arm on claims it proved. For moves and
  primitives this counts steps in successful sub-proofs; for cell arguments, successful settlements during the
  search, including branches later abandoned. It describes use, not necessity.

## Reading the result

A piece is **load-bearing** if removing it loses at least one claim that is still lost at 5×. A piece is a
**cost saver** if it loses claims at 200,000 that the large arm proves. A piece is **replaceable by practice**
if every claim it loses is recovered in all three practice orders. A loss of zero means this test set
does not exercise the piece, not that the piece is useless.

This is a diagnostic study with one seed. It ranks pieces for future work. It does not estimate how often
practice recovers a removed piece on unseen families, because the practice set shares families with the test
set.

Any wrong verdict or rejected certificate is a bug to report, whatever else the run shows.
