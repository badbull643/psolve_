# Twelfth comparison: aiming at a boundary argument the engine never had

Frozen before the seed was drawn. The fingerprint covers this file, `compare12.py`, the boundary and engine files of
the tenth comparison and everything it covers, and `compare5.py`.

## The new argument

The boundary gains a fourth way to settle a sign: **weighted AM-GM allocation** (`boundary/box.py`, `Box.amgm`). For
t ≥ 0 and weights wᵢ ≥ 0 summing to one, Σ wᵢ t^(eᵢ) ≥ t^m when m = Σ wᵢ eᵢ. Each negative term c·t^m is paid for by
giving c·wᵢ of the coefficient of t^(eᵢ) from two or three positive terms, and what is left must pass the termwise
bound. It tries at most 4,000 combinations per call and at most 12 positive terms. On 4,000 random polynomials, every
"yes" was nonnegative on a grid of the cell. `box.explain` returns its allocation as a witness.

The engine has no copy of this argument. `claims.MISSING` names it, and only a substitute can fill its slot.

## Question

Can the engine learn to aim at an argument it never had? The ninth to eleventh comparisons rebuilt pieces the engine
had lost, from yes or no answers. A first look showed that the existing vocabulary learns almost nothing from yes or no
answers about AM-GM. So this comparison adds a second way to learn: from the boundary's reasons.

## The engine's step

Practice is 2 claims from each of 16 families at 200,000 units: `amgm`, `amgm3z`, `muirhead5`, `quartic3`, `quartic`,
`powers`, `cyclic4`, `schur2`, `three`, `fourth3`, `quartic1`, `muir3`, `falsesym`, `squares`, `residues`, `nested`.

1. **Ask with reasons.** In the AM-GM slot the engine asks the boundary, paying for each question, and keeps the
   allocation whenever the boundary settles by AM-GM.
2. **Learn patterns.** Each allocation becomes a pattern of exponent offsets and weights, closed under permutations of
   the coordinates. The 64 most frequent are kept. Every pattern is a valid AM-GM step, so a "yes" from patterns is a
   true statement, though the boundary's own search may not find the same allocation. A size guard is learned from the
   witnesses: patterns are tried only on polynomials with no more negative and positive terms than any the boundary
   settled this way.
3. **Audit.** Practice runs again with the patterns, checking each "yes" with the boundary. Patterns used in a "yes"
   the boundary did not confirm are dropped.
4. **For comparison**, the existing learner (`learn` and `grow`) is trained on the same yes or no answers.

## Test

3 claims from each of the 16 families (48), disjoint from practice, at 200,000 units, with the default deep engine
and every supplied piece in place. Arms:

- **no slot:** the engine does not aim at the new argument (the engine before this change);
- **asking:** a paid question to the boundary every time;
- **vocabulary:** the test learned by the existing learner;
- **patterns:** the audited patterns with their size guard, no questions;
- **random patterns:** valid AM-GM patterns of the same sizes and weights with random offsets, same guard.

## Pilots

Three pilots used seed 23. The first had pattern checks costing more than they saved (30 proved against 39 with no
slot); indexing patterns by offset gave 32, and the learned size guard gave 38 against 39 with 18% less work, gaining
one `muir3` claim and losing two `fourth3` claims near the cap. Asking gained one `quartic3` and one `muir3` claim with
no loss. The design was frozen at that point, and this run tests it on a fresh draw.

## Questions

1. Do patterns prove more claims than no slot?
2. Do patterns prove more claims than the vocabulary test?
3. Is no certificate in the patterns arm rejected?
4. Do patterns gain at least half of what asking gains over no slot?
5. Do patterns prove more claims than random patterns?

Any wrong verdict is a bug to report. A rejected certificate is a possible outcome in the learned arms.
