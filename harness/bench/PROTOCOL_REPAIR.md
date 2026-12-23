# Protocol: proof templates repaired by step

Frozen before the seed is drawn. The fingerprint of the files listed in `repair.py` (`FILES`) is recorded in the
results; the seed is drawn after this file is committed to the working tree, from the operating system's random source.

## What is tested

A checked proof of a claim is turned into a template: its skeleton (rules, references, and the monomials of every
polynomial) and its slots (coefficients), fitted as functions of the claim's numbers ([`engine/replay.py`](../../engine/replay.py)).
A template writes a whole proof for a new claim of the same shape with no search. That proof can be wrong. The
boundary's report on a rejected step says which step failed; repair proves only that step again with the prover's
search, or the nearest step above it whose statement is known, and keeps every step that checked.

## Claims

Seven families (`FAMILIES` in `repair.py`), each with the reason its answer holds written beside it:
square_floor, dominate, dominate_square, shifted_cube, even_product, no_square and cancel. Training: 6 claims per
family with small numbers. Test: 3 rounds of 4 claims per family with large numbers, no claim repeated.

## Arms, on the same test claims

- **search**: the prover's search, with the witness library trained on the training claims.
- **retry**: each template's proof checked as written (up to 3 templates); if none checks, the search from the start.
- **repair**: as retry, but rejected steps and holes are proved again by search, cheapest repair first, before
  falling back to the search from the start.
- **learn**: as repair; every checked test proof also teaches the templates, and the templates' records (how often
  their proofs checked as written) order them. Templates carry over from round to round. The other arms keep the
  trained templates.

Work: 10⁶ units a claim. Writing a template's proof costs one unit per 40 characters; searches cost what the prover
counts. Every check by the boundary is counted, accepted or rejected.

## Questions, and the rule for each answer

1. **Reach.** Does repair verify more test claims than search, and more than retry? Yes if its count is higher.
2. **Cost where both succeed.** On the claims that both search and repair verify, is repair's total work lower? Yes
   if lower.
3. **Repair against restart.** On claims where no template's proof checked as written, does repair verify more than
   retry, and with less median work on those claims? Answered by the two numbers.
4. **Learning from failure.** In the learn arm, are rejected checks in round 3 fewer than in round 1? And are the
   learn arm's rejected checks in rounds 2 and 3 together fewer than the repair arm's? Each yes or no.
5. **Soundness.** No accepted proof may be wrong: every answer is the boundary's verdict on a checked proof, compared
   with the expected answer. Any wrong answer fails the whole run.

## Pilot notes (seeds 1 and 2, before freezing)

The pilot found and fixed, in this order:

- Holes from statement slots that cannot be fitted escalated repairs up to the witness step. Fixed by deriving each
  premise's statement from its consumer's (`derive`): the claim's own numbers then reach every determined statement.
- Repairs inside residue cases cost as much as a whole search, because the prover did not use an equation hypothesis
  x = t. A substitution tactic was added to the prover (`substitution`).
- Repaired proofs did not join their templates because step ids and fresh names differed. Proofs are now renamed
  canonically (`canonical`) before learning.
- One expensive climbing repair could take the whole budget. Repairs now go cheapest first across candidates (height
  0, then 1, ...), each search for a step taking at most a quarter of the work left.
- A rejection at a guessed justification (a fit with no row to spare) now marks the same rule's other guessed
  justifications for repair before the next check, and holes are repaired before any check is spent.
- Justifications (multipliers, squares) are refitted from the step's own derived statement when the fit in the claim's
  numbers fails or is a guess (`local`).
- In the learn arm, templates are ordered by how often their proofs checked as written.

Pilot totals (seed 1 / seed 2), verified of 84: search 60 / 60, retry 70 / 66, repair 78 / 78, learn 78 / 78, none
wrong. Learn arm rejected checks by round: 20, 5, 3 / 20, 18, 10; repair arm: 12, 10, 12 / 17, 13, 13. So the
pilot expects yes for questions 1 and 2, a learning effect by round 3, and that learning costs extra rejections in
round 1.
