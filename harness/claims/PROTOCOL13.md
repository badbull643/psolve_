# Thirteenth comparison: a cheaper pattern check for the AM-GM slot

Frozen before the seed was drawn. The fingerprint covers this file, `compare13.py`, and everything the twelfth
comparison's fingerprint covers.

## Question

In the [twelfth comparison](RESULTS12.md), AM-GM patterns learned from the boundary's reasons won every `muir3` claim
that asking won, but lost two claims near the cap, which was attributed to the cost of checking patterns. Two changes
aim to make the check cheaper without changing what it says:

- **Memory.** An allocation depends only on the polynomial. With memory on, it is computed once per polynomial within a
  claim, and each later visit pays for a lookup and the termwise check on what is left.
- **A feature guard.** From the polynomials the boundary settled by AM-GM in practice, the engine learns the range of
  five features: negative terms, positive terms, degree, largest exponent and variables used. Patterns are tried only
  inside that range, so no settled example from practice is excluded.

## The engine's step

As in the twelfth comparison: ask with reasons on 2 practice claims from each of its 16 families, learn patterns, a size
limit and the feature guard, audit the patterns (now with memory and guard), and drop patterns used in a "yes" the
boundary did not confirm.

## Test

3 claims from each of the 16 families (48), disjoint from practice, at 200,000 units. Arms:

- **no slot** and **asking**, as before;
- **first patterns:** the twelfth comparison's check (size limit, no memory) with the audited patterns;
- **cheaper patterns:** the audited patterns with memory and the feature guard;
- **random cheaper:** valid random patterns of the same shapes, with memory and guard;
- **cheaper, nothing blamed:** every pattern found, before the audit, with memory and guard. This is a diagnostic.

## Pilot

One pilot with seed 31 ran every arm except the diagnostic. Cheaper and first patterns proved the same 41 claims with
the same work, against 40 with no slot and 43 asking; both lost one `three` claim. Tracing that claim showed that with
every pattern found in practice, one pattern settles its whole box and the claim is proved in 50,584 units. The audit
had dropped that pattern, because a "yes" it was part of was not confirmed by the boundary, whose greedy search may not
find an allocation the patterns find. The diagnostic arm was added to test that explanation.

## Questions

1. Do cheaper patterns prove more claims than no slot?
2. Do they lose no claim that no slot proves?
3. Do they prove at least as many claims as first patterns?
4. Do they gain at least half of what asking gains over no slot?
5. Do they prove more claims than random cheaper patterns?
6. Is no certificate in the cheaper arm rejected?
7. Diagnostic: does the arm with nothing blamed prove at least as many claims as cheaper patterns? Its rejected
   certificates are reported.

Any wrong verdict is a bug to report.
