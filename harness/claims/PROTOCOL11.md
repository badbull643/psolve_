# Eleventh comparison: the hub's own upkeep

Frozen before the seed was drawn. The fingerprint covers this file, `compare11.py`, the hub worker, the claims engine,
the menu and settle learners, the boundary session, server and client, and the tenth comparison's harness and
everything it covers.

## Question

The eighth to tenth comparisons ran the menu and settle learners in a harness. Do they work inside the real hub
worker, which solves one claim at a time through a separate boundary process, learns in its review step and keeps
what it learns in its stored state?

## What the hub does

- **Questions.** The boundary answers settle questions (`op: settles`) about a polynomial on a cell, up to a limit per
  problem, and logs each one. The engine pays a fixed rate per question from its own route budget.
- **Settle tests.** When the stored menu switches off a settle piece, the claims route asks the boundary in its place
  and returns the answers as evidence. The review stores them, and once there are 300 answers with at least 10 "yes"
  it learns a test, growing the vocabulary if needed. A new test is audited: each "yes" is checked with the boundary
  until 200 checks in a row agree. A disagreement is stored and the test is learned again, and a rejected certificate
  restarts the audit. After that the test runs without questions.
- **Menu.** With menu learning on, each review that can afford it tries one more removal on the 12 most recent
  practice claims at 100,000 units each. It keeps the removal only if no claim finished before stops finishing, and
  either more finish or the work falls by at least 2%. The boundary is not consulted in these trials.

## Stream

2 claims from each of 36 families (the 28 of comparisons 1 to 4 and the 8 of the eighth), 72 in all, drawn and
shuffled with the seed. Every arm processes the same claims in the same order with `mode='hub'`, 1,000,000 units per
job and 4,000,000 units of research per job. The second half of the stream (36 claims) is the test, after the hub
has had the first half to learn.

## Arms, each in its own fresh state

- **hub:** the default hub;
- **termwise off:** the stored menu removes the termwise copy, and settle learning is off;
- **termwise off, learning:** the same with settle learning on;
- **menu learning:** the default hub with menu learning on.

A claim counts as solved when the hub reports it solved and the answer matches the family's known verdict.

## Pilots

Two pilots used seed 19. In the first, the hub learned "negative terms at the middle point" from 763 answers, a test
that is not sound, and 3 certificates were rejected. No verdict was wrong. The audit loop described above was added in
response. The second pilot learned "negative terms at the far corner", had no rejections, and solved as many late
claims as the default hub. This run confirms the design on a fresh stream; it is not a test of an unseen idea.

## Questions, on the second half of the stream

1. Does settle learning solve more claims than the hub without the termwise copy?
2. Does it win back at least three quarters of the difference from the default hub?
3. Does it have no rejected certificate and no wrong verdict in the whole stream?
4. Does menu learning solve at least as many claims as the default hub, with less solve work?

Research work is reported for every arm, without a pass mark. Any wrong verdict is a bug to report.
