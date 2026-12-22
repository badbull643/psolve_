# Ninth comparison: can the engine rebuild its termwise bound from the boundary's answers?

Frozen before the seed was drawn. The fingerprint covers this file, `compare9.py`, `claim_settle.py`, the eighth
comparison's harness and everything it covers.

## Question

In the [seventh comparison](RESULTS7.md) the engine's copy of the boundary's termwise bound was the most load-bearing
supplied piece: without it 35 of 95 claims were lost, and practice with invented moves won none back. Can the engine
build a replacement itself, from questions it asks the boundary during practice?

## The engine's step

With its termwise copy switched off, the engine practises on 56 claims (2 from each of the 28 families of comparisons
1 to 4) at 200,000 units each:

1. **Ask.** At every point where the copy would have been used, it asks the boundary whether the polynomial is
   nonnegative on the cell (`boundary.box.settles`), paying for each question, and records the answer.
2. **Learn.** [`claim_settle.learn`](../../engine/claim_settle.py) chooses tests from a supplied vocabulary of 25:
   keep all, negative, positive, even or odd terms, then evaluate at the origin, at all ones, at the middle, at the far
   corner or at every corner, and compare with zero. Only tests with no wrong "yes" on the answers are eligible. It
   takes the test covering the most "yes" answers, then the next covering most of the rest, up to four.
3. **Audit.** It practises again with the learned test, asks the boundary about every "yes" the test gives, and learns
   again from all answers.

A control learns from the first answers with their labels shuffled. All practice work is setup cost. No answer key is
used anywhere in these steps.

## Test

3 claims from each of the 28 practised families and the 8 families of the eighth comparison (108), drawn with the
seed and disjoint from practice, at 200,000 units, with the default deep engine and no library. Arms:

- **supplied:** the engine's own termwise copy;
- **removed:** no copy and nothing in its place;
- **learned:** the audited test, with no questions at test time;
- **learned before audit:** the first test;
- **shuffled:** the test learned from shuffled answers;
- **asking:** no copy, and a question to the boundary every time instead, each paid for.

Every certificate goes to `boundary.certificate.prove`, and every verdict is compared with the known answer. The test
answers collected in the asking arm are also used to compare the learned test and the engine's copy question by
question.

## Pilot

A pilot of this comparison with seed 13 ran every arm. It
learned the test "negative terms at the far corner", which matched the engine's copy on every later question, and
proved 93 claims against 95 for the copy and 67 without it. This protocol was written after that pilot, so the run
below confirms it on fresh claims rather than testing an unseen idea. Nothing in the engine or harness was changed
after the pilot.

## Questions

1. Does the learned test prove more claims than the engine without a copy?
2. Does it win back at least three quarters of what removing the copy lost?
3. Is no certificate in the learned arm rejected?
4. Does the test learned before the audit prove more claims than the shuffled control?

Wrong verdicts are bugs to report. A rejected certificate in a learned arm is a possible outcome, not a bug: it means a
learned test said "yes" where the boundary does not agree.
