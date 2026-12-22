# Ninth comparison: the engine rebuilt its termwise bound

Seed 8224675675023375969, drawn after the engine and [protocol](PROTOCOL9.md) were frozen at
`bd6041923f2b4e44477c2c467ec43790064a9cd2a142c896e5977fce3889b000`. [Full receipts](results/ninth.json). A pilot
with seed 13 had already shown the same outcome; the protocol says so, and this run confirms it on fresh claims.

```sh
python3 harness/claims/compare9.py --seed 8224675675023375969 --out scratch/ninth.json
```

## What the engine learned

With its termwise copy switched off, the engine asked the boundary 19,811 distinct questions during practice, and
1,031 were answered yes. From those answers alone it chose **keep the negative terms and the constant, evaluate at the
far corner, compare with zero**. That is the termwise bound, chosen from 25 candidate tests. The audit pass then checked
the test's 2,800 "yes" answers against the boundary and found none wrong, so the second round learned the same test.
Learning from the same answers with shuffled labels produced no test at all, because every candidate had a wrong
"yes". Practice cost 9.98 million units, about one test run.

On the 35,539 questions the boundary answered during the test's asking arm, the learned test and the engine's copy gave
the same answer every time: 1,767 correct yes, 33,723 correct no, and 49 no where the boundary could settle by sums of
squares, which neither covers.

## Results on 108 test claims

| Arm | Proved | Practised families (84) | Other families (24) | Rejected | Work |
| --- | ---: | ---: | ---: | ---: | ---: |
| supplied copy | 95 | 71 | 24 | 0 | 8.99M |
| removed | 69 | 48 | 21 | 0 | 11.48M |
| **learned** | **93** | 71 | 22 | 0 | 9.18M |
| learned before audit | 93 | 71 | 22 | 0 | 9.18M |
| shuffled answers | 69 | 48 | 21 | 0 | 11.48M |
| asking every time | 84 | 62 | 22 | 0 | 9.91M |

No verdict was wrong and no certificate was rejected.

## Verdicts by the rules of the protocol

1. **Yes.** 93 against 69 without a copy.
2. **Yes.** The learned test won back 24 of the 26 claims lost, 92%.
3. **Yes.** No certificate in the learned arm was rejected.
4. **Yes.** 93 against 69 for the shuffled control.

## How to read it

- **A supplied piece was rebuilt, not just pruned.** The seventh comparison's practice could only recombine supplied
  splits and won back nothing here. Asking the checker and choosing among generic tests recovered the piece itself,
  and the learned test behaves exactly like the copy on every later question.
- **The remaining gap is accounting.** The two claims the learned arm misses are `schur3` claims that the copy proves
  with about 150,000 of the 200,000 units. The learned test is charged for its own evaluation, adding 1.5% to the work
  of claims both arms prove, which pushes these two over the cap.
- **Learning beats asking.** Asking the boundary at every step, with each question paid for, proved 84. Learning a
  cheap test once proved 93.
- **What was still supplied.** The vocabulary of 25 tests, the rule that no wrong "yes" is allowed, and the greedy
  choice. The vocabulary does not name termwise, but it was written by someone who knew termwise is one of its
  combinations, and it is small. A harder test would be a piece whose replacement is not in the vocabulary, such as
  the sums-of-squares argument, which no evaluation test captures.

## What changed in the engine

- `boundary.box.settles(p, sizes)` answers one question: is p nonnegative on a cell of these sizes, by the
  boundary's arguments, without hypotheses. It says nothing about any claim.
- [`claim_settle.py`](../../engine/claim_settle.py) has the vocabulary, `learn`, `Learned` (with an optional audit)
  and `Asking`. `claims.SUBSTITUTE` lets a learned or asking replacement fill the slot of a switched-off piece; it is
  empty in normal use, so the default engine is unchanged.
- The hub does not yet ask, learn or store a test. Doing so needs a question budget in the hub's session and a place
  in `state['claims']` for the learned test.

Later change: the tenth comparison changed how `claim_settle` charges a learned test (per atom, only for the
evaluation done), which changes this harness's fingerprint. For a single base test the charge is the same. Fifty rows of
this run, from the learned and removed arms, replayed afterwards with identical verdicts and work.
