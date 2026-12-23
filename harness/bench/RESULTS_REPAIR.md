# Proof templates, repaired by step

Seed 1968041100421949030, drawn after the [protocol](PROTOCOL_REPAIR.md) was frozen at
`c1f0b8f6940165c2750aaaa18fa3364a797557f8c8c3deeedf0fd14b3af4e434`. Receipts: [repair.json](repair.json).

```sh
python3 harness/bench/repair.py --seed 1968041100421949030 --out harness/bench/repair.json
```

After the run, `engine/replay.py` gained the storage checks the hub needs, and the prover route began to use
templates, so the fingerprint is now `62302bc6…`. A rerun on the same seed gave the same proofs, sources, checks and
work for every claim; only the timings differed.

## What is new

A checked proof becomes a **template**: its rules and structure, with every coefficient a slot fitted as a function
of the claim's numbers ([`engine/replay.py`](../../engine/replay.py)). For a new claim of the same shape the template
writes a whole proof without searching. That proof can be wrong, and the boundary's report says which step failed.
**Repair** proves only that step again with the prover's search, or the nearest step above it whose statement is
known, and keeps every step that checked.

Four things make repair stay local:

- **Statements are derived, not guessed.** Each premise's statement follows from its consumer's by the rule (for
  example a witness step fixes its premise as the body with the witness put in). So the claim's numbers reach every
  such statement exactly, from the top down.
- **Justifications are refitted from their own step.** A multiplier or square that does not fit the claim's numbers
  often fits the inequality its step proves.
- **One wrong guess casts doubt on its kind.** When a step whose justification was a guess (a fit with no row to
  spare) is rejected, the same rule's other guessed steps are re-proved before the next check.
- **The cheapest repairs go first.** Every candidate template is first repaired at the failing step itself, then one
  step up, and so on.

## Results: 84 test claims with large numbers, in 3 rounds

| Arm | Verified | Wrong | Total work | Median work | Checks | Rejected checks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| search | 60 | 0 | 24.2M | 4,321 | 60 | 0 |
| retry | 65 | 0 | 19.1M | 148.5 | 140 | 75 |
| repair | **76** | 0 | 8.2M | 148.5 | 222 | 146 |
| learn | **76** | 0 | 8.1M | **84** | 142 | 66 |

Failed claims count the full budget of 10⁶ units, which is most of every total.

### By family: verified of 12, and median work

| Family | search | retry | repair | learn |
| --- | --- | --- | --- | --- |
| square_floor | 12 · 45 | 12 · 11 | 12 · 11 | 12 · 11 |
| cancel | 12 · 3,705 | 12 · 15 | 12 · 15 | 12 · 15 |
| even_product | 12 · 1,845 | 12 · 30 | 12 · 30 | 12 · 30 |
| no_square | 12 · 6,203 | 12 · 3,250 | 12 · 3,078 | 12 · 431 |
| shifted_cube | 12 · 4,321 | 12 · 4,406 | 12 · 3,180 | 12 · **85** |
| dominate | 0 | 0 | **10 · 515** | **10 · 289** |
| dominate_square | 0 | 5 | 6 | 6 |

### Learning, by round (rejected checks)

| Round | repair | learn |
| --- | ---: | ---: |
| 1 | 53 | 42 |
| 2 | 40 | 11 |
| 3 | 53 | 13 |

## Verdicts by the rules of the protocol

1. **Reach: yes.** Repair verified 76, against 60 for search and 65 for retry.
2. **Cost where both succeed: yes.** On the 60 claims both search and repair verified, repair used 146,478 units
   against 193,527 for search.
3. **Repair against restart: yes.** On the 37 claims where no template's proof checked as written, repair verified 29
   and retry 18. Median work was 3,180 for repair against 10⁶ for retry, whose median claim failed.
4. **Learning from failure: yes, and yes.** Rejected checks in the learn arm fell from 42 in round 1 to 13 in round 3.
   In rounds 2 and 3 together the learn arm had 24 rejected checks against 93 for repair with frozen templates.
5. **Soundness: yes.** No arm gave a wrong answer; every answer is the boundary's verdict on a checked proof.

## How to read it

- **Repair reaches what neither search nor restart can.** Take c ≥ a + 49 and c ≥ b + 22. The proof has 69 steps.
  The search fails within 10⁶ units, and so does retry, which falls back to it. The template's proof was rejected at
  two combine steps (s29 and s65). Repair re-proved just those two and kept every other step. The cost was 513 units
  and 4 checks.
- **Learning works through failures.** Each repaired proof becomes a new row of its template, so slots that were
  guesses become fits with a row to spare. Templates whose proofs check as written move ahead of those that are
  rejected. On shifted_cube the median fell from 3,180 units to 85: after a few repairs the template writes the six
  residue cases correctly.
- **The cost is checks.** Each check is a question to the boundary. Repair asked 222 questions against search's 60;
  146 of them were rejected. Learning brought the total down to 142, but that is still more than search's one check
  a claim.
- **Where it fails.** In all 8 claims that no arm solved, t > s. The proof's case split depends on which of s and t
  is larger, and only 2 of the 6 training claims in each family had t > s. A template from the other direction proves the wrong case
  split. Its repairs then climb to the witness step, and finding that witness at these numbers is beyond the search.
  Repair can only fix what search can prove in the small.
- **Limits.** Each family has one fixed shape, so this transfer is same shape, new numbers. The pilot (seeds 1 and 2)
  shaped seven design choices, listed in the protocol, before the freeze.
