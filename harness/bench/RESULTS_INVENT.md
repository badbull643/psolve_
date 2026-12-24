# Results: inventing definitions from failed proofs

Protocol: [PROTOCOL_INVENT.md](PROTOCOL_INVENT.md), frozen before the run. Fingerprint `26f28abf22300d0f`. Full
records: [invent.json](invent.json). Run on 2026-12-24, about 12 minutes for the three arms; a second run gave the
same outcome on every task (the first run's counts of rejected candidates covered only the last task, so it was
run again with the counting fixed).

## Tasks solved

A task counts only when the boundary's checker replays the proof and the statement agrees with Python's arithmetic.

| Arm | Old (20) | Development (10) | Test (12) |
|---|---|---|---|
| `control` (no invention) | 16 | 3 | 3 |
| `invent` | 16 | **9** | **6** |
| `isolated` (invention, nothing kept between tasks) | 16 | 9 | 6 |

The old 20 went from 15 in the derivation benchmark to 16 in every arm. `count(x, integers(0, N - 1), x % 2 == 0)`
is now proved, because the prover falls back to induction when a case split fails. It never needed a bound; my
earlier explanation of that failure was wrong.

## What the engine invented

No predicate, relation or name was supplied. These are the definitions `invent` kept, with what they turn out to be
when their values are compared afterwards with familiar relations:

| Definition (as the engine wrote it) | Is | First needed for |
|---|---|---|
| p1(0) = true; p1(S(x)) = eqn(x, 0) | x < 2 | Σ (x mod 2) for x < n = n // 2 |
| p2(0, 0) = false; p2(0, S(y)) = true; p2(S(x), 0) = true; p2(S(x), S(y)) = p2(x, y) | x ≠ y | (n mod 3) // 3 = 0 |
| p3(0) = true; p3(S(x)) = p1(x) | x < 3, built from its own x < 2 | (n mod 3 + 3) // 3 = 1 |
| p4(0) = true; p4(S(x)) = false | x = 0 | tried on (n mod (a+1) + a + 1) // (a + 1) = 1; that task was not solved |

Each was kept only after two lemmas were proved:
- every value of the stuck subterm has the property;
- the stuck goal holds wherever the property holds.

5 other obstructions were closed by a conditional lemma (the stuck goal, with its hypotheses as conditions) instead
of a property. The library's predicates were reused 14 times on later tasks.

In `isolated` every task starts again from the explored library. It made 9 definitions, against 4 in `invent`,
because x < 2 was rebuilt for each of 5 tasks. Where `invent` built x < 3 from its own x < 2, `isolated` invented
x ≤ y (by cases on both arguments) and used it as p(n mod 3, 2). Keeping inventions changed which concepts were made
and how many, but not which tasks were solved.

## Rejected ideas

`invent` analysed 52 obstructions and proposed 62 candidates; 44 were rejected (`isolated`: 50 of 68). Most were
rejected because the stuck goal could not be proved under the property (22), or because the property could not be
proved of the subterm's values (most of the rest).

## Failures

- **A bug, found by the checker:** `(n % 2 == 3) == False`, which `control` proves, was lost in both invention
  arms. Its stuck goal is boolean, so the second lemma's if-then-else had boolean branches. That is ill-kinded, and
  the checker rejected it. Invention now skips boolean goals. With that fix the task is proved and checked (run on
  its own after the frozen run; the benchmark was not run again).
- `(n % a) // a == 0`, `(n % 4) // 4 == 0`, `(n % 5) // 5 == 0` and the two (a + 1) statements: the right properties
  (x < 4, x < y) were proposed, but the engine could not prove that the subterm's values have them under the
  branch's hypotheses.
- `((n % 2) * (n % 2) + n % 2) // 2 == n % 2`: out of time.
- The same four old tasks as before: their relations are too large or need subtraction.

## Cost

`invent` took 278 seconds and `control` 193, after a shared exploration of 10 seconds.

## What was supplied, constructed and changeable

- **Supplied:**
  - the mechanism: obstructions found by evaluation, and the two shapes of new definition (one argument; two
    arguments by cases on both);
  - the form of the two lemmas;
  - the new general moves (cases on a natural, contradictory hypotheses, eqn(s, t) = true gives s = t);
  - the checker.
- **Constructed by the engine:**
  - every predicate and its definition, including one built from an earlier one;
  - every conditional lemma;
  - every proof.
- **Changeable on a later problem:** the theory and the lemma library, both kept between tasks in `invent`; every
  later proof is checked again with every definition and lemma it inherits.
