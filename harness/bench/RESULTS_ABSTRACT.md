# Results: abstraction across inventions

Protocol: [PROTOCOL_ABSTRACT.md](PROTOCOL_ABSTRACT.md), frozen before the run (and restarted once, as recorded
there). Fingerprint `4e44363bfc72fde6`. Full records: [abstraction.json](abstraction.json). Each arm's final library
is a B wire: [nolearn](abstraction_nolearn.bwire.json), [invent](abstraction_invent.bwire.json),
[abstract](abstraction_abstract.bwire.json). Run on 2026-12-25, about 15 minutes in all.

## Tasks solved

| Arm | Curriculum (22) | Held-out (10) | Lemmas at the end | Rejected proposals |
|---|---|---|---|---|
| `nolearn` (solved statements not kept) | 16 | 3 | 90 | 86 |
| `invent` (solved statements kept) | **21** | **6** | 106 | 29 |
| `abstract` (and abstraction after each task) | 21 | 6 | 106 | 29 |

**Abstraction never fired.** In `abstract` the engine invented only two predicates:
- p1(0) = true; p1(S(x)) = eqn(x, 0), which is x < 2;
- p2(0) = true; p2(S(x)) = eqn(x, 1), which is true only at 0 and 2.

p2 is not x < 3, so no two-argument definition Q has Q(x, 2) = p1(x) and Q(x, 3) = p2(x) for every small x. The
abstraction step found that and kept nothing. It is the right answer given the evidence: the two are not one
concept. The mechanism itself works when a family exists (`tests/test_unify.py`). From p1 = x < 2 and a predicate
equal to x < 3, it builds x < y, proves both bridges, and proves the family lemma mod(m, k+1) < k+1 for every k.
But the curriculum never produced such a family.

**Keeping solved statements accounts for every difference.**
- Task 5 proved mod(mod(n, a), a) = mod(n, a). Kept as a lemma, it let task 6 prove quot(mod(n, a), a) = 0.
- That general statement then settled (n % 4) // 4, (n % 5) // 5, (n % (a + 1)) // (a + 1) and, on held-out tasks,
  (n % 6) // 6, (n % 8) // 8 and (n % (a + 2)) // (a + 2), each as an instance.
- 20 statements were kept in all.

`nolearn` proved none of these 8. With general facts in the library, the engine also needed fewer inventions (2
against 4) and made fewer rejected proposals (29 against 86).

## Failures

- **Held-out, all three arms:**
  - (n % 7 + 7) // 7 = 1 and (n % 5 + 5) // 5 = 1. Each needs quot(r + k, k) = quot(r, k) + 1 together with
    r < k. The engine tried conditional lemmas, but none was proved.
  - (n % 4 + n % 4) // 8 = 0 and (n % 3)² // 9 = 0. Each needs a bound on a sum or product of bounded values.
- **Curriculum:** (n % (a + 1) + a + 1) // (a + 1) = 1, for the same reason as the first two.

## Changes made while building this, now in every arm

- **Strengthened induction.** The induction hypothesis may hold for every value of the goal's other free
  variables, with a checker rule that lets a step bind only those. It proves eqn(x, y) = eqn(y, x), which
  exploration had left unproved.
- **A failed induction step is retried as plain cases.**
- **Boolean goals in invention.** A boolean goal is handled against true or false through the indicator, so the
  lemma's if-then-else has natural-number branches.
- **The time limit is checked on every proof attempt.**
- **Prover moves run from a strategy list,** with B form `genesis/strategy`. A rerun of the frozen invention
  benchmark gave the same outcome on every task except the one the boolean-goal fix was expected to change.
- **Theories, lemmas and certificates have a B form and a portable wire** (`engine/genesis/bwire.py`).

## Supplied, constructed and changeable

- **Supplied:**
  - the anti-unification and fitting procedure;
  - the two-argument shapes it fits;
  - the form of the bridges and family lemma;
  - the rule that a statement is kept only after the boundary's check passes.
- **Constructed by the engine:** every lemma, invention and proof.
- **Changeable on a later problem:** the theory and the library, now as portable B objects, and the strategy object,
  which nothing learns yet.
