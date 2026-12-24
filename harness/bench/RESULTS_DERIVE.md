# Results: deriving closed forms from ground-up definitions

Protocol: [PROTOCOL_DERIVE.md](PROTOCOL_DERIVE.md), frozen before the run. Fingerprint `85124b7eba9deff9`. Full
records: [derive.json](derive.json). Run on 2026-12-24, about 8 minutes for all five arms on two CPU cores.

## Tasks solved

A task counts only when the boundary's checker replays the proof and the statement agrees with Python's
arithmetic at the larger set of points. The checker rejected no proof in any arm.

| Arm | Development (9) | Test (11) | Total |
|---|---|---|---|
| `explored` | 8 | 7 | **15 / 20** |
| `carried` | 2 | 3 | 5 / 20 |
| `fresh` | 1 | 3 | 4 / 20 |
| `bare` | 0 | 0 | 0 / 20 |
| `blackbox` | 0 | 0 | 0 / 20 proved; 8 programs fit the examples |

Theory exploration, the learning step before any task, took 7.6 seconds and 57,034 rewrite steps. It proved 63
lemmas, all accepted by the checker, and retired 37 that the others already cover. The 26 that stay active include
add(x, 0) = x, add(x, S(y)) = S(add(x, y)), commutativity, associativity and left-commutativity of add and mul,
mul(x, S(y)) = add(x, mul(x, y)) and distributivity, plus facts about eqn such as eqn(x, x) = true. 31 conjectures
stayed unproved, mostly symmetry of eqn, which needs an induction hypothesis over a second variable (the prover's
hypotheses are fixed in the other variables).

## What `explored` proved

| Question | Proved statement |
|---|---|
| count(x, integers(1, N), x % a == 0) | T = N // a |
| total(x, integers(1, n), 2 * x) | T = n(n + 1) |
| total(x, integers(0, n - 1), 2 * x + 1) | T = n² |
| total(x, integers(1, n), x) | 2T = n(n + 1) |
| total(x, integers(0, n - 1), 2 ** x) | T + 1 = 2ⁿ |
| total(x, integers(1, n), x * (x + 1)) | 3T = n(n + 1)(n + 2) |
| total(x, integers(1, n), x * x) | 6T = n(n + 1)(2n + 1) |
| total(x, integers(1, n), x * x * x) | 4T = (n(n + 1))² |
| total(x, integers(1, n), a) | T = n·a |
| total(x, integers(0, n - 1), 3 ** x) | 2T + 1 = 3ⁿ |
| count(x, integers(1, N), x % 2 == 0) | T = N // 2 |
| count(x, integers(1, N), True) | T = N |
| total(x, integers(1, n), x * a + x) | 2T = n(n + 1)(a + 1) |
| total(x, integers(0, n - 1), 2 * x + 2) | T = n(n + 1) |
| count(x, integers(1, N), x % 3 == 0) | T = N // 3 |

The count of multiples is the first case where the moves on definitions do what example search could not. The proof
unfolds the definitions of count, mod and quot; splits on whether S(N mod a) = a; uses the induction hypothesis;
and closes each branch with lemmas from exploration.

## Failures

- `count(x, integers(0, N - 1), x % 2 == 0)`: the right closed form, (N + 1) // 2, was conjectured but not proved.
  I first put this down to a missing bound (N mod 2 < 2). That was wrong. The prover split on a condition before
  inducting, which fixed N in a hypothesis and ruled out induction on it. With a fallback to induction when the
  split fails, it is proved without any bound ([RESULTS_INVENT.md](RESULTS_INVENT.md), where this benchmark's 20
  tasks are rerun).
- `total(x, integers(1, n), a * x + b)`: its relation, 2T = a·n(n + 1) + 2bn, has 12 symbols, beyond the
  9-symbol conjecture search.
- `x * 2 ** x`, `a ** x` and `total(x, integers(0, n - 1), x * x)`: no candidate, as expected. They need a relation
  not of the form c·T + d, or subtraction.

## The other arms

- **`carried` and `fresh`** speculated 2 and 7 lemmas during tasks. That proved the count tasks and one geometric
  sum, but not the polynomial sums, which need a whole normal form for products. The learning gain across tasks
  (`carried` against `fresh`) is one task. The 2 lemmas `carried` made on the count of multiples, add(x, 0) = x and
  add(x, 1) = S(x), were kept and let it prove T + 1 = 2ⁿ, which `fresh` did not; with them kept,
  `carried` needed no new lemma on the later count tasks, where `fresh` made 5 again. The gain from exploring first
  (`explored` against `carried`) is ten tasks.
- **`bare`** solved nothing: every task needs a fact about add or mul that the definitions alone don't give.
- **`blackbox`** had add and mul supplied as instructions. It found programs fitting the examples for 8 tasks, and
  7 of those are right at every larger point, for example n·(n + 1) as add(in0, mul(in0, in0)). One is wrong
  elsewhere: mul(in0, add(in1, in2)) for a·x + b. It proves nothing. It found no program for the count of
  multiples, which needs floor division (it ran out of time), nor for the geometric sums or sums of squares within
  its budget.

## What was supplied, constructed and changeable

- **Supplied:**
  - the definitions of Z, S and arithmetic as equations;
  - the translation of count and total into definitions;
  - the moves (rewrite, split, generalise, substitute, induction);
  - the path order;
  - the shapes searched for closed forms (c·T + d over add, mul, pow, quot, mod);
  - the checker.
- **Constructed by the engine:**
  - every lemma: no fact about arithmetic was given;
  - every closed form;
  - every proof.
- **Changeable on a later problem:** the lemma library, kept from task to task in `explored` and `carried`. It is
  checked again with every proof that uses it.
