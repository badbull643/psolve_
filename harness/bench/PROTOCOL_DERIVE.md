# Protocol: deriving closed forms from ground-up definitions

Frozen before the run. The fingerprint of the files in `derive.py` (`FILES`) is recorded in the results. Nothing in
the run is random beyond fixed seeds, so there is no seed to draw.

## What is tested

Whether describing a question from the ground up lets the engine do what example-driven search cannot: find a
closed form and prove it for every value of the parameters.

- **The description** ([`engine/genesis/defs.py`](../../engine/genesis/defs.py)). A natural is Z or S(n). Add, mul,
  pow, mod, quot, equality, if-then-else and the indicator are equations by cases on Z and S. A count or total over
  `integers(1, h)` or `integers(0, h - 1)` becomes a new definition by cases on h. Nothing else is supplied: no
  number operations and no facts about arithmetic.
- **The moves** ([`engine/genesis/induct.py`](../../engine/genesis/induct.py)): unfold a definition, rewrite with a
  proved equation (in the direction a path order makes smaller), split on a condition, generalise a subterm,
  substitute from an equation, and split a natural into Z or S(m) with an induction hypothesis.
- **Learned lemmas**, two ways: theory exploration (evaluate small terms over add, mul and eqn, conjecture the
  equalities that hold at sample values, prove them, retire the ones the others already cover), and speculation (when
  a proof is stuck, generalise what is not arithmetic, check the result at small values, prove it on its own and
  keep it).
- **Closed forms** are conjectured by evaluation: terms over the parameters, built from add, mul, pow, quot and mod,
  up to 9 symbols, that agree with c · T + d (c in 1, 2, 3, 4, 6 and d in 0, 1) at 25 sample points. The 6 smallest
  are tried, plain closed forms (c = 1, d = 0) first.

## Success

A task is solved only when the boundary's checker ([`boundary/induction.py`](../../boundary/induction.py)), which
shares no code with the engine, replays the whole proof: the definitions are checked to be total, then every lemma
in order, then the goal. The proved statement must also agree with Python's own arithmetic on the question text at
every point with the first parameter in 0..30 and the others in 1..4 and 0..2. Each task gets 1,500,000 rewrite steps.

## Tasks

20 questions in `derive.py`. The 9 development tasks were used while building the prover: a pilot on them led to
three changes (faster evaluation of pow, mod and quot; factor 4 added to the relation forms; retrying conjectures
smallest first). The 11 test tasks were written down before any of them was run. Some are expected to fail: their
closed forms need subtraction (`total(x, integers(0, n - 1), x * x)`), or a relation not of the form c · T + d
(`x * 2 ** x`, `a ** x`).

## Arms

| Arm | Lemmas | Kept between tasks |
|---|---|---|
| `explored` | theory exploration first (its cost is reported apart), then speculation | yes |
| `carried` | speculation only | yes |
| `fresh` | speculation only | no |
| `bare` | none: definitions and induction alone | — |
| `blackbox` | no definitions: the genesis enumerator on 16 examples of the question's value, B2 instructions, cost up to 10, 10 seconds | — |

The black-box arm cannot prove anything; a program it finds is reported with its errors at the larger set of points.
The difference between `carried` and `fresh` is the gain from learning across tasks; between `explored` and
`carried`, the gain from exploring before solving.
