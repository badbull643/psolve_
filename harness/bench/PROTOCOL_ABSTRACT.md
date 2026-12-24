# Protocol: abstraction across inventions

Frozen before the run. The fingerprint of the files in `abstraction.py` (`FILES`) is recorded in the results.
Nothing is random beyond fixed seeds.

## What is tested

Whether the engine can notice that several of its own inventions are one concept with a parameter, replace them by
one definition it proves equivalent, prove one property for the whole family, and then use the abstraction on
constants it never invented a predicate for.

[`engine/genesis/abstract.py`](../../engine/genesis/abstract.py) anti-unifies the use sites of invented
one-argument predicates as B objects. For example, p1(mod(m, 2)) and p2(mod(n, 3)) give the spine mod(_, k), with
the numeral k as the only differing leaf. It fits a two-argument definition Q with Q(x, k) = P_k(x) at small x, and
proves each bridge Q(x, k) = P_k(x). It then tries one family lemma Q(u[k := t], t) = true for t = k, k + 1 or
k + 2 (the first that holds at sample values), and proves it for every k. invent.py then tries abstractions first,
with second arguments that include the stuck subterm's own numerals.

## Changes common to all arms, made while building this

- Strengthened induction: the hypothesis holds for every value of the goal's other free variables. It has a
  checker rule; the checker binds only the quantified variables.
- A failed induction step is retried as plain cases without its hypothesis.
- Invention handles a boolean goal against true or false through the indicator, instead of skipping it.
- Prover moves run from a strategy list (the same order as before).
- Theories, lemmas and certificates have a B form and a portable wire.

The strategy refactor was checked against the frozen invention benchmark: every task had the same outcome, except
the one the boolean-goal fix was expected to change.

## Success

As in [PROTOCOL_INVENT.md](PROTOCOL_INVENT.md): the boundary's checker replays the whole proof, and the statement
agrees with Python's arithmetic. Each task gets 300,000 rewrite steps and 60 seconds; abstraction after a task gets
the same again. An abstraction is kept only if every lemma it adds passes the checker.

## Tasks

The curriculum is the 22 bound tasks of the invention benchmark, in the same order (10 development, then 12 test).
Then come 10 held-out tasks, written before any run and checked true with Python:
- remainders by 5, 6, 7, 8 and by a + 2;
- two boolean statements;
- (n % 4 + n % 4) // 8 = 0 and (n % 3)² // 9 = 0;
- a count of multiples of 4.

## Arms

| Arm | Solved statements kept | Abstraction |
|---|---|---|
| `nolearn` | no | no |
| `invent` | yes | no |
| `abstract` | yes | yes |

`invent` against `nolearn` measures keeping what is solved; `abstract` against `invent` measures abstraction. Each
arm's final library is saved as a B wire.

## Restart

The first start was stopped after about 10 minutes. On one held-out task in the `nolearn` arm, case splits branched
for minutes without rewriting anything, and the 60-second limit was only checked while rewriting. The limit is now
also checked on every proof attempt. Before the restart I had seen `nolearn` results for the curriculum and for 8
of the 10 held-out tasks, and none from the other two arms. Nothing else changed.
