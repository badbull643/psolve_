# Protocol: inventing definitions from failed proofs

Frozen before the run. The fingerprint of the files in `invent.py` (`FILES`) is recorded in the results. Nothing is
random beyond fixed seeds.

## What is tested

Whether a failed proof can show the engine which concept is missing, and whether the engine can then build that
concept, prove it is the right one, and use it.

When a proof is stuck (in an induction step, or where a stuck subterm u holds every occurrence of one of its
variables), the engine ([`engine/genesis/invent.py`](../../engine/genesis/invent.py)) replaces u by a fresh variable g
and evaluates. Values u really takes, where the hypotheses hold, are positive examples. Values of g at which the
generalised goal fails are negative examples. It then searches for a small definition separating them, first among
those it already invented, then new ones by cases on Z and S with one or two arguments. A definition is kept only
when two lemmas are proved:
- every value of u has the property, unconditionally or under the branch's hypotheses;
- the generalised goal holds wherever the property holds.

If there are no negative examples, the goal already holds with g under its hypotheses. Then the engine tries it as a
lemma with those hypotheses as conditions.

New general moves, in every arm: cases on a natural that a split's own hypotheses mention (not one only an
induction hypothesis mentions); closing a branch whose hypothesis
has different constructors on its two sides; and eqn(s, t) = true gives s = t. The checker
([`boundary/induction.py`](../../boundary/induction.py)) has rules for these and for adding an instance of an earlier
lemma as a hypothesis.

## Success

A task is solved only when the checker replays the whole proof and the statement agrees with Python's arithmetic,
with the first variable in 0..30 and the others in 1..4 (closed forms as in
[PROTOCOL_DERIVE.md](PROTOCOL_DERIVE.md)). Each task gets 300,000 rewrite steps and 60 seconds, shared equally among its candidate statements, and 6 obstructions and 4 candidate
definitions for each obstruction.

## Tasks

42, in a fixed order:
- **Old:** the 20 derivation tasks, as a check that nothing is lost.
- **Development:** 10 bound tasks I used while building invention.
- **Test:** 12 tasks written before any of them was run.

Every statement was checked to be true with Python before the run. Two tasks I first wrote were false
((n % 3)³ = n % 3 and (n % 3)² = n % 3); both were dropped during development.

## Arms

| Arm | Invention | Theory and library kept between tasks |
|---|---|---|
| `control` | no | yes |
| `invent` | yes | yes |
| `isolated` | yes | no: reset to the explored state before every task |

All three start from the same exploration. `invent` against `control` is the gain from invention. `invent` against
`isolated` is the gain from keeping what was invented. After the run, each invented predicate's values at small
arguments are compared with familiar relations (<, ≤, ≠, < k), for the write-up only; the engine never sees these
names.
