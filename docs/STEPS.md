# Step-checked proofs

The boundary checks a proof as a chain of steps. Each step states one fact, names one rule and the earlier steps it
uses. The checker verifies every step on its own. A proof is accepted when every step checks and the last step is the
stated claim. When a step fails, the checker reports which step, why, and where it can a point at which the step's
premises hold and its conclusion does not.

This replaces "is this certificate one of the shapes the boundary knows?" with "does each step follow?". A method the
engine discovers needs no new boundary code; it only has to produce steps the rules accept. The existing certificate
kinds (`integer_cover/v1`, `box_cover/v1`) stay as they are.

The checker lives in [`boundary/steps.py`](../boundary/steps.py) and imports nothing from the engine.

## Statements

Variables range over the integers. Polynomials have integer coefficients and are written as text (`a**4 + b**4 -
a**3*b`). A formula is one of

| Form | Meaning |
| --- | --- |
| `["ge", p]`, `["eq", p]`, `["ne", p]` | p ≥ 0, p = 0, p ≠ 0 |
| `["true"]`, `["false"]` | |
| `["and", f, g]`, `["or", f, g]`, `["not", f]`, `["implies", f, g]` | |
| `["forall", x, lo, hi, f]`, `["exists", x, lo, hi, f]` | x ranges over lo ≤ x ≤ hi; lo or hi may be `null` for no end |

A claim in the problem language is translated to a formula when it uses only these forms (comparisons of polynomials,
`And`, `Or`, `Not`, quantifiers over `integers(lo, hi)`), and `p % k` or `p // k` for a positive constant k. A
comparison containing `p % k` becomes: for every q, and every r from 0 to k − 1, if p = kq + r then the comparison
with r in its place (q for `//`). Claims using `abs` or `if_`, or dividing by a variable, stay with the cover
certificates for now.

## Steps

A proof is `{"kind": "steps/v1", "steps": [...]}`. Each step is a sequent: from the hypotheses `given`, the formula
`show` follows.

```json
{"id": "s7", "given": [["ge", "a"], ["ge", "b"]], "show": ["ge", "a**2 + b**2 - 2*a*b"],
 "by": "combine", "use": {"squares": [["1", "a - b"]]}}
```

A premise named in `from` may be used if its hypotheses are among the step's hypotheses. The last step must have no
hypotheses and show the claim.

## Rules

Logic: `hyp` (a hypothesis), `and`, `and_left`, `and_right`, `or_left`, `or_right`, `cases` (from f ∨ g and a proof
from each), `intro` and `apply` for implication, `not_intro` (from a proof of false), `absurd` (from f and not f),
`generalize` (for-all from a proof about a fresh variable inside the range), `instance` (for-all at a term, with its
range checked), `witness` (there-exists from an instance), `choose` (use a there-exists by naming a fresh variable), `lemma` (a proved fact may be assumed), `negate`
(for integers, not p ≥ 0 is −p − 1 ≥ 0, and not p = 0 is p ≠ 0).

Integers: `split` (for an integer polynomial p and constant c, either p ≤ c or p ≥ c + 1), `residues` (x = kq + r for
some integer q and one r from 0 to k − 1), `substitute` (a hypothesis x = t lets x be replaced by t everywhere),
`divide` (from k·p + c ≥ 0 with k ≥ 1, p + ⌊c/k⌋ ≥ 0), `define` (a fresh name for a polynomial), `equal` (from
p ≥ 0 and −p ≥ 0, p = 0), `apart` (from p − 1 ≥ 0 or −p − 1 ≥ 0, p ≠ 0), `induction` (for-all n ≥ a from the case a and the step from
n to n + 1).

Arithmetic: `combine` proves r ≥ 0 (or r = 0) when r minus a stated combination of hypotheses is evidently
nonnegative. The combination gives each hypothesis h ≥ 0 a multiplier m ≥ 0, each hypothesis g = 0 any multiplier,
and any number of terms λ·s² with λ ≥ 0. A multiplier or remainder is evidently nonnegative when every coefficient is
nonnegative and every variable with an odd exponent has a hypothesis v ≥ 0. Coefficients may be fractions. This one
rule covers the boundary's termwise bounds, sums of squares and hypothesis subtraction once the engine supplies the
multipliers. `amgm` gives Σ wᵢ·Mᵢ − M ≥ 0 when the weights are nonnegative, sum to one and average the exponents to M's, and
each variable is known nonnegative or has an even exponent in every Mᵢ (then every Mᵢ ≥ 0 whatever the signs, and
AM-GM gives Σ wᵢ·Mᵢ ≥ |M| ≥ M). `congruence` gives p ≠ 0 when every non-constant coefficient is divisible
by k and the constant is not. `compute` checks a statement with no free variables, or one over finite ranges, by
evaluation within a work limit.

Every rule is a few lines that can be read and checked by hand. The rules are the whole trusted base; nothing about
how a proof was found is trusted.

## Failure reports

`check` returns either the proved claim or the first failing step:

```json
{"ok": false, "step": "s7", "rule": "combine", "why": "remainder has a negative coefficient on a*b",
 "witness": {"a": 3, "b": 1}}
```

For an arithmetic step the checker searches small integer points that satisfy the step's atomic hypotheses. A point
where the conclusion is false shows the step is wrong, not just unjustified. Steps that check are kept as proved
lemmas, so a failed proof still returns what it established.

## Staging

1. **Done:** the kernel and the translation of claims.
2. **Done:** a converter from `box_cover/v1` certificates to steps
   ([`harness/steps/chains.py`](../harness/steps/chains.py)), with explicit multipliers for each settled cell.
3. **Done:** `%` and `//` with a constant divisor. `p % k` is translated by its definition (for all q, and r from 0
   to k − 1, if p = kq + r then …), and in each cell `divide` and `combine` show that q and r are the cell's quotient
   and remainder. All 95 certificates the engine produced across the 36 claim families now check step by step
   ([coverage](../harness/steps/README.md)).
4. **Done:** the engine writes step proofs itself ([`engine/stepwrite.py`](../engine/stepwrite.py), with its own
   statement language in [`engine/steplang.py`](../engine/steplang.py) and its own cell arithmetic). All 95 of the
   engine's certificates on the coverage claims are written by the engine and accepted. The claims route offers a step
   proof, with the cover as fallback, when a learned AM-GM allocator is active or when asked (`ctx['steps']`).
   Learned AM-GM patterns supply their allocations as `amgm` steps, which removed the mismatch of the thirteenth
   comparison ([later finding](../harness/claims/RESULTS13.md#later-finding-step-proofs-remove-the-mismatch)).
5. **Done:** the failure channel. A rejected step proof returns `step_report` (step, rule, reason, witness, how many
   steps checked) with the submission, and the `check` question checks a proof without submitting
   (`Session.check`, `Boundary.check`).
6. **Done:** the hub learns AM-GM patterns from the boundary's reasons (the `explain` question) and proves with them
   through steps ([`engine/claim_amgm.py`](../engine/claim_amgm.py)), including direct proofs in the claim's own
   variables (`stepwrite.direct`) that no cover can give. On four streams of 12 claims it solved 45 against 40
   ([results](../harness/steps/README.md#am-gm-learned-in-the-hub-proved-through-steps)).
7. **Done:** a goal-directed step prover ([`engine/prover.py`](../engine/prover.py)) for claims that mix quantifiers,
   which no cover can certify. Its witness tactics can be wrong: candidates are guessed (solved from an equation, fitted
   to small cases, predicted, or enumerated), refuted on samples and a grid of large values, and each proof is checked
   with the `check` question before it is submitted. A witness step the boundary rejects is avoided on the next
   attempt. Witnesses are learned as templates in the claim's numbers, kept in the hub's state (`prover.library`).
   Frozen run: 25 of 25 mixed claims, and 30 of 30 large-number claims with the learned library against 18 of 30
   without ([results](../harness/bench/RESULTS.md)). A first look by direct evaluation now runs before every other
   route ([`engine/router.py`](../engine/router.py)); with it the failure survey solves 80 of 92 instead of 74
   ([survey](../harness/survey/README.md#after-the-router)).
8. **Done:** whole checked proofs are learned as templates in the claim's numbers and replayed with no search; a
   step the boundary rejects is proved again on its own, or the nearest step above it with a known statement, and the
   steps that checked are kept ([`engine/replay.py`](../engine/replay.py)). Statements are derived top-down from the
   claim; justifications are refitted from their own step; repaired proofs become new template rows. The prover route
   tries templates first, with half its budget, and the hub stores them (`prover.templates`). Frozen run on 84
   large-number claims: 76 verified against 60 for search and 65 for restarting the search after a rejection, and
   rejected checks in the learning arm fell from 42 to 13 over three rounds
   ([results](../harness/bench/RESULTS_REPAIR.md)).
9. **Done:** lemmas across shapes ([`engine/lemmas.py`](../engine/lemmas.py)). Closed inequalities that the cheap
   closers could not prove are harvested from checked proofs, with smaller forms. The prover closes inequalities by
   subtracting positive multiples of lemma instances (at a variable, its negative, its square or 0). The hub stores
   lemmas (`prover.lemmas`), and with lemmas the prover route also follows the other routes on claims a cover can
   state. Frozen run on 39 claims of shapes not in training: 37 verified against 27 for search, and 39 when test
   proofs are harvested too ([results](../harness/bench/RESULTS_LEMMAS.md)).
10. **Done:** methods as data. The prover's strategy is a tactic program ([`engine/tactics.py`](../engine/tactics.py));
    the hand-written prover is the default program and reproduces every earlier frozen result. New primitives for
    hypotheses, bounded variables and contradictions sit in a pool the default does not use. A learner
    ([`engine/learn.py`](../engine/learn.py)) changes programs under a keep-only-if-better rule, steered by where
    proofs fail. The proposer of changes is itself data, judged by the same rule. On 34 outside problems (miniF2F's
    test split, translated by [`harness/outside/minif2f.py`](../harness/outside/minif2f.py)), the learned program
    verified 18 against 13 for the default; my hand placement verified 20, and the meta level added nothing
    ([results](../harness/bench/RESULTS_METHODS.md)). In the hub the program learns online: a candidate change is
    tried beside the current program on each claim and promoted after two wins with no loss.
11. **Done:** questions described from the ground up ([`engine/genesis/defs.py`](../engine/genesis/defs.py)):
    naturals as Z and S, arithmetic as equations, and a question's count or total as a new definition. Moves act on
    definitions ([`engine/genesis/induct.py`](../engine/genesis/induct.py)): unfold, ordered rewriting, case splits,
    generalisation and induction. Lemmas come from theory exploration and from speculation when a proof is stuck;
    none is supplied. Closed forms are conjectured by evaluation and proved. Each proof is a certificate that an
    independent checker in the boundary replays ([`boundary/induction.py`](../boundary/induction.py)). Frozen run on
    20 questions: 15 proved with exploration first, 5 with lemmas speculated and kept, 4 with them dropped after
    each task, 0 with definitions alone, and 0 by black-box search from examples, which fits 8 but proves none
    ([results](../harness/bench/RESULTS_DERIVE.md)).
12. **Done:** definitions invented from failed proofs ([`engine/genesis/invent.py`](../engine/genesis/invent.py)).
    When a proof is stuck, evaluation finds where the goal stops being true once a stuck subterm is generalised:
    values the subterm takes are positive examples, failures are negative ones. The engine searches for a small
    definition separating them and keeps it only when it proves both that the values have it and that the goal
    follows. With no predicates supplied it invented x < 2, x ≠ y and x = 0, and built x < 3 from its own x < 2.
    Frozen run on 22 bound tasks: 15 with invention, 6 without; the 20 old tasks are unchanged at 16
    ([results](../harness/bench/RESULTS_INVENT.md)). The checker caught one ill-kinded lemma it produced.
13. **Done:** genesis on the B nucleus ([unification notes](UNIFICATION.md)). Theories, lemmas, certificates and the
    prover's move order are B objects with a portable wire. Induction hypotheses can range over the other variables
    (eqn symmetry is now proved). Abstraction across inventions anti-unifies their uses and fits one parameterised
    definition. On the frozen run it never fired: the engine's two inventions were not one concept. Keeping each
    solved statement after the boundary's check raised the curriculum from 16 to 21 of 22 and held-out tasks from
    3 to 6 of 10 ([results](../harness/bench/RESULTS_ABSTRACT.md)).
14. **Done:** a derivation route for stage-1 missions ([`engine/genesis/route.py`](../engine/genesis/route.py)),
    with statement shapes learned between generations from the engine's own training records
    ([`harness/stage1/learn_shapes.py`](../harness/stage1/learn_shapes.py)). On the official runner, one learned
    shape, Q(N) = Q(N mod P) + Q(P)·⌊N/P⌋, took training from 3 to 12 of 40 (arithmetic 0 to 6 of 10) as
    conjectures ([results](../harness/stage1/RESULTS_DERIVE_ROUTE.md)). The same runs showed that the official
    runner measures the pre-hub path: the default solver solves all 45 tasks of both generations.
15. **Done:** arithmetic from B objects and elementary operations ([`engine/genesis/bkernel.py`](../engine/genesis/bkernel.py)).
    The only hand-given equations are the kernel's: B constructors, join, removing a child, pairs, same, choose
    and the connectives. add, mul, pow, sub, ≤, <, quot and mod are B3 programs compiled mechanically into
    definitions. Exploration rebuilds the arithmetic laws from them. On the derivation benchmark the B base matches
    the hand-written one (16 of 20) and beats it on definitions alone (6 against 0)
    ([results](../harness/bench/RESULTS_BBASE.md)).
16. Next: invention, abstraction and the stage-1 route on the B base; lists of other things (sequences, strings,
    subsets) with induction on them; a stage-1 protocol version that measures the default (hub) solver on harder
    families or sizes; proofs of the reduction shape; a learner for the strategy object.
