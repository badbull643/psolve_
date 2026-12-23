# Nested and unbounded claims

The default hub can prove or refute claims such as

```
forall(n, integers(1, None), (n**3 - n) % 6 == 0)
forall(a, integers(None, None), forall(b, integers(None, None), (a*a + b*b) % 4 != 3))
exists(x, integers(None, None), exists(y, integers(None, None), x*x - 7*y*y == 3))
```

[`engine/claims.py`](../engine/claims.py) searches and [the boundary](../boundary/README.md#certificates) proves. No reference answer is needed. A result settled this way has `evidence_kind: certified`.

## How the search works

1. Try small points. One counterexample or witness decides the claim.
2. Otherwise try to settle the whole box. A cell that resists reports the polynomial responsible.
3. That polynomial chooses the next split. A remainder asks for residue classes. An equation asks for a small modulus without solutions. An inequality asks for a cut after which its sign is constant, or for splitting into `a >= b` and `a < b`.
4. Several moves usually apply. A policy picks one. If that uses up half the remaining allowance, the search restarts and compares moves by one step of lookahead.

The engine sends only the splits. The moves, the outlines and the learning procedure are supplied knowledge.

## What it learns

In `hub` mode with a research budget, [`claim_policy.py`](../engine/claim_policy.py) reruns a finished claim with one move changed at a time and records the relative cost under an outline of the obstruction. Outlines ignore coefficients, so they can recur on new problems. The learned order is tried first on later claims. It cannot affect correctness, because the boundary proves every result again. See `inventory.claims` in `--status` for the first move it now prefers. `hub-frozen` reads the policy without changing it.

A [frozen comparison](../harness/claims/RESULTS.md) on six unseen families gave 42 verified claims out of 60 against 40 without learning, with 18% less work. Most of that comes from one generally useful move, and an order written by hand does as well.

## Strategy search

[`claim_strategy.py`](../engine/claim_strategy.py) evolves a short list of rules from features of a stuck polynomial to moves. The hub worker keeps up to 24 recent claims as practice. When practice is all solved, it makes harder claims by changing variables (`v` to `v + w`, `v*v` or `2*v + 1`) and keeps those it cannot finish. A child replaces the parent if it finishes more practice covers, or the same with less work. No answer key is used. `inventory.claims.strategy` shows the current rules.

In the [second comparison](../harness/claims/RESULTS2.md), search raised the mean on six new families from 49 to 52.7 out of 60, but one draw of three fell below no learning, blind proposals did as well, and two draws regressed on remainder problems. A [third comparison](../harness/claims/RESULTS3.md) added a guard, agreement between three members and a bounded share for the learned order. These removed the regressions and also the gains, and a searched practice generator did no better than a coin-flip control. Strategy search is therefore not part of the default `hub` study. Call `claim_strategy.study` to run it. When a stored strategy exists, the solver gives it a third of the allowance and then falls back to the first-move order.

## Deep search and invented moves

When the greedy cover fails, [`claim_deep.py`](../engine/claim_deep.py) tries every ordering, cut at 1 and stride by 2 at each stuck cell, depth first to depth 3. Three nested orderings sort three variables, which proves claims such as Schur's inequality that the greedy order never reaches.

A proof found this way becomes a composite move: the tree of splits, with each axis written as its rank among the cell's live axes. In `hub` mode the worker stores it under the outline of the obstruction it solved, up to 32 moves (`inventory.claims.invented_moves`). Later claims try a matching move's step first at each node. If one matches the first obstruction, deep search runs before the greedy stage. Every result is still proved by the boundary, which did not change.

With `compose=True` a stored move is also one step of deep search: it is followed from a cell with its ranks rotated over the live axes, and the cells it leaves open are searched with one less level. The whole proof is then stored, so moves are built from earlier moves. In a [confirmatory run](../harness/claims/RESULTS6.md) this proved four-variable claims that nothing else could, 22 of 60 against 20 without composition, with stored moves of up to 302 splits. At 2,000,000 units per claim it [made no difference](../harness/claims/RESULTS5.md). It is off by default.

In the [fourth comparison](../harness/claims/RESULTS4.md), deep search raised six new families from 11 to 35 verified claims out of 60, and invented moves raised that to 40.4 with 30% less work. At 50,000 units per claim deep search lost three remainder claims.

## What was supplied

[`engine/supplied.py`](../engine/supplied.py) lists every piece of this route that a developer wrote: stages, moves,
the primitive steps of deep search, the engine's copies of the boundary's arguments, the outline, settings and the
learners' own features. Each is a B record with its location and layer. The 21 search pieces have switches
(`claims.OFF`) for ablation, and `claims.FIRED` counts how often each succeeds without charging the meter.

The [seventh comparison](../harness/claims/RESULTS7.md) removed them one at a time on 112 claims from 28 families.
The engine's termwise bound, the deep search's ordering step, its gcd test, the residue and scan moves and the
small-point stage are load-bearing: their losses stay lost at five times the budget, and practice with invented
moves won back one claim in total. Practice recombines supplied steps; it cannot replace a missing argument or step.
Without the outline, practice itself fell from 99 to a mean of 91.3. An exploratory follow-up found that shift,
bisect and peel substitute for each other, and that dropping the cut-at-1 and stride-by-2 primitives gained the same
4 claims that practice gains. That change needs a fresh confirmation before it becomes the default.

[`claim_menu.py`](../engine/claim_menu.py) lets the engine prune that menu itself. On practice claims, with no answer
key, it leaves out one more piece at a time and keeps a removal only if no proved claim is lost and the trial proves
more or spends less. In the [eighth comparison](../harness/claims/RESULTS8.md) it removed lookahead, shift and the cut
and stride primitives. On families it had never seen it lost nothing, proved one more claim at 50,000 units, and used
24% less work overall, 29% less on four-variable claims. The 97.9 million units of trials repay after about 2,100 claims.
The hub reads a stored menu (`state['claims']['menu']`) but does not yet learn one: the keep rule accepted a 197-unit
saving that probably cost two claims, so it needs a minimum saving first.

The engine can also rebuild a piece rather than drop it. With its termwise copy switched off,
[`claim_settle.py`](../engine/claim_settle.py) asks the boundary during practice whether each polynomial is nonnegative
on its cell (`boundary.box.settles`, each question paid for), then picks tests from a vocabulary of 25 (which terms to
keep, where to evaluate, compare with zero) that never give a wrong "yes". In the [ninth
comparison](../harness/claims/RESULTS9.md) it chose exactly the termwise bound, which agreed with the copy on all
35,539 later questions, and won back 24 of the 26 claims the removal lost. Learning from shuffled answers produced
nothing. The default engine still uses the supplied copy.

When no supplied test can stand in, the vocabulary grows. `claim_settle.grow` composes the engine's own order
substitution, used inside a test as a case split, with a base test and a degree guard, again keeping only composites
with no wrong "yes". In the [tenth comparison](../harness/claims/RESULTS10.md), with the sums-of-squares copies
switched off, none of the 25 base tests helped, and growth found "degree at most 2, in every sorted order, the negative
terms at the middle point are nonnegative". It won back 11 of the 12 claims lost, all 12 of them quadratic. The test is
not sound in general, so a cell could defeat it and the boundary would reject that certificate; none was rejected.

Both mechanisms now run inside the hub. The boundary answers a limited number of logged settle questions per problem
(`Boundary.settles`). When the hub's stored menu (`state['claims']['menu']`) switches off a settle piece, the claims
route asks in its place, and the review stores the answers, learns a test and audits it until 200 of its "yes" answers
in a row agree with the boundary (`state['claims']['settle']`). With `menu.learn` on, each review tries one more
removal from the menu. In the [eleventh comparison](../harness/claims/RESULTS11.md), the hub without its termwise copy
relearned the termwise bound within 8 jobs and solved 31 late claims against 22 without learning and 34 for the default
hub. Menu learning matched the default hub with 5% less solve work, at 74% more research work. Menu learning is off by
default.

The boundary has since gained an argument the engine never had: weighted AM-GM allocation (`Box.amgm`), which pays for
each negative term with two or three positive terms whose exponents average to its own. The engine's existing learner
could not express it. Learning from the boundary's reasons could: `box.explain` returns the allocation, and the engine
keeps it as a pattern of exponent offsets and weights (`claim_settle.Patterns`), each a valid AM-GM step. In the
[twelfth comparison](../harness/claims/RESULTS12.md) the patterns won every `muir3` claim that asking won, with no
questions at test time, but lost two other claims: 40 against 39, while asking gave 43. The
[thirteenth](../harness/claims/RESULTS13.md) made the check cheaper and nothing changed. The losses come from a mismatch:
the boundary searches for its own allocation and may not find the engine's, and the audit that prevents rejected
certificates also drops patterns the engine needs. Letting a certificate carry the allocation, for the boundary to check
rather than search for, is the fix this points to.

The [fourteenth comparison](../harness/claims/RESULTS14.md) went further: it rebuilt pieces from a generic elementary
language ([`engine/elementary.py`](../engine/elementary.py)) that names no bound, point or divisibility argument. With
termwise switched off, every search method found "every coefficient is positive", 4 nodes, which proves as many test
claims as the engine's copy (93; 66 without it). With gcd switched off, a learner of conjunctions under a binder, with
counterexample-guided refinement and counterexamples the engine makes itself ([`engine/recover.py`](../engine/recover.py)),
found the gcd argument: for some k, every non-constant coefficient is divisible by k and some coefficient is not. It
proves 84 against 93, because trying every k is charged for; stopping folds early it proves 90, and uncharged, like the
copy, 93. Fair enumeration and plain bottom-up search could not reach it, and guided search on the boundary's answers
alone produced the only rejected certificates. A recovered program runs in a switched-off slot through
`recover.ProgramTest`.

Certificates can also be step proofs ([`docs/STEPS.md`](STEPS.md)). `claims.stepped` writes one with
[`engine/stepwrite.py`](../engine/stepwrite.py) when a substitute carries its own allocations, or when the context asks
for steps, and keeps the cover as the fallback that `entry.py` submits if the step proof is rejected. With learned AM-GM
patterns as allocations, step proofs turned the thirteenth comparison's 40 claims into 41, as many as asking.

In the hub, AM-GM is learned and proved through steps ([`engine/claim_amgm.py`](../engine/claim_amgm.py)). A hub
state `claims.amgm` with learning on fills the AM-GM slot with learned patterns. Where they fail, the slot asks the
boundary to `explain` the cell, if the polynomial is nonnegative at the cell's corners and within a per-job allowance.
Upkeep learns patterns from the allocations. With patterns, the route first tries a direct step proof in the claim's
own variables (`stepwrite.direct`); this proves claims such as a⁶ + b⁶ + c⁶ + 2 ≥ 3a²b²c² over all integers, which no
cover can.

## Order and budget

The route runs only in the hub, on nested claims and on ranges without an end. It gets at most a quarter of the remaining budget, capped at 200,000 units. CP70 keeps the first turn on finite existential claims because it learns from them. It cannot refute a claim, so an eighth of the budget (at most 50,000) is held back for a refutation. `--no-hub`, `--legacy` and the earlier worker modes are unchanged.

## Known limits

Many inequalities in three variables, mixed quantifiers, variable exponents and large smallest solutions (`x*x - 61*y*y == 1`) are not handled. Three-variable congruences can exhaust the allowance.
