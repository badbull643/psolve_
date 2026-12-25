# Stage 1 with the derivation route, and what the official runner measures

Runs on 2026-12-25 under the stage 1 protocol ([tasks/PROTOCOL.md](../../tasks/PROTOCOL.md)), with the generator
frozen and salts picked at run time. Both runs were made with uncommitted engine changes (`engine_dirty: true` in the
run files); the engine commit they record is `c7ac3e6`.

## The derivation route

[`engine/genesis/route.py`](../../engine/genesis/route.py) answers count and total missions written in the V185
term text (`total(x, integers(1, N), x % m)` and so on). It translates the term into ground-up definitions, keeping
every parameter a symbol, and instantiates statement shapes from a learned book. It tests each instance at the
stated parameters for every N up to 2P + 3, then evaluates it with a metered evaluator. It tries a bounded proof
(100,000 steps, 8 seconds), and the boundary's induction checker replays any proof it finds. The checker is passed
in by `solve.py`; the engine never imports the boundary.

[`harness/stage1/learn_shapes.py`](learn_shapes.py) learns the book between generations. It uses only the previous
run's training problems, regenerated from its recorded salt; the held-out batch is never touched. It searches for
statements about each problem's own definition: right sides over the parameters, with the problem's own function
at smaller arguments counting as one leaf. It stores each statement found as a shape with holes. It adopts the book
only if replaying the training problems in the runner's mode solves more and gets none wrong that the parent did
not.

## Results on the official runner (strict arm)

| Run | Book | Training (40) | Arithmetic (10) | Held-out (5) | Wrong |
|---|---|---|---|---|---|
| [gen 0](runs/gen0_derive-route_b1bf993136875047.json) | empty | 3 | 0 | 0 | 1 (small-cases, not this route) |
| [gen 1](runs/gen1_derive-route_cec0f266bdc4d6ba.json) | learned from gen 0 | **12** | **6** | 0 | 0 |

Between the two runs the engine learned one shape from its own gen 0 training records
([log](improve/shapes_gen0_b1bf993136875047.json)):

    Q(N) = Q(N mod P) + Q(P) · ⌊N / P⌋

It was found on the squares problem and again on Σ (x mod m). Replaying gen 0's training problems with it raised
them from 3 to 12 solved, with no new wrong answers, so it was adopted. In gen 1, on new tasks, it solved every
Σ (x mod m), every squares count and every count of multiples of a or b. For those it used P = m, P = m and P = a·b,
none of which it had been told. All 6 answers are conjectures: the bounded proof attempt never succeeded. None of the
4 floor sums (Σ ⌊x / k⌋) was solved; no shape of this form fits them.

The other families moved by small amounts between generations (subsets 0 → 2, strings 3 → 4). Each generation has
new tasks, so this is batch variation, not an effect of the route, which answers only arithmetic tasks.

## The finding that matters more: the runner does not measure the default solver

`run_generation.py` passes the engine state to `solve.run` explicitly, and an explicit state turns off coordinated
solving (the hub), which has been the default since 21 Dec. Run without an explicit state on the same tasks and in
the same strict arm, the default solver solves all 45 of gen 1's tasks by exact computation
([hub-mode record](runs/hubmode_gen1_derive-route_cec0f266bdc4d6ba.json)):
- the 40 training tasks, including all 10 arithmetic;
- the 5 held-out permutations.

The gen 0 tasks gave the same 45 of 45. The stage 1 numbers so far (3 to 12 of 40, and 0 held-out) describe the
older path only.

Two consequences:
- The pass criterion (more training problems solved over 3–5 generations) is already saturated for the default
  solver at these sizes. Stage 1 can no longer show improvement of the default engine. That needs a protocol
  version with the hub as the measured mode and harder families or sizes.
- In hub mode, derivation is now the last route for counts and totals, because exact computation gives stronger
  evidence than a conjecture. (Run first, it took 6 arithmetic answers from exact computation and gave them as
  conjectures.) With it last, hub-mode results are what they were before this work.

## Not done

- **A learner for the prover's strategy object.**
- **Proofs of the reductions.** The true branch of the induction step needs mod(g, g + 1) = g, a generalisation the
  prover does not find. Until then derivation's answers are conjectures.
- **Floor sums.** These need a quadratic relation in ⌊N / k⌋, beyond the c·T + d forms and the reduction shape.
