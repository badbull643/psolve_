# Learning methods: first results

Seed 2570708617591242461, drawn after the [protocol](PROTOCOL_METHODS.md) was frozen at
`081fad8625f6164f49e98327f98874d9246c9d2e1bc539def618cbc0971b0718`. Receipts: [methods.json](methods.json).

```sh
python3 harness/bench/methods.py --seed 2570708617591242461 --out harness/bench/methods.json
```

After the run, `engine/learn.py` gained the hub's online loop and `engine/prover.py` the candidate trial in its
route, so the fingerprint changed. A rerun on the same seed gave identical results in every arm, down to the work and
the learning cost. The four earlier frozen benchmarks also rerun identically on this code.

## What is new

- **Tactics are data.** The prover's strategy is a program ([`engine/tactics.py`](../../engine/tactics.py)). For each
  kind of goal it lists moves, in order, with their parameters and guards. The hand-written prover is one such
  program (DEFAULT), and it reproduces all four earlier frozen benchmarks exactly.
- **New primitives the default does not use**, in a pool:
  - `decide`: proves "not H or C" by cases on H's atoms and remainders;
  - `enumerate`: one case per value of a bounded variable;
  - `contradiction`: the hypotheses contradict each other (an equation, or two of them, that no integers satisfy;
    inequalities that sum below zero);
  - `residues` over a hypothesis's variables;
  - `sign_split` and `unit_split`: case splits on a variable.
- **A learner** ([`engine/learn.py`](../../engine/learn.py)) changes programs. It inserts, deletes, swaps,
  re-parameterises or guards moves. Failures steer where it inserts. A change is kept only when the training problems
  improve and the validation problems lose nothing.
- **A meta level.** The proposer, which decides which kinds of change to try, is data too. Variants are kept only when
  the learning sessions they drive gain more.
- **Outside problems.** 58 miniF2F theorems translated by a strict translator
  ([`harness/outside/minif2f.py`](../outside/minif2f.py)); 430 were left out. The learning sees only the 24 from
  miniF2F's valid split. The 34 from its test split are used only in the final test.

## Results (50,000 units and 3 seconds an attempt)

| Program | miniF2F test (34) | family test (11) | train (38) | validation (14) |
| --- | ---: | ---: | ---: | ---: |
| default (control) | 13 | 8 | 22 | 11 |
| hand (my placement of the pool moves) | **20** | 8 | 28 | 11 |
| learned | **18** | 8 | 29 | 11 |
| meta (proposer improved first) | 18 | 8 | 29 | 11 |
| ablated start, then learned | 15 | 8 | 23 | 9 |

No proof was rejected and no answer was wrong in any arm. Of the 13 that default verifies on the miniF2F test, 11
are closed computations.

**What the learner kept** (40 rounds, 44 evaluations, 1,125 boundary checks, 29.5M units of work, 275 seconds):

1. `decide` at the front of the list for "or" goals, in round 1;
2. `residues` mod 6 on the goal's variables for "or" goals, in round 19.

The first change came from the failure counts: "or" goals were where the program failed most often.

**New miniF2F test problems verified by the learned program:** mathd_numbertheory_247, 185 and 582,
amc12_2000_p12 and amc12b_2002_p2. The hand program verifies those five and two more, mathd_numbertheory_1124 and
293. Both need `enumerate`, which the learner did not find in this run. In the pilot (seed 1) it did.

## Verdicts by the rules of the protocol

1. **Does learning help on unseen outside problems? Yes.** 18 against 13 for the default.
2. **Against my hand placement? No.** 18 against 20.
3. **No harm elsewhere? Yes.** 8 of 11 family test claims, as for the default.
4. **The meta level. A variant was kept, but it changed nothing.** The kept variant lowered the targeted share of
   insertions from 0.7 to 0.4, gaining 2.5 training problems in short sessions. With it, learning made the same two
   changes, so meta also verified 18. It cost 131M units and 1,151 seconds, about 4.5 times the learning itself.
5. **Recovery? Yes, but by replacement, not rediscovery.** From a start without residue splits for there-exists goals
   and without substitution by an equation hypothesis, learning reached 15, above the default's 13. It did not put
   either move back: it added `decide` and `residues` for "or" goals, as in the main run. It stays below the program
   learned from the full default: 23 against 29 on training, 9 against 11 on validation.
6. **Soundness? Yes.** No wrong answer and no rejected proof.

## How to read it

- **What is real.** The engine changed its own method and kept the change on evidence. Nobody told it to use
  `decide` for "or" goals. The failure counts pointed at those goals, and the boundary-checked results kept the
  change. The program it produced verifies 5 more of 34 miniF2F test problems it never saw.
- **What was supplied.** I wrote the primitives, after looking at failures on all 58 outside problems, the test
  split included. So the primitives are not blind to the test; only the learning is. The learner picks among moves
  and places them; it does not write new moves. And my own placement beat it.
- **The learner is weak.** It proposes changes at random, guided only by failure counts, and keeps one in 20 rounds.
  On three toy problems, only one of seven seeds found the useful change within 12 rounds. Finding `enumerate`, or
  combining two moves that only help together, is beyond it in 40 rounds.
- **The meta level is not yet worth its cost.** Judging a proposer takes whole learning sessions, so each comparison
  is slow and noisy. The variant it kept was within the noise.
- **In the full engine.** The cover-based claims route already solves many of these problems. In a hub stream of 38
  outside problems with variables, it solved most of them, and the prover only two. So the prover's program matters mostly on
  what is left. In the hub, the program now learns online. A candidate change is tried beside the current program
  on each new claim, both proofs checked. It is promoted after two wins with no loss, and the proposer's weights
  follow the outcomes. In that stream no candidate won a conclusive trial, because the claims that reached the
  prover were hard for both programs.

## Next

- **A better proposer.** Mine the moves that succeed inside proofs and the goals where proofs fail, and propose
  changes that connect them, instead of sampling at random.
- **Composite moves.** Let the learner name a sequence of moves that worked together as a new move.
- **Primitives written by the engine.** Moves built from kernel rules, beyond the pool I wrote.
