# Protocol: learning methods

Frozen before the seed is drawn. The fingerprint of the files in `methods.py` (`FILES`) is recorded in the results;
the seed is drawn from the operating system's random source after this file is written.

## What is tested

The prover's strategy is now a program ([`engine/tactics.py`](../../engine/tactics.py)). For each kind of goal it
lists the moves to try, in order, with their parameters and guards. The hand-written prover is one such program
(DEFAULT), and it reproduces the earlier frozen results exactly. Six primitives are in a pool that DEFAULT does
not use:

- `sign_split` and `unit_split`: case splits on a variable;
- `residues` on any goal, splitting a goal variable or a hypothesis variable;
- `contradiction`: the hypotheses contradict each other;
- `enumerate`: one case per value of a bounded variable;
- `decide`: proves "not H or C" by deciding H's atoms and remainder statements by cases.

The learner ([`engine/learn.py`](../../engine/learn.py)) changes programs and keeps a change only when the training
problems improve and the validation problems lose nothing. Failures steer where it inserts moves. One level up, the
proposer, which decides what kinds of changes to suggest, is itself data, and is kept or changed by the gains of the
short learning sessions it drives.

## Problems

- **Outside problems:** the 58 miniF2F theorems that the strict translator
  ([`harness/outside/minif2f.py`](../outside/minif2f.py)) accepts, from github.com/openai/miniF2F at commit
  4e433ff5. The 24 from its valid split are for learning. The 34 from its test split are used only in the final test.
- **Family claims:** from the repair and transfer benchmarks, drawn with the seed. Half are added to training, half
  are the validation set, and fresh draws are the family test.

Every claim is true. A claim counts as verified only when the boundary accepts a proof of it. Each attempt has 50,000
units of work and 3 seconds.

## Arms

`default`, `hand`, `learned`, `meta` and `ablated`, as `methods.py` describes them. Learning gets 40 rounds. The meta
level tries 4 proposer variants, each judged by two 12-round sessions. `hand` is fixed in `methods.py` before the
seed is drawn. In the pilot it verified 20 of the 34 outside test problems.

## Questions, and the rule for each answer

1. **Does learning help on unseen outside problems?** Yes if `learned` verifies more of the 34 miniF2F test problems
   than `default`.
2. **Against a developer's hand placement.** Is `learned` at least as good as `hand` on the 34? Reported as yes or no,
   with both counts.
3. **No harm elsewhere.** Does `learned` verify at least as many family test claims as `default`? Yes or no.
4. **The meta level.** Was any proposer variant kept? If one was, does `meta` verify more of the 34 than `learned`?
   Answered with the counts and the learning work of each.
5. **Recovery.** Does learning from the ablated start verify at least as many of the 34 as `default`? Yes or no, with
   what it put back or put in their place.
6. **Soundness.** No wrong answer and no rejected proof in any arm.

The cost of learning (work of every evaluation, number of evaluations, boundary checks, wall time) is reported for
every learned arm, the meta level's included.

## Pilot (before freezing)

- One 40-round session with seed 1, on a different draw of family claims. It kept two changes:
  - `decide` at the front of the `or` list;
  - `enumerate` in the `eq` list.

  Those two took the 34 miniF2F test problems from 13 to 19 verified.
- A 2-round smoke run of `methods.py` (seed 5) to check that the harness runs.
- While building the pool, I looked at failures on all 58 outside problems, both splits, to decide which primitives
  to write. So the primitives are not blind to the test split; only the learning is. `hand` was also composed after
  seeing those failures.
