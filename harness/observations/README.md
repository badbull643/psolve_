# Can PSolver construct a missing observation?

Run from the repository root with Python 3.12 or later. Use a fresh directory. The first command fits the observation, saves it and measures its transfer. The second repeats the calculations and checks the local files. The final command uses the saved program in the normal solver.

```sh
python3 harness/observations/trial.py --out scratch/observations
python3 harness/observations/trial.py --out scratch/observations --verify
python3 solve.py harness/invention/missions/16.json --budget 1000000 --discover --observation scratch/observations/observation.json --max-submissions 0
```

Specify `--seed INTEGER` for a particular draw or omit it for a new seed. To replay the three development draws, use seeds `2123293271`, `4108546545` and `925873878` with separate output directories. The local files include source fingerprints, training attempts, the observation, predictions and a summary. The two command-line invocations of the trial use the same seed during verification. This is deterministic replay with a separate witness check and independent answer enumeration. It assumes the recorded source and inputs. It provides no external attestation.

## Design

Use a single ungraded binary sequence problem. Extract the read positions of its constraints with the existing compiler. The engine sees the current step, assignment position and frequency of that position in the constraints. It can propose additional scalar observations over the original lists of positions.

1. Ask if deleting a position immediately after a step would break a subsequent scheduled read. Treat retaining an unneeded value as undesirable for training. This local training objective is supplied.
2. Try replacing one coordinate occurrence with another legal coordinate inside a scope. Keep the first internal probe giving identical scalar inputs with opposite decisions. The probe changes a read pattern solely inside the training procedure. Check this witness independently by replaying the outstanding read events.
3. Enumerate observation programs from filters, row measurements and reductions. Fit a comparison using the observation. Reject any feature that leaves a known conflict unresolved in the guided condition. Verify the resulting decision at every practice cut. The original clause scopes, grammar, enumeration order, edit operation and critic are supplied.
4. Freeze the program and digest. Use the same file in both counters. Each counter supplies its own scopes in assignment order and verifies the entire proposed deletion schedule before executing it. A deleted input cannot reappear. A plan may keep extra values. No answers or fitted tables are stored in the observation.

## Comparisons

Use one million engine work units per training attempt and per measured counting call. Count unsuccessful programs and counterexample checks. Training includes mission parsing, scope extraction, probes, fitting and preflight. Measurement starts with a parsed task, matching the earlier component audit. Loading, orchestration and external checks are outside these implementation-specific work estimates.

| Training condition | What changes |
|---|---|
| scalar | Produce a conflicting pair as a certificate against every deterministic function of the original three scalars. |
| unfiltered | Allow aggregate observations of whole lists with no row filtering. |
| one | Fit on the single original read pattern without trying an edit or screening. |
| plain | Use the same edited pair, candidates, comparison learner and ordering as guided. Skip collision screening. |
| guided | Screen features on the conflicts before fitting comparisons. |

In the two paired arms, a feature with the same value on a conflict cannot support a correct decision. The order of remaining candidates stays fixed. Both arms should find the same first fit when they finish within budget. Compare actual work as well as comparison counts. A program may also succeed without a probe. Keep that control separate.

## Transfer and robustness

Freeze the implementation before drawing three seeds. Each seed generates the following comparisons. Report repeated inputs as repeated draws. Templates and the main practice problem are developer-designed. The necklace is an exposed development case.

- Use the [framework generator](../framework/trial.py) for five sequences, five functions, five subsets and five colourings. Compare the learned observation with the handwritten rule, the existing projection book and the [earlier peer-list experiment](../framework/README.md). Charge its practice separately. The earlier implementation still allocates the stock last-read table behind the scenes.
- Run eight block-equality counts with additional cyclic pair or triple constraints and the necklace separately through the partition procedure. Compare with the ordinary quotient counter. Check actual program use in every quotient, require a nonempty retained set somewhere in each task and replay the partition identities. Generate predictions before grading against original assignments and the archived necklace calculation.
- Draw 24 other six-position practice graphs per seed, four distinct edges per graph. Count how often pairing with another random graph naturally exposes a conflict. Compare single-input fitting with probing that first graph, then compare guided and plain on the same generated pair. Repeat this training from scratch for each graph. Stress-test each fitted program on all 105 sets of one or two distinct nonempty scopes of arity at most three on four positions. Report exact schedules, conservative schedules, unsafe programs stopped by preflight and training failures separately. Count each program once at its worst outcome. These small schedules are reused throughout, and the stress test is outside training.

The harness tests components independently so another solver route cannot hide a failure. The CLI can continue to other routes after a refusal. Look for `observation` in the fold trace or the individual quotient records to establish actual use.

## Follow-up on overfitting

The [follow-up experiment](refine.py) was designed after seeing an unsafe rule from the first trial. A rule can pass its practice schedules yet discard a coordinate before a later read. The question is whether internal challenges can catch this before external testing.

```sh
python3 harness/observations/refine.py --seed 4206229488
python3 harness/observations/refine.py --seed 4206229488 --reverse
```

Use the same one-million-unit cap for each of three continuations. Enumerate all 1,365 sets of four distinct pairs on six positions. Use one canonical row order per set. The second command is a sensitivity check using the reverse of each order, with the same evaluation patterns. Start each continuation at the same first guided fit and charge for it in full. The order of rows can change which probe is tried first.

- **Initial** freezes the first fit immediately.
- **Extra** adds the first different one-coordinate probe and refits on all three schedules unconditionally.
- **Challenge** checks up to eight different edits of the original, skipping the initial probe. The first read failure triggers one refit on all three schedules. When every check succeeds, keep the original program. Excess retention alone cannot trigger repair.

The follow-up policy is supplied by the experiment. The learner constructs the programs. Freeze every fit before evaluation. Classify each by its worst outcome on the 105 small patterns and separately on 200 generated patterns with 7–11 positions, 3–13 rows and 1–5 distinct positions per row. Stop checking a suite at the first refused plan. Verify required inputs independently for accepted plans. Identical programs share one external evaluation. These are counts of training starts, and many produce identical programs. Include all probe and refit work. The stress checks are grading overhead.
