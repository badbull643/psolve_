# Stage 1 task protocol

Fixed before any stage 1 engine run. Changing anything here or in `generator.py` makes a new protocol version with a new freeze; earlier runs are kept and stay comparable only with runs under the same version.

## Freeze

`FROZEN.sha256` holds the hash of `generator.py`. The generation runner (`harness/stage1/run_generation.py`) refuses to run if the hash doesn't match.

## Families

| Family | Use | Task types (chosen at random) | Stated size |
|---|---|---|---|
| `subsets` | training | count subsets of {1..n} with no two differing by d, a sum ≡ r (mod m), a fixed size, equal numbers of even and odd elements, or two of these combined | n in 16–30 |
| `smallest` | training | smallest n with n² + an + b ≡ 0 (mod m), exactly k divisors, n(n+1)/2 ≡ 0 (mod m), or bⁿ ≡ 1 (mod m) | m in 20–500, k in 6–24 |
| `strings` | training | count strings of length n over q symbols with no run of r equal symbols, or avoiding a random word of length 2–3 | n in 14–30, q in 2–3 |
| `arithmetic` | training | Σ x mod m, #{x² ≡ r (mod m)}, Σ ⌊x/k⌋, #{a divides x or b divides x}, for x from 1 to N | N in 20,000–200,000 |
| `permutations` | **held out** | count permutations of {1..n} with no adjacent consecutive values, or avoiding displacements 0 and d | n in 8–12 |

Every reference answer is computed by the generator's own code (dynamic programming, closed forms, direct scans). `tests/test_tasks.py` checks that these agree exactly with the boundary's evaluator on small instances of every task type.

## Seeds

Seeds are never fixed in advance. Each run picks a random salt at run time and records it in its output. The seed for a batch is `sha256(salt | generation | batch | train-or-held)`, so a batch exists only inside the run that uses it, and nobody can tune the engine on it beforehand. A run can be reproduced exactly from its recorded salt.

## Each generation

- **Budget:** 1,000,000 work units per problem, the same in every generation. Experiments and engine work share it.
- **Training measurement:** 2 independent batches of 5 tasks per training family (40 tasks).
- **Held-out measurement:** 1 batch of 5 `permutations` tasks. Measured every generation. The engine never learns from it.
- **Fixed engine state:** the engine state (learned book, policies) is frozen for the whole of a generation's measurement. Between generations the engine may learn only from its own records of training problems.
- **Recorded with every run:** the engine commit, the protocol hash, the salt and every result, including misses.

## Arms (added 19 Dec 2026, before any run under this addendum; generator unchanged)

Each run measures both arms on the same tasks, so the comparison is paired:

- **strict** (the stage 1 headline): the experiment service is switched off. The engine computes any small cases itself with its own metered programs (`engine/own_cases.py`).
- **experiments** (a labelled control): the boundary's experiment service is available.

Results report which kind of evidence each answer has: `proved` (a certificate replayed by the kernel) or `conjecture` (an extrapolation checked only by the boundary).

## Pass criterion

Measured on the strict arm. See `docs/BASELINE.md` section 7: more training problems solved at the same budget over 3–5 generations, larger than the spread between batches, caused by the engine's own changes, with the held-out family improving too.
