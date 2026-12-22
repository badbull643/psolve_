# Fourth comparison: deep search and invented composite moves

Seed 8112961699316216909, drawn after the engine and [protocol](PROTOCOL4.md) were frozen at
`dcdba7d7cfc5f9c77cf6b75a347671bd0d56f95e8ad629d79d5f4b19eaae85d5`. [Full receipts](results/fourth.json).

```sh
python3 harness/claims/compare4.py --seed 8112961699316216909 --out scratch/fourth.json
```

The hub route and the worker were changed after the run so that the hub uses both mechanisms. The comparison calls
`claims.search` directly, so its results do not depend on that wiring, but a replay reports a different source label.

## New families, 60 claims, 200,000 units per claim

| Arm | Verified, five stream orders | Mean | Work |
| --- | --- | ---: | ---: |
| cold | 11 | 11.0 | 10.1M |
| deep (supplied) | 35 | 35.0 | 8.5M |
| **invent** | 39, 41, 40, 41, 41 | **40.4** | 5.9M |
| scrambled templates | 12, 12, 12, 12, 15 | 12.6 | 9.9M |
| invent after exposed | 41, 41, 41, 41, 41 | 41.0 | 5.8M |

By family, `invent` against `deep`: `muirhead5` 9.4 against 4, the same 10 on `schur2`, `cyclic4` and `falsesym`, and the same 0
on `amgm3z` and 1 on `divides4`. At 50,000 units every arm verified 2.

No verdict was wrong and no proof was rejected.

## Verdicts by the frozen rules

1. **Supplied search: yes.** Deep search raised the new set from 11 to 35. This is a better search procedure written by the
   developer, not learning.
2. **Invention: yes.** `invent` beat `deep` in every order and averaged 40.4, using 30% less work. Templates with the same
   shape but scrambled steps gave 12.6, so the gain comes from what the invented moves contain.
3. **Transfer: yes, barely.** A library carried over from the exposed families gave 41.0 against 40.4. That is one family
   (`muirhead5`, 10 against 9.4) and should not be read as strong evidence.

## Other sets

| Set, cap | cold | deep | invent (mean) | scrambled (mean) |
| --- | ---: | ---: | ---: | ---: |
| Exposed, 200,000 | 40 | 52 | 57.2 | 41.6 |
| Exposed, 50,000 | 29 | 26 | 26.0 | (see receipts) |
| Familiar, 200,000 | 16 | 16 | 16.0 | 16.0 |
| Familiar, 50,000 | 14 | 16 | 16.0 | 15.8 |

## Limits

- **Small budgets regress.** At 50,000 units deep search lost three `divides3` claims that cold proved. It takes half of what
  the final lookahead stage used to get.
- **Wrong templates are costly.** Scrambled templates did worse than deep search alone, because a matching template moves
  deep search to the front with a third of the budget, and no later deep stage follows. A template that matches but does
  not transfer would hurt the same way.
- **No arm isolated the scheduling.** Running deep search early without templates was not tested, so part of the gain may
  come from running it first rather than from what the templates contain. The scrambled control shows the content matters
  but does not measure how much the timing adds.
- **Still out of reach:** `amgm3z` (degree 6 over all integers) and `divides4` (four variables).
- **The moves are compositions of supplied splits.** The engine found which compositions to keep. It did not invent a new
  kind of argument.

## What changed in the engine

The hub's claims route now runs deep search and reads invented moves from `state.claims.library`. Only `hub` mode adds new
moves, and only from proofs the boundary accepted. `hub-frozen` reads them without changing state. `--no-hub` and the
earlier modes are unchanged.
