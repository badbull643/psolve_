# Twelfth comparison: aiming at an argument the engine never had

Seed 7583906320150924062, drawn after the engine, the new boundary argument and the [protocol](PROTOCOL12.md) were
frozen at `79a279d428aa684ae14ff9d894ec6c7e3ddbbed60371d76d7b06d6a0e0961db7`. [Full receipts](results/twelfth.json).
Three pilots with seed 23 came first; the protocol lists what each changed.

```sh
python3 harness/claims/compare12.py --seed 7583906320150924062 --out scratch/twelfth.json
```

## What the engine learned

In practice the engine asked 5,793 distinct questions in the new AM-GM slot, and 41 were answered yes. The boundary
explained 49 of its answers with allocations. From those the engine kept 63 patterns (one was dropped by the audit),
and a size guard of at most 16 negative and 12 positive terms. The existing learner, from the same yes or no answers,
produced one composite, which proved nothing new.

## Results on 48 test claims

| Arm | Proved | Gained over no slot | Lost | Rejected | Work |
| --- | ---: | --- | --- | ---: | ---: |
| no slot | 39 | | | 0 | 5.10M |
| asking every time | 43 | 3 `muir3`, 1 `quartic3` | none | 0 | 3.24M |
| vocabulary test | 39 | none | none | 0 | 5.03M |
| **patterns** | **40** | 3 `muir3` | 2 `three` | 0 | 4.11M |
| random patterns | 39 | none | none | 0 | 5.19M |

No verdict was wrong and no certificate was rejected.

## Verdicts by the rules of the protocol

1. **Yes, narrowly.** 40 against 39.
2. **Yes.** 40 against 39 for the vocabulary test.
3. **Yes.** No rejected certificate.
4. **No.** Patterns gained one claim net; asking gained four, so half would be two.
5. **Yes.** 40 against 39 for random patterns.

## How to read it

- **Learning from reasons works where learning from yes or no did not.** The existing vocabulary cannot express an
  AM-GM step, and learned nothing useful. Patterns taken from the boundary's allocations won every `muir3` claim that
  asking won, with no question asked at test time. Random patterns of the same shapes won none.
- **The cost of checking patterns cancels most of the gain.** The two lost `three` claims need about 130,000 units with
  no slot and run out at 200,000 with patterns, because the patterns are tried on every sign check that the supplied
  arguments cannot settle. On claims both arms prove, patterns used 22% less work, so the cost falls on the claims
  near the cap.
- **Asking is the strongest arm here.** Each question costs a fixed small charge, while the engine's pattern test costs
  a pass over the polynomial's terms. A better guard, or a cache of earlier results, is the obvious next step.
- **The new argument is worth having.** With the engine aiming at it by asking, four more claims were proved with 36%
  less work, including a `quartic3` claim the default engine misses at this budget.

## What changed

- **Boundary.** `Box.amgm` is a new trusted argument, used after the termwise and square tests, with a cap of 4,000
  combinations per call. `box.explain` gives the reason for a yes and the AM-GM allocation. Fifty rows of the seventh
  and tenth comparisons replayed with identical verdicts and work.
- **Engine.** `claims.MISSING` names arguments the engine has no copy of; only a substitute fills their slot.
  `claim_settle` gains `pattern`, `learn_patterns`, `shape_limits` and `Patterns`. The default engine and the hub do not
  aim at the new argument yet. Questions to the hub's boundary still answer with it, because `settles` uses every
  argument.

Later finding: the [thirteenth comparison](RESULTS13.md) made the pattern check cheaper and nothing changed, so the
reading above that checking cost lost the near-cap claims was wrong. The losses come from a mismatch between the
engine's allocation and the boundary's own search, through the audit that drops patterns the boundary did not confirm.
