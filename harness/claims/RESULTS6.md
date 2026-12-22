# Confirmatory run: composition at 6,000,000 units per claim

Seed 2396729464995224492, drawn after the engine and [protocol](PROTOCOL6.md) were frozen at
`7da4d150b4f0d736698d70e4cc9fc763c7d1c18f6103e43d8d360ca42406d961`. [Full receipts](results/sixth.json). An earlier launch
crashed before printing any result and is described in the protocol.

```sh
python3 harness/claims/compare6.py --seed 2396729464995224492 --out scratch/sixth.json
```

## New set, 60 claims

| Arm | Verified, three orders | Mean | Largest stored move (splits) |
| --- | --- | ---: | ---: |
| deep | 20 | 20.0 | |
| invent | 20, 20, 20 | 20.0 | 5 |
| **compose** | 22, 22, 22 | **22.0** | 39, 125, 125 |
| compose scrambled | 10, 19, 10 | 13.0 | 5 to 9 |
| compose alone | 21, 22, 22 | 21.7 | 39 to 302 |

As before, `muir3` and `false4` account for 20. The extra claims are four-variable inequalities: `compose` proved four
`maclaurin4` and two `muir4` claims across three orders, and `compose alone` five claims from `muir4`, `maclaurin4` and
`power4`. Nothing proved `pairs4`. No verdict was wrong and no proof was rejected.

## Verdicts by the rules of the fifth protocol

1. **Composition: yes.** `compose` beat `invent` in every order and averaged 22.0 against 20.0 and 13.0 for the scrambled
   control.
2. **Bootstrapping: yes.** Starting empty on the new set, `compose alone` averaged 21.7 against 20 for deep search.

## How to read it

- **Small but real.** Two extra claims out of 60, all from four-variable families that nothing else could prove. Most
  four-variable claims are still out of reach.
- **The moves do compound.** The largest stored moves contain the five-split sorts from the curriculum and grow to 125 and
  302 splits. Each is still a combination of the supplied splits, checked in full by the boundary.
- **Weaker evidence than a fresh test.** These families were exposed by the fifth comparison, and the cap was raised after
  that run failed. This confirms the mechanism once the budget allows it. It does not test new families.
- **Expensive.** Each arm spent around 230 to 290 million units on the 60 claims, mostly on claims it could not prove.

## What changed in the engine

Composition remains off by default, because it was only tested at 2,000,000 and 6,000,000 units per claim, far above what
the hub's claims route receives. Enable it with `claim_deep.settings(..., compose=True)`. The template validator now allows
moves 64 levels deep and up to 4,000 splits, which the earlier limit of 8 levels would have rejected in `hub` mode.
