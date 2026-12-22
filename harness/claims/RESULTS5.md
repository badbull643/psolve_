# Fifth comparison: moves built from invented moves

Seed 1562506334311841199, drawn after the engine and [protocol](PROTOCOL5.md) were frozen at
`1b19902cddd9c1512570425f20fbed6376b4847dd79e91a50a4a4be3f160e7d9`. [Full receipts](results/fifth.json).

```sh
python3 harness/claims/compare5.py --seed 1562506334311841199 --out scratch/fifth.json
```

## New set, 60 claims, 2,000,000 units per claim

| Arm | Verified, three orders | Mean | Largest stored move (splits) |
| --- | --- | ---: | ---: |
| cold | 10 | 10.0 | |
| deep | 20 | 20.0 | |
| invent | 20, 20, 20 | 20.0 | 5 |
| compose | 20, 20, 20 | 20.0 | 5 |
| compose scrambled | 10, 11, 10 | 10.3 | 5 to 12 |
| compose alone | 21, 21, 21 | 21.0 | 39 to 42 |

The 20 are `muir3` and `false4`. Of the four-variable inequalities, only `compose alone` proved any: two `muir4` claims and one
`maclaurin4` claim across three orders. No verdict was wrong and no proof was rejected.

On the curriculum, invent and compose both verified 28 of 30, and the scrambled control 6.

## Verdicts by the frozen rules

1. **Composition: not shown.** `compose` equalled `invent` in every order.
2. **Bootstrapping: yes, narrowly.** Starting with an empty library, composition built moves of up to 42 splits out of
   moves it had found earlier in the same stream, and verified 21 against 20 for deep search.

## Why composition after the curriculum did nothing

Found after seeing the results, so this is not evidence. A four-variable proof built from curriculum moves needs about
760,000 to 1,100,000 units of deep search. At 2,000,000 per claim the early deep stage receives about a third of what is
left after sampling, which is too little. With 10,000,000 units, the curriculum library proved a `muir4` claim from this
set. The cap was chosen without checking the stage share. [A confirmatory run](PROTOCOL6.md) repeats the comparison at
6,000,000.
