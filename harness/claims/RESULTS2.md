# Second comparison: strategy search

Seed 5973229092436375628, drawn after the engine and [protocol](PROTOCOL2.md) were frozen at
`d13951290c9e09fbb2ed53d5ddf3582e725989c2cc4bd57f393322762fd5174c`. [Full receipts](results/second.json).

```sh
python3 harness/claims/compare2.py --seed 5973229092436375628 --out scratch/second.json
```

## New families, 60 claims (primary at 200,000)

| Arm | Verified at 200,000, per draw | Mean | At 50,000, mean |
| --- | --- | ---: | ---: |
| cold | 49 | 49.0 | 37.0 |
| first-move | 49, 49, 49 | 49.0 | 37.0 |
| **strategy** | 45, 54, 59 | **52.7** | 32.3 |
| blind proposals | 59, 49, 49 | 52.3 | 37.0 |
| random selection | 54, 34, 49 | 45.7 | 32.3 |
| exposed rule (ceiling from last time) | 49 | 49.0 | 37.0 |

No verdict was wrong and no proof was rejected, in any arm or set.

## Reading

- **By the frozen rule, strategy search passed.** Its mean beat cold, first-move and random selection.
- **The pass is fragile.** The three draws gave 45, 54 and 59. One of them is below cold. At 50,000 units the strategies did worse than no learning.
- **Failure-guided proposals were not shown to help.** Blind proposals reached the same mean, also with one large win.
- **Selection by result does matter.** Coin-flip selection averaged 45.7 and its worst draw solved 34.
- **The gain is new capability, not efficiency.** `fourth3` (three-variable quartic inequalities) went from 0 to 10 in two strategy draws and one blind draw. Nothing else solved any. Practice the engine made itself, such as replacing `a` with `a + p`, gave three-variable claims of this kind.
- **The cost is a regression.** In two draws a learned rule overrode the residue move on remainder obstructions, and `divides2` fell from 9 to 4, or from 7 to 0 at 50,000. Practice contained few such obstructions, so nothing penalised the rule.
- **The rule found by inspection did not transfer.** On the new families it matched cold exactly.
- **Search is expensive.** Each draw spent about 1.8 million units on practice jobs and 40 million on search, against 60 test claims.

## Exposed and familiar sets (secondary)

On the exposed families strategy search averaged 46.0 at 200,000 units against 40 for cold, 41 for first-move and 57 for the hand-written rule. The familiar set was saturated: every learned arm solved all 16 at 200,000.

## What this suggests next

1. A child should not be adopted if it worsens a kind of obstruction that practice barely covers. That would have blocked the remainder regression.
2. Rules that survive several independent searches are more trustworthy than the winner of one. More draws are needed before any claim about guidance.
3. Practice made by the engine was the ingredient that produced new capability. Making that generator learnable is the natural place to let the engine change its own learning procedure.
