# First comparison

Seed 5551156863424357886, drawn after the engine and [protocol](PROTOCOL.md) were frozen at
`8348b6de4c5b6bca14a99b0a5118d78f1f6533f28c777a26c5d951030855017b`. [Full receipts](results/first.json). Reproduce with

```sh
python3 harness/claims/compare.py --seed 5551156863424357886 --out scratch/claims.json
```

## Held-out families, 60 claims

| First stage | Verified at 50,000 | Work | Verified at 200,000 | Work |
| --- | ---: | ---: | ---: | ---: |
| cold | 40 | 1,837,668 | 40 | 6,515,018 |
| **learned**, mean of 3 | **42** (42, 42, 42) | 1,500,259 | **42** (42, 42, 42) | 5,388,479 |
| moves shuffled, mean of 9 | 38.0 (37 to 40) | 2,011,459 | 39.8 (37 to 50) | 6,912,587 |
| outlines shuffled, mean of 9 | 40.7 (37 to 42) | 1,620,640 | 42.2 (37 to 54) | 5,657,104 |
| lookahead | 37 | 1,798,897 | 37 | 6,249,617 |
| hand | 42 | 1,499,159 | 42 | 5,387,379 |

No verdict was wrong and no proof was rejected. Work includes failed claims.

## Reading

- **By the frozen rule, learning helped.** It beat cold and both shuffled controls on the primary measure, and used 18% less work than cold. All three training draws agree.
- **The effect is small.** The gain is two claims, both from the family `three`. Forty of the sixty claims were solved by the default order, so the set separates the arms poorly.
- **Most of it is a favourite move.** Five of nine controls with shuffled outlines also reached 42, and at the larger cap that control ties on average. There is little evidence that the learner knew *when* to use a move.
- **A person could have supplied it.** The `hand` order matches it on both counts.
- **Training costs more than it saves at this scale.** Mean training work was 1.76 million units. At 50,000 units per claim it is repaid after about 310 similar claims, and after about 94 at 200,000.

## What the controls revealed

This part was done after seeing the results and is not evidence for the claim above. Two shuffled controls solved 50 and 54 claims at the larger cap. Both happened to use `order` until one variable had power 1 and then `shift`. The learned state used `order` again and ran out of budget. The outlines can express that rule. Practice on one and two variables never met the obstruction, and a study only varies the first few it meets.

Written out by hand, that rule verifies 59 of these 60 claims at the larger cap. On a new draw of `three` and `both` (seed 99) it verifies 17 of 20, against 2 for the learned order and 2 for `hand`. It is not installed. It shows how much a better learner could gain with the same moves and the same outlines, and it is the target for the next version.
