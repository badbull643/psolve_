# Eighth comparison: a menu the engine pruned itself

Seed 5671798147363491124, drawn after the engine and [protocol](PROTOCOL8.md) were frozen at
`8f443d5b51dd2169b93a1ab9e04a3ac9561628c6893fb4f14c42fb27c6755eb7`. [Full receipts](results/eighth.json).
A pilot on seed 11 is described in the protocol; it led to the 50,000-unit part and question 4.

```sh
python3 harness/claims/compare8.py --seed 5671798147363491124 --out scratch/eighth.json
```

## What the engine removed

On its 56 practice claims, with no answer key, `claim_menu.prune` removed four of the 21 switchable pieces:
**lookahead, shift, primitive stride and primitive cut**. Practice claims proved rose from 47 to 49 and practice work
fell from 4.91 to 4.34 million units. It turned down the other 17. Two refusals show the rule working:

- Without the small-point stage, practice work fell to 3.00 million with the same count of 49, but one proved claim
  changed, so the removal was refused.
- Without shift, work fell by 197 units out of 4.46 million and nothing was lost, so the removal was kept. That
  saving is negligible, and the removal probably cost two claims below.

The 22 trials, one with the full menu and one per piece, cost 97.9 million units of setup work.

## Results

| Menu | New at 200k (32) | New at 50k (32) | Familiar (56) | Four-variable at 2M (12) | Work, all four sets |
| --- | ---: | ---: | ---: | ---: | ---: |
| supplied | 32 | 23 | 46 | 4 | 25.6M |
| **self-pruned** | 32 | **24** | 48 | 4 | **19.5M** |
| hand-pruned (cut and stride) | 32 | 23 | **50** | 4 | 25.2M |
| random removals of four, mean of 3 | 23.3 | 18.0 | 33.0 | 2.7 | |

No verdict was wrong and no certificate was rejected in any arm.

## Verdicts by the rules of the protocol

1. **Yes, narrowly.** Self-pruned proved all 32 new claims at 200,000 units, as did the supplied menu, and 24 against 23
   at 50,000. The extra claim is one `false2` refutation.
2. **Yes.** 32 against a mean of 23.3 for random removals of four pieces.
3. **Yes.** 4 of 12 four-variable claims for both, with 29% less work for the self-pruned menu (12.4M against 17.6M).
4. **Yes, narrowly.** 2.03M against 2.08M units on the new claims at 200,000, 2.4% less.

## How to read it

- **The engine made a supplied piece smaller, and the change held on claims it never practised on.** Nothing was lost on
  the new or four-variable sets. Work fell by 24% across all four sets, most of it on the four-variable claims.
- **The gains in claims are small.** One more new claim at 50,000 units and two more familiar claims. The hand-found
  removal did better on the familiar set (50 against 48). The difference is two `quartic` claims. The engine's menu also left out
  shift and lookahead, and shift was removed for a 197-unit saving. A keep rule that demands a minimum saving would have
  kept it.
- **Setup is expensive.** At the measured average saving of about 46,000 units per claim, the 97.9 million units of
  trials pay for themselves after about 2,100 claims. On the new set alone, where the saving was 1,573 units per claim,
  it would take about 62,000.
- **The menu depends on the draw.** The pilot's practice set led to removing order and the small-point stage as well.
  Without the small-point stage the seventh comparison lost every `falsesym` claim, so a menu learned from one practice
  set can remove a piece another family needs. The rule protects only the claims in practice.
- **Random removal is a strong warning.** Removing four pieces at random cost between 4 and 16 new claims. The pruning
  rule is what makes removal safe, not removal itself.

## What changed in the engine

- [`claim_menu.py`](../../engine/claim_menu.py) holds `trial`, `prune` and `reader`. `claims.search` takes `off`, the
  pieces to leave out of one search, and restores the global switches afterwards.
- `claims.attempt` reads a stored menu from `state['claims']['menu']['removed']` and ignores an invalid one.
- The default hub study does **not** run `prune`, and stores no menu. The supplied menu remains the default. Before that
  changes, the keep rule needs a minimum saving, and the menu should be relearned as practice grows rather than fixed
  from one set.

Later change: the ninth comparison added `claims.SUBSTITUTE`, which changes this harness's fingerprint. Sixty rows of
this run, from the supplied and self-pruned arms on the new and familiar sets, replayed afterwards with identical
verdicts and work.

Later change: the eleventh comparison changed `claims.py` and `claim_menu.py` again. Fifteen rows of the self-pruned arm replayed afterwards with identical verdicts and work.
