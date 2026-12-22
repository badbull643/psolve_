# Seventh comparison: which supplied pieces matter

Seed 3603839701503492066, drawn after the engine, registry and [protocol](PROTOCOL7.md) were frozen at
`2334a82babcf8f61da9d12d487c7e770e2ced64c109ac56dd3d3b4cc34303b0c`. [Full receipts](results/seventh.json).
A pilot on a throwaway seed (7) checked that the harness ran; it changed only the reporting (two stages were not
counted as firing, and a column for the effect on practice was added).

```sh
python3 harness/claims/ablate.py --seed 3603839701503492066 --out scratch/seventh.json
```

The full engine proved 95 of the 112 test claims at 200,000 units, 102 at 1,000,000, and 99 after practice in each
of the three orders. Across all 107 arms no verdict was wrong and no certificate was rejected.

## One piece removed at a time

| Removed | Fired | Proved | Lost | Gained | Lost at 5× | Practice | Change from practice | Recovered by practice |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| termwise (engine's copy) | 2,510 | 60 | 35 | 0 | 35 | 61 | −38 | 0 / 0 / 0 |
| primitive order | 151 | 70 | 25 | 0 | 21 | 70 | −29 | 0 / 0 / 0 |
| deep search | 37 | 70 | 25 | 0 | 23 | | | |
| gcd (engine's copy) | 2,889 | 79 | 16 | 0 | 16 | 83 | −16 | 0 / 0 / 0 |
| residue | 290 | 85 | 10 | 0 | 7 | 89 | −10 | 1 / 1 / 1 |
| scan | 1,042 | 87 | 8 | 0 | 8 | 91 | −8 | 0 / 0 / 0 |
| decisive | 10 | 95 | 4 | 4 | 4 | 95 | −4 | 0 / 0 / 0 |
| outline | 0 | 95 | 0 | 0 | 0 | 91.3 | −7.7 | |
| primitive cut | 5 | 98 | 0 | 3 | 0 | 99 | 0 | |
| primitive stride | 0 | 98 | 0 | 3 | 0 | 99 | 0 | |
| parity | 0 | 96 | 0 | 1 | 0 | 99 | 0 | |
| lookahead, shift, bisect, peel, order, third, fixed moduli, squares, even squares, exchange | 0 to 39 | 95 | 0 | 0 | 0 | 99 | 0 | |

"Fired" counts successes in the full engine on the claims it proved, as the protocol defines it. "Change from
practice" compares the mean of the three practice arms with the full engine's 99.

## Verdicts by the rules of the protocol

- **Load-bearing:** termwise, primitive order, deep search, gcd, residue, scan and decisive. Each loses claims that
  stay lost at five times the budget. Residue's 10 losses include 3 that the larger budget wins back.
- **Cost savers:** only residue, and only partly.
- **Replaceable by practice:** none. Practice won back one lost claim (a `forms` claim without residue), the same
  one in all three orders.
- **Matters only to learning:** the outline. The cold engine never uses it, but without it practice fell from 99 to
  88, 88 and 98 in the three orders, because invented moves could no longer be filed by the obstruction they solve.
- **Not exercised here:** the ten pieces in the last row neither lost nor gained a claim when removed alone.

## Where the losses fall

| Removed | Families lost |
| --- | --- |
| termwise | quartic, quartic1, powers, fourth3, cyclic4, schur2 (4 each); amgm, muirhead5 (3); nested, nested3 (2); nestmix (1) |
| primitive order | three, schur, fourth3, cyclic4, schur2 (4 each); muirhead5 (3); both (2) |
| gcd | squares, cubes, squares3, cubes3 (4 each) |
| residue | divides3, forms (3 each); divides2, both (2 each) |
| scan | squares3, cubes3 (4 each) |
| decisive | falsesym (4), which is false; its smallest counterexamples are found only by trying points |

## Exploratory follow-up: pieces removed together

Written after reading the result above, on the same claims and seed, so it is exploratory.
[Receipts](results/seventh_joint.json), from [`ablate_joint.py`](ablate_joint.py).

| Removed together | Proved at 200k | Lost | Gained | Proved at 5× | Proved after practice |
| --- | ---: | ---: | ---: | ---: | ---: |
| The 13 pieces that lost nothing alone | 93 | 7 | 5 | 97 | 92 |
| shift, bisect and peel | 90 | 5 | 0 | 97 | 94 |
| primitive cut and primitive stride | 99 | 0 | 4 | 102 | 99 |
| squares and even squares | 95 | 0 | 0 | 102 | 99 |

- **Some pieces stand in for each other.** shift, bisect and peel each lost nothing alone, but together they lose 3
  `quartic1` and 2 `cubic` claims, at both budgets and after practice. Removing one at a time understates their value.
- **Two supplied primitives cost more than they give here.** Without the cut-at-1 and stride-by-2 steps the deep
  search wins 4 more claims at 200,000 units (2 `quartic3`, 1 `both`, 1 `muirhead5`) and loses none. These are exactly
  the 4 claims practice adds to the full engine. On this set, what invented moves contribute is the same as deleting
  two unhelpful steps from the menu. This matches comparison 1, where a hand-written order did as well as learning.
- **The engine's sums of squares are unused here.** None of these families needs them, so this set cannot say
  whether they matter.

## How to read it

- **Practice recombines; it does not rebuild.** Invented moves are sequences of the supplied splits, filed under the
  supplied outline. When a cell argument (termwise, gcd), a move that proposes new strides (residue, scan) or a
  primitive step (order) is removed, no sequence of what is left replaces it. That is a statement about the current
  learner: replacing these pieces needs a learner that can propose new arguments and steps and have them checked.
- **The heaviest supplied knowledge is the engine's own copies of the boundary's arguments.** Without termwise
  bounds the engine cannot tell that a cell is settled, so it never stops splitting. The boundary still has the
  argument; only the engine's ability to aim at it is lost.
- **One seed, related practice.** The practice set shares families with the test set, and the ten unexercised
  pieces may matter on other families. The follow-up is exploratory. Removing the cut and stride primitives should be
  confirmed on fresh families, including the four-variable ones, before it changes the default.

## What changed in the engine

Nothing in the default behaviour. [`engine/supplied.py`](../../engine/supplied.py) lists 33 supplied pieces as B
records, 21 of them with switches. `claims.OFF` holds the switches for an ablation run and is empty in normal use;
`claims.FIRED` counts successes without charging the meter. Twelve replayed claims from comparison 4 gave identical
verdicts and work, and [`tests/test_supplied.py`](../../tests/test_supplied.py) checks that every switch is read and
that no removal lets a wrong verdict through.

Later change: the eighth comparison added `off` to `claims.search`, which changes this harness's fingerprint. Fifty rows
of this run, 30 from the full engine and 20 without the ordering step, replayed afterwards with identical verdicts and
work.
