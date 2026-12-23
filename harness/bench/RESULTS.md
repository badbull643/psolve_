# The step prover: mixed quantifiers, and learned witness templates

Seed 8287713793461637596, drawn after the prover and [protocol](PROTOCOL.md) were frozen at
`7069c55f43a7d6f128487486c444bef79fc81ceec55686857ee8fcdfbcfeb40f`. Receipts: [generalisation](results.json),
[mixed claims](mixed.json).

```sh
python3 harness/bench/generalize.py --seed 8287713793461637596 --out harness/bench/results.json
python3 harness/bench/mixed.py --seed 8287713793461637596 --out harness/bench/mixed.json
```

After the run, `engine/prover.py` gained the hub's storage of the library (`records`, `merge`, `check_library`, and
the route reading the stored library), so its fingerprint is now `b36ad197…`. A rerun with that code on the same seed
gave the same proofs, witnesses, verdicts and work for every claim; only the timings differed. The prover then gained
a substitution tactic and proof templates ([RESULTS_REPAIR.md](RESULTS_REPAIR.md)); a second rerun again gave the
same results, and the mixed claims are still 25 of 25.

## Mixed claims

Before the prover, the engine solved none of these: its claims route needs a chain of one quantifier, and no other
route takes a claim with a variable bound inside another quantifier.

| Family | Example | Verified |
| --- | --- | ---: |
| above | for every a there is b with b² > c·a + d | 3 / 3 |
| divisible | for every n there is k with n³ − n = 6k (and other products) | 3 / 3 |
| indivisible | for every n there is k with n² = 2k (false) | 3 / 3 |
| square_floor | there is x with y² − 2cy + x ≥ 0 for every y | 3 / 3 |
| bigger | for every n there is m > n with m % 2 = r | 2 / 2 |
| dominate | for every a, b there is c ≥ a + s and c ≥ b + t | 3 / 3 |
| cancel | for every x, y there is z with cx + dy + z = e | 3 / 3 |
| difference | every n is a difference of two squares (false) | 1 / 1 |
| halves | for every n there is k with n = 2k or n = 2k + 1 | 1 / 1 |
| no_root | for every x, x² ≠ c for a non-square c | 3 / 3 |

**25 of 25 verified, none wrong or rejected.** (Some families have only one or two distinct claims in their parameter
range.) The true claims are proved with witnesses: equations solved for the witness, data fits, or small polynomials
checked on a grid of large values. Several need residue splits, for example n³ − n = 6k by n mod 6 with a cubic witness
in each case. The false claims are refuted by a counterexample and a proof that it fails.

## Generalisation

| Family | No library | Learned library |
| --- | ---: | ---: |
| square_floor (c from 20 to 60) | 0 / 6 | **6 / 6** |
| dominate (s from 20 to 80) | 0 / 6 | **6 / 6** |
| above_square (c from 25 to 90) | 6 / 6 | 6 / 6 |
| shifted (c from 20 to 70) | 6 / 6 | 6 / 6 |
| cancel, control (numbers to 180) | 6 / 6 | 6 / 6 |
| **total** | **18 / 30** | **30 / 30** |

Training proved all 30 small-number claims. No proof was wrong or rejected; the library's predictions were used 18
times.

## Verdicts by the rules of the protocol

1. **Mixed claims: 25 of 25**, none wrong.
2. **Generalisation: yes.** 30 against 18.
3. **Soundness: yes.** No proof was wrong or rejected in either arm.

## How to read it

- **The library reaches what the search cannot.** For y² + 66y + x ≥ 0 the witness is x = 1,089 = 33². The prover's
  own search tries constants up to 8 and samples witnesses up to 200. The library had seen x = c² for c from −6 to 6
  and fitted the witness as a quadratic in the coefficient of y. The proof is then three steps. For c ≥ a + 76 and
  c ≥ b + 76 it predicted a² + b² + 76, which works because a² − a ≥ 0 for every integer.
- **What was learned is a relation, not a list.** Each witness coefficient is a function of the claim's numbers (a
  constant, linear in one number, linear in all, or quadratic in one), accepted only when it also fits one more solved
  instance than it has parameters.
- **What to learn from matters.** The pilot found that a library which predicts too early teaches itself: a witness
  that is valid but not minimal (x = 9 where 4 suffices) is used again and recorded again. Learning only from the
  search's own smallest witnesses, and asking for one more instance than parameters, fixed it.
- **Limits.** Each family has one fixed shape, so this is the simplest kind of transfer: same shape, new numbers. The
  families were written knowing which witnesses exist. Two families were within reach of the prover's own data fit even
  at large numbers, so the library added nothing there.
