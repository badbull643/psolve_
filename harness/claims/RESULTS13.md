# Thirteenth comparison: a cheaper pattern check did not help, and showed why

Seed 6249375443857981553, drawn after the engine and [protocol](PROTOCOL13.md) were frozen at
`8c2b2797dae21424c5ad688aacfe354f3ef35bc4c807ad3e6b5e4614849a49c9`. [Full receipts](results/thirteenth.json). One
pilot with seed 31 came first; the protocol says what it showed and why the diagnostic arm was added.

```sh
python3 harness/claims/compare13.py --seed 6249375443857981553 --out scratch/thirteenth.json
```

## Results on 48 test claims

| Arm | Proved | Gained over no slot | Lost | Rejected | Work |
| --- | ---: | --- | --- | ---: | ---: |
| no slot | 40 | | | 0 | 4.89M |
| asking every time | 41 | 1 `muir3` | none | 0 | 3.33M |
| first patterns | 40 | 1 `muir3` | 1 `three` | 0 | 3.80M |
| cheaper patterns | 40 | 1 `muir3` | 1 `three` | 0 | 3.80M |
| random cheaper | 40 | none | none | 0 | 4.89M |
| cheaper, nothing blamed | 40 | 1 `muir3` | 1 `schur2` (rejected) | 1 | 3.39M |

No verdict was wrong. The engine kept 63 of 64 patterns after the audit, and learned the guard ranges negative terms
1 to 13, positive terms 2 to 12, degree 3 to 7, largest exponent 2 to 7, variables 2 to 3.

## Verdicts by the rules of the protocol

1. **No.** 40, the same as no slot.
2. **No.** One `three` claim was lost.
3. **Yes.** The same 40 as first patterns, with the same work.
4. **No.** Asking gained one claim; the cheaper patterns gained none net.
5. **No.** 40, the same as random patterns.
6. **Yes.** No rejected certificate.
7. **Yes.** With nothing blamed, also 40: the `three` claim came back and a `schur2` certificate was rejected.

## How to read it

- **Cost was not the problem.** Memory and the feature guard did not change a single result, and the work of the two
  pattern arms is the same. On claims that both no slot and the cheaper patterns prove, patterns used 32% less work.
  The twelfth comparison's reading, that checking cost lost the near-cap claims, was wrong.
- **The problem is a mismatch between two searches.** A "yes" from patterns is always a true AM-GM step, but the
  boundary looks for its own allocation, greedily, and may not find the engine's. The audit drops patterns used in such
  a "yes". That avoids rejected certificates, and also drops patterns the engine needs: here, the one that settles the
  lost `three` claim in a single cell. Keeping every pattern brings that claim back and lets a mismatch through instead,
  which the boundary rejects.
- **The fix is in the certificate.** If a certificate could carry the engine's allocation for a cell, the boundary
  would only have to check it: that the weights sum to one, the offsets balance, and the coefficients suffice. That is
  easier to verify than to search for, and it would remove the mismatch in both directions.
- **The gain from this argument is small on these families.** Asking gained 4 claims in the twelfth comparison and 1
  here, mostly `muir3`.

## What changed

`claim_settle.Patterns` takes `guard` (feature ranges from `learn_guard`) and `remember`, and `forget` clears its
memory. Neither changes an answer, which a test checks. The engine's default behaviour is unchanged. Twenty-four rows
of the twelfth comparison's pattern arm replayed with identical verdicts and work after the refactor.
