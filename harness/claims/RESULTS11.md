# Eleventh comparison: the hub keeps itself up

Seed 7872390662126687811, drawn after the engine and [protocol](PROTOCOL11.md) were frozen at
`0aee0c2a5dec7eba62b6c596fc97e3b5d40cc237e5d0ffff6812e07893f92f75`. [Full receipts](results/eleventh.json). Two
pilots with seed 19 came first; the first found that the hub could learn an unsound test, which led to the audit loop.

```sh
python3 harness/claims/compare11.py --seed 7872390662126687811 --out scratch/eleventh.json
```

Each arm ran the real hub worker on the same 72 claims in the same order, with its own stored state, one boundary
process per claim, 1,000,000 units per job and 4,000,000 units of research per job.

## Results

| Arm | Solved, all 72 | Solved, second half (36) | Solve work, second half | Research, all | Questions asked |
| --- | ---: | ---: | ---: | ---: | ---: |
| hub | 65 | 34 | 2.09M | 22.7M | 0 |
| termwise off | 42 | 22 | 3.93M | 22.7M | 0 |
| **termwise off, learning** | 59 | **31** | 2.53M | 24.0M | 2,475 |
| **menu learning** | 64 | **34** | **1.98M** | 39.4M | 0 |

No verdict was wrong and no certificate was rejected in any arm.

## Verdicts by the rules of the protocol

1. **Yes.** With settle learning, the hub without its termwise copy solved 31 late claims against 22.
2. **Yes, exactly at the bar.** It won back 9 of the 12, and the bar was 9.
3. **Yes.** No rejected certificate and no wrong verdict in the whole stream.
4. **Yes.** Menu learning solved 34 late claims, as the default hub did, with 5% less solve work.

## What the hub learned

- **Settle test.** The hub asked the boundary questions in the first 8 jobs only: 2,475 in all, keeping 863 distinct
  answers. It learned "negative terms at the far corner", the termwise bound, and the audit confirmed 200 of its "yes"
  answers in a row by job 8. It asked nothing in the second half.
- **Menu.** It tried each of the 21 pieces once, one per job, and kept three removals: lookahead, peel and the
  cut-at-1 primitive. It turned down the other 18, including termwise and the small-point stage.

## How to read it

- **The rebuild works in the real hub, with its audit.** Without the audit, the first pilot learned an unsound test
  from fewer answers and had 3 certificates rejected. The audit turns the boundary's answers into the counterexamples
  that rule such a test out.
- **The three claims still missed trace back to cost.** The learning arm missed three late `muirhead5` and `schur3`
  claims that the default hub solved in about 57,000 units each. It had also missed the one early `schur3` claim (job
  34), which the default hub solved and so could store an invented move from. The likely chain is the one the ninth
  comparison showed: the learned test's own small charge pushes a near-cap `schur3` claim over, and the move it would
  have taught is then missing later. This was not tested directly.
- **Menu learning costs research.** It used 39.4 million research units against 22.7 million, for 5% less solve work
  in the second half, and it missed one early `cubic` claim that the default hub solved. It pays off only over a much
  longer stream.

## What changed

- The boundary answers settle questions (`op: settles`, `Boundary.settles`), with a limit per problem
  (`--max-questions`, default 50,000). Each question is logged; the engine pays for it at a fixed rate.
- The hub's claims route uses a learned test, audited or not, or asks, whenever its stored menu switches off a settle
  piece. Its review stores answers, relearns and audits (`state['claims']['settle']`), and with
  `state['claims']['menu']['learn']` on, tries one removal per job.
- **Defaults.** Settle learning is on but acts only when a piece is switched off, so the default hub is unchanged.
  Menu learning is off unless the stored menu turns it on. `--status` shows both under `inventory.claims`.
