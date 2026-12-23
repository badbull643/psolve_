# Lemmas carried across shapes

Seed 2159429495161423374, drawn after the [protocol](PROTOCOL_LEMMAS.md) was frozen at
`795d66579c7610e2af69dfac6d575f6f02ab4f7064a0336d7a3782e1ab0710a5`. Receipts: [transfer.json](transfer.json).

```sh
python3 harness/bench/transfer.py --seed 2159429495161423374 --out harness/bench/transfer.json
```

After the run, the prover route and the hub began to use lemmas, so the fingerprint changed. Reruns on the same
seeds gave identical results for this benchmark and for the three earlier ones (generalisation, mixed claims,
repair); only the timings differed.

## What is new

Templates (the [previous step](RESULTS_REPAIR.md)) carry a proof to new numbers but only within one shape. Lemmas
carry a fact to any shape. From its own checked proofs the engine keeps every inequality with no hypotheses that its
cheap methods could not prove. It keeps each one as a closed lemma, together with its proof and smaller forms
([`engine/lemmas.py`](../../engine/lemmas.py)). Training on the repair benchmark's families gave three lemmas, all from
the dominate family:

- a² + b² − a ≥ 0, which a cover proved inside a witness proof;
- its smaller form a² − a ≥ 0, made by setting b to 0;
- a² + b² − b ≥ 0.

The prover uses them where its cheap closers fail. It subtracts positive multiples of lemma instances, at a variable,
its negative, its square or 0, until what is left is evidently nonnegative or a sum of squares. So x⁴ − x² ≥ 0 is
a² − a ≥ 0 at a = x², and a sum over six variables takes six instances.

## Results: 39 test claims of shapes not in training

| Arm | Verified | Wrong | Total work | Median work |
| --- | ---: | ---: | ---: | ---: |
| search | 27 | 0 | 12.5M | 12,105 |
| lemmas (from training, frozen) | **37** | 0 | 2.6M | 5,896 |
| online (also harvesting test proofs) | **39** | 0 | 0.69M | 5,778 |

No proof was rejected and no claim timed out. Failed claims count the full 10⁶ units.

### By family: verified, and median work

| Family | search | lemmas | online |
| --- | --- | --- | --- |
| sum_squares (2–6 variables) | 4/6 · 58,324 | **6/6 · 3,749** | 6/6 · 3,487 |
| signed_sum (2–6 variables) | 0/6 | **6/6 · 38,485** | 6/6 · 54,770 |
| quartic (1–3 variables) | 4/6 · 57,241 | **6/6 · 339** | 6/6 · 3,008 |
| sextic (1–3 variables) | 4/6 · 57,897 | 4/6 · 58,224 | **6/6 · 13,644** |
| two_sided | 6/6 · 6,365 | 6/6 · **512** | 6/6 · 910 |
| pair_bound (control) | 6/6 · 6,085 | 6/6 · 6,085 | 6/6 · 6,085 |
| tilted (control) | 3/3 · 9 | 3/3 · 9 | 3/3 · 9 |

## Verdicts by the rules of the protocol

1. **Reach: yes.** The lemmas arm verified 37, against 27 for search.
2. **Cost where both succeed: yes.** On the 27 claims both verified, the lemmas arm used 240,722 units against
   517,971 for search.
3. **No harm where lemmas do not fit: yes.** On the 9 control claims both arms verified all 9. Work was 88,210 against
   87,958, a ratio of 1.003.
4. **Learning on the way: yes, and yes.** Online verified 39, against 37 for lemmas. On sextic it verified 6 against 4.
5. **Soundness: yes.** No wrong answer in any arm.

## How to read it

- **One fact learned in one place reaches many shapes.** The dominate family's witness proof needed
  a² + b² − a ≥ 0, and a cover gave it. Setting b to 0 gives a² − a ≥ 0. That one lemma then proves:
  - sums of squares over up to six variables, where the search fails because a cover takes at most four;
  - the same sums with either sign on each term;
  - fourth powers, as an instance at a = x²;
  - the two-sided claim inside its witness proof.
- **Learning during the stream reaches what training did not.** No training lemma gives x⁶ ≥ x². The search proved
  the one-variable sextic claims, for about 9,000 to 10,000 units each. Lemmas harvested from those proofs, a⁶ − a² ≥
  0 among them, then proved the two- and three-variable claims. The search could not prove the three-variable ones.
- **More lemmas are not free.** The online arm's larger library made some proofs dearer: quartic's median rose from
  339 to 3,008 and signed_sum's from 38,485 to 54,770. The prover tries every lemma it holds. Ordering lemmas by use,
  and dropping ones that never help, is the obvious next step.
- **Limits.** The test families were written knowing these facts exist. They are close relatives of x² ≥ x, chosen
  to test transfer, not breadth. Only inequality lemmas are learned so far: no equations, divisibility or
  there-exists statements. The pilot (seeds 1 to 4) widened the families and added sextic before the freeze, as the
  protocol records.
