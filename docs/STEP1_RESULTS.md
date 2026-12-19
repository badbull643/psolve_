# Step 1 results: does the current engine beat older ones on new problems?

Run 19 Dec 2026 by Claude. The problem set, reference answers, encodings and protocol were committed before any engine ran (see `git log` in this folder).

## Main finding

Nothing after V188 can take a whole problem. CP103 only accepts eight narrow request kinds. On whole problems the oldest engine tested (V114) did best. On CP103's own request kinds, the simplest setting (native FIFO) did best, and the CP98–CP103 learning layers changed nothing.

## Part A: 16 new whole problems (120 s each)

| | V114 (14 Dec) | V188 (15 Dec) |
|---|---:|---:|
| Correct | **16/16** | 10/16 |
| Proved exact (exhaustive or certified) | 9 | **10** |
| Correct from a fitted pattern (not proved) | 5 | 0 |
| Correct via a sample-checked stop rule | 1 (A15) | 0 |
| Correct but unproved best-so-far | 1 (A11) | 0 |
| Unresolved | 0 | 6 |
| Total wall time | 398 s | 7 s |

- V188 rejected every problem with an unbounded integer range (A04, A08, A09, A11, A15) at once ("unbounded/noninteger range"). V114 solved them. The ability was lost between V114 and V188.
- V188 also missed A02 (derangements of 12) when it hit its paid cap. V114 fitted the derangement recurrence.
- On the large counting problems (A01, A03, A07, A16), V188 **proved** the exact answer in under 1.3 s each. V114 got the same answers by fitting a recurrence to small cases, taking 27–110 s and giving no proof.
- The two engines complement each other. V114 has breadth (unbounded domains, pattern finding); V188 has certified exact counting. Together they cover 16/16, with 13 proved.
- **Caveat:** V114 got every problem right, so this set is too easy to show where it tops out. The next set needs to be harder (S1–S4 HMMT problems were 4/9 for V114).

## Part B: 49 new tasks in CP103's request kinds

Built the same way as CP86's datasets (two-thirds of each grid to train on, graded on every point; recurrences extended to 41 terms; sequences forecast 5 held-back terms). None of them matches an archived task.

| Family | native FIFO | native both (default) | CP100 predictive | full CP103 |
|---|---:|---:|---:|---:|
| Arithmetic (8) | 2 | 4 | 4 | 4 |
| Logic (6) | 1 (2 wrong) | 0 (1 wrong) | 0 (1 wrong) | 0 (1 wrong) |
| Graph (5) | 1 | 0 | 0 | 0 |
| Constraint (6) | 4 | 1 | 1 | 1 |
| Recurrence (12) | 5 | 2 | 2 | 2 |
| Sequence (12) | 4 | 4 | 4 | 4 |
| **Correct / 49** | **17** | 11 | 11 | 11 |
| Wrong | 2 | 1 | 1 | 1 |
| Logged work | 75,474 | 94,443 | 94,562 | 94,562 |
| Wall time | 0.85 s | 1.18 s | 3.56 s | 13.5 s |

- Native-both, predictive and full CP103 gave identical grades on every task. Full CP103 ran 4 component tests and 102 extra branch/validation/intervention steps, and adopted nothing.
- FIFO gained 8 tasks over the default and lost 2 (x^2+x+y, x^3-y). This repeats CP89's archived result (66 vs 34) on new tasks.

## Other problems found

- `import full_engine` fails in a fresh checkout of branch `psolver-cp86-information`. `CP88/lab/transfer.py` shadows `CP96/transfer.py` (CP97/refine.py inserts CP96 at sys.path position 1, behind CP88/lab). The engine only runs from `CP103/PSolver.zip`, which leaves out the CP88 file. Part B was run from the zip.
- The workspace ran Python 3.13 rather than the specified 3.12. Every engine ran and reproduced the expected answers on the encoding checks.
- Part A ran while Part B also used the second core, so the wall times are approximate.

## Files

`problems.md`, `answers.py`/`answers.json` (independent reference), `enc_v114/`, `enc_v188/`, `check_enc.py`, `PROTOCOL.md`, `partb.py` and its request/hidden files, `run_parta.py`, `run_partb.py`, and `runs/` (raw engine outputs and logs).
