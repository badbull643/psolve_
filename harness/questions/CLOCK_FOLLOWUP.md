# Follow-up after inspecting the first draw

The first run produced a zero edit-frequency preference and the ordinary
degree order. Treat its ranking comparison as inconclusive. Keep the
original run and fingerprint intact. Freeze this follow-up before drawing
another seed. Use the same families, caps, metrics and grader from
[CLOCK_PROTOCOL.md](CLOCK_PROTOCOL.md) with two declared changes.

1. Add one four-bit training instance of independent clears with one
   inactive variable to the three learning arms. Assert a nonzero learned
   direction before evaluation. No test case enters training.
2. Run an additional exploratory arm through the worker's clock question
   with a fresh graph for every case. The supplied affine test goes first.
   Check its weighted potential on every legal edge by direct enumeration.
   If no weighted affine solution is available, fall back to construction
   without training. Count graph, affine and fallback work together.
   This arm tests a supplied solver choice. Exclude it from claims of
   autonomous algorithm discovery.

Use a fresh 63-bit seed. This replication is exploratory because these
generator families have already been inspected. Keep the primary results
separate. Run with an unused output path.

```sh
python3 harness/questions/clock_followup.py --seed SEED --out scratch/replication.json
```
