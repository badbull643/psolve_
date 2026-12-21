# Same-job discovery and later transfer

Run the existing comparison runner in Python 3.12. Choose an unused directory.

```sh
python3 harness/questions/compare.py --transfer --seed SEED --freeze SOURCE --out scratch/transfer
```

This is a local engineering comparison. The developer supplied the grammar,
factor representations and generators. Draw a seed after fixing these settings.
No generator names, grades or expected answers enter the engine. Generate the
reference for every binary case by exhaustive enumeration outside the worker.
For scalar sums use direct arithmetic over the original interval.

Run 8 training and 24 later cases. Use shuffled coordinate labels, fresh
parameters and larger inputs. Train on scalar square and cube residues,
Boolean parity chains and weighted exclusions. Add two later structures
absent from training, mixed orientations and nonlinear count constraints.
Restart the session for every case. Give each arm a fresh database. Compare
memory, recursive, cold hub and learning hub. The cold hub runs frozen on
every job. The learning hub can construct methods during the first eight jobs.
In the later phase all arms run frozen. Check that the state digest is
unchanged in every frozen call. Use the same task order, 20,000 solve units
each and at most 18,000 extra research units per training job, including
unsuccessful work. Allow one independent submission. Report every failed
or wrong answer. Compare verified solves first and total charged work second.
This meter excludes startup, Python overhead and independent grading.
The benchmark does not isolate a causal benefit from the act of learning.
