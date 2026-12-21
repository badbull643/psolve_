# Finite alphabet transfer and subset certificates

Run the existing worker comparison from the repository root with Python 3.12.
Choose a fresh output directory and draw the seed after freezing the sources.

```sh
python3 harness/questions/compare.py --abstraction --seed SEED --freeze SOURCE --out scratch/abstraction
```

All arms see six learning jobs followed by eighteen frozen jobs. The four
workers are memory only, recursive RC2, a permanently frozen hub with no
training, and the live hub followed by frozen replay. The first phase has
four shifted parity problems over varying alphabets and two subset spacing
problems. The second phase includes six larger parity problems, four
three-class residue problems, four interval groupings and four cycles.
Shuffle each phase. Restart the session per job. Use a separate database
per arm. Reject any frozen state change. Give every solve 200,000 units
and at most one independent submission. Allow up to 18,000 extra research
units per training job. Count all metered work including unsuccessful trials.

The generator independently counts products by conditioning on each common
observation. It exhaustively enumerates subsets for the other family. Each
job's elapsed time includes mission file setup, opening the session, state
inspection, worker execution, boundary startup, grading and session close.
It excludes generating the common input draw and references, interpreter
startup of the harness and serialization of the comparison log. Report
outcomes and charged work first. Timing is a single local observation.
Measure verified label reuse separately from the supplied graph and
contraction algorithms. This comparison does not isolate a causal benefit
from self-improvement.
