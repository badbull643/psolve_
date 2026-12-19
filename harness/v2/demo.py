"""A small reproducible queue. Each degree gets two sources, one challenge and one reuse."""
from pathlib import Path
import json
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from harness.feedback import problems as G


def jobs():
    rng = random.Random(71)
    for degree in (2, 3, 4):
        for i, (a, b) in enumerate(((3, 5), (11, 7), (13, 17), (23, 19)), 1):
            m = G.inverse(rng, degree)
            m['parameters'].update(a=a, b=b)
            yield dict(id=f'degree-{degree}-{i}', mission=m, reference=G.grade('inverse', degree, m))


if __name__ == '__main__':
    for job in jobs():
        print(json.dumps(job))
