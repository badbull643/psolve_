"""Small deterministic CPU stream for inspecting self-application in V1."""
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from harness.feedback import problems as G


def jobs():
    for seed in (71, 72):
        for kind, degree, mission in G.mixed(seed):
            if kind == 'inverse':
                yield dict(mission=mission, reference=G.grade(kind, degree, mission))


if __name__ == '__main__':
    for i, job in enumerate(jobs(), 1):
        print(json.dumps(dict(job, id=f'inverse-{i}')))
