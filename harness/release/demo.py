"""Print an independently graded queue for solve.py full --stream."""
from itertools import islice
import json

from evaluate import transfer, history


def main():
    jobs = [*islice(transfer(2106460521), 10),
            *(job for job in history() if job[0] in ('A03', 'A09', 'A11', 'A15'))]
    for key, problem, ref in jobs:
        print(json.dumps(dict(id=key, mission=problem, reference=ref)))


if __name__ == '__main__':
    main()
