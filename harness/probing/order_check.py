"""Post-hoc check of a frozen controller on mixed arities and reversed order."""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import argparse
import json
import random
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.probing.trial import C, grade, predict


def mixed(seed):
    rng = random.Random(seed)
    for i in range(128):
        n = 10
        sizes = (1, 2, 3, 4)[:2+i%3]
        rows = [tuple(sorted(rng.sample(range(n), k))) for k in sizes]
        rng.shuffle(rows)
        yield n, tuple(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed', type=int, required=True)
    parser.add_argument('--policy', type=Path, required=True)
    args = parser.parse_args()
    p = C.load(args.policy)
    arms = dict(adopted=p, fixed=C.FIXED, stop=C.NEVER,
                always=C.policy(1, p['rank'], p['limit'], p['pool']),
                gate_only=C.policy(p['gate'], 0, C.WIDTH))
    patterns = list(mixed(args.seed))
    with ProcessPoolExecutor(4) as pool:
        records = list(pool.map(predict, [(label, (n, rows[::direction]), arms)
            for n, rows in patterns for label, direction in [('drawn', 1), ('reversed', -1)]]))
    print(json.dumps(grade(records, args.seed), sort_keys=True))


if __name__ == '__main__':
    main()
