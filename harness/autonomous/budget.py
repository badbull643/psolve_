"""Sensitivity only. Repeat the mechanism test at RC1's ordinary solve ceiling."""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from campaign import algebra, dump, run


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--seed', type=int, required=True)
    p.add_argument('--rc1', type=Path, required=True)
    args = p.parse_args()
    folder = args.out.resolve()
    folder.mkdir(parents=True)
    arms = ('rc1','live','flat','fresh')
    with ProcessPoolExecutor(4) as pool:
        results = dict(pool.map(run, [(folder, args.rc1.resolve(), arm, 1_000_000, algebra(args.seed))
                                     for arm in arms]))
    dump(folder/'summary.json', results)
    print({k: (r['train']['solved'],r['test']['solved']) for k,r in results.items()})
