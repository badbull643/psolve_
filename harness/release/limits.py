"""Exploratory transfer study at a smaller per-job cap. Practice is charged."""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import argparse
import json
import secrets
from evaluate import ROOT, load, run, transfer


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--seed', type=int)
    p.add_argument('--control-root', type=Path, default=ROOT)
    p.add_argument('--cap', type=int, default=25000)
    args = p.parse_args()
    seed = args.seed if args.seed is not None else secrets.randbits(32)
    out = args.out.resolve()
    out.mkdir(exist_ok=False, parents=True)
    cases = list(transfer(seed))
    arms = ('v2', 'fixed', 'flat', 'full', 'direct')
    jobs = [('transfer', k, cases, args.control_root.resolve(), out, args.cap) for k in arms]
    with ProcessPoolExecutor(5) as pool:
        records = list(pool.map(run, jobs))
    result = dict(seed=seed, cap=args.cap, arms={})
    base = load(out/'transfer-v2.json')['rows']
    for _, arm, stats, _ in records:
        rows = load(out/f'transfer-{arm}.json')['rows']
        if [x['task'] for x in rows] != [x['task'] for x in base]:
            raise RuntimeError('unpaired jobs')
        result['arms'][arm] = dict(stats, practice=sum(x['status']=='solved' for x in rows[:8]),
                                  test=[x['status'] for x in rows[8:]])
    (out/'summary.json').write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
    print('seed',seed)
    for arm, data in result['arms'].items():
        print(arm, data['practice'], data['test'].count('solved'), data['paid'])


if __name__ == '__main__':
    main()
