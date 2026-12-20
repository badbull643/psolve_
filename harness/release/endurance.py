"""Matched sustained workload. Compare every report and the final restart ledger."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
from evaluate import run, load, ROOT
from harness.v1.streams import workload


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--seed', type=int, required=True)
    p.add_argument('--control-root', type=Path, default=ROOT)
    args = p.parse_args()
    out = args.out.resolve()
    out.mkdir(exist_ok=False, parents=True)
    cases = workload(args.seed, 'shift')
    jobs = [('shift', k, cases, args.control_root.resolve(), out) for k in ('v2', 'full')]
    with ProcessPoolExecutor(2) as pool:
        records = list(pool.map(run, jobs))
    a, b = [load(out/f'shift-{arm}.json') for arm in ('v2', 'full')]
    changes = []
    for i, (x,y) in enumerate(zip(a['rows'], b['rows'], strict=True)):
        if x['task'] != y['task']:
            raise RuntimeError('input mismatch')
        if x != y:
            changes.append(i)
    stats = dict(seed=args.seed, changed_rows=changes, same_status=a['status'] == b['status'],
                 arms={arm: result for _,arm,result,_ in records})
    (out/'summary.json').write_text(json.dumps(stats, indent=2, sort_keys=True)+'\n')
    (out/'seconds.json').write_text(json.dumps({k: t for _, k, _, t in records}))
    print(stats)


if __name__ == '__main__':
    main()
