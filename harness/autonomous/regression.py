"""Replay the original release suite, including a worker with external methods already loaded."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
import shutil
import subprocess
import sys

from campaign import ROOT, dump
sys.path.insert(0, str(ROOT))
from harness.release import evaluate as release


def worker(args):
    out, rc1, trained, q, arm, seed = args
    items = release.tasks(seed, q)
    folder = out/(arm+'-'+q)
    folder.mkdir()
    repo = rc1 if arm == 'rc1' else ROOT
    db = folder/'worker.db'
    if arm == 'loaded':
        shutil.copyfile(trained, db)
    cmd = [sys.executable, str(repo/'solve.py'), 'full' if arm == 'rc1' else 'research', '--db', str(db)]
    status = lambda: json.loads(subprocess.check_output(cmd+['--status'], cwd=repo))
    before = status() if db.exists() else dict(paid=0, events=0)
    batch = 8 if q in ('support','transfer') else 32
    rows = []
    for i in range(0, len(items), batch):
        data = items[i:i+batch]
        path = folder/'queue.jsonl'
        path.write_text(''.join(json.dumps(dict(id=key, mission=v, reference=r))+'\n' for key,v,r in data))
        total = len(data)*1_000_000
        raw = subprocess.check_output(cmd+['--queue', str(path), '--horizon', '64', '--mode','full',
                '--budget', str(total), '--research-budget', str(total//8)], cwd=repo, text=True)
        rows.extend(map(json.loads, raw.splitlines()))
    s = status()
    assert s['paid']-before['paid'] == sum(r['paid'] for r in rows)
    assert s['events']-before['events'] == len(rows) == len(items)
    for r,(key,_,ref) in zip(rows,items,strict=True):
        assert r['record'] == str(key) and r['boundary']['submissions'] <= 1
        if r['status'] == 'solved':
            assert type(r['answer']) is type(ref) and r['answer'] == ref
    dump(folder/'rows.json', rows)
    return (q, arm, sum(r['status']=='solved' for r in rows), len(rows), s['paid']-before['paid'])


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--rc1', type=Path, required=True)
    p.add_argument('--trained', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    args = p.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True)
    seed = release.load(ROOT/'harness/release/results/first.json')['seed']
    jobs = [(out, args.rc1.resolve(), args.trained.resolve(), q, arm, seed)
            for q in release.QUEUES for arm in ('rc1','live','loaded')]
    with ProcessPoolExecutor(6) as pool:
        stats = list(pool.map(worker, jobs))
    for q in release.QUEUES:
        groups = [release.load(out/(arm+'-'+q)/'rows.json') for arm in ('rc1','live','loaded')]
        for items in zip(*groups, strict=True):
            assert len({r['task'] for r in items}) == 1
    dump(out/'summary.json', stats)
    print(stats)
