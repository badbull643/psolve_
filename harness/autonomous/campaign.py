"""Train once, restart, lock knowledge, grade paired transfers in separate processes."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
from pathlib import Path
import random
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
ARMS = {
    'rc1': ('full', 'full'), 'live': ('research', 'full'), 'flat': ('research', 'flat'),
    'frozen': ('research', 'frozen'), 'memory': ('research', 'memory'),
    'fresh': ('research', 'fresh'), 'v1': ('v1', 'live'),
}


def rows(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def dump(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2)+'\n')


def external(folder):
    keys = json.loads((folder/'references.json').read_text())
    return [dict(id=r['id'], mission=r['mission'], reference=keys[r['id']], digest=r['digest'])
            for r in rows(folder/'missions.jsonl')]


def algebra(seed):
    """Controlled mechanism test. The experimenter chose the three identities."""
    rng = random.Random(seed)
    methods = ['x', 'x*x*x', 'x*x*x+x']

    def record(j, n, phase, kind):
        term = 'total(x,integers(1,y),'+methods[j]+')'
        params = dict(n=n)
        prefix = []
        s = 0
        for i in range(1, n+1):
            s += [i, i**3, i**3+i][j]
            prefix.append(s)
        if kind == 'total':
            question = 'total(y,integers(1,n),'+term+')'
            ref = sum(prefix)
        else:
            params['t'] = rng.randrange(prefix[-1])
            question = 'count(y,integers(1,n),'+term+'>t)'
            ref = sum(v > params['t'] for v in prefix)
        return dict(id=f'{phase}-{kind}-{j}-{n}', reference=ref,
                    mission=dict(schema='psolver-v185', kind='evaluate', parameters=params, term=question))

    train = [record(j, rng.randint(550, 680), 'train', 'total') for j in range(3)]
    test = [record(j, n, 'test', kind) for j in range(3) for kind in ('total','count')
            for n in rng.sample(range(900, 1250), 6)]
    rng.shuffle(test)
    return train, test


def run(params):
    out, control, arm, cap, data = params
    worker, mode = ARMS[arm]
    repo = ROOT if worker == 'research' else control
    folder = out/arm
    folder.mkdir()
    cmd = [sys.executable, str(repo/'solve.py'), worker, '--db', str(folder/'worker.db')]
    summary = {}
    for phase, items in zip(('train','test'), data):
        chosen = mode if phase == 'train' or mode == 'fresh' else 'frozen'
        before = time.monotonic()
        results = []
        for i in range(0, len(items), 24):
            block = items[i:i+24]
            queue = folder/'input.jsonl'
            queue.write_text(''.join(json.dumps({k:r[k] for k in ('id','mission','reference')})+'\n'
                                     for r in block))
            # The same dedicated acquisition allowance is available to every arm.
            allowance = 180_000*len(block) if phase == 'train' else 0
            total = len(block)*cap+allowance
            proc = subprocess.run(cmd+['--queue', str(queue), '--details', '--mode', chosen,
                '--horizon', '64', '--budget', str(total), '--per-task', str(cap),
                '--research-budget', str(allowance)], cwd=repo, capture_output=True,
                text=True, timeout=900, check=True)
            receipts = list(map(json.loads, proc.stdout.splitlines()))
            assert len(receipts) == len(block)
            assert total-receipts[-1]['remaining_budget'] == sum(r['paid'] for r in receipts)
            for q, r in zip(block, receipts, strict=True):
                assert q['id'] == r['record'] and r['mode'] == chosen
                assert r['task'] == q.get('digest', r['task'])
                assert r['boundary']['submissions'] <= 1 and r['solve'] <= r['budget'] == cap
                assert r['paid'] == r['solve'] + r['research']['work']
                if r['status'] == 'solved':
                    assert type(q['reference']) is type(r['answer']) and r['answer'] == q['reference']
            results.extend(receipts)
            with (folder/(phase+'.jsonl')).open('a') as f:
                for r in receipts:
                    print(json.dumps(r, sort_keys=True), file=f)
        elapsed = time.monotonic()-before
        status = json.loads(subprocess.check_output(cmd+['--status'], cwd=repo, text=True))
        dump(folder/(phase+'.state.json'), status)
        if phase == 'test':
            assert status['digest'] == summary['train']['digest']
        summary[phase] = dict(digest=status['digest'], solved=sum(r['status']=='solved' for r in results),
            wrong=sum(r['status']=='wrong' for r in results), n=len(results),
            submitted=sum(r['boundary']['submissions'] for r in results),
            inquiry=sum(r['route']=='inquiry' for r in results), seconds=round(elapsed, 3),
            paid=sum(r['paid'] for r in results), research=sum(r['research']['work'] for r in results))
        assert status['paid'] == sum(r['paid'] for r in summary.values())
        assert status['research'] == sum(r['research'] for r in summary.values())
        assert status['events'] == sum(r['n'] for r in summary.values())
    dump(folder/'summary.json', summary)
    return arm, summary


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--rc1', type=Path, required=True)
    choice = p.add_mutually_exclusive_group(required=True)
    choice.add_argument('--external', nargs=2, type=Path, metavar=('TRAIN','TEST'))
    choice.add_argument('--seed', type=int)
    p.add_argument('--reverse', action='store_true')
    p.add_argument('--workers', type=int, default=7)
    args = p.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    if args.external:
        data = list(map(external, args.external))
        cap = 1_000_000
    else:
        data = algebra(args.seed)
        cap = 100_000
    if args.reverse:
        data[0].reverse()
    for phase, records in zip(('train','test'), data):
        dump(out/(phase+'.json'), records)
    for getter in [lambda r: json.dumps(r['mission'], sort_keys=True)]+(
            [lambda r: r['digest']] if args.external else []):
        assert len({getter(r) for block in data for r in block}) == sum(map(len, data))
    hashes = [hashlib.sha256((out/(name+'.json')).read_bytes()).hexdigest() for name in ('train','test')]
    dump(out/'freeze.json', dict(inputs=hashes, cap=cap, reverse=args.reverse, seed=args.seed))
    with ProcessPoolExecutor(args.workers) as pool:
        futures = [pool.submit(run, (out, args.rc1.resolve(), a, cap, data)) for a in ARMS]
        summary = {}
        for f in futures:
            a, s = f.result()
            summary[a] = s
            print(a, *[(r['solved'], r['wrong'], r['paid']) for r in s.values()], flush=True)
    dump(out/'summary.json', summary)


if __name__ == '__main__':
    main()
