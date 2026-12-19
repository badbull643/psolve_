"""Paired V1 and V2 CLI runs, including restarts, changing input order and mixed jobs."""
from collections import Counter
from copy import deepcopy
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from hashlib import sha256
import argparse
import json
import random
import secrets
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.v1 import streams as S
from harness.v1.payback import compare

ARMS = ('frozen', 'memory', 'live', 'sustain', 'recall', 'flat', 'names', 'full')
QUEUES = (*S.STREAMS, 'reversal', 'mixed')
check = S.check


def cases(seed, queue):
    if queue in S.STREAMS:
        return S.workload(seed, queue)
    if queue == 'mixed':
        return S.V.workload(seed)
    rng = random.Random(str(('reversal', seed)))
    result = []
    for i in range(128):
        d = 2+(i//2)%5
        m = S.V.G.inverse(rng, d)
        a = 3+i*7
        b = a+rng.randint(1, 5)
        if i % 2:
            a, b = b, a
        m['parameters'].update(a=a, b=b)
        result.append(('inverse', m, S.V.G.grade('inverse', d, m)))
    return result


def execute(job):
    out, seed, queue, mode, verify = job
    tasks = cases(seed, queue)
    version = 'v2' if mode in ('full', 'names', 'flat', 'recall') else 'v1'
    data = S.run(mode, tasks, version)
    S.store(out/f'{queue}-{mode}.json', data, verify)
    return queue, mode, data['status']['paid']


def audit(data, tasks, mode):
    rows = data['rows']
    check(len(rows) == len({r['task'] for r in rows}) == len(tasks), 'jobs')
    status = data['status']
    check(status['events'] == len(rows) and status['paid'] == sum(r['paid'] for r in rows)
          and status['research'] == sum(r['research']['work'] for r in rows), 'accounting')
    if mode in ('sustain', 'full'):
        S.H.audit(data)
    if mode == 'full':
        # Replay the existing controller with only its own bill. The outer
        # ledger, including acquisition costs, is verified separately below.
        inner = deepcopy(data)
        for r in inner['rows']:
            r['mode'] = 'sustain'
            s = r['research']
            s['work'] -= s.pop('naming', {}).get('work', 0)
            s.get('ledger', {}).pop('naming', None)
        S.audit(inner, S.HORIZON)
    stats = Counter()
    prior, nominated, promoted = set(), {}, {}
    for i, (row, (_, _, answer)) in enumerate(zip(rows, tasks, strict=True)):
        s = row['research']
        check(row['mode'] == mode and row['record'] == str(i), 'arm or order')
        check(row['boundary']['submissions'] <= 1 and row['boundary']['paid'] == 0, 'boundary')
        check(row['solve'] <= row['budget'] <= S.V.CAP and row['paid'] == row['solve']+s['work'], 'bill')
        if row['status'] == 'solved':
            check(type(answer) is type(row['answer']) and row['answer'] == answer, 'bad answer')
        stats.update(paid=row['paid'], solving=row['solve'], research=s['work'],
                     solved=int(row['status'] == 'solved'), rejected=int(row['rejected']))
        study = s.get('naming', {})
        if study:
            check(row['status'] == 'solved' and not row['rejected'], 'untrusted source')
            check(sum(study['ledger'].values()) == study['work'] == s.get('ledger', {}).get('naming', 0)
                  and sum(s.get('ledger', {}).values()) == s['work'], 'bad naming bill')
            stats['naming'] += study['work']
        used = set()
        for op in row['operations']:
            a = op.get('library', {})
            stats.update(tested=op.get('tested', 0), exact_trials=a.get('attempts', 0),
                         paused=int(a.get('paused', False)))
            if a.get('matched'):
                check(op.get('reused') and a['calls'][0] == a['name'], 'bad call')
                check(nominated.get(a['scope']) == a['name'], 'unseen name')
                check(mode != 'flat' or len(a['calls']) == 1, 'composition in flat arm')
                used.add(a['name'])
                stats['matches'] += 1
                if promoted.get(a['scope']) == a['name']:
                    stats['later_calls'] += 1
                    stats['composed_calls'] += int(len(a['calls']) > 1)
            elif op.get('reused'):
                stats['exact_hits'] += 1
        for event in study.get('events', []):
            action = event['action']
            stats[action] += 1
            if action == 'nominate':
                key = event['scope']
                nominated[key] = event['name']
                promoted.pop(key, None)
            elif action == 'promote':
                name = event['name']
                key = next(op['library']['scope'] for op in row['operations']
                           if op.get('library', {}).get('name') == name)
                sources = event['sources']
                check(name in used and len(set(sources)) == 3 and sources[-1] == row['task']
                      and set(sources[:2]) <= prior, 'premature promotion')
                promoted[key] = name
            elif action == 'use':
                check(event['name'] in used and event['name'] in promoted.values(), 'unverified use')
        if row['status'] == 'solved' and not row['rejected']:
            prior.add(row['task'])
    inv = status['inventory'].get('vocabulary', {})
    stats['available'] = len(inv.get('available', []))
    return dict(stats)


def score(out, seed, queue):
    tasks = cases(seed, queue)
    runs, scores = {}, {}
    for mode in ARMS:
        data = json.loads((out/f'{queue}-{mode}.json').read_text())
        runs[mode] = data['rows']
        scores[mode] = audit(data, tasks, mode)
    for mode in ARMS:
        # Every successfully instantiated program must equal the operation
        # produced by a cold fit on the very same obligation.
        for row, cold in zip(runs[mode], runs['frozen'], strict=True):
            for op in row['operations']:
                if op.get('library', {}).get('matched'):
                    check(any(o['goal'] == op['goal'] and o['id'] == op['id']
                              for o in cold['operations']), 'cold operation differs')
        result = {}
        for base in ('frozen', 'memory', 'sustain', 'recall', 'flat', 'names'):
            diff = compare(runs[mode], runs[base])
            diff.pop('curve')
            result[base] = diff
        scores[mode]['against'] = result
    return scores


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--seed', type=int)
    parser.add_argument('--workers', type=int, default=4)
    parser.add_argument('--verify', action='store_true')
    parser.add_argument('--only', choices=ARMS, help='reexecute just one arm during verification')
    parser.add_argument('--quick', action='store_true', help='reversal and mixed queues only')
    args = parser.parse_args()
    out = args.out
    if args.only and not args.verify:
        parser.error('--only requires --verify')
    if args.verify:
        original = json.loads((out/'run.json').read_text())
        seed = original['seed']
        check(args.seed in (None, seed), 'wrong seed')
        queues = original['queues']
    else:
        seed = secrets.randbits(32) if args.seed is None else args.seed
        queues = QUEUES[-2:] if args.quick else QUEUES
        out.mkdir(parents=True, exist_ok=False)
    paths = [Path(__file__), Path(S.__file__), ROOT/'v1.py', ROOT/'v2.py',
             Path(S.V.__file__), Path(S.V.G.__file__), ROOT/'harness/v1/payback.py']
    S.store(out/'run.json', dict(seed=seed, queues=queues, engine=S.V.fingerprint(),
            files={str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in paths}),
            args.verify)
    print('seed', seed, flush=True)
    with ProcessPoolExecutor(args.workers) as pool:
        jobs = [(out, seed, q, m, args.verify) for q in queues for m in ARMS
                if args.only in (None, m)]
        for result in pool.map(execute, jobs):
            print(*result, flush=True)
    for q in queues:
        S.store(out/f'{q}-scores.json', score(out, seed, q), args.verify)


if __name__ == '__main__':
    main()
