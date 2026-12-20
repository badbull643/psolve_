"""Paired CLI comparison. Every worker gets a fresh DB per queue, restarted in blocks."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import random
import secrets
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.v2.evaluate import cases as v2_cases

ARMS = {'v2': ('v2', 'full'), 'v2-frozen': ('v2', 'frozen'),
        **{m: ('full', m) for m in ('fixed', 'direct', 'flat', 'memory', 'frozen', 'full')}}
QUEUES = ('history', 'support', 'transfer', 'mixed', 'reversal')
CAP = 1_000_000


def load(path):
    return json.loads(path.read_text())


def history():
    step = ROOT/'harness/step1'
    for key, answer in sorted(load(step/'answers.json').items()):
        yield key, load(step/'enc_v188'/(key+'.json')), answer
    inv = ROOT/'harness/invention'
    for key, score in sorted(load(inv/'results/scores.json')['baseline'].items()):
        yield 'I'+key, load(inv/'missions'/(key+'.json')), score['reference']


def mission(term, **parameters):
    return dict(schema='psolver-v185', kind='evaluate', parameters=parameters, term=term)


def support(seed):
    rng = random.Random(('support-'+str(seed)))
    for d in (2, 3, 4):
        for m in (3, 4, 5, 6):
            s = d*m-3
            domains = ','.join(['integers(1,None)']*d)
            lhs = '+'.join(f't[{i}]' for i in range(d))
            guard = ' and '.join(f't[{i}]<=m' for i in range(d))
            term = f'count(t,tuples({domains}),{lhs}==s and {guard})'
            ref = sum(sum(x) == s for x in product(range(1, m+1), repeat=d))
            yield f'box-{d}-{m}', mission(term, m=m, s=s), ref
    for i in range(4):
        c, e = rng.randint(2, 15), 6+i
        # n+e divides c-e^3. Brute force the resulting finite superset.
        p = mission('maximum(n,integers(1,None),n,(n**3+c)%(n+e)==0)', c=c, e=e)
        yield f'mod-{i}', p, max(n for n in range(1, e**3+1) if (n**3+c) % (n+e) == 0)
        n = rng.randint(15, 23)
        lim = 1+i
        p = mission('count(s,sequences(integers(0,1),n),forall(k,integers(0,n),'
                    'count(j,integers(0,k-1),s[j]==1)*2<=k+b))', n=n, b=lim)
        # Reflection principle for a walk with a one-sided barrier.
        from math import comb
        ways = sum(comb(n, k)-(comb(n, k-lim-1) if k>lim else 0)
                   for k in range((n+lim)//2+1))
        yield f'prefix-{i}', p, ways
        a, b = rng.randint(2, 8), rng.randint(10, 19)
        p = mission('count(t,tuples(integers(0,None),integers(0,None)),'
                    't[0]<t[1]+a and t[1]<b and t[0]%3!=1)', a=a, b=b)
        yield f'indirect-{i}', p, sum(x%3!=1 for y in range(b) for x in range(y+a))
        # Purposefully give a disjunction. Narrowing from one arm would be unsound.
        p = mission('count(t,tuples(integers(1,None),integers(1,None)),'
                    't[0]<=a and (t[1]<=b or t[1]==b+2))', a=a, b=b)
        yield f'branch-{i}', p, a*(b+1)


def transfer(seed):
    # Two practice phases followed by a change in arity and coefficient scale.
    training = [(1,1,10), (1,2,14), (1,3,18), (1,4,19),
                (2,3,15), (3,5,22), (4,7,30), (5,8,40)]
    for i, (k, lo, b) in enumerate(training):
        p = mission('count(t,tuples(integers(1,None),integers(lo,None)),k*t[0]+t[1]<=b)',
                    lo=lo, k=k, b=b)
        yield f'practice-{i}', p, sum(k*x+y<=b for x in range(1,b+1) for y in range(lo,b+1))
    rng = random.Random('transfer-'+str(seed))
    for i in range(16):
        k, w, b = rng.randint(3, 13), rng.randint(10, 24), rng.randint(2500, 8500)
        p = mission('count(u,tuples(integers(1,None),integers(1,None),integers(1,None)),'
                    'u[0]<=w and u[1]<=w and u[0]+2*u[1]+k*u[2]<=b)', w=w, k=k, b=b)
        # Count qualifying (x,y) by a direct scan for each z.
        ref = sum(max(0, min(w,b-k*z-2*y)) for z in range(1, b//k+1) for y in range(1, w+1))
        yield f'transfer-{i}', p, ref


def tasks(seed, q):
    if q == 'history':
        return list(history())
    if q == 'support':
        return list(support(seed))
    if q == 'transfer':
        return list(transfer(seed))
    return v2_cases(seed, q)


def check(flag, message):
    if not flag:
        raise RuntimeError(message)


def run(args):
    queue, arm, cases, control, out, *limits = args
    per_job = limits[0] if limits else CAP
    command, mode = ARMS[arm]
    root = control if command == 'v2' else ROOT
    block = 8 if queue in ('support', 'transfer') else 32
    rows = []
    start = perf_counter()
    with TemporaryDirectory() as tmp:
        cmd = [sys.executable, str(root/'solve.py'), command, '--db', str(Path(tmp)/'test.db')]
        for first in range(0, len(cases), block):
            items = cases[first:first+block]
            path = Path(tmp)/'batch.jsonl'
            path.write_text(''.join(json.dumps(dict(id=i, mission=p, reference=ref))+'\n'
                                    for i, (_,p,ref) in enumerate(items, first)))
            cap = per_job*len(items)
            raw = subprocess.check_output(cmd+['--queue', str(path), '--budget', str(cap),
                '--per-task', str(per_job), '--research-budget', str(cap//8), '--horizon', '64', '--mode', mode], cwd=root, text=True)
            batch = [json.loads(s) for s in raw.splitlines()]
            check(len(batch) == len(items) and sum(r['paid'] for r in batch) ==
                  cap-batch[-1]['remaining_budget'], 'batch ledger')
            check(sum(r['research']['work'] for r in batch) <= cap//8, 'research ceiling')
            rows.extend(batch)
        status = json.loads(subprocess.check_output(cmd+['--status'], cwd=root, text=True))
    seconds = perf_counter()-start
    check(status['events'] == len(cases) and status['paid'] == sum(r['paid'] for r in rows)
          and status['research'] == sum(r['research']['work'] for r in rows), 'restart ledger')
    totals, events = Counter(), Counter()
    for i,(row, (_, _, answer)) in enumerate(zip(rows,cases,strict=True)):
        research = row['research']
        check(row['record'] == str(i) and row['mode'] == mode and row['task'], 'queue mismatch')
        check(row['solve'] <= row['budget'] == per_job and row['paid'] == row['solve']+research['work'],
              'job ledger')
        check(row['boundary']['submissions'] <= 1 and row['boundary']['paid'] == 0, 'boundary')
        if row['status'] == 'solved':
            check(row['answer'] == answer and type(row['answer']) is type(answer), 'incorrect acceptance')
        totals.update([row['status']])
        totals.update(rejected=int(row['rejected']), solving=row['solve'], research=research['work'],
                      paid=row['paid'], obligations=int(row['route']=='obligations'))
        for e in research.get('obligations', {}).get('events', []):
            events[e['action']] += 1
            if e['action'] == 'use' and len(e['calls']) > 1:
                events['composed-use'] += 1
    (out/f'{queue}-{arm}.json').write_text(json.dumps(dict(rows=rows, status=status), sort_keys=True))
    return queue, arm, dict(**totals, events=dict(events), digest=status['digest']), seconds


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--control-root', type=Path, default=ROOT, help='optional pristine V2 checkout')
    p.add_argument('--seed', type=int)
    p.add_argument('--workers', type=int, default=4)
    p.add_argument('--verify', type=Path, help='compare deterministic summary against this file')
    args = p.parse_args()
    original = load(args.verify) if args.verify else None
    seed = original['seed'] if original else (args.seed if args.seed is not None else secrets.randbits(32))
    output = args.out.resolve()
    output.mkdir(exist_ok=False, parents=True)
    cohorts = {q: tasks(seed, q) for q in QUEUES}
    result = dict(seed=seed, workload=sha256(json.dumps(cohorts, sort_keys=True).encode()).hexdigest(),
                  queues={q: {} for q in QUEUES})
    times = {}
    print('seed', seed, flush=True)
    jobs = [(q, arm, cases, args.control_root.resolve(), output)
            for q, cases in cohorts.items() for arm in ARMS]
    with ProcessPoolExecutor(args.workers) as pool:
        for q, arm, stats, seconds in pool.map(run, jobs):
            result['queues'][q][arm] = stats
            times[f'{q}-{arm}'] = round(seconds, 3)
            print(q, arm, stats.get('solved',0), stats['paid'], flush=True)
    for q, arms in result['queues'].items():
        base = load(output/f'{q}-v2.json')['rows']
        for arm, stats in arms.items():
            rows = load(output/f'{q}-{arm}.json')['rows']
            gains, losses = [], []
            for i,(a,b) in enumerate(zip(base, rows, strict=True)):
                check(a['task'] == b['task'], 'unpaired inputs')
                key = f'{i}-{cohorts[q][i][0]}'
                if a['status'] != 'solved' and b['status'] == 'solved':
                    gains.append(key)
                elif a['status'] == 'solved' and b['status'] != 'solved':
                    losses.append(key)
            stats.update(gains=gains, losses=losses)
    (output/'summary.json').write_text(json.dumps(result, sort_keys=True, indent=2)+'\n')
    (output/'seconds.json').write_text(json.dumps(times, sort_keys=True, indent=2)+'\n')
    if original:
        check(result == original, 'summary changed')


if __name__ == '__main__':
    main()
