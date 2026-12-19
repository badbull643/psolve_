"""A fresh paired workload through the actual V1 CLI, with a process restart."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from pathlib import Path
import argparse
import json
import random
import secrets
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.feedback import problems as G
from harness.integrated.run import fingerprint
from harness.observations.trial import store, check
from tasks import generator as T

MODES = ('frozen', 'memory', 'live')
CAP = 1_000_000
BLOCK = 32


def workload(seed):
    rng = random.Random(seed)
    cases, seen = [], set()

    def add(name, mission, answer):
        key = json.dumps(mission, sort_keys=True)
        if key in seen:
            return False
        seen.add(key)
        cases.append((name, mission, answer))
        return True

    for d in (2, 3, 4, 2, 3, 4, 3, 4):
        m = G.summation(rng, d)
        m['parameters']['hi'] = rng.randint(15000, 40000)
        add('sums', m, G.grade('sum', d, m))
    counts = Counter()
    while min(counts[k] for k in ('counts', 'sequences', 'inverse')) < 8:
        for kind, d, m in G.mixed(rng.getrandbits(64)):
            if kind == 'sum':
                continue
            group = 'sequences' if kind in ('gap', 'parking') else 'counts'
            if kind == 'inverse':
                group = 'inverse'
            if counts[group] < 8 and add(group, m, G.grade(kind, d, m)):
                counts[group] += 1
    for group, generate, target in [('strings', T.strings_task, 8), ('arithmetic', T.arithmetic_task, 8),
                                    ('subsets', T.subsets_task, 6)]:
        while counts[group] < target:
            m, ref, _ = generate(rng)
            counts[group] += int(add(group, m, ref))
    while counts['masks'] < 6:
        n, h = rng.randint(80, 135), rng.randint(5, 11)
        a, b = rng.sample(range(4), 2)
        m = G.mission('count(t,tuples(integers(0,n),integers(0,n)),forall(d,integers(4,h),'
                      '(t[0]%d!=a or t[1]%d!=b) and (t[0]%d==a or t[1]%d==b)))',
                      n=n, h=h, a=a, b=b)
        ref = sum(all((x%d == a) != (y%d == b) for d in range(4, h+1))
                  for x in range(n+1) for y in range(n+1))
        counts['masks'] += int(add('masks', m, ref))
    while counts['proofs'] < 4:
        a, b = rng.randint(2, 40), rng.randint(1, 30)
        m = G.mission('exists(x,integers(0,1000),a*x+b==c)', a=a, b=b, c=a*rng.randint(5, 300)+b)
        counts['proofs'] += int(add('proofs', m, True))
    check(len(cases) == BLOCK*2, 'expected distinct missions')
    # Give every arm the same three increasing degrees, then shuffle.
    tail = cases[3:]
    rng.shuffle(tail)
    return cases[:3]+tail


def run(job, research_cap=CAP, horizon=None, second_mode=None):
    mode, cases = job
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        db = Path(tmp)/'engine.db'
        queue = Path(tmp)/'jobs.jsonl'
        cmd = [sys.executable, str(ROOT/'solve.py'), 'v1', '--db', str(db)]
        if horizon is not None:
            cmd.extend(['--horizon', str(horizon)])
        for first in (0, BLOCK):
            queue.write_text(''.join(json.dumps(dict(id=i, mission=m, reference=answer))+'\n'
                                     for i, (_, m, answer) in enumerate(cases[first:first+BLOCK], first)))
            worker = second_mode if first and second_mode else mode
            output = subprocess.check_output(cmd+['--queue', str(queue), '--mode', worker,
                '--budget', str(BLOCK*CAP), '--research-budget', str(research_cap)], text=True)
            batch = [json.loads(line) for line in output.splitlines()]
            check(len(batch) == BLOCK, 'incomplete batch')
            check(sum(r['paid'] for r in batch) == BLOCK*CAP-batch[-1]['remaining_budget'], 'total work')
            check(sum(r['research']['work'] for r in batch) <= research_cap, 'research overrun')
            rows.extend(batch)
        status = json.loads(subprocess.check_output(cmd+['--status'], text=True))
        check(status['events'] == len(rows) and status['paid'] == sum(r['paid'] for r in rows), 'restart')
        return dict(rows=rows, status=status)


def grade(cases, data):
    result = {}
    for mode, run_data in data.items():
        stats = {}
        for i, ((name, _, answer), row) in enumerate(zip(cases, run_data['rows'], strict=True)):
            check(row['record'] == str(i) and row['task'] == data['frozen']['rows'][i]['task'], 'pair')
            check(row['boundary']['submissions'] <= 1 and row['boundary']['paid'] == 0, 'boundary')
            check(row['solve'] <= row['budget'] <= CAP, 'solver overrun')
            if row['status'] == 'solved':
                check(type(row['answer']) is type(answer) and row['answer'] == answer, 'bad pass')
            for key in ('total', name, 'before' if i < BLOCK else 'after'):
                c = stats.setdefault(key, Counter())
                c[row['status']] += 1
                c.update(work=row['paid'], solving=row['solve'], research=row['research']['work'],
                         rejected=int(row['rejected']), adopted=int(row['research']['decision'] == 'adopt'))
                for op in row['operations']:
                    c.update(operations=1, recalled=int(bool(op.get('reused') or op.get('parents'))),
                             policy_matches=int(bool(op.get('policy'))))
        result[mode] = stats
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--seed', type=int)
    parser.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    out = args.out
    if args.verify:
        seed = json.loads((out/'run.json').read_text())['seed']
        check(args.seed in (None, seed), 'wrong seed')
    else:
        seed = secrets.randbits(32) if args.seed is None else args.seed
        out.mkdir(parents=True, exist_ok=False)
    print('seed', seed, flush=True)
    paths = [Path(__file__), ROOT/'v1.py', Path(G.__file__), ROOT/'harness/representations/reference.py',
             ROOT/'harness/representations/draw.py', ROOT/'harness/integrated/results/combined.json']
    store(out/'run.json', dict(seed=seed, engine=fingerprint(), block=BLOCK, cap=CAP,
          files={str(p.resolve().relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in paths}),
          args.verify)
    cases = workload(seed)
    with ProcessPoolExecutor(3) as pool:
        for order in ('increasing', 'shuffled'):
            if order == 'shuffled':
                random.Random('order'+str(seed)).shuffle(cases)
            data = dict(zip(MODES, pool.map(run, [(k, cases) for k in MODES]), strict=True))
            store(out/(order+'-attempts.json'), data, args.verify)
            scores = grade(cases, data)
            store(out/(order+'-scores.json'), scores, args.verify)
            for k in MODES:
                print(order, k, dict(scores[k]['total']), flush=True)


if __name__ == '__main__':
    main()
