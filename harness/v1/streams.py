"""Run uninterrupted V1 learning across restarts on long, distinct job streams."""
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
from harness.v1.value import H, V, audit, check, store, RESTART

MODES = (*V.MODES, 'controller', 'value', 'sustain', *RESTART)
STREAMS = ('recurring', 'shift', 'replication')
JOBS = 512
HORIZON = 64


def workload(seed, stream):
    """The shift stream changes family every quarter without notifying the worker."""
    rng = random.Random(str(('sustain', seed, stream)))
    coefficients = list(range(1, JOBS+1))
    rng.shuffle(coefficients)
    cases = []
    for i, a in enumerate(coefficients):
        if stream == 'shift' and (i//(JOBS//4)) % 2:
            kind = 'sum'
            degree = rng.randint(2, 4)
            mission = V.G.summation(rng, degree)
            mission['parameters']['hi'] = 16000+a
        else:
            kind = 'inverse'
            degree = rng.randint(2, 6)
            mission = V.G.inverse(rng, degree)
            mission['parameters'].update(a=a, b=a+rng.randint(1, 4))
        cases.append((kind, mission, V.G.grade(kind, degree, mission)))
    check(len({json.dumps(m, sort_keys=True) for _, m, _ in cases}) == JOBS, 'duplicate mission')
    return cases


def worker(mode, first):
    if mode in RESTART:
        return RESTART[mode] if first >= V.BLOCK else 'value'
    return mode


def run(mode, cases, command='v1'):
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        queue = Path(tmp)/'jobs.jsonl'
        cmd = [sys.executable, str(ROOT/'solve.py'), command, '--db', str(Path(tmp)/'worker.db')]
        for first in range(0, len(cases), V.BLOCK):
            group = cases[first:first+V.BLOCK]
            queue.write_text(''.join(json.dumps(dict(id=i, mission=m, reference=ref))+'\n'
                                     for i, (_, m, ref) in enumerate(group, first)))
            raw = subprocess.check_output(cmd+['--queue', str(queue), '--mode', worker(mode, first),
                '--horizon', str(HORIZON), '--budget', str(V.BLOCK*V.CAP),
                '--research-budget', str(H.RESEARCH)], text=True)
            batch = [json.loads(line) for line in raw.splitlines()]
            check(len(batch) == V.BLOCK, 'incomplete batch')
            check(sum(r['paid'] for r in batch) == V.BLOCK*V.CAP-batch[-1]['remaining_budget'],
                  'block accounting')
            check(sum(r['research']['work'] for r in batch) <= H.RESEARCH, 'research budget')
            rows.extend(batch)
        status = json.loads(subprocess.check_output(cmd+['--status'], text=True))
    return dict(rows=rows, status=status)


def validate(data, cases, mode):
    rows, status = data['rows'], data['status']
    check(len(rows) == status['events'] == len(cases), 'lost jobs')
    check(len({r['task'] for r in rows}) == len(rows), 'duplicate task digest')
    for i, (r, (_, _, ref)) in enumerate(zip(rows, cases, strict=True)):
        check(r['mode'] == worker(mode, i) and r['record'] == str(i), 'wrong job')
        check(r['boundary']['submissions'] <= 1 and r['boundary']['paid'] == 0, 'checker')
        check(r['solve'] <= r['budget'] <= V.CAP and r['paid'] == r['solve']+r['research']['work'],
              'job ledger')
        if r['status'] == 'solved':
            check(type(r['answer']) is type(ref) and r['answer'] == ref, 'incorrect answer')
    check(sum(r['paid'] for r in rows) == status['paid'] and
          sum(r['research']['work'] for r in rows) == status['research'], 'restart accounting')
    if mode not in V.MODES:
        H.audit(data)
        if mode == 'controller':
            H.audit_prices(data, True, HORIZON, mode)
        else:
            audit(data, HORIZON)


def execute(job):
    out, stream, mode, cases, verify = job
    data = run(mode, cases)
    store(out/f'{stream}-{mode}.json', data, verify)
    validate(data, cases, mode)
    return stream, mode, data['status']['paid'], sum(r['status'] == 'solved' for r in data['rows'])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--seed', type=int)
    p.add_argument('--workers', type=int, default=4)
    p.add_argument('--verify', action='store_true')
    p.add_argument('--only', choices=MODES, help='limit fresh execution during verification')
    args = p.parse_args()
    if args.only and not args.verify:
        p.error('--only requires --verify')
    out = args.out
    if args.verify:
        seed = json.loads((out/'run.json').read_text())['seed']
        check(args.seed in (None, seed), 'wrong seed')
    else:
        seed = secrets.randbits(32) if args.seed is None else args.seed
        out.mkdir(parents=True, exist_ok=False)
    paths = [Path(__file__), ROOT/'v1.py', Path(H.__file__), Path(V.__file__), Path(V.G.__file__),
             ROOT/'harness/v1/value.py']
    store(out/'run.json', dict(seed=seed, jobs=JOBS, horizon=HORIZON, block=V.BLOCK,
          research=H.RESEARCH, engine=V.fingerprint(),
          files={p.name: sha256(p.read_bytes()).hexdigest() for p in paths}), args.verify)
    print('seed', seed, flush=True)
    jobs = []
    for stream in STREAMS:
        cases = workload(seed, stream)
        for mode in MODES:
            if not args.only or args.only == mode:
                jobs.append((out, stream, mode, cases, args.verify))
    with ProcessPoolExecutor(args.workers) as pool:
        for result in pool.map(execute, jobs):
            print(*result, flush=True)


if __name__ == '__main__':
    main()
