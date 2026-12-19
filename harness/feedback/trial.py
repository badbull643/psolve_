"""One adoption followed by three mixed draws with no further learning of the policy."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from pathlib import Path
import argparse
import json
import secrets
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.feedback import learner as L, problems as G
from harness.integrated.run import fingerprint
from harness.observations.trial import store


def predict(job):
    mission, policies = job
    return {name: L.run(mission, p) for name, p in policies.items()}


def summarize(examples, predictions, charges):
    sections = {}
    for (kind, degree, mission), arms in zip(examples, predictions, strict=True):
        expected = G.grade(kind, degree, mission)
        scope = 'familiar' if kind in ('sum', 'inverse') else 'transfer'
        group = kind
        if scope == 'transfer':
            group = 'sequences' if kind in ('gap', 'parking') else 'partitions'
        for key in (group, scope, 'mixed'):
            counts = sections.setdefault(key, {a: Counter() for a in charges})
            for arm, row in arms.items():
                c = counts[arm]
                status = row['status']
                if status == 'answered':
                    status = 'correct' if type(row['value']) is int and row['value'] == expected else 'wrong'
                    c['fitting'] += row['fitting']
                    c['candidates'] += row['candidates']
                c[status] += 1
                c['work'] += row['work']
                c['cheaper'] += int(row['work'] < arms['frozen']['work'])
                c['dearer'] += int(row['work'] > arms['frozen']['work'])
    for arm, c in sections['mixed'].items():
        c['training'] = charges[arm]
        c['total'] = charges[arm]+c['work']
    return sections


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--seed', type=int)
    parser.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    out = args.out
    if args.verify:
        seed = json.loads((out/'run.json').read_text())['seed']
        L.check(args.seed in (None, seed), 'wrong seed')
    else:
        seed = secrets.randbits(32) if args.seed is None else args.seed
        out.mkdir(exist_ok=False, parents=True)

    def save(name, data):
        path = out/(name+'.json')
        store(path, data, args.verify)
        return path

    sources = [Path(__file__), Path(L.__file__), Path(G.__file__), ROOT/'harness/observations/trial.py',
               *(ROOT/'harness/representations'/f for f in ('audit.py', 'draw.py', 'reference.py'))]
    save('run', dict(seed=seed, runtime=fingerprint(), training_cap=L.LIMIT, cap=L.CAP,
                     files={str(p.resolve().relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                            for p in sources}))
    print('seed', seed, flush=True)
    practice, validation = G.source(seed), G.source(seed, True)
    policies = dict(frozen=L.PARENT, all_failures='cases')
    charges = dict(frozen=0, all_failures=0)
    for name in ('constant', 'editable'):
        state, log = L.learn(practice, validation, constants_only=name == 'constant')
        L.check(log['work'] == sum(log['ledger'].values()) <= L.LIMIT, 'acquisition work')
        save(name+'-training', log)
        policies[name] = L.load(save(name, state))
        charges[name] = log['work']
    print('policies', policies, flush=True)

    examples = [item for draw in range(3) for item in G.mixed((seed, draw))]
    jobs = [(m, policies) for _, _, m in examples]
    with ProcessPoolExecutor(4) as pool:
        rows = list(pool.map(predict, jobs))
    save('predictions', [dict(mission=m, arms=row) for (m, _), row in zip(jobs, rows, strict=True)])
    results = summarize(examples, rows, charges)
    save('results', results)
    print(json.dumps(results['mixed'], sort_keys=True))


if __name__ == '__main__':
    main()
