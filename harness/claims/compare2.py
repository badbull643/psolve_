"""Frozen comparison of strategy search on claims. See PROTOCOL2.md.

    python3 harness/claims/compare2.py --seed SEED --out harness/claims/results/second.json
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import random
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import compare as first                                 # noqa: E402  (also puts engine/ on the path)
from compare import N, O, Z, mission, solve, summary    # noqa: E402
import claim_policy                                     # noqa: E402
import claim_strategy                                   # noqa: E402
import claims                                           # noqa: E402

ROOT = first.ROOT
NEW = ('fourth3', 'amgm', 'falsewide', 'squares3', 'divides2', 'nested3')
CAPS = (50_000, 200_000)
STUDY = 40_000_000
VARIANTS = (('strategy', 'guided', 'fitness'), ('blind proposals', 'blind', 'fitness'),
            ('random selection', 'guided', 'random'))
FILES = ('harness/claims/PROTOCOL2.md', 'harness/claims/compare2.py', 'harness/claims/compare.py', 'engine/claims.py',
         'engine/claim_policy.py', 'engine/claim_strategy.py', 'boundary/box.py', 'boundary/certificate.py',
         'questions_worker.py', 'engine/campaign.py')


def fingerprint():
    return sha256(b''.join((ROOT/p).read_bytes() for p in FILES)).hexdigest()


def fourth3(rng):
    k, e, s = rng.randrange(1, 5), rng.randrange(0, 7), rng.choice([0, 1, 2])
    d = f'integers({s},None)'
    return f'forall(a,{d},forall(b,{d},forall(c,{d},{k}*(a**4+b**4+c**4)+{e}>={k}*a*b*c*(a+b+c))))', True


def amgm(rng):
    n, k, e, s = rng.randrange(3, 7), rng.randrange(1, 4), rng.randrange(0, 6), rng.choice([0, 1])
    d = f'integers({s},None)'
    return f'forall(a,{d},forall(b,{d},{k}*({n-1}*a**{n}+b**{n})+{e}>={k*n}*a**{n-1}*b))', True


def falsewide(rng):
    p, k = rng.randrange(3, 6), rng.randrange(2, 5)
    e = rng.randrange(2, 30)*10**rng.randrange(0, 3)
    s = rng.choice([1, 2])
    d = f'integers({s},None)'
    return f'forall(a,{d},forall(b,{d},a**{p}+b**{p}+{e}>={k}*(a**{p-1}*b+a*b**{p-1})))', False


def squares3(rng):
    k = rng.randrange(0, 40)
    r = 8*k+7
    return f'exists(x,{Z},exists(y,{Z},exists(z,{Z},x*x+y*y+z*z=={r})))', False


def divides2(rng):
    term, d = rng.choice([('a*b*(a*a-b*b)', 6), ('a**5*b-a*b**5', 30), ('a*b*(a**4-b**4)', 30), ('a**3*b-a*b**3', 6),
                          ('(a**3-a)*(b**3-b)', 36), ('a*b*(a+b)*(a-b)', 3)])
    c = rng.randrange(1, 6)
    return f'forall(a,{Z},forall(b,{Z},({c}*({term}))%{d}==0))', True


def nested3(rng):
    p = rng.randrange(2, 5)
    j = rng.randrange(1, p)
    k, e, s = rng.randrange(1, 4), rng.randrange(0, 5), rng.choice([0, 1])
    return (f'forall(a,integers({s},None),forall(b,integers({s},a),forall(c,integers({s},b),'
            f'{k}*a**{p}+{e}>={k}*b**{j}*c**{p-j})))'), True


first.FAMILIES.update(fourth3=fourth3, amgm=amgm, falsewide=falsewide, squares3=squares3, divides2=divides2,
                      nested3=nested3)


def exposed_rule(q, sizes, m):
    used = [i for i in range(len(sizes)) if sizes[i] != 1 and any(e[i] for e in q.p)]
    if q.kind != 'sign' or len(used) < 2:
        return claims.CHOICES[q.kind]
    powers = [max(e[i] for e in q.p) for i in used]
    return ('shift', 'order') if min(powers) == 1 and max(powers) >= 3 else ('order', 'shift', 'peel')


def search(args):
    index, name, proposals, selection, state = args
    evolved = state['evolved']
    receipt = claim_strategy.evolve(evolved, state, STUDY, proposals=proposals, selection=selection)
    return index, name, receipt, evolved


def evaluate(args):
    name, run, policy, cap, part, tasks = args
    rows = [solve(t, policy, cap) for t in tasks]
    families = {f: summary([r for r in rows if r['family'] == f]) for f in dict.fromkeys(r['family'] for r in rows)}
    return name, dict(run=run, cap=cap, part=part, **summary(rows), families=families, rows=rows)


def policy_for(kind, state):
    if kind == 'cold':
        return claims.default
    if kind == 'exposed rule':
        return exposed_rule
    if kind == 'first-move':
        return claim_policy.reader(state, strategy=[])
    return claim_policy.reader(state)


class Policy:
    """Picklable description of an arm. Rebuilt in each worker process."""
    def __init__(self, kind, state):
        self.kind, self.state = kind, state

    def __call__(self, q, sizes, m):
        if not hasattr(self, 'live'):
            self.live = policy_for(self.kind, self.state)
        return self.live(q, sizes, m)

    def __getstate__(self):
        return dict(kind=self.kind, state=self.state)


def compare(seed):
    rng = random.Random(seed)
    lessons = []
    for _ in range(3):
        tasks = first.draw(rng, first.TRAIN, 6)
        rng.shuffle(tasks)
        lessons.append(tasks)
    test = dict(new=first.draw(rng, NEW, 10), exposed=first.draw(rng, first.HELD, 10),
                familiar=first.draw(rng, first.TRAIN, 4))
    out = dict(seed=seed, freeze=fingerprint(), caps=CAPS, study=STUDY, tasks=dict(train=lessons, **test),
               training=[], searches=[], arms={})
    trained = []
    for tasks in lessons:
        with TemporaryDirectory() as d:
            state, rows = first.train(tasks, Path(d))
        trained.append(state)
        out['training'].append(dict(rows=rows, work=sum(r['paid'] for r in rows), research=sum(r['research'] for r in rows),
                                    pool=len(state['evolved']['pool'])))
    jobs = [(i, name, p, s, json.loads(json.dumps(state))) for i, state in enumerate(trained) for name, p, s in VARIANTS]
    arms = [('cold', 0, Policy('cold', {})), ('exposed rule', 0, Policy('exposed rule', {}))]
    arms += [('first-move', i, Policy('first-move', state)) for i, state in enumerate(trained)]
    with ProcessPoolExecutor(2) as pool:
        for i, name, receipt, evolved in pool.map(search, jobs):
            state = dict(trained[i], evolved=evolved)
            out['searches'].append(dict(run=i, arm=name, receipt=receipt, strategy=evolved['strategy'],
                                        practice=evolved['practice'], lineage=evolved['lineage']))
            arms.append((name, i, Policy(name, state)))
        work = [(name, run, policy, cap, part, tasks) for name, run, policy in arms
                for cap in CAPS for part, tasks in test.items()]
        for name, row in pool.map(evaluate, work):
            out['arms'].setdefault(name, []).append(row)
    return out


def table(out):
    print('training work', [t['work'] for t in out['training']], 'research', [t['research'] for t in out['training']],
          'wrong', sum(r['wrong'] for t in out['training'] for r in t['rows']))
    for s in out['searches']:
        r = s['receipt']
        print(f"search {s['arm']:17} run {s['run']} children {r['children']:4} adopted {r['adopted']:3} made "
              f"{r.get('made')} finished {r['finished']} of {r['pool']}+{r['practice']} rules {s['strategy']}")
    for part in ('new', 'exposed', 'familiar'):
        for cap in out['caps']:
            print(f'\n{part}, {len(out["tasks"][part])} claims, cap {cap}')
            for name, runs in out['arms'].items():
                rows = [r for r in runs if r['cap'] == cap and r['part'] == part]
                mean = lambda f: sum(f(r) for r in rows)/len(rows)      # noqa: E731
                fam = {f: round(mean(lambda r: r['families'][f]['verified']), 1) for f in rows[0]['families']}
                print(f'{name:17} verified {mean(lambda r: r["verified"]):5.1f} {[r["verified"] for r in rows]} '
                      f'work {mean(lambda r: r["work"]):11,.0f} wrong {sum(r["wrong"] for r in rows)} '
                      f'rejected {sum(r["rejected"] for r in rows)} {fam}')


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--seed', type=int, required=True)
    p.add_argument('--out', type=Path, required=True)
    a = p.parse_args()
    a.out.parent.mkdir(parents=True, exist_ok=True)
    with a.out.open('x') as f:
        result = compare(a.seed)
        json.dump(result, f, indent=1)
    table(result)
