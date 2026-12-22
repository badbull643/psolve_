"""Frozen comparison of move orders on nested and unbounded claims. See PROTOCOL.md.

    python3 harness/claims/compare.py --seed SEED --out harness/claims/results/first.json
"""
import argparse
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import random
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
import questions_worker as worker                       # noqa: E402  (puts engine/ on the path)
import claim_policy                                     # noqa: E402
import claims                                           # noqa: E402
from boundary import certificate                        # noqa: E402
from inquiry.spaces import UNSUPPORTED, statement       # noqa: E402
from psolve.base_objects import Arena                   # noqa: E402
from psolve.universal_discovery import Exhausted, Meter  # noqa: E402

TRAIN = ('quartic', 'squares', 'residues', 'cubic')
HELD = ('three', 'powers', 'cubes', 'forms', 'nested', 'both')
CAPS = (50_000, 200_000)
Z, N, O = 'integers(None,None)', 'integers(1,None)', 'integers(0,None)'
FILES = ('harness/claims/PROTOCOL.md', 'harness/claims/compare.py', 'engine/claims.py', 'engine/claim_policy.py',
         'boundary/box.py', 'boundary/certificate.py', 'questions_worker.py')


def fingerprint():
    return sha256(b''.join((ROOT/p).read_bytes() for p in FILES)).hexdigest()


# ---------------------------------------------------------------- families. Each returns (term, expected verdict)

def blocked(f, variables, modulus):
    """Is f = 0 impossible modulo some modulus in the list?"""
    return any(all(f(*xs) % d for xs in product(range(d), repeat=variables)) for d in modulus)


def quartic(rng):
    k, e, s = rng.randrange(1, 6), rng.randrange(0, 9), rng.randrange(-3, 4)
    right = rng.choice(['a**3*b+a*b**3', '2*a**2*b**2'])
    d = rng.choice([Z, f'integers({s},None)'])
    return f'forall(a,{d},forall(b,{d},{k}*(a**4+b**4)+{e}>={k}*({right})))', True


def squares(rng):
    while True:
        m, r, c = rng.randrange(2, 14), rng.randrange(-12, 13), rng.randrange(1, 4)
        if blocked(lambda x, y: c*x*x-m*y*y-r, 2, (3, 4, 5, 7, 8)):
            return f'exists(x,{Z},exists(y,{Z},{c}*x*x-{m}*y*y=={r}))', False


def residues(rng):
    if rng.random() < .5:
        p, d = rng.choice([(3, 6), (5, 30), (7, 42), (5, 10), (7, 14), (3, 3), (5, 15)])
        c, e = rng.randrange(1, 9), rng.randrange(0, 6)
        return f'forall(n,{Z},({c}*n**{p}-{c}*n+{e})%{d}=={e%d})', True
    d, p = rng.choice([5, 7, 8, 9, 11, 12, 16]), rng.choice([2, 3, 4])
    left = sorted(set(range(d))-{pow(n, p, d) for n in range(d)})
    return (f'forall(n,{Z},(n**{p})%{d}!={rng.choice(left)})', True) if left else residues(rng)


def cubic(rng):
    a, b, s = rng.randrange(1, 40), rng.randrange(-300, 300), rng.randrange(-5, 30)
    low = min(n**3-a*n*n-b*n for n in range(s, s+400))
    c = -low+rng.randrange(0, 40)
    return f'forall(n,integers({s},None),n**3+{c}>={a}*n*n+({b})*n)', True


def three(rng):
    k, e = rng.randrange(1, 5), rng.randrange(0, 7)
    left, right = rng.choice([('(a+b)*(b+c)*(c+a)', '8*a*b*c'), ('a**3+b**3+c**3', '3*a*b*c'),
                              ('a**3+b**3+c**3', 'a*a*b+b*b*c+c*c*a'), ('(a+b+c)**3', '27*a*b*c'),
                              ('a*a*b+b*b*c+c*c*a', '3*a*b*c')])
    d = rng.choice([N, O, 'integers(2,None)'])
    return f'forall(a,{d},forall(b,{d},forall(c,{d},{k}*({left})+{e}>={k}*({right}))))', True


def powers(rng):
    p = rng.randrange(5, 9)
    j = rng.randrange(1, p//2+1)
    k, e = rng.randrange(1, 6), rng.randrange(0, 9)
    d = rng.choice([N, O, 'integers(3,None)'])
    return f'forall(a,{d},forall(b,{d},{k}*(a**{p}+b**{p})+{e}>={k}*(a**{p-j}*b**{j}+a**{j}*b**{p-j})))', True


def cubes(rng):
    while True:
        m, r, c = rng.randrange(1, 15), rng.randrange(-20, 21), rng.randrange(1, 4)
        if blocked(lambda x, y: c*x**3+m*y**3-r, 2, (7, 9, 13)):
            return f'exists(x,{Z},exists(y,{Z},{c}*x**3+{m}*y**3=={r}))', False


def forms(rng):
    while True:
        d = rng.choice([4, 5, 7, 8])
        u, v, w = (rng.randrange(1, 8) for _ in range(3))
        left = sorted(set(range(d))-{(u*x*x+v*y*y+w*z*z) % d for x, y, z in product(range(d), repeat=3)})
        if left:
            r = rng.choice(left)
            return f'forall(x,{O},forall(y,{O},forall(z,{O},({u}*x*x+{v}*y*y+{w}*z*z)%{d}!={r})))', True


def nested(rng):
    p, s, k = rng.randrange(2, 6), rng.randrange(0, 4), rng.randrange(1, 5)
    j = rng.randrange(1, p)
    body = rng.choice([f'{k}*a**{p}>={k}*b**{p}', f'{k+1}*a**{p}>={k}*a**{j}*b**{p-j}+b**{p}',
                       f'a**{p}+b**{p}>=2*a**{j}*b**{p-j}-{k}*a**{p}'])
    return f'forall(a,integers({s},None),forall(b,integers({s},a),{body}))', True


def both(rng):
    k, e = rng.randrange(1, 5), rng.randrange(0, 7)
    p, d = rng.choice([(3, 6), (3, 3), (5, 5), (5, 10)])
    d1 = rng.choice([N, O])
    return (f'forall(a,{d1},forall(b,{d1},{k}*(a**3+b**3)+{e}>={k}*(a*a*b+a*b*b) and '
            f'((a+b)**{p}-(a+b))%{d}==0))'), True


FAMILIES = dict(quartic=quartic, squares=squares, residues=residues, cubic=cubic, three=three, powers=powers,
                cubes=cubes, forms=forms, nested=nested, both=both)


def mission(term):
    return dict(schema='psolver-v185', kind='evaluate', parameters={}, term=term)


def draw(rng, names, count):
    out, seen = [], set()
    for name in names:
        while sum(x['family'] == name for x in out) < count:
            term, expected = FAMILIES[name](rng)
            if term not in seen:
                seen.add(term)
                out.append(dict(family=name, term=term, expected=expected))
    return out


# ---------------------------------------------------------------- arms

def train(tasks, path):
    """Practice through the ordinary worker with no references."""
    rows = []
    for i, task in enumerate(tasks):
        source = path/'job.json'
        source.write_text(json.dumps(mission(task['term'])))
        with worker.Session(path/'state.db') as s:
            r = s.process(source, 400_000, mode='hub', research=200_000, record=str(i))
            rows.append(dict(family=task['family'], status=r['status'], paid=r['paid'], research=r['research']['work'],
                             wrong=r['status'] == 'solved' and r['answer'] is not task['expected']))
            state = s.read()[1].get('claims', claim_policy.initial())
    return state, rows


def permuted(state, rng):
    """Keep every record but give each kind's moves to one another."""
    names = {}
    for kind, moves in claims.CHOICES.items():
        other = list(moves)
        while other == list(moves):
            rng.shuffle(other)
        names[kind] = dict(zip(moves, other))
    out = json.loads(json.dumps(state))
    for key, row in out['table'].items():
        kind = key.split('|')[1]
        row['moves'] = {names[kind][k]: v for k, v in row['moves'].items()}
    return out


def reassigned(state, rng):
    """Keep every record but attach it to another outline of the same kind and level."""
    out = json.loads(json.dumps(state))
    groups = {}
    for key in sorted(state['table']):
        groups.setdefault(tuple(key.split('|')[:2]), []).append(key)
    for keys in groups.values():
        other = keys[:]
        rng.shuffle(other)
        for a, b in zip(keys, other):
            out['table'][a] = json.loads(json.dumps(state['table'][b]))
    return out


def hand(q, sizes, m):
    several = sum(any(e[i] for e in q.p) for i in range(len(sizes))) > 1
    if q.kind == 'sign' and several:
        return 'order', 'shift', 'bisect', 'peel'
    return claims.CHOICES[q.kind]


def solve(task, policy, cap):
    m, ev = Meter(cap), {}
    row = dict(family=task['family'], status='open')
    try:
        tree = claims.search(statement(Arena(m), mission(task['term'])), m, ev, policy)[1]
        value = certificate.prove(mission(task['term']), dict(kind=claims.KIND, tree=tree))
        row.update(status='verified' if value is task['expected'] else 'wrong', by=ev.get('chosen_by', 'point'))
    except certificate.Rejected:
        row['status'] = 'rejected'
    except (Exhausted, TypeError, *UNSUPPORTED):
        pass
    return dict(row, work=m.paid)


def summary(rows):
    return dict(verified=sum(r['status'] == 'verified' for r in rows), wrong=sum(r['status'] == 'wrong' for r in rows),
                rejected=sum(r['status'] == 'rejected' for r in rows), work=sum(r['work'] for r in rows),
                first_stage=sum(r.get('by') == 'policy' for r in rows))


def compare(seed):
    rng = random.Random(seed)
    lessons = []
    for _ in range(3):
        tasks = draw(rng, TRAIN, 6)
        rng.shuffle(tasks)
        lessons.append(tasks)
    test = dict(held=draw(rng, HELD, 10), familiar=draw(rng, TRAIN, 4))
    out = dict(seed=seed, freeze=fingerprint(), caps=CAPS, tasks=dict(train=lessons, **test), training=[], arms={})
    arms = [('cold', 0, claims.default), ('hand', 0, hand), ('lookahead', 0, lambda q, sizes, m: ())]
    for i, tasks in enumerate(lessons):
        with TemporaryDirectory() as d:
            state, rows = train(tasks, Path(d))
        out['training'].append(dict(rows=rows, state=state, describe=claim_policy.describe(state),
                                    work=sum(r['paid'] for r in rows), research=sum(r['research'] for r in rows)))
        arms.append(('learned', i, claim_policy.reader(state)))
        for j in range(3):
            arms.append(('moves shuffled', 3*i+j, claim_policy.reader(permuted(state, rng))))
            arms.append(('outlines shuffled', 3*i+j, claim_policy.reader(reassigned(state, rng))))
    for name, index, policy in arms:
        for cap in CAPS:
            for part, tasks in test.items():
                rows = [solve(t, policy, cap) for t in tasks]
                families = {f: summary([r for r in rows if r['family'] == f]) for f in dict.fromkeys(r['family'] for r in rows)}
                out['arms'].setdefault(name, []).append(dict(run=index, cap=cap, part=part, **summary(rows),
                                                             families=families, rows=rows))
    return out


def table(out):
    print('training work', [t['work'] for t in out['training']], 'research', [t['research'] for t in out['training']],
          'solved', [sum(r['status'] == 'solved' for r in t['rows']) for t in out['training']],
          'wrong', sum(r['wrong'] for t in out['training'] for r in t['rows']))
    for part in ('held', 'familiar'):
        for cap in out['caps']:
            print(f'\n{part}, {len(out["tasks"][part])} claims, cap {cap}')
            for name, runs in out['arms'].items():
                rows = [r for r in runs if r['cap'] == cap and r['part'] == part]
                mean = lambda f: sum(f(r) for r in rows)/len(rows)      # noqa: E731
                fam = {f: round(mean(lambda r: r['families'][f]['verified']), 1) for f in rows[0]['families']}
                print(f'{name:18} verified {mean(lambda r: r["verified"]):5.1f} {[r["verified"] for r in rows]} '
                      f'first {mean(lambda r: r["first_stage"]):5.1f} work {mean(lambda r: r["work"]):10,.0f} '
                      f'wrong {sum(r["wrong"] for r in rows)} rejected {sum(r["rejected"] for r in rows)} {fam}')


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
