"""Frozen comparison of deep search and invented composite moves on claim streams. See PROTOCOL4.md.

    python3 harness/claims/compare4.py --seed SEED --out harness/claims/results/fourth.json
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import random
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import compare as first                                 # noqa: E402  (also puts engine/ on the path)
import compare3 as third                                # noqa: E402  (registers its families)
from compare import N, O, Z, mission, summary           # noqa: E402
import claim_deep                                       # noqa: E402
import claims                                           # noqa: E402
from boundary import certificate                        # noqa: E402
from inquiry.spaces import UNSUPPORTED, statement       # noqa: E402
from psolve.base_objects import Arena                   # noqa: E402
from psolve.universal_discovery import Exhausted, Meter  # noqa: E402

ROOT = first.ROOT
NEW = ('schur2', 'cyclic4', 'muirhead5', 'amgm3z', 'falsesym', 'divides4')
ORDERS = 5
CAPS = (50_000, 200_000)
FILES = ('harness/claims/PROTOCOL4.md', 'harness/claims/compare4.py', 'harness/claims/compare3.py',
         'harness/claims/compare2.py', 'harness/claims/compare.py', 'engine/claims.py', 'engine/claim_deep.py',
         'engine/claim_policy.py', 'boundary/box.py', 'boundary/certificate.py')


def fingerprint():
    return sha256(b''.join((ROOT/p).read_bytes() for p in FILES)).hexdigest()


def nonneg(rng):
    return f'integers({rng.choice([0, 1])},None)'


def schur2(rng):
    k, e, d = rng.randrange(1, 4), rng.randrange(0, 6), nonneg(rng)
    body = 'a*a*(a-b)*(a-c)+b*b*(b-a)*(b-c)+c*c*(c-a)*(c-b)'
    return f'forall(a,{d},forall(b,{d},forall(c,{d},{k}*({body})+{e}>=0)))', True


def cyclic4(rng):
    k, e, d = rng.randrange(1, 4), rng.randrange(0, 6), nonneg(rng)
    return f'forall(a,{d},forall(b,{d},forall(c,{d},{k}*(a**3*b+b**3*c+c**3*a)+{e}>={k}*a*b*c*(a+b+c))))', True


def muirhead5(rng):
    k, e, d = rng.randrange(1, 4), rng.randrange(0, 6), nonneg(rng)
    return f'forall(a,{d},forall(b,{d},forall(c,{d},{k}*(a**5+b**5+c**5)+{e}>={k}*a*b*c*(a*a+b*b+c*c))))', True


def amgm3z(rng):
    k, e = rng.randrange(1, 4), rng.randrange(0, 6)
    return f'forall(a,{Z},forall(b,{Z},forall(c,{Z},{k}*(a**6+b**6+c**6)+{e}>={3*k}*a*a*b*b*c*c)))', True


def falsesym(rng):
    k, e = rng.randrange(1, 4), rng.randrange(1, 1000)
    return f'forall(a,{O},forall(b,{O},forall(c,{O},{k}*(a**3+b**3+c**3)+{e}>={3*k+1}*a*b*c)))', False


def divides4(rng):
    c = rng.randrange(1, 21)
    return (f'forall(a,{Z},forall(b,{Z},forall(c,{Z},forall(d,{Z},'
            f'({c}*(a-b)*(a-c)*(a-d)*(b-c)*(b-d)*(c-d))%12==0))))'), True


first.FAMILIES.update(schur2=schur2, cyclic4=cyclic4, muirhead5=muirhead5, amgm3z=amgm3z, falsesym=falsesym,
                      divides4=divides4)


def solve(task, cap, deep):
    m, ev = Meter(cap), {}
    row = dict(family=task['family'], status='open')
    try:
        tree = claims.search(statement(Arena(m), mission(task['term'])), m, ev, claims.default, deep=deep)[1]
        value = certificate.prove(mission(task['term']), dict(kind=claims.KIND, tree=tree))
        row.update(status='verified' if value is task['expected'] else 'wrong', by=ev.get('chosen_by', 'point'))
    except certificate.Rejected:
        row['status'] = 'rejected'
    except (Exhausted, TypeError, *UNSUPPORTED):
        pass
    return dict(row, work=m.paid, invented=ev.get('invented', 0))


def stream(args):
    """Run one arm through some sets in order. A learning arm keeps one library throughout."""
    arm, index, parts, cap, seed = args
    library = None
    if arm in ('invent', 'invent after exposed'):
        library = claim_deep.Library()
    elif arm == 'scrambled':
        library = claim_deep.Library(scramble=random.Random(seed))
    out = []
    for part, tasks in parts:
        if arm != 'invent after exposed' and library is not None:
            library.entries = []                # each set starts fresh except for the transfer arm
        deep = None if arm == 'cold' else claim_deep.settings(library, early=library is not None,
                                                              keep=library is not None)
        rows = [solve(t, cap, deep) for t in tasks]
        families = {f: summary([r for r in rows if r['family'] == f]) for f in dict.fromkeys(r['family'] for r in rows)}
        half = len(rows)//2
        out.append(dict(arm=arm, run=index, cap=cap, part=part, **summary(rows), families=families, rows=rows,
                        halves=[sum(r['status'] == 'verified' for r in rows[:half]),
                                sum(r['status'] == 'verified' for r in rows[half:])],
                        library=len(library.entries) if library else 0))
    return out


def compare(seed):
    rng = random.Random(seed)
    sets = dict(new=first.draw(rng, NEW, 10), exposed=first.draw(rng, third.NEW, 10),
                familiar=first.draw(rng, first.TRAIN, 4))
    orders = []
    for _ in range(ORDERS):
        order = {k: rng.sample(v, len(v)) for k, v in sets.items()}
        orders.append(order)
    out = dict(seed=seed, freeze=fingerprint(), caps=CAPS, sets=sets, orders=orders, arms={})
    jobs = []
    for cap in CAPS:
        for part in ('new', 'exposed', 'familiar'):
            for arm in ('cold', 'deep'):                # no memory, so one order is enough
                jobs.append((arm, 0, [(part, orders[0][part])], cap, seed))
        for i, order in enumerate(orders):
            for arm in ('invent', 'scrambled'):
                jobs += [(arm, i, [(part, order[part])], cap, seed+i) for part in ('new', 'exposed', 'familiar')]
            jobs.append(('invent after exposed', i, [('exposed', order['exposed']), ('new', order['new'])], cap, seed+i))
    with ProcessPoolExecutor(2) as pool:
        for rows in pool.map(stream, jobs):
            for r in rows:
                if r['arm'] == 'invent after exposed' and r['part'] == 'exposed':
                    continue
                out['arms'].setdefault(r['arm'], []).append(r)
    out['questions'] = verdicts(out)
    return out


def verdicts(out, cap=200_000):
    def rows(arm):
        return [r for r in out['arms'][arm] if r['part'] == 'new' and r['cap'] == cap]

    def mean(arm):
        return sum(r['verified'] for r in rows(arm))/len(rows(arm))
    deep = rows('deep')[0]['verified']
    q = {arm: mean(arm) for arm in out['arms']}
    q['wrong'] = sum(r['wrong'] for runs in out['arms'].values() for r in runs)
    q['question1'] = q['deep'] > q['cold']
    q['question2'] = q['invent'] > q['deep'] and q['invent'] > q['scrambled'] and all(
        r['verified'] >= deep for r in rows('invent'))
    q['question3'] = q['invent after exposed'] > q['invent']
    return q


def table(out):
    for part in ('new', 'exposed', 'familiar'):
        for cap in out['caps']:
            print(f'\n{part}, {len(out["sets"][part])} claims, cap {cap}')
            for name, runs in out['arms'].items():
                rows = [r for r in runs if r['cap'] == cap and r['part'] == part]
                if not rows:
                    continue
                mean = lambda f: sum(f(r) for r in rows)/len(rows)      # noqa: E731
                fam = {f: round(mean(lambda r: r['families'][f]['verified']), 1) for f in rows[0]['families']}
                print(f'{name:21} verified {mean(lambda r: r["verified"]):5.1f} {[r["verified"] for r in rows]} '
                      f'halves {[r["halves"] for r in rows]} work {mean(lambda r: r["work"]):11,.0f} '
                      f'wrong {sum(r["wrong"] for r in rows)} rejected {sum(r["rejected"] for r in rows)} '
                      f'library {[r["library"] for r in rows]} {fam}')
    print(json.dumps(out['questions'], indent=1))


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
