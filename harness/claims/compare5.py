"""Frozen comparison of composed moves. See PROTOCOL5.md.

    python3 harness/claims/compare5.py --seed SEED --out harness/claims/results/fifth.json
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
import compare4 as fourth                               # noqa: E402  (registers earlier families)
from compare import O, summary                          # noqa: E402
import claim_deep                                       # noqa: E402

ROOT = first.ROOT
NEW = ('muir4', 'maclaurin4', 'pairs4', 'power4', 'false4', 'muir3')
CURRICULUM = ('schur', 'quartic3', 'schur2', 'cyclic4', 'muirhead5', 'falsesym')
ORDERS = 3
TEACH, CAP = 400_000, 2_000_000
ARMS = ('cold', 'deep', 'invent', 'compose', 'compose scrambled', 'compose alone')
FILES = ('harness/claims/PROTOCOL5.md', 'harness/claims/compare5.py', 'harness/claims/compare4.py',
         'harness/claims/compare3.py', 'harness/claims/compare2.py', 'harness/claims/compare.py', 'engine/claims.py',
         'engine/claim_deep.py', 'engine/claim_policy.py', 'boundary/box.py', 'boundary/certificate.py')


def fingerprint():
    return sha256(b''.join((ROOT/p).read_bytes() for p in FILES)).hexdigest()


def four(body):
    return f'forall(a,{O},forall(b,{O},forall(c,{O},forall(d,{O},{body}))))'


def muir4(rng):
    k, e = rng.randrange(1, 4), rng.randrange(0, 6)
    return four(f'{k}*(a**3+b**3+c**3+d**3)+{e}>={k}*(a*b*c+a*b*d+a*c*d+b*c*d)'), True


def maclaurin4(rng):
    k, e = rng.randrange(1, 4), rng.randrange(0, 6)
    return four(f'{k}*(a+b+c+d)**3+{e}>={16*k}*(a*b*c+a*b*d+a*c*d+b*c*d)'), True


def pairs4(rng):
    k, e = rng.randrange(1, 4), rng.randrange(0, 6)
    return four(f'{3*k}*(a**4+b**4+c**4+d**4)+{e}>={2*k}*(a*a*b*b+a*a*c*c+a*a*d*d+b*b*c*c+b*b*d*d+c*c*d*d)'), True


def power4(rng):
    k, e = rng.randrange(1, 4), rng.randrange(0, 6)
    return four(f'{k}*(a**5+b**5+c**5+d**5)+{e}>={k}*a*b*c*d*(a+b+c+d)'), True


def false4(rng):
    k, e = rng.randrange(1, 4), rng.randrange(0, 31)
    return four(f'{k}*(a**3+b**3+c**3+d**3)+{e}>={4*k+1}*a*b*c*d'), False


def muir3(rng):
    k, e, s = rng.randrange(1, 4), rng.randrange(0, 6), rng.choice([0, 1])
    d = f'integers({s},None)'
    left = 'a**4*b+a**4*c+b**4*a+b**4*c+c**4*a+c**4*b'
    return f'forall(a,{d},forall(b,{d},forall(c,{d},{k}*({left})+{e}>={2*k}*a*b*c*(a*b+b*c+c*a))))', True


first.FAMILIES.update(muir4=muir4, maclaurin4=maclaurin4, pairs4=pairs4, power4=power4, false4=false4, muir3=muir3)


def stream(args):
    arm, index, parts, seed = args
    library = None
    if arm in ('invent', 'compose', 'compose alone'):
        library = claim_deep.Library()
    elif arm == 'compose scrambled':
        library = claim_deep.Library(scramble=random.Random(seed))
    compose = arm.startswith('compose')
    out = []
    for part, cap, tasks in parts:
        deep = None if arm == 'cold' else claim_deep.settings(library, early=library is not None,
                                                              keep=library is not None, compose=compose)
        rows = [fourth.solve(t, cap, deep) for t in tasks]
        families = {f: summary([r for r in rows if r['family'] == f]) for f in dict.fromkeys(r['family'] for r in rows)}
        half = len(rows)//2
        out.append(dict(arm=arm, run=index, cap=cap, part=part, **summary(rows), families=families, rows=rows,
                        halves=[sum(r['status'] == 'verified' for r in rows[:half]),
                                sum(r['status'] == 'verified' for r in rows[half:])],
                        library=len(library.entries) if library else 0,
                        largest=max((claim_deep.size(e['template']) for e in library.entries), default=0)
                        if library else 0))
    return out


def compare(seed):
    rng = random.Random(seed)
    sets = dict(new=first.draw(rng, NEW, 10), curriculum=first.draw(rng, CURRICULUM, 5))
    orders = [{k: rng.sample(v, len(v)) for k, v in sets.items()} for _ in range(ORDERS)]
    out = dict(seed=seed, freeze=fingerprint(), caps=dict(curriculum=TEACH, new=CAP), sets=sets, orders=orders, arms={})
    jobs = [(arm, 0, [('new', CAP, orders[0]['new'])], seed) for arm in ('cold', 'deep')]
    for i, order in enumerate(orders):
        for arm in ('invent', 'compose', 'compose scrambled'):
            jobs.append((arm, i, [('curriculum', TEACH, order['curriculum']), ('new', CAP, order['new'])], seed+i))
        jobs.append(('compose alone', i, [('new', CAP, order['new'])], seed+i))
    with ProcessPoolExecutor(2) as pool:
        for rows in pool.map(stream, jobs):
            for r in rows:
                out['arms'].setdefault(r['arm'], []).append(r)
    out['questions'] = verdicts(out)
    return out


def verdicts(out):
    def rows(arm):
        return [r for r in out['arms'][arm] if r['part'] == 'new']

    def mean(arm):
        return sum(r['verified'] for r in rows(arm))/len(rows(arm))
    q = {arm: mean(arm) for arm in ARMS}
    q['wrong'] = sum(r['wrong'] for runs in out['arms'].values() for r in runs)
    invent = {r['run']: r['verified'] for r in rows('invent')}
    q['question1'] = q['compose'] > q['invent'] and q['compose'] > q['compose scrambled'] and all(
        r['verified'] >= invent[r['run']] for r in rows('compose'))
    q['question2'] = q['compose alone'] > q['deep']
    return q


def table(out):
    for part in ('curriculum', 'new'):
        print(f'\n{part}, {len(out["sets"][part])} claims, cap {out["caps"][part]}')
        for name in ARMS:
            rows = [r for r in out['arms'].get(name, []) if r['part'] == part]
            if not rows:
                continue
            mean = lambda f: sum(f(r) for r in rows)/len(rows)      # noqa: E731
            fam = {f: round(mean(lambda r: r['families'][f]['verified']), 1) for f in rows[0]['families']}
            print(f'{name:18} verified {mean(lambda r: r["verified"]):5.1f} {[r["verified"] for r in rows]} '
                  f'halves {[r["halves"] for r in rows]} work {mean(lambda r: r["work"]):13,.0f} '
                  f'wrong {sum(r["wrong"] for r in rows)} rejected {sum(r["rejected"] for r in rows)} '
                  f'library {[r["library"] for r in rows]} largest {[r["largest"] for r in rows]} {fam}')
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
