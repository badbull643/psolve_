"""Frozen comparison of a menu the engine pruned itself. See PROTOCOL8.md.

    python3 harness/claims/compare8.py --seed SEED --out harness/claims/results/eighth.json
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import random
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import ablate                                           # noqa: E402  (registers families 1 to 4)
import compare as first                                 # noqa: E402
import compare5 as fifth                                # noqa: E402  (four-variable families)
from compare import O, Z, N, mission, summary          # noqa: E402
import claim_deep                                       # noqa: E402
import claim_menu                                       # noqa: E402
import claims                                           # noqa: E402
import supplied                                         # noqa: E402
from boundary import certificate                        # noqa: E402
from inquiry.spaces import UNSUPPORTED, statement       # noqa: E402
from psolve.base_objects import Arena                   # noqa: E402
from psolve.universal_discovery import Exhausted, Meter  # noqa: E402

ROOT = first.ROOT
OLD = ablate.FAMILIES
NEW = ('schur3', 'powermean', 'quad4', 'quad3', 'divab', 'forms2', 'cubesum', 'false2')
FOUR = fifth.NEW
CAP, TIGHT_CAP, FOUR_CAP = 200_000, 50_000, 2_000_000
CONTROLS = 3
FILES = ('harness/claims/PROTOCOL8.md', 'harness/claims/compare8.py', 'engine/claim_menu.py')+ablate.FILES[1:]+(
    'harness/claims/compare5.py',)


def fingerprint():
    return sha256(b''.join((ROOT/p).read_bytes() for p in FILES)).hexdigest()


# ---------------------------------------------------------------- new families, written before any run

def schur3(rng):
    k, e, d = rng.randrange(1, 4), rng.randrange(0, 6), rng.choice([O, N])
    body = 'a**3*(a-b)*(a-c)+b**3*(b-a)*(b-c)+c**3*(c-a)*(c-b)'
    return f'forall(a,{d},forall(b,{d},forall(c,{d},{k}*({body})+{e}>=0)))', True


def powermean(rng):
    k, e, d = rng.randrange(1, 4), rng.randrange(0, 6), rng.choice([O, N])
    return f'forall(a,{d},forall(b,{d},{4*k}*(a**3+b**3)+{e}>={k}*(a+b)**3))', True


def quad4(rng):
    k, e = rng.randrange(1, 4), rng.randrange(0, 6)
    return (f'forall(a,{Z},forall(b,{Z},forall(c,{Z},forall(d,{Z},'
            f'{k}*(a*a+b*b+c*c+d*d)+{e}>={k}*(a*b+b*c+c*d+d*a)))))'), True


def quad3(rng):
    k, e = rng.randrange(1, 4), rng.randrange(0, 6)
    return f'forall(a,{Z},forall(b,{Z},forall(c,{Z},{k}*(a*a+b*b+c*c)+{e}>={k}*(a*b+b*c+c*a))))', True


def divab(rng):
    c = rng.randrange(1, 40)
    return f'forall(a,{Z},forall(b,{Z},({c}*a*b*(a*a-b*b))%6==0))', True


def forms2(rng):
    while True:
        d = rng.choice([3, 4, 5, 8])
        u, v = rng.randrange(1, 9), rng.randrange(1, 9)
        left = sorted(set(range(d))-{(u*x*x+v*y*y) % d for x, y in product(range(d), repeat=2)})
        if left:
            return f'forall(x,{O},forall(y,{O},({u}*x*x+{v}*y*y)%{d}!={rng.choice(left)}))', True


def cubesum(rng):
    r = 9*rng.randrange(-20, 21)+rng.choice([4, 5])
    return f'exists(x,{Z},exists(y,{Z},exists(z,{Z},x**3+y**3+z**3=={r})))', False


def false2(rng):
    e, d = rng.randrange(1, 900), rng.choice([O, N])
    return f'forall(a,{d},forall(b,{d},a*a+b*b+{e}>=3*a*b))', False


first.FAMILIES.update(schur3=schur3, powermean=powermean, quad4=quad4, quad3=quad3, divab=divab, forms2=forms2,
                      cubesum=cubesum, false2=false2)


def check(task, cert):
    try:
        return certificate.prove(task, cert)
    except certificate.Rejected:
        return None


def solve(task, cap, removed):
    """Cold deep engine without the removed pieces, graded against the family's known verdict."""
    m, row = Meter(cap), dict(family=task['family'], term=task['term'], status='open')
    try:
        tree = claims.search(statement(Arena(m), mission(task['term'])), m, {}, claims.default,
                             deep=claim_deep.settings(None), off=claim_menu.switches(removed))[1]
        value = certificate.prove(mission(task['term']), dict(kind=claims.KIND, tree=tree))
        row['status'] = 'verified' if value is task['expected'] else 'wrong'
    except certificate.Rejected:
        row['status'] = 'rejected'
    except (Exhausted, TypeError, *UNSUPPORTED):
        pass
    return dict(row, work=m.paid)


def arm(args):
    name, removed, sets = args
    out = dict(arm=name, removed=removed, parts={})
    for part, tasks in sets.items():
        cap = dict(four=FOUR_CAP, tight=TIGHT_CAP).get(part, CAP)
        rows = [solve(t, cap, removed) for t in tasks]
        out['parts'][part] = dict(**summary(rows), rows=rows)
    return out


def compare(seed):
    rng = random.Random(seed)
    practice = first.draw(rng, OLD, 2)
    seen = {t['term'] for t in practice}
    familiar = []
    for name in OLD:
        while sum(t['family'] == name for t in familiar) < 2:
            term, expected = first.FAMILIES[name](rng)
            if term not in seen:
                seen.add(term)
                familiar.append(dict(family=name, term=term, expected=expected))
    sets = dict(new=first.draw(rng, NEW, 4), familiar=familiar, four=first.draw(rng, FOUR, 2))
    sets['tight'] = sets['new']                         # the same claims at a quarter of the budget
    out = dict(seed=seed, freeze=fingerprint(), caps=dict(practice=CAP, test=CAP, tight=TIGHT_CAP, four=FOUR_CAP),
               practice=practice, sets=sets)
    # The engine's own step: prune on practice claims, no answer key.
    menu = claim_menu.prune([t['term'] for t in practice], CAP, check)
    out['menu'] = menu
    removed = menu['removed']
    controls = [sorted(rng.sample(supplied.ABLATABLE, len(removed))) for _ in range(CONTROLS)] if removed else []
    jobs = [('supplied', [], sets), ('self-pruned', removed, sets),
            ('hand-pruned', ['primitive cut', 'primitive stride'], sets)]
    jobs += [(f'random {i+1}', c, sets) for i, c in enumerate(controls)]
    with ProcessPoolExecutor(2) as pool:
        out['arms'] = list(pool.map(arm, jobs))
    out['questions'] = verdicts(out)
    return out


def verdicts(out):
    arms = {a['arm']: a for a in out['arms']}

    def v(name, part):
        return arms[name]['parts'][part]['verified']
    randoms = [a for a in arms if a.startswith('random')]
    q = dict(wrong=sum(p['wrong']+p['rejected'] for a in out['arms'] for p in a['parts'].values()))
    q['random_new'] = sum(v(a, 'new') for a in randoms)/len(randoms) if randoms else None
    q['question1'] = v('self-pruned', 'new') >= v('supplied', 'new') and v('self-pruned', 'tight') > v('supplied', 'tight')
    q['question2'] = bool(randoms) and v('self-pruned', 'new') > q['random_new']
    q['question3'] = v('self-pruned', 'four') >= v('supplied', 'four')
    q['question4'] = arms['self-pruned']['parts']['new']['work'] < arms['supplied']['parts']['new']['work']
    return q


def table(out):
    m = out['menu']
    print(f"menu: removed {m['removed']}  practice {m['solved']} proved  setup work {m['setup']:,}")
    print(f"{'arm':14}{'new':>6}{'at 50k':>8}{'familiar':>10}{'four':>6}{'work (new)':>14}")
    for a in out['arms']:
        p = a['parts']
        print(f"{a['arm']:14}{p['new']['verified']:>6}{p['tight']['verified']:>8}{p['familiar']['verified']:>10}"
              f"{p['four']['verified']:>6}{p['new']['work']:>14,}  {a['removed']}")
    print(out['questions'])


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
