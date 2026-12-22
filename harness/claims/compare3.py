"""Frozen comparison of stabilised strategy search and generator search. See PROTOCOL3.md.

    python3 harness/claims/compare3.py --seed SEED --out harness/claims/results/third.json
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import random
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import compare as first                                 # noqa: E402  (also puts engine/ on the path)
import compare2 as second                               # noqa: E402  (registers its families)
from compare import N, O, Z, mission, summary           # noqa: E402
import claim_policy                                     # noqa: E402
import claim_strategy                                   # noqa: E402
import claims                                           # noqa: E402
from boundary import certificate                        # noqa: E402
from inquiry.spaces import UNSUPPORTED, statement       # noqa: E402
from psolve.base_objects import Arena                   # noqa: E402
from psolve.universal_discovery import Exhausted, Meter  # noqa: E402

ROOT = first.ROOT
NEW = ('schur', 'quartic3', 'cubes3', 'divides3', 'nestmix', 'quartic1')
DRAWS = 5
STUDY = 30_000_000
CAPS = (50_000, 200_000)
LEARNERS = ('previous', 'stable', 'generator', 'random generator')
FILES = ('harness/claims/PROTOCOL3.md', 'harness/claims/compare3.py', 'harness/claims/compare2.py',
         'harness/claims/compare.py', 'engine/claims.py', 'engine/claim_policy.py', 'engine/claim_strategy.py',
         'boundary/box.py', 'boundary/certificate.py', 'questions_worker.py', 'engine/campaign.py')


def fingerprint():
    return sha256(b''.join((ROOT/p).read_bytes() for p in FILES)).hexdigest()


def schur(rng):
    k, e, s = rng.randrange(1, 4), rng.randrange(0, 6), rng.choice([0, 1])
    d = f'integers({s},None)'
    body = 'a*(a-b)*(a-c)+b*(b-a)*(b-c)+c*(c-a)*(c-b)'
    return f'forall(a,{d},forall(b,{d},forall(c,{d},{k}*({body})+{e}>=0)))', True


def quartic3(rng):
    k, e = rng.randrange(1, 5), rng.randrange(0, 6)
    d = rng.choice([Z, O, N])
    return (f'forall(a,{d},forall(b,{d},forall(c,{d},{k}*(a**4+b**4+c**4)+{e}>='
            f'{k}*(a*a*b*b+b*b*c*c+c*c*a*a))))'), True


def cubes3(rng):
    r = 9*rng.randrange(0, 25)+rng.choice([4, 5])
    return f'exists(x,{Z},exists(y,{Z},exists(z,{Z},x**3+y**3+z**3=={r})))', False


def divides3(rng):
    term, d = rng.choice([('(a+b+c)**3-a**3-b**3-c**3', 6), ('(a-b)*(b-c)*(c-a)', 2),
                          ('(a*b+b*c+c*a)*(a+b+c)-a*b*c', 2)])
    c = rng.randrange(1, 6)
    return f'forall(a,{Z},forall(b,{Z},forall(c,{Z},({c}*({term}))%{d}==0)))', True


def nestmix(rng):
    k, p, s = rng.randrange(1, 4), rng.randrange(2, 5), rng.randrange(1, 4)
    kind = rng.randrange(3)
    if kind == 0:
        return f'forall(a,integers({s},None),forall(b,integers({s},a),{k}*a**{p}>={k+1}*b**{p}))', False
    if kind == 1:
        q = 2*rng.randrange(1, 40)+1
        return f'exists(a,integers(1,None),exists(b,integers(1,a),a*a-b*b=={q}))', True
    return f'forall(a,integers({s},None),forall(b,integers({s},a),a**{p}+{k}*a>=b**{p-1}*a))', True


def quartic1(rng):
    a, b, s = rng.randrange(1, 30), rng.randrange(-300, 300), rng.randrange(-5, 20)
    low = min(n**4-a*n**3-b*n for n in range(s, s+400))
    c = -low+rng.randrange(0, 40)
    return f'forall(n,integers({s},None),n**4+{c}>={a}*n**3+({b})*n)', True


first.FAMILIES.update(schur=schur, quartic3=quartic3, cubes3=cubes3, divides3=divides3, nestmix=nestmix,
                      quartic1=quartic1)


def learn(args):
    index, arm, state = args
    state = json.loads(json.dumps(state))
    evolved = state['evolved']
    if arm == 'previous':
        receipt = claim_strategy.evolve(evolved, state, STUDY)
    else:
        meta = STUDY//2 if arm != 'stable' else 0
        receipt = claim_strategy.study(evolved, state, STUDY, meta=meta,
                                       meta_selection='random' if arm == 'random generator' else 'fitness')
    return index, arm, receipt, evolved


def policies(arm, state):
    """The first-stage order and the fallback order for an arm."""
    if arm == 'cold':
        return claims.default, None
    if arm in ('first-move', 'previous'):
        return claim_policy.reader(state, strategy=[] if arm == 'first-move' else None), None
    return claim_policy.reader(state), claim_policy.reader(state, strategy=[])


def solve(task, order, fallback, cap):
    m, ev = Meter(cap), {}
    row = dict(family=task['family'], status='open')
    try:
        tree = claims.search(statement(Arena(m), mission(task['term'])), m, ev, order, fallback=fallback)[1]
        value = certificate.prove(mission(task['term']), dict(kind=claims.KIND, tree=tree))
        row.update(status='verified' if value is task['expected'] else 'wrong', by=ev.get('chosen_by', 'point'))
    except certificate.Rejected:
        row['status'] = 'rejected'
    except (Exhausted, TypeError, *UNSUPPORTED):
        pass
    return dict(row, work=m.paid)


def evaluate(args):
    arm, run, state, cap, part, tasks = args
    order, fallback = policies(arm, state)
    rows = [solve(t, order, fallback, cap) for t in tasks]
    families = {f: summary([r for r in rows if r['family'] == f]) for f in dict.fromkeys(r['family'] for r in rows)}
    return arm, dict(run=run, cap=cap, part=part, **summary(rows), families=families, rows=rows,
                     stages={k: sum(r.get('by') == k for r in rows) for k in ('policy', 'fallback', 'lookahead', 'point')})


def compare(seed):
    rng = random.Random(seed)
    lessons = []
    for _ in range(DRAWS):
        tasks = first.draw(rng, first.TRAIN, 6)
        rng.shuffle(tasks)
        lessons.append(tasks)
    test = dict(new=first.draw(rng, NEW, 10), previous=first.draw(rng, second.NEW, 10),
                familiar=first.draw(rng, first.TRAIN, 4))
    out = dict(seed=seed, freeze=fingerprint(), caps=CAPS, study=STUDY, tasks=dict(train=lessons, **test),
               training=[], searches=[], arms={})
    trained = []
    for tasks in lessons:
        with TemporaryDirectory() as d:
            state, rows = first.train(tasks, Path(d))
        trained.append(state)
        out['training'].append(dict(rows=rows, work=sum(r['paid'] for r in rows),
                                    research=sum(r['research'] for r in rows)))
    runs = [('cold', 0, {})]+[('first-move', i, s) for i, s in enumerate(trained)]
    with ProcessPoolExecutor(2) as pool:
        for i, arm, receipt, evolved in pool.map(learn, [(i, a, s) for i, s in enumerate(trained) for a in LEARNERS]):
            out['searches'].append(dict(run=i, arm=arm, receipt=receipt, strategy=evolved['strategy'],
                                        members=[x['strategy'] for x in evolved.get('members', [])],
                                        generator=evolved.get('generator'), practice=evolved['practice']))
            runs.append((arm, i, dict(trained[i], evolved=evolved)))
        work = [(arm, i, state, cap, part, tasks) for arm, i, state in runs for cap in CAPS for part, tasks in test.items()]
        for arm, row in pool.map(evaluate, work):
            out['arms'].setdefault(arm, []).append(row)
    out['questions'] = verdicts(out)
    return out


def stable_test(out, arm):
    """Criteria (a), (b) and (c) of the protocol on the new set."""
    cold = {cap: next(r for r in out['arms']['cold'] if r['part'] == 'new' and r['cap'] == cap) for cap in CAPS}
    rows = {cap: [r for r in out['arms'][arm] if r['part'] == 'new' and r['cap'] == cap] for cap in CAPS}
    mean = sum(r['verified'] for r in rows[200_000])/len(rows[200_000])
    worst = {f: min(sum(r['families'][f]['verified'] for r in rows[cap])/len(rows[cap])-cold[cap]['families'][f]['verified']
                    for cap in CAPS) for f in cold[200_000]['families']}
    return dict(mean=mean, cold=cold[200_000]['verified'], above=mean > cold[200_000]['verified'],
                no_draw_below=all(r['verified'] >= cold[cap]['verified'] for cap in CAPS for r in rows[cap]),
                no_family_drop=all(v >= -1 for v in worst.values()), family_change=worst)


def verdicts(out):
    q = {arm: stable_test(out, arm) for arm in LEARNERS}
    for v in q.values():
        v['passes'] = v['above'] and v['no_draw_below'] and v['no_family_drop']
    q['question1'] = q['stable']['passes']
    g = q['generator']
    q['question2'] = (q['question1'] and g['mean'] > q['stable']['mean'] and g['mean'] > q['random generator']['mean']
                      and g['no_draw_below'] and g['no_family_drop'])
    return q


def table(out):
    print('training work', [t['work'] for t in out['training']], 'research', [t['research'] for t in out['training']],
          'wrong', sum(r['wrong'] for t in out['training'] for r in t['rows']))
    for s in out['searches']:
        g = s['receipt'].get('generator', {})
        print(f"search {s['arm']:16} run {s['run']} rules {s['strategy'] or s['members']} generator {s['generator']} "
              f"candidates {len(g.get('candidates', []))} adopted {g.get('adopted')}")
    for part in ('new', 'previous', 'familiar'):
        for cap in out['caps']:
            print(f'\n{part}, {len(out["tasks"][part])} claims, cap {cap}')
            for name, runs in out['arms'].items():
                rows = [r for r in runs if r['cap'] == cap and r['part'] == part]
                mean = lambda f: sum(f(r) for r in rows)/len(rows)      # noqa: E731
                fam = {f: round(mean(lambda r: r['families'][f]['verified']), 1) for f in rows[0]['families']}
                print(f'{name:16} verified {mean(lambda r: r["verified"]):5.1f} {[r["verified"] for r in rows]} '
                      f'work {mean(lambda r: r["work"]):11,.0f} wrong {sum(r["wrong"] for r in rows)} '
                      f'rejected {sum(r["rejected"] for r in rows)} {fam}')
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
