"""Frozen check of the hub's own upkeep: settle tests rebuilt from questions, and a self-pruned menu. See PROTOCOL11.md.

    python3 harness/claims/compare11.py --seed SEED --out harness/claims/results/eleventh.json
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
import compare10                                        # noqa: E402  (registers every earlier family)
import compare8                                         # noqa: E402
import compare as first                                 # noqa: E402
import questions_worker as worker                       # noqa: E402
import claim_menu                                       # noqa: E402
import claim_policy                                     # noqa: E402
import claim_settle                                     # noqa: E402

ROOT = first.ROOT
FAMILIES = compare10.OLD+compare8.NEW
PER_FAMILY = 2
BUDGET, RESEARCH = 1_000_000, 4_000_000
ARMS = ('hub', 'termwise off', 'termwise off, learning', 'menu learning')
FILES = ('harness/claims/PROTOCOL11.md', 'harness/claims/compare11.py', 'questions_worker.py', 'engine/claim_menu.py',
         'engine/claim_settle.py', 'engine/claims.py', 'engine/claim_policy.py', 'boundary/session.py',
         'boundary/server.py', 'boundary/client.py')+compare10.FILES[1:]


def fingerprint():
    return sha256(b''.join((ROOT/p).read_bytes() for p in dict.fromkeys(FILES))).hexdigest()


def seed(db, arm):
    """Set the arm's starting state before the first job."""
    with worker.Session(db) as s:
        with s.db:
            s.db.execute('BEGIN IMMEDIATE')
            revision, state, digest = s.read()
            c = state.setdefault('claims', claim_policy.initial())
            if arm.startswith('termwise off'):
                c['menu'] = claim_menu.initial()
                c['menu']['removed'] = ['termwise']
                c['settle'] = claim_settle.initial()
                c['settle']['learn'] = arm.endswith('learning')
            elif arm == 'menu learning':
                c['menu'] = claim_menu.initial(learn=True)
            s.save_live(revision, state, digest)


def stream(args):
    arm, tasks = args
    rows = []
    with TemporaryDirectory() as d:
        db, path = Path(d)/'s.db', Path(d)/'m.json'
        seed(db, arm)
        for i, t in enumerate(tasks):
            path.write_text(json.dumps(first.mission(t['term'])))
            with worker.Session(db) as s:
                r = s.process(path, BUDGET, mode='hub', research=RESEARCH, details=True)
            routes = r['report']['routes']
            claims_row = next((x for x in routes if x['name'] == 'claims'), {})
            status = r['status']
            right = status == 'solved' and r['answer'] is t['expected']
            rows.append(dict(index=i, family=t['family'], term=t['term'], status=status,
                             verdict='right' if right else 'wrong' if status in ('solved', 'wrong') else 'none',
                             solve=r['solve'], research=r['research']['work'],
                             rejected=sum('certificate_rejected' in x for x in routes),
                             asked=claims_row.get('evidence', {}).get('questions_asked', 0),
                             menu=r['research'].get('menu', {}).get('tried'),
                             kept=r['research'].get('menu', {}).get('kept')))
        with worker.Session(db) as s:
            final = s.read()[1].get('claims', {})
    return dict(arm=arm, rows=rows, menu=final.get('menu'),
                tests=final.get('settle', {}).get('tests'),
                answers={k: len(v) for k, v in final.get('settle', {}).get('answers', {}).items()})


def compare(seed_value):
    rng = random.Random(seed_value)
    tasks = first.draw(rng, FAMILIES, PER_FAMILY)
    rng.shuffle(tasks)
    out = dict(seed=seed_value, freeze=fingerprint(), budget=BUDGET, research=RESEARCH, tasks=tasks)
    with ProcessPoolExecutor(2) as pool:
        out['arms'] = list(pool.map(stream, [(a, tasks) for a in ARMS]))
    out['questions'] = verdicts(out)
    return out


def late(arm):
    rows = arm['rows']
    return rows[len(rows)//2:]


def verdicts(out):
    a = {x['arm']: x for x in out['arms']}

    def solved(name):
        return sum(r['verdict'] == 'right' for r in late(a[name]))

    def work(name):
        return sum(r['solve'] for r in late(a[name]))
    q = dict(wrong=sum(r['verdict'] == 'wrong' for x in out['arms'] for r in x['rows']),
             rejected={x['arm']: sum(r['rejected'] for r in x['rows']) for x in out['arms']},
             late={x['arm']: solved(x['arm']) for x in out['arms']},
             late_work={x['arm']: work(x['arm']) for x in out['arms']})
    q['question1'] = solved('termwise off, learning') > solved('termwise off')
    q['question2'] = solved('termwise off, learning')-solved('termwise off') >= 0.75*(solved('hub')-solved('termwise off'))
    q['question3'] = q['rejected']['termwise off, learning'] == 0 and not any(
        r['verdict'] == 'wrong' for r in a['termwise off, learning']['rows'])
    q['question4'] = solved('menu learning') >= solved('hub') and work('menu learning') < work('hub')
    return q


def table(out):
    print(f"{'arm':26}{'all':>6}{'late':>6}{'late solve work':>17}{'research':>12}{'asked':>8}  final")
    for x in out['arms']:
        rows = x['rows']
        print(f"{x['arm']:26}{sum(r['verdict'] == 'right' for r in rows):>6}"
              f"{sum(r['verdict'] == 'right' for r in late(x)):>6}{sum(r['solve'] for r in late(x)):>17,}"
              f"{sum(r['research'] for r in rows):>12,}{sum(r['asked'] for r in rows):>8}  "
              f"menu={x['menu'] and x['menu']['removed']} tests={x['tests']} answers={x['answers']}")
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
