"""Confirmatory run of PROTOCOL5 with a larger cap. See PROTOCOL6.md.

    python3 harness/claims/compare6.py --seed SEED --out harness/claims/results/sixth.json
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
import compare5 as fifth                                # noqa: E402
import compare as first                                 # noqa: E402

CAP = 6_000_000
FILES = ('harness/claims/PROTOCOL6.md', 'harness/claims/compare6.py')+fifth.FILES


def fingerprint():
    return sha256(b''.join((fifth.ROOT/p).read_bytes() for p in FILES)).hexdigest()


def compare(seed):
    rng = random.Random(seed)
    sets = dict(new=first.draw(rng, fifth.NEW, 10), curriculum=first.draw(rng, fifth.CURRICULUM, 5))
    orders = [{k: rng.sample(v, len(v)) for k, v in sets.items()} for _ in range(fifth.ORDERS)]
    out = dict(seed=seed, freeze=fingerprint(), caps=dict(curriculum=fifth.TEACH, new=CAP), sets=sets, orders=orders,
               arms={})
    jobs = [('deep', 0, [('new', CAP, orders[0]['new'])], seed)]
    for i, order in enumerate(orders):
        for arm in ('invent', 'compose', 'compose scrambled'):
            jobs.append((arm, i, [('curriculum', fifth.TEACH, order['curriculum']), ('new', CAP, order['new'])], seed+i))
        jobs.append(('compose alone', i, [('new', CAP, order['new'])], seed+i))
    with ProcessPoolExecutor(2) as pool:
        for rows in pool.map(fifth.stream, jobs):
            for r in rows:
                out['arms'].setdefault(r['arm'], []).append(r)
    out['questions'] = verdicts(out)
    return out


def verdicts(out):
    def rows(arm):
        return [r for r in out['arms'][arm] if r['part'] == 'new']

    def mean(arm):
        return sum(r['verified'] for r in rows(arm))/len(rows(arm))
    q = {arm: mean(arm) for arm in fifth.ARMS if arm != 'cold'}
    q['wrong'] = sum(r['wrong'] for runs in out['arms'].values() for r in runs)
    invent = {r['run']: r['verified'] for r in rows('invent')}
    q['question1'] = q['compose'] > q['invent'] and q['compose'] > q['compose scrambled'] and all(
        r['verified'] >= invent[r['run']] for r in rows('compose'))
    q['question2'] = q['compose alone'] > q['deep']
    return q


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--seed', type=int, required=True)
    p.add_argument('--out', type=Path, required=True)
    a = p.parse_args()
    a.out.parent.mkdir(parents=True, exist_ok=True)
    with a.out.open('x') as f:
        result = compare(a.seed)
        json.dump(result, f, indent=1)
    fifth.table(result)
