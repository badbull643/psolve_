"""Proof templates replayed for new claims, and repaired by step when the boundary rejects one. See PROTOCOL_REPAIR.md.

Training claims (small numbers) are proved by the prover's search; each checked proof teaches its family's template
(engine/replay.py) and its witnesses teach the prover's library. Test claims (new and larger numbers) are proved in
four arms, all with the same trained library:

  search    the prover's search alone
  retry     the template's proof; if it has a hole or is rejected, the search from the start
  repair    the template's proof; a rejected step (or a hole) is proved again by search, keeping what checked;
            the search from the start only when repair fails
  learn     as repair, and every checked test proof teaches the templates as the stream goes on

The test claims come in ROUNDS rounds of TEST claims per family, drawn afresh; the learn arm carries its templates
from round to round, and the other arms keep the trained ones.

Every proof is checked by boundary/steps.py, every check is counted, and every expected answer is worked out here.

    python3 harness/bench/repair.py --seed SEED --out harness/bench/repair.json
"""
import argparse
import copy
from hashlib import sha256
import json
from pathlib import Path
import random
import statistics
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'engine'))
sys.path.insert(0, str(ROOT))
import prover                                           # noqa: E402
import replay                                           # noqa: E402
from boundary import steps as K                         # noqa: E402

TRAIN, TEST, ROUNDS = 6, 4, 3
WORK = 10**6
FILES = ('harness/bench/PROTOCOL_REPAIR.md', 'harness/bench/repair.py', 'engine/replay.py', 'engine/prover.py',
         'engine/stepwrite.py', 'engine/steplang.py', 'boundary/steps.py')
ARMS = ('search', 'retry', 'repair', 'learn')


def fingerprint():
    return sha256(b''.join((ROOT/p).read_bytes() for p in FILES)).hexdigest()


def pick(rng, big, small, large):
    return rng.choice([v for v in range(-large, large+1) if abs(v) >= small]) if big else \
        rng.choice([v for v in range(-small+1, small) if v])


# Each family: (term, expected). The comment says why the expected answer holds.

def square_floor(rng, big):
    """x = c*c: y*y - 2*c*y + c*c = (y - c)**2 >= 0."""
    c = pick(rng, big, 7, 60)
    return f'exists(x,integers(None,None),forall(y,integers(None,None),y*y-{2*c}*y+x>=0))', True


def dominate(rng, big):
    """c = a*a + b*b + s + t + 1 is at least a + s and b + t, since a*a >= a for integers."""
    s, t = (rng.randint(20, 80), rng.randint(20, 80)) if big else (rng.randint(1, 6), rng.randint(1, 6))
    return (f'forall(a,integers(None,None),forall(b,integers(None,None),exists(c,integers(None,None),'
            f'c>=a+{s} and c>=b+{t})))'), True


def dominate_square(rng, big):
    """c = a*a + b*b + s + t works: b*b >= b."""
    s, t = (rng.randint(20, 80), rng.randint(20, 80)) if big else (rng.randint(1, 6), rng.randint(1, 6))
    return (f'forall(a,integers(None,None),forall(b,integers(None,None),exists(c,integers(None,None),'
            f'c>=a*a+{s} and c>=b+{t})))'), True


def shifted_cube(rng, big):
    """m = n + c makes m**3 - m = (m - 1)*m*(m + 1), a product of three consecutive integers, so divisible by 6."""
    c = pick(rng, big, 7, 50)
    return (f'forall(n,integers(None,None),exists(k,integers(None,None),(n+{c})**3-(n+{c})==6*k))'), True


def even_product(rng, big):
    """n*n + (2c+1)*n = n*(n+1) + 2*c*n is even."""
    c = pick(rng, big, 7, 60)
    return f'forall(n,integers(None,None),exists(k,integers(None,None),n*n+{2*c+1}*n==2*k))', True


def no_square(rng, big):
    """x*x is 0 or 1 mod 4, so x*x != c when c is 2 or 3 mod 4."""
    lo, hi = (30, 400) if big else (-12, 12)
    c = rng.choice([v for v in range(lo, hi+1) if v % 4 in (2, 3)])
    return f'forall(x,integers(None,None),exists(y,integers(None,None),x*x!={c}+0*y))', True


def cancel(rng, big):
    """z = e - c*x - d*y (control: the equation gives z for any numbers)."""
    r = 60 if big else 4
    c, d, e = rng.randint(-r, r), rng.randint(-r, r), rng.randint(-3*r, 3*r)
    return (f'forall(x,integers(None,None),forall(y,integers(None,None),exists(z,integers(None,None),'
            f'{c}*x+{d}*y+z=={e})))'), True


FAMILIES = dict(square_floor=square_floor, dominate=dominate, dominate_square=dominate_square,
                shifted_cube=shifted_cube, even_product=even_product, no_square=no_square, cancel=cancel)


def draw(rng, big, count, seen):
    out = []
    for name, make in FAMILIES.items():
        n = 0
        for _ in range(400):
            if n == count:
                break
            term, expected = make(rng, big)
            if term not in seen:
                seen.add(term)
                out.append(dict(family=name, term=term, expected=expected))
                n += 1
    return out


def checker(term, counter):
    def check(proof):
        counter[0] += 1
        return K.check(dict(term=term, parameters={}), proof)
    return check


def search(term, library, work):
    """The prover's search; (proof, value, work)."""
    proof, value, log = prover.prove_claim(term, work=work, library=library)
    used = next((d for k, d in reversed(log) if k == 'work'), work)
    return proof, value, used


def run_arm(arm, tests, templates, library_data):
    rows = []
    templates = copy.deepcopy(templates)
    for t in tests:
        library = prover.Library.load(library_data)
        t0 = time.time()
        counter = [0]
        check = checker(t['term'], counter)
        row = dict(family=t['family'], term=t['term'], expected=t['expected'], round=t['round'])
        if arm == 'search':
            proof, value, used = search(t['term'], library, WORK)
            r = check(proof) if proof is not None else dict(ok=False)
            row.update(work=used, source='search' if proof else None, events=[])
        else:
            got = replay.replay(t['term'], templates, check, WORK, library=library, repair=arm != 'retry')
            used, events, r = got['work'], got['events'], None
            if got['proof'] is not None:
                proof, value, r = got['proof'], got['value'], dict(ok=True, value=got['value'])
                row.update(source=got['source'])
            else:
                proof, value, s_used = search(t['term'], library, max(1, WORK-used))
                used += s_used
                r = check(proof) if proof is not None else dict(ok=False)
                row.update(source='search' if proof else None)
            row.update(work=used, events=[list(map(str, e)) for e in events][:12])
            if arm == 'learn':
                templates.feedback(t['term'], got['tried'])
                if r.get('ok'):
                    templates.learn(t['term'], proof)
        row.update(verified=bool(r.get('ok')) and r.get('value') == t['expected'],
                   wrong=bool(r.get('ok')) and r.get('value') != t['expected'],
                   checks=counter[0], steps=len(proof['steps']) if proof else 0,
                   seconds=round(time.time()-t0, 2))
        rows.append(row)
    return rows


def summary(rows):
    works = [r['work'] for r in rows]
    return dict(verified=sum(r['verified'] for r in rows), wrong=sum(r['wrong'] for r in rows), claims=len(rows),
                work=sum(works), median_work=statistics.median(works) if works else 0,
                checks=sum(r['checks'] for r in rows),
                rejected_checks=sum(r['checks']-(1 if r['verified'] or r['wrong'] else 0) for r in rows),
                by_source={s: sum(r['source'] == s for r in rows) for s in ('template', 'repaired', 'search', None)})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seed', type=int, required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--families', default=','.join(FAMILIES))
    a = ap.parse_args()
    keep = a.families.split(',')
    rng = random.Random(a.seed)
    seen = set()
    train = [t for t in draw(rng, False, TRAIN, seen) if t['family'] in keep]
    rounds = []
    for k in range(ROUNDS):
        batch = [dict(t, round=k+1) for t in draw(rng, True, TEST, seen) if t['family'] in keep]
        rng.shuffle(batch)
        rounds.append(batch)
    test = [t for batch in rounds for t in batch]
    library = prover.Library()
    templates = replay.Templates()
    training = []
    for t in train:
        proof, value, log = prover.prove_claim(t['term'], work=WORK, library=library)
        r = K.check(dict(term=t['term'], parameters={}), proof) if proof else dict(ok=False)
        ok = bool(r.get('ok')) and r['value'] == t['expected']
        if ok:
            templates.learn(t['term'], proof)
        training.append(dict(family=t['family'], term=t['term'], verified=ok))
    out = dict(seed=a.seed, freeze=fingerprint(), work=WORK, train=TRAIN, test=TEST, rounds=ROUNDS, training=training,
               templates={k: [len(x['rows']) for x in ts] for k, ts in templates.data.items()}, arms={})
    data = library.export()
    for arm in ARMS:
        rows = run_arm(arm, test, templates, data)
        out['arms'][arm] = dict(summary=summary(rows), rounds=[summary([r for r in rows if r['round'] == k+1])
                                                               for k in range(ROUNDS)], rows=rows)
        print(arm, json.dumps(out['arms'][arm]['summary']), flush=True)
    Path(a.out).write_text(json.dumps(out, indent=1, default=str))


if __name__ == '__main__':
    main()
