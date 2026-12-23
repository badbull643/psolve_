"""Does a learned witness template reach claims the prover's own search cannot? See PROTOCOL.md.

Each family's witness depends on the claim's numbers. Training claims use small numbers, which the prover's own
search can handle; test claims use numbers far outside its reach (enumerated constants go to 8, sampled witnesses to
200). Arms on the same test claims: the prover with no library, and with the library learned on the training
claims. Every proof is checked by boundary/steps.py, and every expected answer is worked out here.

    python3 harness/bench/generalize.py --seed SEED --out harness/bench/results.json
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import random
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'engine'))
sys.path.insert(0, str(ROOT))
import prover                                           # noqa: E402
from boundary import steps as K                         # noqa: E402

TRAIN, TEST = 6, 6
WORK = 10**6
FILES = ('harness/bench/PROTOCOL.md', 'harness/bench/generalize.py', 'engine/prover.py', 'engine/stepwrite.py',
         'engine/steplang.py', 'boundary/steps.py')


def fingerprint():
    return sha256(b''.join((ROOT/p).read_bytes() for p in FILES)).hexdigest()


def square_floor(rng, big):
    """there is x with y*y - 2*c*y + x >= 0 for every y: x = c*c completes the square."""
    c = rng.choice([v for v in range(-60, 61) if abs(v) >= 20]) if big else rng.randint(-6, 6)
    return f'exists(x,integers(None,None),forall(y,integers(None,None),y*y-{2*c}*y+x>=0))', True


def dominate(rng, big):
    """for every a and b there is c >= a + s and c >= b + s: a*a + b*b + s + 1 will do."""
    s = rng.randint(20, 80) if big else rng.randint(0, 6)
    return (f'forall(a,integers(None,None),forall(b,integers(None,None),exists(c,integers(None,None),'
            f'c>=a+{s} and c>=b+{s})))'), True


def above_square(rng, big):
    """for every a there is b >= a*a + c: b = a*a + c."""
    c = rng.choice([v for v in range(-90, 91) if abs(v) >= 25]) if big else rng.randint(-6, 6)
    return f'forall(a,integers(None,None),exists(b,integers(None,None),b>=a*a+{c}))', True


def shifted(rng, big):
    """for every n there is m with m*m == n*n + 2*c*n + c*c: m = n + c."""
    c = rng.choice([v for v in range(-70, 71) if abs(v) >= 20]) if big else rng.choice([v for v in range(-6, 7) if v])
    return f'forall(n,integers(None,None),exists(m,integers(None,None),m*m==n*n+{2*c}*n+{c*c}))', True


def cancel(rng, big):
    """for every x and y there is z with c*x + d*y + z == e (control: the equation gives z for any numbers)."""
    r = 60 if big else 4
    c, d, e = rng.randint(-r, r), rng.randint(-r, r), rng.randint(-3*r, 3*r)
    return (f'forall(x,integers(None,None),forall(y,integers(None,None),exists(z,integers(None,None),'
            f'{c}*x+{d}*y+z=={e})))'), True


FAMILIES = dict(square_floor=square_floor, dominate=dominate, above_square=above_square, shifted=shifted,
                cancel=cancel)


def draw(rng, big, count):
    out = []
    for name, make in FAMILIES.items():
        seen = set()
        while sum(t['family'] == name for t in out) < count:
            term, expected = make(rng, big)
            if term not in seen:
                seen.add(term)
                out.append(dict(family=name, term=term, expected=expected))
    return out


def attempt(task, library):
    t0 = time.time()
    proof, value, log = prover.prove_claim(task['term'], work=WORK, library=library)
    row = dict(family=task['family'], term=task['term'], seconds=round(time.time()-t0, 2))
    if proof is None:
        return dict(row, status='open', reason=str(log[-1][1])[:100] if log else '')
    r = K.check(dict(term=task['term'], parameters={}), proof)
    ok = r['ok'] and r['value'] == task['expected']
    work = next((v for k, v in log if k == 'work'), None)
    return dict(row, status='verified' if ok else ('wrong' if r['ok'] else 'rejected'), steps=len(proof['steps']),
                work=work, predicted=any(k == 'predicted' for k, _ in log),
                witnesses=[v for k, v in log if k == 'witness'][:4])


def run(seed):
    rng = random.Random(seed)
    train, test = draw(rng, False, TRAIN), draw(rng, True, TEST)
    out = dict(seed=seed, freeze=fingerprint(), work=WORK, train=train, test=test)
    library = prover.Library()
    out['training'] = [attempt(t, library) for t in train]          # the library learns as it goes
    out['learned'] = {k: len(v) for k, v in library.data.items()}
    out['library'] = library.export()
    frozen = prover.Library.load(out['library'])
    arms = {}
    for name, lib in (('no library', None), ('learned library', frozen)):
        arms[name] = [attempt(t, prover.Library.load(out['library']) if lib is not None else None) for t in test]
    out['arms'] = arms
    return out


def table(out):
    fams = list(FAMILIES)
    print('training proved', sum(r['status'] == 'verified' for r in out['training']), 'of', len(out['training']))
    print(f"{'family':14}" + ''.join(f'{a:>18}' for a in out['arms']))
    for f in fams:
        print(f'{f:14}' + ''.join(f"{sum(r['status'] == 'verified' for r in rows if r['family'] == f):>15} / "
                                  f"{sum(r['family'] == f for r in rows)}" for rows in out['arms'].values()))
    for a, rows in out['arms'].items():
        print(a, 'verified', sum(r['status'] == 'verified' for r in rows), 'wrong', sum(r['status'] == 'wrong' for r in rows),
              'rejected', sum(r['status'] == 'rejected' for r in rows), 'predicted', sum(r.get('predicted', False) for r in rows))


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--seed', type=int, required=True)
    ap.add_argument('--out')
    a = ap.parse_args()
    out = run(a.seed)
    if a.out:
        Path(a.out).write_text(json.dumps(out, indent=1, default=str))
    table(out)
