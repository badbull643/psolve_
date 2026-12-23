"""Lemmas learned on some shapes, used on claims of other shapes. See PROTOCOL_LEMMAS.md.

Training: the seven families of the repair benchmark (repair.py), with small numbers, proved by the prover's search.
Every checked proof is harvested for lemmas (engine/lemmas.py). Test: six families of shapes that appear nowhere in
training, written below with the reason each answer holds. Arms, on the same test claims:

  search   the prover's search, with no lemmas
  lemmas   the prover's search with the lemmas harvested from training, frozen
  online   as lemmas, and every checked test proof is harvested too, as the stream goes on

Every proof is checked by boundary/steps.py. Each claim has WORK units and, because a search's work count does not
bound its running time everywhere, SECONDS of wall time; running out of either is a failure.

    python3 harness/bench/transfer.py --seed SEED --out harness/bench/transfer.json
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import random
import signal
import statistics
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'engine'))
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT/'harness'/'bench'))
import lemmas as L                                       # noqa: E402
import prover                                           # noqa: E402
import repair                                           # noqa: E402
from boundary import steps as K                         # noqa: E402

TRAIN, TEST = 6, 6
WORK = 10**6
SECONDS = 60
FILES = ('harness/bench/PROTOCOL_LEMMAS.md', 'harness/bench/transfer.py', 'harness/bench/repair.py', 'engine/lemmas.py',
         'engine/prover.py', 'engine/stepwrite.py', 'engine/steplang.py', 'boundary/steps.py')
ARMS = ('search', 'lemmas', 'online')
NAMES = ('a', 'b', 'd', 'e', 'f', 'g')


def fingerprint():
    return sha256(b''.join((ROOT/p).read_bytes() for p in FILES)).hexdigest()


def forall(names, body):
    for x in reversed(names):
        body = f'forall({x},integers(None,None),{body})'
    return body


def sum_squares(rng):
    """x*x >= x for every integer, so the sum of k squares plus c >= 0 is at least the sum of the variables."""
    k, c = rng.randint(2, 6), rng.randint(0, 1)
    xs = NAMES[:k]
    return forall(xs, '+'.join(f'{x}*{x}' for x in xs)+f'+{c}>=' + '+'.join(xs)), True


def signed_sum(rng):
    """x*x >= x and x*x >= -x for every integer."""
    k = rng.randint(2, 6)
    xs = NAMES[:k]
    signs = [rng.choice('+-') for _ in xs]
    rhs = ''.join(f'{s}{x}' for s, x in zip(signs, xs))
    return forall(xs, '+'.join(f'{x}*{x}' for x in xs)+'>=0'+rhs), True


def quartic(rng):
    """n**4 - n**2 = n**2 * (n**2 - 1) >= 0 for every integer, since n**2 is 0 or at least 1; summed over k variables."""
    k, c = rng.randint(1, 3), rng.randint(0, 2)
    xs = NAMES[:k]
    return forall(xs, '+'.join(f'{x}**4' for x in xs)+f'+{c}>=' + '+'.join(f'{x}*{x}' for x in xs)), True


def sextic(rng):
    """x**6 - x**2 = x**2 * (x**4 - 1) >= 0 for every integer, since x**4 is 0 or at least 1; summed over k variables.
    No lemma from training gives it; a proof of the one-variable case gives one for the others."""
    k, c = rng.randint(1, 3), rng.randint(0, 2)
    xs = NAMES[:k]
    return forall(xs, '+'.join(f'{x}**6' for x in xs)+f'+{c}>=' + '+'.join(f'{x}*{x}' for x in xs)), True


def two_sided(rng):
    """c = a*a + max(s, t) works: a*a >= a and a*a >= -a."""
    s, t = rng.randint(0, 4), rng.randint(0, 4)
    return f'forall(a,integers(None,None),exists(c,integers(None,None),c>=a+{s} and c>={t}-a))', True


def pair_bound(rng):
    """c = a*a + b*b + s works: a*a + b*b >= a + b."""
    s = rng.randint(0, 5)
    return f'forall(a,integers(None,None),forall(b,integers(None,None),exists(c,integers(None,None),c>=a+b+{s})))', True


def tilted(rng):
    """x*x + x*y + y*y - x + c >= 0 for integers (control: no lemma fits). Over the reals its least value is
    c - 1/3, at x = 2/3, y = -1/3; at integers the value is an integer above c - 1, so at least c."""
    c = rng.randint(0, 2)
    return f'forall(x,integers(None,None),forall(y,integers(None,None),x*x+x*y+y*y+{c}>=x))', True


FAMILIES = dict(sum_squares=sum_squares, signed_sum=signed_sum, quartic=quartic, sextic=sextic, two_sided=two_sided,
                pair_bound=pair_bound, tilted=tilted)


def draw(rng, count):
    out = []
    for name, make in FAMILIES.items():
        seen = set()
        for _ in range(400):
            if len(seen) == count:
                break
            term, expected = make(rng)
            if term not in seen:
                seen.add(term)
                out.append(dict(family=name, term=term, expected=expected))
    return out


class Timeout(Exception):
    pass


def alarm(sig, frame):
    raise Timeout()


def attempt(term, library):
    signal.signal(signal.SIGALRM, alarm)
    signal.alarm(SECONDS)
    t0 = time.time()
    try:
        proof, value, log = prover.prove_claim(term, work=WORK, lemmas=library)
        timed_out = False
    except Timeout:
        proof, value, log, timed_out = None, None, [], True
    finally:
        signal.alarm(0)
    used = next((d for k, d in reversed(log) if k == 'work'), WORK)
    return proof, value, log, used, timed_out, round(time.time()-t0, 2)


def run_arm(arm, tests, data):
    library = L.Library.load(data) if arm != 'search' else None
    rows = []
    for t in tests:
        proof, value, log, used, timed_out, secs = attempt(t['term'], library)
        r = K.check(dict(term=t['term'], parameters={}), proof) if proof else dict(ok=False)
        ok = bool(r.get('ok'))
        row = dict(family=t['family'], term=t['term'], expected=t['expected'], work=used, seconds=secs,
                   timeout=timed_out, verified=ok and r['value'] == t['expected'],
                   wrong=ok and r['value'] != t['expected'], rejected=proof is not None and not ok,
                   steps=len(proof['steps']) if proof else 0,
                   lemmas_used=sorted({d for k, d in log if k == 'lemma'}))
        if arm == 'online' and row['verified']:
            row['harvested'] = library.harvest(proof, t['term'])
        rows.append(row)
    return rows


def summary(rows):
    works = [r['work'] for r in rows]
    return dict(verified=sum(r['verified'] for r in rows), wrong=sum(r['wrong'] for r in rows),
                rejected=sum(r['rejected'] for r in rows), timeouts=sum(r['timeout'] for r in rows), claims=len(rows),
                work=sum(works), median_work=statistics.median(works) if works else 0,
                used_lemmas=sum(bool(r['lemmas_used']) for r in rows))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seed', type=int, required=True)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    train = repair.draw(rng, False, TRAIN, set())
    library = L.Library()
    training = []
    for t in train:
        proof, value, log = prover.prove_claim(t['term'], work=WORK)
        r = K.check(dict(term=t['term'], parameters={}), proof) if proof else dict(ok=False)
        ok = bool(r.get('ok')) and r['value'] == t['expected']
        got = library.harvest(proof, t['term']) if ok else 0
        training.append(dict(family=t['family'], term=t['term'], verified=ok, harvested=got))
    # Each lemma's own proof is checked, as a claim, before the test.
    checked = []
    for e in library.entries:
        r = K.check(dict(term=prover.to_term(e.formula), parameters={}), dict(kind='steps/v1', steps=e.steps))
        checked.append(dict(lemma=e.export()['q'], names=e.names, steps=len(e.steps), ok=bool(r.get('ok')),
                            source=e.source))
    library.entries = [e for e, c in zip(library.entries, checked) if c['ok']]
    tests = draw(rng, TEST)
    rng.shuffle(tests)
    out = dict(seed=a.seed, freeze=fingerprint(), work=WORK, seconds=SECONDS, train=TRAIN, test=TEST,
               training=training, lemmas=checked, arms={})
    data = library.export()
    for arm in ARMS:
        rows = run_arm(arm, tests, data)
        out['arms'][arm] = dict(summary=summary(rows), rows=rows)
        print(arm, json.dumps(out['arms'][arm]['summary']), flush=True)
    Path(a.out).write_text(json.dumps(out, indent=1, default=str))


if __name__ == '__main__':
    main()
