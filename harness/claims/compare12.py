"""Frozen comparison: can the engine learn to aim at a boundary argument it never had? See PROTOCOL12.md.

    python3 harness/claims/compare12.py --seed SEED --out harness/claims/results/twelfth.json
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import random
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import compare10                                        # noqa: E402  (registers every earlier family)
import compare5                                         # noqa: E402,F401  (muir3)
import compare9                                         # noqa: E402
import compare as first                                 # noqa: E402
from compare import summary                             # noqa: E402
import claim_settle as S                                # noqa: E402
import claims                                           # noqa: E402
from boundary import box                                # noqa: E402

ROOT = first.ROOT
FAMILIES = ('amgm', 'amgm3z', 'muirhead5', 'quartic3', 'quartic', 'powers', 'cyclic4', 'schur2', 'three', 'fourth3',
            'quartic1', 'muir3', 'falsesym', 'squares', 'residues', 'nested')
CAP = 200_000
FILES = ('harness/claims/PROTOCOL12.md', 'harness/claims/compare12.py')+compare10.FILES[1:]+(
    'harness/claims/compare5.py',)


def fingerprint():
    return sha256(b''.join((ROOT/p).read_bytes() for p in dict.fromkeys(FILES))).hexdigest()


class Explaining(S.Asking):
    """Ask the boundary, and keep its reason when it settles by AM-GM."""
    def __init__(self):
        super().__init__(box.settles)
        self.witnesses, self.settled = [], []

    def __call__(self, p, sizes, m):
        m.pay('settle_query', 1+len(p)+len(sizes)**3)
        why = box.explain(dict(p), list(sizes))
        self.found.append((dict(p), list(sizes), why is not None))
        if type(why) is tuple:
            self.witnesses.append(why[1])
            self.settled.append(dict(p))
        return why is not None


def decode_patterns(rows):
    return [tuple((tuple(d), Fraction(*w)) for d, w in r) for r in rows]


def encode_patterns(pats):
    return [[[list(d), [w.numerator, w.denominator]] for d, w in r] for r in pats]


def configure(spec):
    kind, data = spec
    claims.SUBSTITUTE.clear()
    if kind == 'asking':
        claims.SUBSTITUTE['amgm'] = S.Asking(box.settles)
    elif kind == 'explaining':
        claims.SUBSTITUTE['amgm'] = Explaining()
    elif kind == 'vocabulary':
        claims.SUBSTITUTE['amgm'] = S.Learned([tuple(a) for a in data])
    elif kind == 'patterns':
        claims.SUBSTITUTE['amgm'] = S.Patterns(decode_patterns(data[0]), limits=data[1])
    elif kind == 'audited patterns':
        claims.SUBSTITUTE['amgm'] = S.Patterns(decode_patterns(data[0]), audit=box.settles, limits=data[1])
    return claims.SUBSTITUTE.get('amgm')


def run(tasks, spec):
    sub = configure(spec)
    try:
        rows = [compare9.solve(t, CAP) for t in tasks]
    finally:
        claims.SUBSTITUTE.clear()
    return rows, sub


def arm(args):
    name, spec, tests = args
    rows, _ = run(tests, spec)
    return dict(arm=name, **summary(rows), rows=rows)


def random_like(pats, rng):
    """Valid AM-GM patterns of the same sizes and weights, with random offsets."""
    out = []
    for rows in pats:
        n = len(rows[0][0])
        while True:
            ds = [tuple(rng.randrange(-4, 5) for _ in range(n)) for _ in rows[:-1]]
            w_last = rows[-1][1]
            last = [-sum(w*d[k] for d, (_, w) in zip(ds, rows[:-1]))/w_last for k in range(n)]
            if all(x.denominator == 1 for x in last):
                cand = tuple(sorted(list(zip(ds, [w for _, w in rows[:-1]]))+[(tuple(int(x) for x in last), w_last)]))
                if S.pattern((0,)*n, [(d, (w.numerator, w.denominator)) for d, w in cand]) is not None:
                    out.append(cand)
                    break
    return out


def compare(seed):
    rng = random.Random(seed)
    seen = set()
    practice = compare10.draw_disjoint(rng, [(f, 2) for f in FAMILIES], seen)
    tests = compare10.draw_disjoint(rng, [(f, 3) for f in FAMILIES], seen)
    out = dict(seed=seed, freeze=fingerprint(), cap=CAP, practice=practice, tests=tests)
    # The engine's step: ask with reasons, learn patterns (and, for comparison, a vocabulary test), audit, drop blamed.
    rows1, asked = run(practice, ('explaining', None))
    answers = S.unique(asked.found)
    first_patterns = S.learn_patterns(asked.witnesses)
    base = S.learn(answers)
    vocabulary = base+S.grow(answers, base)
    limits = S.shape_limits(asked.settled)
    rows2, audited = run(practice, ('audited patterns', (encode_patterns(first_patterns), limits)))
    blamed = set(audited.wrong)
    patterns = [p for p in first_patterns if p not in blamed]
    control = random_like(patterns, rng)
    out['learning'] = dict(asked=len(answers), asked_yes=sum(y for *_, y in answers), witnesses=len(asked.witnesses),
                           patterns=len(first_patterns), blamed=len(blamed), kept=len(patterns),
                           audited=len(audited.found), audited_wrong=sum(not y for *_, y in audited.found),
                           vocabulary=vocabulary, limits=limits, setup=sum(r['work'] for r in rows1+rows2),
                           kept_patterns=encode_patterns(patterns))
    jobs = [('no slot', ('none', None)), ('asking', ('asking', None)), ('vocabulary', ('vocabulary', vocabulary)),
            ('patterns', ('patterns', (encode_patterns(patterns), limits))),
            ('random patterns', ('patterns', (encode_patterns(control), limits)))]
    with ProcessPoolExecutor(2) as pool:
        out['arms'] = list(pool.map(arm, [(n, s, tests) for n, s in jobs]))
    out['questions'] = verdicts(out)
    return out


def verdicts(out):
    a = {x['arm']: x for x in out['arms']}

    def v(n):
        return a[n]['verified']
    q = dict(wrong=sum(x['wrong'] for x in out['arms']), rejected={x['arm']: x['rejected'] for x in out['arms']})
    q['question1'] = v('patterns') > v('no slot')
    q['question2'] = v('patterns') > v('vocabulary')
    q['question3'] = a['patterns']['rejected'] == 0
    q['question4'] = v('patterns')-v('no slot') >= 0.5*(v('asking')-v('no slot'))
    q['question5'] = v('patterns') > v('random patterns')
    return q


def table(out):
    L = out['learning']
    print({k: v for k, v in L.items() if k != 'kept_patterns'})
    print(f"{'arm':16}{'proved':>8}{'rejected':>10}{'work':>14}")
    for x in out['arms']:
        print(f"{x['arm']:16}{x['verified']:>8}{x['rejected']:>10}{x['work']:>14,}")
    print(out['questions'])


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--seed', type=int, required=True)
    p.add_argument('--out', type=Path, required=True)
    a = p.parse_args()
    a.out.parent.mkdir(parents=True, exist_ok=True)
    with a.out.open('x') as f:
        result = compare(a.seed)
        json.dump(result, f, indent=1, default=list)
    table(result)
