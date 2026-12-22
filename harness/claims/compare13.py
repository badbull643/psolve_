"""Frozen comparison: a cheaper pattern check for the AM-GM slot. See PROTOCOL13.md.

    python3 harness/claims/compare13.py --seed SEED --out harness/claims/results/thirteenth.json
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
import compare12 as twelfth                             # noqa: E402  (registers every family it uses)
import compare10                                        # noqa: E402
import compare9                                         # noqa: E402
import compare as first                                 # noqa: E402
from compare import summary                             # noqa: E402
import claim_settle as S                                # noqa: E402
import claims                                           # noqa: E402
from boundary import box                                # noqa: E402

ROOT = first.ROOT
FAMILIES = twelfth.FAMILIES
CAP = twelfth.CAP
FILES = ('harness/claims/PROTOCOL13.md', 'harness/claims/compare13.py')+twelfth.FILES[1:]


def fingerprint():
    return sha256(b''.join((ROOT/p).read_bytes() for p in dict.fromkeys(FILES))).hexdigest()


def configure(spec):
    kind, data = spec
    claims.SUBSTITUTE.clear()
    if kind == 'asking':
        claims.SUBSTITUTE['amgm'] = S.Asking(box.settles)
    elif kind == 'explaining':
        claims.SUBSTITUTE['amgm'] = twelfth.Explaining()
    elif kind == 'first':
        claims.SUBSTITUTE['amgm'] = S.Patterns(twelfth.decode_patterns(data['patterns']), limits=data['limits'])
    elif kind in ('cheaper', 'audited'):
        claims.SUBSTITUTE['amgm'] = S.Patterns(twelfth.decode_patterns(data['patterns']), guard=data['guard'],
                                               remember=True, audit=box.settles if kind == 'audited' else None)
    return claims.SUBSTITUTE.get('amgm')


def run(tasks, spec):
    sub = configure(spec)
    rows = []
    try:
        for t in tasks:
            if hasattr(sub, 'forget'):
                sub.forget()                    # memory lasts one claim, as it would in one hub job
            rows.append(compare9.solve(t, CAP))
    finally:
        claims.SUBSTITUTE.clear()
    return rows, sub


def arm(args):
    name, spec, tests = args
    rows, _ = run(tests, spec)
    return dict(arm=name, **summary(rows), rows=rows)


def compare(seed):
    rng = random.Random(seed)
    seen = set()
    practice = compare10.draw_disjoint(rng, [(f, 2) for f in FAMILIES], seen)
    tests = compare10.draw_disjoint(rng, [(f, 3) for f in FAMILIES], seen)
    out = dict(seed=seed, freeze=fingerprint(), cap=CAP, practice=practice, tests=tests)
    # The engine's step, as in the twelfth comparison, plus a feature guard learned from the same witnesses.
    rows1, asked = run(practice, ('explaining', None))
    found = S.learn_patterns(asked.witnesses)
    data = dict(patterns=twelfth.encode_patterns(found), limits=S.shape_limits(asked.settled),
                guard=S.learn_guard(asked.settled))
    rows2, audited = run(practice, ('audited', data))
    blamed = set(audited.wrong)
    kept = [p for p in found if p not in blamed]
    unblamed = dict(data)                       # every pattern found, before the audit dropped any
    data = dict(data, patterns=twelfth.encode_patterns(kept))
    control = dict(data, patterns=twelfth.encode_patterns(twelfth.random_like(kept, rng)))
    out['learning'] = dict(asked=len(S.unique(asked.found)), witnesses=len(asked.witnesses), patterns=len(found),
                           kept=len(kept), limits=data['limits'], guard=data['guard'],
                           audited=len(audited.found), audited_wrong=sum(not y for *_, y in audited.found),
                           setup=sum(r['work'] for r in rows1+rows2))
    jobs = [('no slot', ('none', None)), ('asking', ('asking', None)), ('first patterns', ('first', data)),
            ('cheaper patterns', ('cheaper', data)), ('random cheaper', ('cheaper', control)),
            ('cheaper, nothing blamed', ('cheaper', unblamed))]
    with ProcessPoolExecutor(2) as pool:
        out['arms'] = list(pool.map(arm, [(n, s, tests) for n, s in jobs]))
    out['questions'] = verdicts(out)
    return out


def verdicts(out):
    a = {x['arm']: x for x in out['arms']}

    def ok(n):
        return {r['term'] for r in a[n]['rows'] if r['status'] == 'verified'}
    v = {n: len(ok(n)) for n in a}
    q = dict(wrong=sum(x['wrong'] for x in out['arms']), rejected={x['arm']: x['rejected'] for x in out['arms']},
             lost=len(ok('no slot')-ok('cheaper patterns')))
    q['question1'] = v['cheaper patterns'] > v['no slot']
    q['question2'] = q['lost'] == 0
    q['question3'] = v['cheaper patterns'] >= v['first patterns']
    q['question4'] = v['cheaper patterns']-v['no slot'] >= 0.5*(v['asking']-v['no slot'])
    q['question5'] = v['cheaper patterns'] > v['random cheaper']
    q['question6'] = a['cheaper patterns']['rejected'] == 0
    q['question7'] = v['cheaper, nothing blamed'] >= v['cheaper patterns']
    return q


def table(out):
    print(out['learning'])
    print(f"{'arm':26}{'proved':>8}{'rejected':>10}{'work':>14}")
    for x in out['arms']:
        print(f"{x['arm']:26}{x['verified']:>8}{x['rejected']:>10}{x['work']:>14,}")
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
