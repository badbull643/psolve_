"""Frozen comparison: can the engine rebuild its sums-of-squares test by growing its vocabulary? See PROTOCOL10.md.

    python3 harness/claims/compare10.py --seed SEED --out harness/claims/results/tenth.json
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from math import ceil
from pathlib import Path
import random
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import compare9                                         # noqa: E402  (registers every earlier family)
import compare as first                                 # noqa: E402
from compare import Z, summary                          # noqa: E402
import claim_settle                                     # noqa: E402
import claims                                           # noqa: E402
from boundary import box                                # noqa: E402

ROOT = first.ROOT
OLD = compare9.PRACTICED
CAP = 200_000
FILES = ('harness/claims/PROTOCOL10.md', 'harness/claims/compare10.py')+compare9.FILES[1:]


def fingerprint():
    return sha256(b''.join((ROOT/p).read_bytes() for p in FILES)).hexdigest()


# ---------------------------------------------------------------- quadratic families, written before any run

def cauchy2(rng):
    k, e = rng.randrange(1, 4), rng.randrange(0, 6)
    return f'forall(a,{Z},forall(b,{Z},{2*k}*(a*a+b*b)+{e}>={k}*(a+b)**2))', True


def cauchy3(rng):
    k, e = rng.randrange(1, 4), rng.randrange(0, 6)
    return f'forall(a,{Z},forall(b,{Z},forall(c,{Z},{3*k}*(a*a+b*b+c*c)+{e}>={k}*(a+b+c)**2)))', True


def quadk(rng):
    k, e = rng.randrange(1, 5), rng.randrange(0, 6)
    m = rng.choice([x for x in range(-2*k, 2*k+1) if x])
    return f'forall(a,{Z},forall(b,{Z},{k}*(a*a+b*b)+{e}>={m}*a*b))', True


def quadlin(rng):
    c = rng.randrange(1, 9)
    e = ceil(c*c/2)+rng.randrange(0, 4)
    return f'forall(a,{Z},forall(b,{Z},a*a+b*b+{e}>={c}*(a+b)))', True


def quadmix3(rng):
    k, e = rng.randrange(1, 4), rng.randrange(0, 6)
    return f'forall(a,{Z},forall(b,{Z},forall(c,{Z},{k}*(a*a+b*b+c*c)+{e}>={k}*(a*b+b*c))))', True


def quad2lin(rng):
    c = rng.randrange(1, 10)
    e = ceil(c*c/3)+rng.randrange(0, 4)
    return f'forall(a,{Z},forall(b,{Z},a*a+a*b+b*b+{e}>={c}*a))', True


first.FAMILIES.update(cauchy2=cauchy2, cauchy3=cauchy3, quadk=quadk, quadlin=quadlin, quadmix3=quadmix3,
                      quad2lin=quad2lin)
SQUARES = ('quad3', 'quad4', 'cauchy2', 'cauchy3', 'quadk', 'quadlin', 'quadmix3', 'quad2lin')


def configure(spec):
    """Switches and substitute for one arm. spec is (kind, atoms)."""
    kind, atoms = spec
    claims.OFF.clear()
    claims.SUBSTITUTE.clear()
    if kind == 'supplied':
        return None
    claims.OFF.update({'squares', 'even squares'})
    if kind == 'asking':
        claims.SUBSTITUTE['squares'] = claim_settle.Asking(box.settles)
    elif kind == 'learned':
        claims.SUBSTITUTE['squares'] = claim_settle.Learned(atoms)
    elif kind == 'audited':
        claims.SUBSTITUTE['squares'] = claim_settle.Learned(atoms, audit=box.settles)
    return claims.SUBSTITUTE.get('squares')


def run(tasks, spec):
    sub = configure(spec)
    try:
        rows = [compare9.solve(t, CAP) for t in tasks]
    finally:
        claims.OFF.clear()
        claims.SUBSTITUTE.clear()
    return rows, (sub.found if sub is not None and hasattr(sub, 'found') else [])


def arm(args):
    name, spec, tests = args
    rows, found = run(tests, spec)
    out = dict(arm=name, atoms=spec[1], **summary(rows), rows=rows)
    if name == 'asking':
        out['answers'] = claim_settle.unique(found)
    return out


def learned(examples):
    base = claim_settle.learn(examples)
    return base, base+claim_settle.grow(examples, base)


def draw_disjoint(rng, plan, seen):
    out = []
    for name, count in plan:
        while sum(t['family'] == name for t in out) < count:
            term, expected = first.FAMILIES[name](rng)
            if term not in seen:
                seen.add(term)
                out.append(dict(family=name, term=term, expected=expected))
    return out


def compare(seed):
    rng = random.Random(seed)
    seen = set()
    practice = draw_disjoint(rng, [(f, 2) for f in SQUARES]+[(f, 1) for f in OLD], seen)
    tests = draw_disjoint(rng, [(f, 4) for f in SQUARES]+[(f, 1) for f in OLD], seen)
    out = dict(seed=seed, freeze=fingerprint(), cap=CAP, practice=practice, tests=tests)
    # The engine's step: ask, learn and grow, audit, learn and grow again. A control does the same on shuffled answers.
    rows1, asked = run(practice, ('asking', None))
    answers1 = claim_settle.unique(asked)
    base1, grown1 = learned(answers1)
    rows2, audited = run(practice, ('audited', grown1))
    answers = claim_settle.unique(answers1+audited)
    base, grown = learned(answers)
    labels = [yes for _, _, yes in answers1]
    rng.shuffle(labels)
    _, shuffled = learned([(p, s, y) for (p, s, _), y in zip(answers1, labels)])
    out['learning'] = dict(asked=len(answers1), asked_yes=sum(labels), first=grown1, audited=len(audited),
                           audited_wrong=sum(not y for _, _, y in audited), base=base, grown=grown, shuffled=shuffled,
                           setup=sum(r['work'] for r in rows1+rows2), practice_ask=summary(rows1),
                           practice_audit=summary(rows2))
    jobs = [('supplied', ('supplied', None)), ('removed', ('removed', None)), ('base only', ('learned', base)),
            ('grown', ('learned', grown)), ('shuffled', ('learned', shuffled)), ('asking', ('asking', None))]
    with ProcessPoolExecutor(2) as pool:
        out['arms'] = list(pool.map(arm, [(n, s, tests) for n, s in jobs]))
    answers_test = next(a for a in out['arms'] if a['arm'] == 'asking').pop('answers')
    out['agreement'] = agreement(answers_test, base, grown)
    out['questions'] = verdicts(out)
    return out


def agreement(examples, base, grown):
    out = {}
    for name, atoms in (('base only', base), ('grown', grown)):
        c = dict(yes_right=0, yes_wrong=0, no_right=0, no_wrong=0)
        for p, s, truth in examples:
            said = any(claim_settle.holds(a, p, s) for a in atoms)
            c[('yes_' if said else 'no_')+('right' if said == truth else 'wrong')] += 1
        out[name] = c
    return out


def verdicts(out):
    a = {x['arm']: x for x in out['arms']}

    def v(n):
        return a[n]['verified']
    q = dict(wrong=sum(x['wrong'] for x in out['arms']), rejected={x['arm']: x['rejected'] for x in out['arms']})
    q['question1'] = v('grown') > v('removed')
    q['question2'] = v('grown')-v('removed') >= 0.75*(v('supplied')-v('removed'))
    q['question3'] = a['grown']['rejected'] == 0
    q['question4'] = v('grown') > v('base only')
    q['question5'] = v('grown') > v('shuffled')
    return q


def table(out):
    L = out['learning']
    print(f"asked {L['asked']} ({L['asked_yes']} yes)  audited {L['audited']} ({L['audited_wrong']} wrong)  "
          f"setup {L['setup']:,}")
    print(f"  base {L['base']}\n  grown {L['grown']}\n  shuffled {L['shuffled']}")
    print(f"{'arm':12}{'proved':>8}{'quadratic':>11}{'other':>7}{'rejected':>10}{'work':>14}")
    for x in out['arms']:
        qd = sum(r['status'] == 'verified' and r['family'] in SQUARES for r in x['rows'])
        print(f"{x['arm']:12}{x['verified']:>8}{qd:>11}{x['verified']-qd:>7}{x['rejected']:>10}{x['work']:>14,}")
    print(out['agreement'])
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
