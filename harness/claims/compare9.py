"""Frozen comparison: can the engine rebuild its termwise bound from the boundary's answers? See PROTOCOL9.md.

    python3 harness/claims/compare9.py --seed SEED --out harness/claims/results/ninth.json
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
import ablate                                           # noqa: E402  (families 1 to 4)
import compare8                                         # noqa: E402  (families of the eighth comparison)
import compare as first                                 # noqa: E402
from compare import mission, summary                    # noqa: E402
import claim_deep                                       # noqa: E402
import claim_settle                                     # noqa: E402
import claims                                           # noqa: E402
from boundary import box, certificate                   # noqa: E402
from inquiry.spaces import UNSUPPORTED, statement       # noqa: E402
from psolve.base_objects import Arena                   # noqa: E402
from psolve.universal_discovery import Exhausted, Meter  # noqa: E402

ROOT = first.ROOT
PRACTICED = ablate.FAMILIES
OTHER = compare8.NEW
CAP = 200_000
FILES = ('harness/claims/PROTOCOL9.md', 'harness/claims/compare9.py', 'engine/claim_settle.py')+compare8.FILES[1:]


def fingerprint():
    return sha256(b''.join((ROOT/p).read_bytes() for p in FILES)).hexdigest()


def configure(spec):
    """Set the switches and substitute for one arm. spec is (kind, atoms)."""
    kind, atoms = spec
    claims.OFF.clear()
    claims.SUBSTITUTE.clear()
    if kind == 'supplied':
        return None
    claims.OFF.add('termwise')
    if kind == 'asking':
        claims.SUBSTITUTE['termwise'] = claim_settle.Asking(box.settles)
    elif kind == 'learned':
        claims.SUBSTITUTE['termwise'] = claim_settle.Learned(atoms)
    elif kind == 'audited':
        claims.SUBSTITUTE['termwise'] = claim_settle.Learned(atoms, audit=box.settles)
    return claims.SUBSTITUTE.get('termwise')


def solve(task, cap):
    m, row = Meter(cap), dict(family=task['family'], term=task['term'], status='open')
    try:
        tree = claims.search(statement(Arena(m), mission(task['term'])), m, {}, claims.default,
                             deep=claim_deep.settings(None))[1]
        value = certificate.prove(mission(task['term']), dict(kind=claims.KIND, tree=tree))
        row['status'] = 'verified' if value is task['expected'] else 'wrong'
    except certificate.Rejected:
        row['status'] = 'rejected'
    except (Exhausted, TypeError, *UNSUPPORTED):
        pass
    return dict(row, work=m.paid)


def practise(tasks, spec):
    """The engine's own step. Returns the answers it collected and the work it spent."""
    sub = configure(spec)
    try:
        rows = [solve(t, CAP) for t in tasks]
    finally:
        claims.OFF.clear()
        claims.SUBSTITUTE.clear()
    return sub.found, sum(r['work'] for r in rows), summary(rows)


def arm(args):
    name, spec, tests = args
    sub = configure(spec)
    try:
        rows = [solve(t, CAP) for t in tests]
    finally:
        claims.OFF.clear()
        claims.SUBSTITUTE.clear()
    out = dict(arm=name, atoms=spec[1], **summary(rows), rows=rows)
    if name == 'asking':
        out['answers'] = claim_settle.unique(sub.found)
    return out


def agreement(examples, atoms):
    """How a test compares with the boundary's answers: true and false yes, true and false no."""
    from psolve.universal_discovery import Meter as M
    out = {}
    for name, test in (('termwise copy', lambda p, s: claims.Cell(list(s), M(10**12)).plain(p)),
                       ('learned', lambda p, s: any(claim_settle.atom(a, p, s) for a in atoms))):
        c = dict(yes_right=0, yes_wrong=0, no_right=0, no_wrong=0)
        for p, s, truth in examples:
            said = test(p, s)
            c[('yes_' if said else 'no_')+('right' if said == truth else 'wrong')] += 1
        out[name] = c
    return out


def compare(seed):
    rng = random.Random(seed)
    practice = first.draw(rng, PRACTICED, 2)
    seen = {t['term'] for t in practice}
    tests = []
    for name in PRACTICED+OTHER:
        while sum(t['family'] == name for t in tests) < 3:
            term, expected = first.FAMILIES[name](rng)
            if term not in seen:
                seen.add(term)
                tests.append(dict(family=name, term=term, expected=expected))
    out = dict(seed=seed, freeze=fingerprint(), cap=CAP, practice=practice, tests=tests)
    # The engine's step: ask, learn, audit, learn again. A control learns from the same answers shuffled.
    asked, work1, summary1 = practise(practice, ('asking', None))
    first_answers = claim_settle.unique(asked)
    first_atoms = claim_settle.learn(first_answers)
    audited, work2, summary2 = practise(practice, ('audited', first_atoms))
    answers = claim_settle.unique(first_answers+audited)
    atoms = claim_settle.learn(answers)
    labels = [yes for _, _, yes in first_answers]
    rng.shuffle(labels)
    shuffled = claim_settle.learn([(p, s, y) for (p, s, _), y in zip(first_answers, labels)])
    out['learning'] = dict(asked=len(first_answers), asked_yes=sum(labels), audited=len(audited),
                           audited_wrong=sum(not y for _, _, y in audited), first=first_atoms, atoms=atoms,
                           shuffled=shuffled, setup=work1+work2, practice_ask=summary1, practice_audit=summary2)
    jobs = [('supplied', ('supplied', None)), ('removed', ('removed', None)), ('learned', ('learned', atoms)),
            ('learned before audit', ('learned', first_atoms)), ('shuffled', ('learned', shuffled)),
            ('asking', ('asking', None))]
    with ProcessPoolExecutor(2) as pool:
        out['arms'] = list(pool.map(arm, [(n, s, tests) for n, s in jobs]))
    asking = next(a for a in out['arms'] if a['arm'] == 'asking')
    out['agreement'] = agreement(asking.pop('answers'), atoms)
    out['questions'] = verdicts(out)
    return out


def verdicts(out):
    a = {x['arm']: x for x in out['arms']}

    def v(n):
        return a[n]['verified']
    q = dict(wrong=sum(x['wrong'] for x in out['arms']),
             rejected={x['arm']: x['rejected'] for x in out['arms']})
    q['question1'] = v('learned') > v('removed')
    q['question2'] = v('learned')-v('removed') >= 0.75*(v('supplied')-v('removed'))
    q['question3'] = a['learned']['rejected'] == 0
    q['question4'] = v('learned before audit') > v('shuffled')
    return q


def table(out):
    L = out['learning']
    print(f"asked {L['asked']} ({L['asked_yes']} yes)  first {L['first']}  audited {L['audited']} "
          f"({L['audited_wrong']} wrong)  learned {L['atoms']}  shuffled {L['shuffled']}  setup {L['setup']:,}")
    fams = set(PRACTICED)
    print(f"{'arm':22}{'proved':>8}{'practiced':>11}{'other':>7}{'rejected':>10}{'work':>14}")
    for x in out['arms']:
        p = sum(r['status'] == 'verified' and r['family'] in fams for r in x['rows'])
        print(f"{x['arm']:22}{x['verified']:>8}{p:>11}{x['verified']-p:>7}{x['rejected']:>10}{x['work']:>14,}")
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
