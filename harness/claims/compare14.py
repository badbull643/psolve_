"""Frozen comparison: can the engine rebuild supplied pieces from a generic elementary language, and which search
methods make that affordable? See PROTOCOL14.md.

    python3 harness/claims/compare14.py --seed SEED --out harness/claims/results/fourteenth.json
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import random
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import compare9                                         # noqa: E402  (claims, solve, families)
import compare as first                                 # noqa: E402
from compare import summary                             # noqa: E402
import claim_settle                                     # noqa: E402
import claims                                           # noqa: E402
import elementary as el                                 # noqa: E402
import recover as rc                                    # noqa: E402
from boundary import box                                # noqa: E402
import numpy as np                                      # noqa: E402

ROOT = first.ROOT
CAP = compare9.CAP
PIECES = dict(termwise=box.settles, gcd=box.never_zero)
BUDGET = 2*10**10                 # work units per method, piece and seed
SEEDS = 3
MADE = 1000                       # counterexamples the engine makes itself, per piece and seed
METHODS = ('enumerate', 'bottom-up', 'guided', 'guided + made', 'levels + made')
FILES = ('harness/claims/PROTOCOL14.md', 'harness/claims/compare14.py', 'engine/elementary.py', 'engine/recover.py',
         'engine/claims.py', 'boundary/box.py')+compare9.FILES[1:]


def fingerprint():
    return sha256(b''.join((ROOT/p).read_bytes() for p in dict.fromkeys(FILES))).hexdigest()


def configure(slot, sub):
    claims.OFF.clear()
    claims.SUBSTITUTE.clear()
    if slot is not None:
        claims.OFF.add(slot)
        if sub is not None:
            claims.SUBSTITUTE[slot] = sub


def run_claims(slot, sub, tasks):
    configure(slot, sub)
    try:
        return [compare9.solve(t, CAP) for t in tasks]
    finally:
        claims.OFF.clear()
        claims.SUBSTITUTE.clear()


def practise(args):
    """With one piece switched off, practise and ask the boundary wherever the piece would have been used."""
    slot, tasks = args
    sub = claim_settle.Asking(PIECES[slot])
    rows = run_claims(slot, sub, tasks)
    return slot, claim_settle.unique(sub.found), sum(r['work'] for r in rows), summary(rows)


# ---------------------------------------------------------------- the five search methods

def by_size(prune):
    def search(pool, score):
        b = rc.BottomUp(pool, score, budget=BUDGET, prune=prune, limit=8000)
        return b.run(12)[0]
    return search


def refined(questions, labels, search, rng):
    """Counterexample-guided refinement, stopping when the method's budget is spent."""
    spent = [0]

    def capped(pool, score):
        if spent[0] > BUDGET:
            return None
        pool.work = 0
        try:
            return search(pool, score)
        finally:
            spent[0] += pool.work
    prog, rounds, work = rc.refine(questions, labels, capped, rng)
    return prog, dict(rounds=rounds, work=work)


def recover(args):
    """One method, one piece, one seed. Returns the recovered program (or None) and what it cost."""
    method, slot, seed, answers = args
    rng = random.Random(seed)
    t0 = time.time()
    data = list(answers)
    made = []
    if method.endswith('made'):
        made = rc.made_counterexamples(slot, data, random.Random(seed+1), MADE)
        data = data+made
    questions, labels = [(p, s) for p, s, _ in data], [y for *_, y in data]
    if method in ('enumerate', 'bottom-up'):
        prog, info = refined(questions, labels, by_size(method == 'bottom-up'), rng)
    elif method.startswith('guided'):
        pool = el.Pool(questions)
        e = rc.Evolve(pool, rc.Score(labels), rng, ('C', 'T', 'A', 'K', 'KT'), budget=BUDGET)
        best = e.run()
        prog = best[2] if best else None
        info = dict(evaluations=e.evaluations, work=pool.work)
    else:
        prog, info = refined(questions, labels, rc.compose_search, rng)
    out = dict(method=method, slot=slot, seed=seed, program=prog, shown=el.show(prog) if prog else None,
               size=el.size(prog) if prog else None, made=len(made), seconds=round(time.time()-t0, 1), **info)
    if prog is not None:
        said = el.Pool(questions).answers(prog)
        out['practice'] = dict(zip(('wrong', 'right'), rc.Score(labels)(said)))
    return out


def shuffled(args):
    """The control: the strongest method on the same answers with their labels shuffled."""
    slot, seed, answers = args
    labels = [y for *_, y in answers]
    random.Random(seed).shuffle(labels)
    fake = [(p, s, y) for (p, s, _), y in zip(answers, labels)]
    return recover(('levels + made', slot, seed, fake))


def arm(args):
    name, slot, prog, tasks = args
    sub = None
    if prog == 'asking':
        sub = claim_settle.Asking(PIECES[slot])
    elif prog is not None:
        sub = rc.ProgramTest(prog)
    rows = run_claims(slot, sub, tasks)
    out = dict(arm=name, slot=slot, **summary(rows), rows=rows)
    if isinstance(sub, rc.ProgramTest):
        out.update(uses=sub.uses, stopped=sub.stopped)
    if prog == 'asking':
        out['answers'] = claim_settle.unique(sub.found)
    return out


def copy(slot):
    """The engine's own copy of a piece, as a test on one question."""
    from math import gcd
    from psolve.universal_discovery import Meter
    if slot == 'termwise':
        return lambda p, s: claims.Cell(list(s), Meter(10**12)).plain(p)

    def divides(p, s):
        one = (0,)*len(s)
        g = gcd(*(v for e, v in p.items() if e != one))
        return bool(g and p.get(one, 0) % g)
    return divides


def agreement(answers, prog):
    """A test (a program, or a function of one question) against the boundary's test-time answers."""
    if prog is None or not answers:
        return None
    truth = np.array([y for *_, y in answers], dtype=bool)
    if callable(prog):
        said = np.array([bool(prog(p, s)) for p, s, _ in answers])
    else:
        said = el.Pool([(p, s) for p, s, _ in answers]).answers(prog)
    return dict(yes_right=int((said & truth).sum()), yes_wrong=int((said & ~truth).sum()),
                no_right=int((~said & ~truth).sum()), no_wrong=int((~said & truth).sum()))


def save(out, path):
    if path:
        Path(path).parent.mkdir(parents=True, exist_ok=True)
        Path(path).write_text(json.dumps(out, indent=1, default=str))


def compare(seed, path=None):
    rng = random.Random(seed)
    practice = first.draw(rng, compare9.PRACTICED, 2)
    seen = {t['term'] for t in practice}
    tests = []
    for name in compare9.PRACTICED+compare9.OTHER:
        while sum(t['family'] == name for t in tests) < 3:
            term, expected = first.FAMILIES[name](rng)
            if term not in seen:
                seen.add(term)
                tests.append(dict(family=name, term=term, expected=expected))
    seeds = [rng.randrange(2**31) for _ in range(SEEDS)]
    out = dict(seed=seed, freeze=fingerprint(), cap=CAP, budget=BUDGET, seeds=seeds, practice=practice, tests=tests)
    with ProcessPoolExecutor(2) as pool:
        asked = {slot: dict(answers=a, work=w, summary=s)
                 for slot, a, w, s in pool.map(practise, [(slot, practice) for slot in PIECES])}
        out['asked'] = {slot: dict(questions=len(v['answers']), yes=sum(y for *_, y in v['answers']), work=v['work'])
                        for slot, v in asked.items()}
        save(out, path)
        jobs = [(m, slot, s, asked[slot]['answers']) for slot in PIECES for m in METHODS for s in seeds]
        out['recovered'] = list(pool.map(recover, jobs))
        save(out, path)
        out['controls'] = list(pool.map(shuffled, [(slot, seeds[0], asked[slot]['answers']) for slot in PIECES]))
        save(out, path)
        arms = [('supplied', None, None), ]
        for slot in PIECES:
            arms += [(f'{slot}: removed', slot, None), (f'{slot}: asking', slot, 'asking')]
            for r in out['recovered']+out['controls']:
                if r['slot'] == slot:
                    tag = 'shuffled' if r in out['controls'] else r['method']
                    arms.append((f"{slot}: {tag} #{r['seed']}", slot, r['program']))
        out['arms'] = []
        for a in pool.map(arm, [(n, slot, p, tests) for n, slot, p in arms]):
            out['arms'].append(a)
            save(dict(out, arms=[{k: v for k, v in x.items() if k != 'answers'} for x in out['arms']]), path)
    for a in out['arms']:
        if a['arm'].endswith('asking'):
            answers = a.pop('answers')
            slot = a['slot']
            out.setdefault('agreement', {})[slot] = {
                'supplied copy': agreement(answers, copy(slot)),
                **{f"{r['method']} #{r['seed']}": agreement(answers, r['program'])
                   for r in out['recovered'] if r['slot'] == slot},
                'shuffled': agreement(answers, next(c['program'] for c in out['controls'] if c['slot'] == slot))}
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seed', type=int, required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--pilot', action='store_true', help='one seed and a tenth of the budget, to check the harness')
    args = ap.parse_args()
    if args.pilot:
        global SEEDS, BUDGET
        SEEDS, BUDGET = 1, BUDGET//10
    out = compare(args.seed, args.out)
    save(out, args.out)
    for a in out['arms']:
        print(f"{a['arm']:<40} proved {a.get('verified')} rejected {a.get('rejected')} work {a.get('work')}")


if __name__ == '__main__':
    main()
