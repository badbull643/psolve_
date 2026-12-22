"""Remove one supplied piece at a time and see whether practice makes up for it. See PROTOCOL7.md.

    python3 harness/claims/ablate.py --seed SEED --out harness/claims/results/seventh.json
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
import compare as first                                 # noqa: E402  (also puts engine/ on the path)
import compare2                                         # noqa: E402,F401  (registers families)
import compare3                                         # noqa: E402,F401
import compare4                                         # noqa: E402,F401
from compare import mission, summary                    # noqa: E402
import claim_deep                                       # noqa: E402
import claims                                           # noqa: E402
import supplied                                         # noqa: E402
from boundary import certificate                        # noqa: E402
from inquiry.spaces import UNSUPPORTED, statement       # noqa: E402
from psolve.base_objects import Arena                   # noqa: E402
from psolve.universal_discovery import Exhausted, Meter  # noqa: E402

ROOT = first.ROOT
FAMILIES = (first.TRAIN+first.HELD+compare2.NEW+compare3.NEW+compare4.NEW)
PRACTICE, TEST, LARGE = 400_000, 200_000, 1_000_000
PER_FAMILY, ORDERS = 4, 3
FILES = ('harness/claims/PROTOCOL7.md', 'harness/claims/ablate.py', 'harness/claims/compare.py',
         'harness/claims/compare2.py', 'harness/claims/compare3.py', 'harness/claims/compare4.py',
         'engine/claims.py', 'engine/claim_deep.py', 'engine/claim_policy.py', 'engine/supplied.py',
         'boundary/box.py', 'boundary/certificate.py')


def fingerprint():
    return sha256(b''.join((ROOT/p).read_bytes() for p in FILES)).hexdigest()


def solve(task, cap, deep):
    claims.FIRED.clear()
    m, ev = Meter(cap), {}
    row = dict(family=task['family'], term=task['term'], status='open')
    try:
        tree = claims.search(statement(Arena(m), mission(task['term'])), m, ev, claims.default, deep=deep)[1]
        value = certificate.prove(mission(task['term']), dict(kind=claims.KIND, tree=tree))
        row.update(status='verified' if value is task['expected'] else 'wrong', by=ev.get('chosen_by', 'point'))
    except certificate.Rejected:
        row['status'] = 'rejected'
    except (Exhausted, TypeError, *UNSUPPORTED):
        pass
    fired = dict(claims.FIRED)
    if row['status'] == 'verified':
        for name, n in ev.get('moves', {}).items():
            fired['move '+name] = fired.get('move '+name, 0)+n
    return dict(row, work=m.paid, fired=fired if row['status'] == 'verified' else {})


def run(args):
    """One arm: an item removed (or none). mode is 'cold', 'large' (five times the budget, no practice)
    or a practice order: the practice set in that order first, then the test set with what was learned."""
    item, mode, sets = args
    claims.OFF.clear()
    if item is not None:
        claims.OFF.update(supplied.switches(item))
    try:
        learn = type(mode) is int
        library = claim_deep.Library() if learn else None
        deep = claim_deep.settings(library, early=learn, keep=learn)
        if learn:
            practice = [solve(t, PRACTICE, deep) for t in sets['practice'][mode]]
        rows = [solve(t, LARGE if mode == 'large' else TEST, deep) for t in sets['test']]
    finally:
        claims.OFF.clear()
    out = dict(item=item, mode=mode, **summary(rows), rows=rows)
    if learn:
        out.update(practice=summary(practice), library=len(library.entries))
    return out


def compare(seed):
    rng = random.Random(seed)
    test = first.draw(rng, FAMILIES, PER_FAMILY)
    seen, practice = {t['term'] for t in test}, []
    for name in FAMILIES:
        for _ in range(2):
            while True:
                term, expected = first.FAMILIES[name](rng)
                if term not in seen:
                    seen.add(term)
                    practice.append(dict(family=name, term=term, expected=expected))
                    break
    sets = dict(practice=[rng.sample(practice, len(practice)) for _ in range(ORDERS)],
                test=rng.sample(test, len(test)))
    out = dict(seed=seed, freeze=fingerprint(), caps=dict(practice=PRACTICE, test=TEST, large=LARGE), sets=sets,
               arms=[])
    # Without the deep search there is nothing to learn from, so that item runs without practice only.
    jobs = [(item, mode, sets) for item in [None, *supplied.ABLATABLE]
            for mode in ('cold', 'large', *range(ORDERS)) if not (item == 'deep search' and type(mode) is int)]
    with ProcessPoolExecutor(2) as pool:
        out['arms'] = list(pool.map(run, jobs))
    out['table'] = table(out)
    return out


def verified(arm):
    return {r['term'] for r in arm['rows'] if r['status'] == 'verified'}


def table(out):
    arms = {(a['item'], a['mode']): a for a in out['arms']}
    base = arms[None, 'cold']
    solved = verified(base)
    usage = {}
    for r in base['rows']:
        for k, n in r['fired'].items():
            usage[k] = usage.get(k, 0)+n
    orders = range(ORDERS)

    def mean(item):
        runs = [arms[item, i] for i in orders if (item, i) in arms]
        return runs and sum(a['verified'] for a in runs)/len(runs)
    rows = []
    for item in supplied.ABLATABLE:
        cold, large = arms[item, 'cold'], arms[item, 'large']
        lost = solved-verified(cold)
        warm = [verified(arms[item, i]) & lost for i in orders if (item, i) in arms]
        rows.append(dict(item=item, fired=sum(usage.get(k, 0) for k in supplied.labels(supplied.find(item))),
                         cold=cold['verified'], lost=len(lost), gained=len(verified(cold)-solved),
                         lost_large=len(lost-verified(large)), learned=mean(item) if warm else None,
                         practice_change=mean(item)-mean(None) if warm else None,
                         recovered=[len(w) for w in warm], recovered_all=len(set.intersection(*warm)) if warm else 0,
                         work=cold['work']))
    wrong = sum(a['wrong']+a['rejected'] for a in out['arms'])
    return dict(full=base['verified'], full_large=arms[None, 'large']['verified'], full_learned=mean(None),
                full_work=base['work'], tests=len(base['rows']), wrong=wrong, items=rows)


def show(out):
    t = out['table']
    print(f"full {t['full']}/{t['tests']}  at 5x budget {t['full_large']}  after practice {t['full_learned']:.1f}"
          f"  wrong or rejected {t['wrong']}")
    print(f"{'removed':18}{'fired':>8}{'solved':>8}{'lost':>6}{'gained':>8}{'lost 5x':>9}{'practice':>10}"
          f"{'change':>8}{'recovered':>12}")
    for r in t['items']:
        practice = '' if r['learned'] is None else f"{r['learned']:.1f}"
        change = '' if r['learned'] is None else f"{r['practice_change']:+.1f}"
        back = '' if r['learned'] is None else '/'.join(map(str, r['recovered']))
        print(f"{r['item']:18}{r['fired']:>8}{r['cold']:>8}{r['lost']:>6}{r['gained']:>8}{r['lost_large']:>9}"
              f"{practice:>10}{change:>8}{back:>12}")


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--seed', type=int, required=True)
    p.add_argument('--out', type=Path, required=True)
    a = p.parse_args()
    a.out.parent.mkdir(parents=True, exist_ok=True)
    with a.out.open('x') as f:
        result = compare(a.seed)
        json.dump(result, f, indent=1)
    show(result)
