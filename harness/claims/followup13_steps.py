"""Exploratory follow-up to the thirteenth comparison, written after it: do step proofs remove the mismatch?

In the thirteenth comparison a "yes" from the learned AM-GM patterns was a true AM-GM step, but the boundary checked a
box cover by searching for its own allocation, and sometimes did not find the engine's. Here the engine writes a
steps/v1 proof (engine/stepwrite.py) in which the patterns' own allocations are amgm steps, and the boundary checks
those steps. Same seed, so the same practice, learning and test claims as the thirteenth comparison.

    python3 harness/claims/followup13_steps.py --out harness/claims/results/thirteenth_steps.json
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
import random
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import compare10                                        # noqa: E402
import compare12 as twelfth                             # noqa: E402
import compare13 as thirteenth                          # noqa: E402
import compare9                                         # noqa: E402
from compare import mission, summary                    # noqa: E402
import claim_deep                                       # noqa: E402
import claim_settle as S                                # noqa: E402
import claims                                           # noqa: E402
import stepwrite                                        # noqa: E402
from boundary import certificate, steps                 # noqa: E402
from inquiry.spaces import UNSUPPORTED, statement       # noqa: E402
from psolve.base_objects import Arena                   # noqa: E402
from psolve.universal_discovery import Exhausted, Meter  # noqa: E402

SEED = 6249375443857981553
CAP = thirteenth.CAP


def solve(task, cap, sub, how):
    """how: 'cover' submits the box cover; 'steps' writes a step proof and falls back to the cover only if it cannot
    write one."""
    m, row = Meter(cap), dict(family=task['family'], term=task['term'], status='open')
    try:
        value, tree = claims.search(statement(Arena(m), mission(task['term'])), m, {}, claims.default,
                                    deep=claim_deep.settings(None))
    except (Exhausted, TypeError, *UNSUPPORTED):
        return dict(row, work=m.paid)
    cert = dict(kind=claims.KIND, tree=tree)
    if how == 'steps':
        stepwrite.ALLOCATOR = sub.allocations if hasattr(sub, 'allocations') else None
        t0 = time.time()
        proof, why = stepwrite.write(task['term'], {}, tree, value)
        row['write_seconds'] = round(time.time()-t0, 2)
        if proof is not None:
            row.update(certificate='steps', steps=len(proof['steps']))
            r = steps.check(mission(task['term']), proof)
            if r['ok']:
                return dict(row, status='verified' if r['value'] is task['expected'] else 'wrong', work=m.paid)
            row['step_report'] = {k: r.get(k) for k in ('step', 'rule', 'why', 'witness')}
            return dict(row, status='rejected', work=m.paid)
        row.update(certificate='cover', not_written=why)
    try:
        v = certificate.prove(mission(task['term']), cert)
        row['status'] = 'verified' if v is task['expected'] else 'wrong'
    except certificate.Rejected:
        row['status'] = 'rejected'
    return dict(row, work=m.paid)


def arm(args):
    name, spec, how, tests = args
    sub = thirteenth.configure(spec)
    rows = []
    try:
        for t in tests:
            if hasattr(sub, 'forget'):
                sub.forget()
            rows.append(solve(t, CAP, sub, how))
    finally:
        claims.SUBSTITUTE.clear()
        stepwrite.ALLOCATOR = None
    return dict(arm=name, **summary(rows), rows=rows)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    # Rebuild exactly what the thirteenth comparison learned, from its seed.
    rng = random.Random(SEED)
    seen = set()
    practice = compare10.draw_disjoint(rng, [(f, 2) for f in thirteenth.FAMILIES], seen)
    tests = compare10.draw_disjoint(rng, [(f, 3) for f in thirteenth.FAMILIES], seen)
    rows1, asked = thirteenth.run(practice, ('explaining', None))
    found = S.learn_patterns(asked.witnesses)
    data = dict(patterns=twelfth.encode_patterns(found), limits=S.shape_limits(asked.settled),
                guard=S.learn_guard(asked.settled))
    rows2, audited = thirteenth.run(practice, ('audited', data))
    blamed = set(audited.wrong)
    kept = [p for p in found if p not in blamed]
    unblamed = dict(data)
    data = dict(data, patterns=twelfth.encode_patterns(kept))
    jobs = [('no slot', ('none', None), 'cover'), ('asking, cover', ('asking', None), 'cover'),
            ('cheaper patterns, cover', ('cheaper', data), 'cover'),
            ('cheaper patterns, steps', ('cheaper', data), 'steps'),
            ('nothing blamed, cover', ('cheaper', unblamed), 'cover'),
            ('nothing blamed, steps', ('cheaper', unblamed), 'steps')]
    with ProcessPoolExecutor(2) as pool:
        arms = list(pool.map(arm, [(n, s, h, tests) for n, s, h in jobs]))
    out = dict(seed=SEED, cap=CAP, patterns=len(found), kept=len(kept), arms=arms)
    Path(a.out).write_text(json.dumps(out, indent=1, default=str))
    for x in arms:
        print(f"{x['arm']:<28} proved {x['verified']} rejected {x['rejected']} wrong {x['wrong']} work {x['work']}")


if __name__ == '__main__':
    main()
