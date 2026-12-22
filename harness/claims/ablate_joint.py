"""Exploratory follow-up to PROTOCOL7: remove several supplied pieces together, on the same claims.

Not frozen. Written after reading seventh.json, so its results are labelled exploratory in RESULTS7.md.

    python3 harness/claims/ablate_joint.py --base harness/claims/results/seventh.json \
        --out harness/claims/results/seventh_joint.json
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import ablate                                           # noqa: E402
from compare import summary                             # noqa: E402
import claim_deep                                       # noqa: E402
import claims                                           # noqa: E402
import supplied                                         # noqa: E402

# Every piece whose removal alone lost no claim in the seventh comparison.
UNUSED = ('lookahead', 'shift', 'bisect', 'peel', 'order', 'parity', 'third', 'fixed moduli', 'primitive cut',
          'primitive stride', 'squares', 'even squares', 'exchange')
GROUPS = {'no unused pieces': UNUSED, 'no cut or stride primitives': ('primitive cut', 'primitive stride'),
          'no greedy cutting moves': ('shift', 'bisect', 'peel'),
          'no sum-of-squares arguments': ('squares', 'even squares')}


def run(args):
    group, mode, sets = args
    claims.OFF.clear()
    for name in GROUPS[group]:
        claims.OFF.update(supplied.switches(name))
    try:
        learn = type(mode) is int
        library = claim_deep.Library() if learn else None
        deep = claim_deep.settings(library, early=learn, keep=learn)
        if learn:
            [ablate.solve(t, ablate.PRACTICE, deep) for t in sets['practice'][mode]]
        rows = [ablate.solve(t, ablate.LARGE if mode == 'large' else ablate.TEST, deep) for t in sets['test']]
    finally:
        claims.OFF.clear()
    return dict(group=group, mode=mode, **summary(rows), rows=rows)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--base', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    a = p.parse_args()
    base = json.loads(a.base.read_text())
    jobs = [(g, mode, base['sets']) for g in GROUPS for mode in ('cold', 'large', 0)]
    with ProcessPoolExecutor(2) as pool:
        arms = list(pool.map(run, jobs))
    full = {(x['item'], x['mode']): ablate.verified(x) for x in base['arms'] if x['item'] is None}
    report = []
    for x in arms:
        mode = x['mode']
        ref = full[None, mode]
        got = ablate.verified(x)
        report.append(dict(group=x['group'], mode=mode, verified=x['verified'], lost=len(ref-got),
                           gained=len(got-ref), wrong=x['wrong']+x['rejected'], work=x['work']))
        print(f"{x['group']:30}{str(mode):>7}{x['verified']:>6}  lost {len(ref-got):>3}  gained {len(got-ref):>3}"
              f"  wrong {x['wrong']+x['rejected']}  work {x['work']:,}")
    with a.out.open('x') as f:
        json.dump(dict(base=str(a.base), groups=GROUPS, arms=arms, report=report), f, indent=1)
