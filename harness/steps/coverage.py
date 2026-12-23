"""How much of what the engine already proves can be checked step by step? See docs/STEPS.md.

For each family of the claims comparisons, draw claims, let the default engine find a box cover, convert it to a
steps/v1 proof (harness/steps/chains.py) and check that proof with boundary/steps.py alone.

    python3 harness/steps/coverage.py --seed 6 --per-family 3 --out harness/steps/results.json
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'harness'/'claims'))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import ablate                                           # noqa: E402
import compare as first                                 # noqa: E402
import compare8                                         # noqa: E402
from compare import mission                             # noqa: E402
import chains                                           # noqa: E402
import claim_deep                                       # noqa: E402
import claims                                           # noqa: E402
from boundary import steps as S                         # noqa: E402
from inquiry.spaces import statement                    # noqa: E402
from psolve.base_objects import Arena                   # noqa: E402
from psolve.universal_discovery import Meter            # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seed', type=int, default=6)
    ap.add_argument('--per-family', type=int, default=3)
    ap.add_argument('--cap', type=int, default=200_000)
    ap.add_argument('--out')
    ap.add_argument('--writer', choices=('harness', 'engine'), default='harness',
                    help='harness: convert the cover with the boundary\'s semantics; engine: engine/stepwrite.py')
    a = ap.parse_args()
    import stepwrite
    rng = random.Random(a.seed)
    rows = []
    for fam in ablate.FAMILIES+compare8.NEW:
        for _ in range(a.per_family):
            term, expected = first.FAMILIES[fam](rng)
            row = dict(family=fam, term=term, expected=expected)
            m = Meter(a.cap)
            try:
                value, tree = claims.search(statement(Arena(m), mission(term)), m, {}, claims.default,
                                            deep=claim_deep.settings(None))
            except Exception:
                rows.append(dict(row, outcome='engine did not prove'))
                continue
            t0 = time.time()
            if a.writer == 'engine':
                proof, why = stepwrite.write(term, {}, tree, value)
            else:
                proof, why = chains.convert(mission(term), dict(kind=claims.KIND, tree=tree))
            if proof is None:
                rows.append(dict(row, outcome='not converted', reason=why))
                continue
            r = S.check(mission(term), proof)
            ok = r['ok'] and r['value'] == expected
            rows.append(dict(row, outcome='checked step by step' if ok else 'converted but failed',
                             steps=len(proof['steps']), seconds=round(time.time()-t0, 2),
                             report=None if ok else r))
    summary = Counter(r['outcome'] for r in rows)
    reasons = Counter(r.get('reason') for r in rows if r['outcome'] == 'not converted')
    out = dict(seed=a.seed, per_family=a.per_family, cap=a.cap, writer=a.writer, summary=dict(summary), reasons=dict(reasons), rows=rows)
    print(json.dumps(dict(summary=out['summary'], reasons=out['reasons']), indent=1))
    sizes = [r['steps'] for r in rows if r.get('steps')]
    if sizes:
        print('steps per proof: median', sorted(sizes)[len(sizes)//2], 'max', max(sizes))
    if a.out:
        Path(a.out).write_text(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
