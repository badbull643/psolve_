"""Run all sixteen exposed whole problems against saved and supplied policies."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
import solve
import portfolio as P
from run import BUDGET, write


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--state', type=Path, required=True)
    ap.add_argument('--out', type=Path, required=True)
    args = ap.parse_args()
    if args.out.exists():
        ap.error('choose a new output file')
    base = ROOT / 'harness' / 'step1'
    refs = json.loads((base / 'answers.json').read_text())
    reports = {}
    for name, st in [('seed', P.seed()), ('learned', P.S.load(args.state)), ('supplied', P.seed(True))]:
        observations = {}
        for label, ref in refs.items():
            result = solve.run(base / 'enc_v188' / (label + '.json'), BUDGET, ref, state=st, arm='strict')
            if result['paid'] > BUDGET or any(t['status'] == 'error' for t in result['routes']):
                raise RuntimeError(result)
            observations[label] = {k: result.get(k) for k in ('status', 'paid', 'reason', 'evidence_kind', 'solved_by')}
        reports[name] = dict(state=st.digest, observations=observations)
        print(name, sum(v['status'] == 'solved' for v in observations.values()), 'of', len(refs))
    write(args.out, reports)


if __name__ == '__main__':
    main()
