"""Run problems through the single entry point (../../solve.py) and summarise.

    python3 harness/entry/run_entry.py [--budget N] [--out FILE] [--no-hub] [--max-submissions K]

Runs the three existential sanity problems in this folder (references by evaluation) and the 16 step 1 problems
(hidden references from harness/step1/answers.json). Each problem starts from the same learned book.
"""
import argparse
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
import solve  # noqa: E402

HERE = Path(__file__).resolve().parent
STEP1 = ROOT / 'harness' / 'step1'


def problems():
    for p in sorted(HERE.glob('E*.json')):
        yield p.stem, p, None
    answers = json.loads((STEP1 / 'answers.json').read_text())
    for pid, ans in answers.items():
        yield pid, STEP1 / 'enc_v188' / f'{pid}.json', ans


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--budget', type=int, default=1_000_000)
    ap.add_argument('--out', type=Path)
    ap.add_argument('--no-hub', action='store_true', help='replay the previous combined policy')
    ap.add_argument('--max-submissions', type=int, default=3)
    a = ap.parse_args()
    mode = 'combined' if a.no_hub else 'hub'
    if a.out is None:
        a.out = ROOT / 'scratch' / ('entry_' + mode + '.json')
    rows = []
    for pid, path, ref in problems():
        t = time.perf_counter()
        r = solve.run(path, a.budget, reference=ref, record=pid,
                      max_submissions=a.max_submissions, use_hub=False if a.no_hub else None)
        rows.append(dict(problem=pid, route=r.get('solved_by'), root=r.get('root'), status=r['status'], answer=r.get('answer'),
                         reason=r.get('reason'), paid=r['paid'], seconds=round(time.perf_counter() - t, 2)))
        print(f"{pid:4} {r.get('root', ''):14} {r['status']:9} paid {r['paid']:>8}  {r.get('reason', '')}", flush=True)
    a.out.parent.mkdir(parents=True, exist_ok=True)
    a.out.write_text(json.dumps(dict(mode=mode, budget=a.budget, max_submissions=a.max_submissions, rows=rows), indent=1) + '\n')
    counts = {}
    for row in rows:
        counts[row['status']] = counts.get(row['status'], 0) + 1
    print(counts)


if __name__ == '__main__':
    main()
