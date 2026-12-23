"""The step prover on the ten mixed-quantifier families (families.py), on a fresh seed. See PROTOCOL.md.

    python3 harness/bench/mixed.py --seed SEED --out harness/bench/mixed.json
"""
import argparse
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT/'engine'))
sys.path.insert(0, str(ROOT))
import families                                         # noqa: E402
import generalize                                       # noqa: E402
import prover                                           # noqa: E402
from boundary import steps as K                         # noqa: E402

PER_FAMILY = 3


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seed', type=int, required=True)
    ap.add_argument('--out')
    a = ap.parse_args()
    rows = []
    for t in families.draw(a.seed, PER_FAMILY):
        t0 = time.time()
        proof, value, log = prover.prove_claim(t['term'], work=generalize.WORK)
        row = dict(t, seconds=round(time.time()-t0, 2))
        if proof is None:
            rows.append(dict(row, status='open'))
            continue
        r = K.check(dict(term=t['term'], parameters={}), proof)
        rows.append(dict(row, status='verified' if r['ok'] and r['value'] == t['expected'] else
                         'wrong' if r['ok'] else 'rejected', steps=len(proof['steps'])))
    out = dict(seed=a.seed, freeze=generalize.fingerprint(), rows=rows)
    if a.out:
        Path(a.out).write_text(json.dumps(out, indent=1))
    for f in families.FAMILIES:
        got = [r['status'] for r in rows if r['family'] == f]
        print(f'{f:14}', got)
    print('verified', sum(r['status'] == 'verified' for r in rows), 'of', len(rows),
          'wrong', sum(r['status'] == 'wrong' for r in rows), 'rejected', sum(r['status'] == 'rejected' for r in rows))


if __name__ == '__main__':
    main()
