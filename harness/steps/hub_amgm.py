"""AM-GM learning in the hub, through step proofs: streams of 12 claims with learning on and off.

With learning on, the hub starts with an empty AM-GM state (claim_amgm.initial). Each job may ask the boundary to
explain cells its own arguments cannot settle, learns patterns from the allocations, writes them into step proofs,
and tries a direct proof (stepwrite.direct) before any cover once it has patterns.

    python3 harness/steps/hub_amgm.py --seeds 4 5 6 7 --out harness/steps/hub_amgm.json
"""
import argparse
import json
from pathlib import Path
import random
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'harness'/'claims'))
import compare12                                        # noqa: E402  (registers the families)
import compare as first                                 # noqa: E402
import questions_worker as worker                       # noqa: E402
import claim_amgm                                       # noqa: E402
import claim_policy                                     # noqa: E402

FAMILIES = ['amgm', 'amgm3z', 'muirhead5', 'muir3', 'schur2', 'three']


def stream(seed, learn):
    rng = random.Random(seed)
    tasks = first.draw(rng, [f for f in compare12.FAMILIES if f in FAMILIES], 2)
    rng.shuffle(tasks)
    rows = []
    with TemporaryDirectory() as d:
        db, path = Path(d)/'s.db', Path(d)/'m.json'
        with worker.Session(db) as s:
            with s.db:
                s.db.execute('BEGIN IMMEDIATE')
                revision, state, digest = s.read()
                c = state.setdefault('claims', claim_policy.initial())
                if learn:
                    c['amgm'] = claim_amgm.initial(True)
                s.save_live(revision, state, digest)
        for t in tasks:
            path.write_text(json.dumps(first.mission(t['term'])))
            with worker.Session(db) as s:
                r = s.process(path, 1_000_000, mode='hub', research=4_000_000, details=True)
            row = next((x for x in r['report']['routes'] if x['name'] == 'claims'), {})
            ev = row.get('evidence', {})
            rows.append(dict(family=t['family'], term=t['term'], status=r['status'],
                             right=r['status'] == 'solved' and r['answer'] is t['expected'],
                             basis=row.get('basis'), steps=ev.get('proof_steps'), direct=bool(ev.get('direct')),
                             asked=ev.get('amgm', {}).get('asked', 0), solve=r['solve']))
        with worker.Session(db) as s:
            a = s.read()[1]['claims'].get('amgm')
    return dict(seed=seed, learn=learn, rows=rows, patterns=a and len(a['patterns']),
                witnesses=a and len(a['witnesses']))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seeds', type=int, nargs='+', default=[4, 5, 6, 7])
    ap.add_argument('--out')
    a = ap.parse_args()
    out = []
    for seed in a.seeds:
        for learn in (False, True):
            r = stream(seed, learn)
            out.append(r)
            print(f"seed {seed} {'learn' if learn else 'off  '}: right {sum(x['right'] for x in r['rows']):2}/12, "
                  f"direct {sum(x['direct'] for x in r['rows'])}, questions {sum(x['asked'] for x in r['rows'])}, "
                  f"solve work {sum(x['solve'] for x in r['rows']):,}, patterns {r['patterns']}")
    if a.out:
        Path(a.out).write_text(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
