"""Post-campaign confirmation on five new draws, with all policies frozen."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
import os
from pathlib import Path
import tempfile

from run import BUDGET, G, P, PER_FAMILY, R, fingerprint, frozen_ok, observe, write


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--state', type=Path, required=True)
    ap.add_argument('--out', type=Path, required=True)
    ap.add_argument('--salt')
    ap.add_argument('--workers', type=int, default=4)
    a = ap.parse_args()
    if a.out.exists() or not frozen_ok()[0]:
        ap.error('output exists or generator mismatch')
    states = {'seed': P.seed(), 'learned': P.S.load(a.state), 'supplied': P.seed(True)}
    salt = a.salt or os.urandom(8).hex()
    data = dict(salt=salt, budget=BUDGET, code=fingerprint(),
                states={k: s.digest for k, s in states.items()}, draws=[])
    write(a.out, data)
    with ProcessPoolExecutor(a.workers) as pool, tempfile.TemporaryDirectory() as td:
        for g in range(5):
            jobs = []
            for b in range(3):
                held = b == 2
                seed = G.seed_for(salt, g, 0 if held else b, held_out=held)
                for t in G.generate(seed, PER_FAMILY, G.HELD_OUT if held else G.TRAINING):
                    path = Path(td) / f'{len(jobs)}.json'
                    write(path, t['mission'])
                    jobs.append((path, t['reference'], len(jobs)))
            draw = {}
            for k, state in states.items():
                rows = list(pool.map(observe, [(*j, state.packed) for j in jobs]))
                draw[k] = dict(train=R.score(rows[:40]), held=R.score(rows[40:]),
                               rows=[[r['status'], r['paid'], r['evidence']] for r in rows])
                print(g, k, draw[k]['train'], draw[k]['held'], flush=True)
            data['draws'].append(draw)
            write(a.out, data)


if __name__ == '__main__':
    main()
