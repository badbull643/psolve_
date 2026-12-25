"""Between generations: the engine learns statement shapes from its own records of training problems.

    python3 harness/stage1/learn_shapes.py --run harness/stage1/runs/gen{G}_..json [--seconds 120]
                                           [--out engine/genesis/shapes.json] [--log harness/stage1/improve/....json]

- Only that run's training batches are used, regenerated exactly from its recorded salt. The held-out batch is never
  touched.
- For every count or total among them, genesis/route.py's search looks for statements about the problem's own
  definition (expensive; outside any problem's budget, as the protocol allows between generations) and stores them
  as shapes.
- Adoption: every training problem is replayed in the strict arm with the parent's book and with the candidate
  book, at the same budget. The engine sees only pass, fail or unsolved. The candidate is adopted only if it
  solves more and gets none wrong that the parent did not.
"""
import argparse
import json
import os
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT/'tasks'))
sys.path.insert(0, str(ROOT/'engine'))
import generator as G                        # noqa: E402
import run_generation as RG                  # noqa: E402
from genesis import route as R               # noqa: E402


def training(run):
    return [(b, task) for b in range(RG.TRAIN_BATCHES)
            for task in G.generate(G.seed_for(run['salt'], run['generation'], b), RG.PER_FAMILY, G.TRAINING)]


def replay(tasks, book_path):
    """In the same mode as run_generation.py: the strict arm with the engine state passed explicitly."""
    import solve
    import state as STATE
    engine_state = STATE.load()
    os.environ['PSOLVER_SHAPES'] = str(book_path)
    R.BOOK = Path(book_path)
    out = []
    with tempfile.TemporaryDirectory() as td:
        for b, task in tasks:
            path = Path(td)/f"{task['id']}.json"
            path.write_text(json.dumps(task['mission']))
            r = solve.run(path, RG.BUDGET, reference=task['reference'], record=task['id'], arm='strict',
                          state=engine_state)
            out.append(dict(id=f'{b}/{task["id"]}', status=r['status'], solved_by=r.get('solved_by'),
                            evidence=r.get('evidence_kind')))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--run', required=True)
    ap.add_argument('--seconds', type=int, default=120)
    ap.add_argument('--out', default=str(R.BOOK))
    ap.add_argument('--log')
    a = ap.parse_args()
    run = json.loads(Path(a.run).read_text())
    tasks = training(run)
    texts = sorted({t['mission']['term'] for _, t in tasks if t['mission']['term'].startswith(('count(', 'total('))})
    t0 = time.time()
    parent = R.load_book(a.out)
    shapes = list(parent)
    known = {json.dumps(s['shape']) for s in shapes}
    for s in R.learn(texts, seconds=a.seconds, log=print):
        if json.dumps(s['shape']) not in known:
            shapes.append(s)
            known.add(json.dumps(s['shape']))
    learn_seconds = round(time.time()-t0, 1)
    with tempfile.TemporaryDirectory() as td:
        pb, cb = Path(td)/'parent.json', Path(td)/'child.json'
        R.save_book(parent, pb)
        R.save_book(shapes, cb)
        before = replay(tasks, pb)
        after = replay(tasks, cb)
    solved = lambda rows: sum(r['status'] == 'solved' for r in rows)     # noqa: E731
    new_wrong = [r2['id'] for r1, r2 in zip(before, after) if r2['status'] == 'wrong' and r1['status'] != 'wrong']
    adopt = solved(after) > solved(before) and not new_wrong
    if adopt:
        R.save_book(shapes, a.out)
    log = dict(run=a.run, salt=run['salt'], generation=run['generation'], texts=texts, learn_seconds=learn_seconds,
               parent_shapes=len(parent), candidate_shapes=len(shapes),
               shapes=[dict(shape=R.D.show(s['shape']), origin=s['origin']) for s in shapes],
               solved_before=solved(before), solved_after=solved(after), new_wrong=new_wrong, adopted=adopt,
               before=before, after=after)
    out = Path(a.log) if a.log else ROOT/'harness'/'stage1'/'improve'/f"shapes_gen{run['generation']}_{run['salt']}.json"
    out.write_text(json.dumps(log, indent=1))
    print(f'training problems solved: {solved(before)} -> {solved(after)}; new wrong: {len(new_wrong)}; '
          f'adopted: {adopt}; {len(shapes)} shapes; log {out}')


if __name__ == '__main__':
    main()
