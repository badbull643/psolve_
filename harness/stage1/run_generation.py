"""Measure one stage 1 generation under tasks/PROTOCOL.md.

    python3 harness/stage1/run_generation.py --generation G [--label NAME] [--salt SALT] [--book BOOK.json]

A generation counts toward stage 1 only if the engine changed itself since the last one. After a human design
change, measure again with --generation 0 and a new --label: that is a new baseline, not progress.

Checks the generator freeze, picks a salt at run time unless one is given (to reproduce a run), generates the
batches inside this run, solves every task through the single entry point with its hidden reference, and writes
harness/stage1/runs/gen{G}_{salt}.json. The engine state is the same for every task in the run.
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'tasks'))
import solve                       # noqa: E402
import generator as G              # noqa: E402

BUDGET = 1_000_000
TRAIN_BATCHES = 2
PER_FAMILY = 5


def frozen_ok():
    want = (ROOT / 'tasks' / 'FROZEN.sha256').read_text().split()[0]
    have = hashlib.sha256((ROOT / 'tasks' / 'generator.py').read_bytes()).hexdigest()
    return want == have, have


def git(*args):
    try:
        return subprocess.run(['git', *args], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    except OSError:
        return ''


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--generation', type=int, required=True)
    ap.add_argument('--salt', help='reuse a recorded salt to reproduce a run')
    ap.add_argument('--arms', nargs='+', default=['strict', 'experiments'], choices=['strict', 'experiments'],
                    help='both arms run on the same tasks (paired); strict is the stage 1 headline')
    ap.add_argument('--label', default='', help='names the engine version, e.g. seed-small-cases')
    ap.add_argument('--state', type=Path, help='engine state for this generation (default engine/state/seed.json)')
    ap.add_argument('--book', type=Path, help='learned book for this generation (default: engine/learned_book.json)')
    a = ap.parse_args()
    ok, gen_hash = frozen_ok()
    if not ok:
        sys.exit('tasks/generator.py does not match tasks/FROZEN.sha256: refusing to run')
    salt = a.salt or os.urandom(8).hex()
    book_text = a.book.read_text() if a.book else None
    sys.path.insert(0, str(ROOT / 'engine'))
    import state as STATE
    engine_state = STATE.load(a.state) if a.state else STATE.load()
    batches = [('train', b, G.generate(G.seed_for(salt, a.generation, b), PER_FAMILY, G.TRAINING))
               for b in range(TRAIN_BATCHES)]
    batches.append(('held', 0, G.generate(G.seed_for(salt, a.generation, 0, held_out=True), PER_FAMILY, G.HELD_OUT)))
    rows = []
    start = time.time()
    with tempfile.TemporaryDirectory() as td:
        for arm in a.arms:
            for split, b, tasks in batches:
                for task in tasks:
                    path = Path(td) / f"{split}{b}-{task['id']}.json"
                    path.write_text(json.dumps(task['mission']))
                    book = None
                    if book_text is not None:
                        from psolve import hypersection_discovery as H
                        book = H.import_book(json.loads(book_text))          # fresh copy: no learning within a run
                    t = time.perf_counter()
                    r = solve.run(path, BUDGET, reference=task['reference'], book=book, record=task['id'], arm=arm,
                                  state=engine_state)
                    rows.append(dict(arm=arm, split=split, batch=b, id=task['id'], family=task['family'], kinds=task['kinds'],
                                     root=r.get('root'), status=r['status'], paid=r['paid'], reason=r.get('reason'),
                                     solved_by=r.get('solved_by'), evidence_kind=r.get('evidence_kind'),
                                     seconds=round(time.perf_counter() - t, 2)))
                    print(f"{arm:11} {split}{b} {task['id']:16} {r['status']:9} {r['paid']:>8}", flush=True)
    summary = {}
    for row in rows:
        key = f"{row['arm']}/{row['split']}{row['batch']}/{row['family']}"
        s = summary.setdefault(key, dict(tasks=0, solved=0, wrong=0))
        s['tasks'] += 1
        s['solved'] += row['status'] == 'solved'
        s['wrong'] += row['status'] == 'wrong'
    out = dict(generation=a.generation, label=a.label, arms=a.arms, state=engine_state.summary(), salt=salt, protocol=gen_hash, engine_commit=git('rev-parse', 'HEAD'),
               engine_dirty=bool(git('status', '--porcelain', '--', 'engine', 'solve.py', 'boundary')),
               budget=BUDGET, book=str(a.book) if a.book else 'engine/learned_book.json',
               started=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(start)), summary=summary, rows=rows)
    (ROOT / 'harness' / 'stage1' / 'runs').mkdir(exist_ok=True)
    dest = ROOT / 'harness' / 'stage1' / 'runs' / f"gen{a.generation}{'_' + a.label if a.label else ''}_{salt}.json"
    dest.write_text(json.dumps(out, indent=1) + '\n')
    for k, s in sorted(summary.items()):
        print(f"{k:40} solved {s['solved']}/{s['tasks']}  wrong {s['wrong']}")
    print('written', dest.relative_to(ROOT))


if __name__ == '__main__':
    main()
