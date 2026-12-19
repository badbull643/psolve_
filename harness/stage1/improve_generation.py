"""One round of self-modification: the engine proposes edits to its state, replays its own records of the
previous generation's training problems under each, and adopts an edit only by its adoption rule.

    python3 harness/stage1/improve_generation.py --run harness/stage1/runs/gen{G}_..json --out-state engine/state/S.json
                                                 [--log harness/stage1/improve/....json]

- The run must have been made with the parent state (its digest is checked) and must include the strict arm.
- Only that run's training batches are replayed (regenerated exactly from its recorded salt). The held-out
  batch is never touched.
- The parent's score is taken from the run itself; each proposal is replayed in the strict arm with the same
  budget per problem. The engine sees only the checker's pass/fail, never reference answers.
- Progress is saved after every proposal; rerunning the same command resumes.
"""
import argparse
import json
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'tasks'))
import solve                                  # noqa: E402  (puts engine/ on the path)
import generator as G                         # noqa: E402
import improve                                # noqa: E402
import state as STATE                         # noqa: E402
from run_generation import BUDGET, TRAIN_BATCHES, PER_FAMILY, frozen_ok  # noqa: E402


def score(rows):
    return dict(solved=sum(r['status'] == 'solved' for r in rows), wrong=sum(r['status'] == 'wrong' for r in rows),
                paid=sum(r['paid'] for r in rows), tasks=len(rows))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--run', type=Path, required=True)
    ap.add_argument('--state', type=Path, help='the parent state (default: engine/state/seed.json)')
    ap.add_argument('--out-state', type=Path, required=True)
    ap.add_argument('--log', type=Path)
    a = ap.parse_args()
    if not frozen_ok()[0]:
        sys.exit('tasks/generator.py does not match tasks/FROZEN.sha256: refusing to run')
    run = json.loads(a.run.read_text())
    parent = STATE.load(a.state) if a.state else STATE.load()
    if run['state']['digest'] != parent.digest:
        sys.exit('the run was not made with this parent state')
    g = run['generation']
    log_path = a.log or ROOT / 'harness' / 'stage1' / 'improve' / f'from_{a.run.stem}.json'
    log_path.parent.mkdir(exist_ok=True)
    log = json.loads(log_path.read_text()) if log_path.exists() else None

    tasks = [t for b in range(TRAIN_BATCHES) for t in G.generate(G.seed_for(run['salt'], g, b), PER_FAMILY, G.TRAINING)]
    parent_rows = [r for r in run['rows'] if r['arm'] == 'strict' and r['split'] == 'train']
    proposals, pool = improve.propose(parent, g)
    if log is None:
        log = dict(run=str(a.run.resolve().relative_to(ROOT)), salt=run['salt'], generation=g, parent=parent.summary(),
                   parent_score=score(parent_rows), neighbourhood=pool, proposals=[], training_work=0,
                   started=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()))
    done = {p['edit'] for p in log['proposals']}
    with tempfile.TemporaryDirectory() as td:
        for desc, replace in proposals:
            if desc in done:
                continue
            child = parent.derive(f'{parent.name}+1', 'engine: ' + desc, replace)
            rows, t0 = [], time.perf_counter()
            for i, task in enumerate(tasks):
                path = Path(td) / f'{i}.json'
                path.write_text(json.dumps(task['mission']))
                r = solve.run(path, BUDGET, reference=task['reference'], record=task['id'], arm='strict', state=child)
                rows.append(dict(id=task['id'], family=task['family'], status=r['status'], paid=r['paid']))
            sc = score(rows)
            log['proposals'].append(dict(edit=desc, state=child.digest, score=sc, seconds=round(time.perf_counter() - t0, 1),
                                         solved=[r['id'] for r in rows if r['status'] == 'solved']))
            log['training_work'] += sc['paid']
            log_path.write_text(json.dumps(log, indent=1) + '\n')
            print(f"{desc:52} solved {sc['solved']:>2}  wrong {sc['wrong']}  paid {sc['paid']:>9}", flush=True)

    best = min(log['proposals'], key=lambda p: improve.key(p['score']))
    adopted = improve.adopt(log['parent_score'], best['score'])
    if adopted:
        desc, replace = next((d, r) for d, r in proposals if d == best['edit'])
        child = parent.derive(f"gen{g + 1}", 'engine: ' + desc, replace)
    else:
        child = parent
    child.save(a.out_state)
    log.update(decision=dict(adopted=adopted, edit=best['edit'] if adopted else None, best=best,
                             state=child.summary(), out_state=str(a.out_state)))
    log_path.write_text(json.dumps(log, indent=1) + '\n')
    print('parent', log['parent_score'])
    print('best  ', best['edit'], best['score'])
    print('adopted' if adopted else 'kept the parent state', '->', a.out_state, child.digest[:12])


if __name__ == '__main__':
    main()
