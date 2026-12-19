"""One round of self-modification: the engine proposes edits to its state, replays its own records of the
previous generation's training problems under each, and adopts an edit only by its adoption rule.

    python3 harness/stage1/improve_generation.py --run harness/stage1/runs/gen{G}_..json --out-state engine/state/S.json
                                                 [--log harness/stage1/improve/....json]

- The run must have been made with the parent state (its digest is checked) and must include the strict arm.
- Only that run's training batches are replayed (regenerated exactly from its recorded salt). The held-out
  batch is never touched.
- The parent is replayed first (it must reproduce the run exactly) to collect its own small-case sequences.
- A knowledge proposal is scored out of sample: knowledge learned from one training batch is replayed on the
  other, both ways. Single edits are replayed on all training problems. Each proposal is compared with the
  parent on the same problems, in the strict arm with the same budget. The engine sees only pass/fail.
- If knowledge is adopted, the child's knowledge is learned from both training batches.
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
import knowledge as K                         # noqa: E402
import state as STATE                         # noqa: E402
from run_generation import BUDGET, TRAIN_BATCHES, PER_FAMILY, frozen_ok  # noqa: E402


def score(rows):
    return dict(solved=sum(r['status'] == 'solved' for r in rows), wrong=sum(r['status'] == 'wrong' for r in rows),
                paid=sum(r['paid'] for r in rows), tasks=len(rows))


def replay(tasks, st, td, keep=False):
    rows = []
    for i, (b, task) in enumerate(tasks):
        path = Path(td) / f'{i}.json'
        path.write_text(json.dumps(task['mission']))
        r = solve.run(path, BUDGET, reference=task['reference'], record=task['id'], arm='strict', state=st)
        row = dict(batch=b, id=task['id'], family=task['family'], status=r['status'], paid=r['paid'])
        if keep:
            row['sequences'] = sequences(r)
        rows.append(row)
    return rows


def sequences(report):
    """The small-case sequences the engine collected on a problem (its own experience, no answers)."""
    out = []
    for route in report.get('routes', []):
        ev = route.get('evidence') or {}
        for att in ev.get('attempts', []) + ([ev] if 'sequence' in ev else []):
            if len(att.get('sequence') or []) >= 6:
                out.append(att['sequence'])
    return out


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

    tasks = [(b, t) for b in range(TRAIN_BATCHES)
             for t in G.generate(G.seed_for(run['salt'], g, b), PER_FAMILY, G.TRAINING)]
    run_rows = {(r['batch'], r['id']): r for r in run['rows'] if r['arm'] == 'strict' and r['split'] == 'train'}
    # edits already tried in earlier rounds of this series (same label), from the engine's own logs
    tried = set()
    for old in sorted((ROOT / 'harness' / 'stage1' / 'improve').glob(f"from_gen*_{run.get('label', '')}_*.json")):
        if old.resolve() != log_path.resolve():
            tried |= {p['edit'] for p in json.loads(old.read_text()).get('proposals', [])}
    proposals, pool = improve.propose(parent, g, tried=tried)
    save = lambda: log_path.write_text(json.dumps(log, indent=1) + '\n')
    with tempfile.TemporaryDirectory() as td:
        if log is None:
            # 1. replay the parent to collect its own small-case sequences; it must reproduce the run exactly
            rows = replay(tasks, parent, td, keep=True)
            for r in rows:
                old = run_rows[(r['batch'], r['id'])]
                if (old['status'], old['paid']) != (r['status'], r['paid']):
                    sys.exit(f"replay differs from the run on {r['id']}: not deterministic")
            log = dict(run=str(a.run.resolve().relative_to(ROOT)), salt=run['salt'], generation=g,
                       parent=parent.summary(), parent_score=score(rows), neighbourhood=pool,
                       parent_rows=[{k: v for k, v in r.items() if k != 'sequences'} for r in rows],
                       sequences={str(b): [s for r in rows if r['batch'] == b for s in r['sequences']]
                                  for b in range(TRAIN_BATCHES)},
                       proposals=[], training_work=score(rows)['paid'],
                       started=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()))
            save()
        done = {p['edit'] for p in log['proposals']}
        parent_by_batch = lambda b: score([r for r in log['parent_rows'] if r['batch'] == b])

        # 2. knowledge, scored out of sample: learn from one training batch, replay the other
        if 'knowledge' not in done:
            rows, work = [], 0
            for learn_b in range(TRAIN_BATCHES):
                test_b = (learn_b + 1) % TRAIN_BATCHES
                k, w = K.build(parent.knowledge(), log['sequences'][str(learn_b)])
                work += w
                trial = parent.derive(f'{parent.name}+k', f'engine: knowledge from batch {learn_b}', {}, knowledge=k)
                rows += replay([t for t in tasks if t[0] == test_b], trial, td)
            sc = score(rows)
            ps = score(log['parent_rows'])
            log['proposals'].append(dict(edit='knowledge', kind='knowledge', score=sc, parent_score=ps,
                                         learning_work=work, solved=[r['id'] for r in rows if r['status'] == 'solved']))
            log['training_work'] += sc['paid'] + work
            save()
            print(f"{'knowledge (learned on one batch, scored on the other)':52} solved {sc['solved']:>2}  "
                  f"wrong {sc['wrong']}  paid {sc['paid']:>9}  (+{work} learning)", flush=True)

        # 3. single edits, scored on all training problems
        for desc, replace in proposals:
            if desc in done:
                continue
            child = parent.derive(f'{parent.name}+1', 'engine: ' + desc, replace)
            t0 = time.perf_counter()
            rows = replay(tasks, child, td)
            sc = score(rows)
            log['proposals'].append(dict(edit=desc, kind='edit', state=child.digest, score=sc,
                                         parent_score=log['parent_score'], seconds=round(time.perf_counter() - t0, 1),
                                         solved=[r['id'] for r in rows if r['status'] == 'solved']))
            log['training_work'] += sc['paid']
            save()
            print(f"{desc:52} solved {sc['solved']:>2}  wrong {sc['wrong']}  paid {sc['paid']:>9}", flush=True)

    # 4. adopt the proposal with the largest gain over its own parent score, if the adoption rule allows it
    ok = [p for p in log['proposals'] if improve.adopt(p['parent_score'], p['score'])]
    best = max(log['proposals'], key=lambda p: improve.gain(p['parent_score'], p['score']))
    chosen = max(ok, key=lambda p: improve.gain(p['parent_score'], p['score'])) if ok else None
    if chosen is None:
        child = parent
    elif chosen['kind'] == 'knowledge':
        k, w = K.build(parent.knowledge(), [s for b in log['sequences'].values() for s in b])
        log['training_work'] += w
        child = parent.derive(f'gen{g + 1}', 'engine: knowledge from both training batches', {}, knowledge=k)
    else:
        desc, replace = next((d, r) for d, r in proposals if d == chosen['edit'])
        child = parent.derive(f'gen{g + 1}', 'engine: ' + desc, replace)
    child.save(a.out_state)
    log.update(decision=dict(adopted=chosen is not None, edit=chosen['edit'] if chosen else None,
                             best=best, state=child.summary(), out_state=str(a.out_state)))
    log_path.write_text(json.dumps(log, indent=1) + '\n')
    print('parent', log['parent_score'])
    print('best  ', best['edit'], best['score'], 'vs its parent score', best['parent_score'])
    print(('adopted ' + chosen['edit']) if chosen else 'kept the parent state', '->', a.out_state, child.digest[:12])


if __name__ == '__main__':
    main()
