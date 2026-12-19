"""Run a strict, paired campaign. No generator labels or answers enter reflection."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'harness' / 'stage1'))
import solve
import entry
import portfolio as P
import reflection as R
from boundary.client import Boundary
from run_generation import G, frozen_ok, BUDGET, TRAIN_BATCHES, PER_FAMILY


def write(path, data):
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps(data, sort_keys=True, separators=(',', ':')) + '\n')
    tmp.replace(path)


def fingerprint():
    paths = [ROOT / 'solve.py', ROOT / 'tasks/generator.py', Path(__file__).resolve(),
             ROOT / 'harness/stage1/run_generation.py', P.BASE, entry.DEFAULT_BOOK]
    paths += [p for d in ('engine', 'boundary') for p in (ROOT / d).rglob('*.py') if p.stat().st_size]
    h = hashlib.sha256()
    for path in sorted(paths):
        h.update(str(path.relative_to(ROOT)).encode() + b'\0' + path.read_bytes() + b'\0')
    return h.hexdigest()


def observe(job):
    path, ref, index, packed = job
    state = P.S.State(packed)
    report = solve.run(path, BUDGET, reference=ref, state=state, arm='strict')
    if report['paid'] > BUDGET or any(t['status'] == 'error' for t in report['routes']):
        raise RuntimeError('overrun or route failure: ' + str(report))
    attempts = report['routes']
    first = next(r for r in attempts if r['name'] == 'portfolio')
    ev = first['evidence']
    obligation = ('separate explanations' if report['status'] == 'wrong' else
                  'reduce cost' if report['status'] == 'solved' else
                  'change construction' if not ev['attempts'] else ev['attempts'][-1]['obligation'])
    return dict(index=index, signature=list(ev['signature']), paid=report['paid'], status=report['status'],
                evidence=report.get('evidence_kind'), method=ev.get('method'), obligation=obligation,
                attempts=ev['attempts'], reason=report.get('reason'), log=report['boundary']['log_digest'])


def fragment(job, procedure, quote, parent):
    # Probe with an isolated, strict boundary, one submission and no fallback.
    path, ref, _ = job
    with Boundary(path, budget=BUDGET, max_submissions=1, reference=ref, experiments=False) as b:
        mission = b.statement()
        m = entry.U.Meter(BUDGET)
        a = entry.O.Arena(m)
        q = entry.B.mission_task(a, mission)
        task = entry.B.freeze_params(a, q.args[0], a.value(q.args[1]))
        r = P.execute(mission, task, parent, procedure, min(quote, BUDGET - m.paid))
        status = r['status']
        if status == 'done' and type(r['value']) in (bool, int):
            status = 'solved' if b.submit(r['value'])['status'] == 'pass' else 'wrong'
        return dict(status=status, paid=m.paid + r['work'], reason=r.get('reason'),
                    projection=r.get('trace', {}).get('projection'))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out', type=Path, required=True)
    ap.add_argument('--salt', help='replay an existing salt')
    ap.add_argument('--rounds', type=int, default=3)
    ap.add_argument('--workers', type=int, default=4)
    ap.add_argument('--start', type=Path, help='continue from a saved integrated state on new draws')
    ap.add_argument('--fixed-controller', action='store_true')
    a = ap.parse_args()
    ok, gen_hash = frozen_ok()
    if not ok or not 0 <= a.rounds <= 20:
        ap.error('generator hash or round count')
    seed = P.S.load(a.start) if a.start else P.seed()
    for key in ('agenda', 'propose_score', 'admit'):
        if key not in seed.entries:
            ap.error('expected an integrated state')
    salt = a.salt or os.urandom(8).hex()
    start = time.monotonic()
    a.out.mkdir(parents=True, exist_ok=False)
    log = dict(protocol=gen_hash, code=fingerprint(), salt=salt, budget=BUDGET, rounds=a.rounds,
               fixed_controller=a.fixed_controller, generations=[], seed=seed.digest)
    write(a.out / 'run.json', log)
    print('salt', salt, 'source', log['code'], flush=True)
    current = seed
    with ProcessPoolExecutor(a.workers) as pool, tempfile.TemporaryDirectory() as td:
        for g in range(a.rounds + 1):
            tasks = [G.generate(G.seed_for(salt, g, b), PER_FAMILY, G.TRAINING)
                     for b in range(TRAIN_BATCHES)]
            tasks.append(G.generate(G.seed_for(salt, g, 0, held_out=True), PER_FAMILY, G.HELD_OUT))
            jobs = []
            for b, batch in enumerate(tasks):
                jobs.append([])
                for i, task in enumerate(batch):
                    path = Path(td) / f'{b}-{i}.json'
                    write(path, task['mission'])
                    jobs[b].append((path, task['reference'], i))

            def run_batch(st, b):
                return list(pool.map(observe, [(*job, st.packed) for job in jobs[b]]))

            def measure(st, name):
                data = [run_batch(st, b) for b in range(len(jobs))]
                write(a.out / f'{name}.json', data)
                result = dict(state=st.digest, train=R.score(data[0] + data[1]),
                              batches=[R.score(rows) for rows in data[:2]], held=R.score(data[2]))
                print(name, result['train'], result['held'], flush=True)
                return result, data[:2]

            current.save(a.out / f'state{g}.json')
            result, train = measure(current, f'gen{g}')
            log['generations'].append(result)
            write(a.out / 'run.json', log)
            if g == a.rounds:
                # No result from any control or held batch is used for training.
                log['paired_seed'], _ = measure(seed, 'seed_final')
                full = P.seed(full=True)
                full.save(a.out / 'supplied_state.json')
                log['paired_supplied'], _ = measure(full, 'supplied_final')
                break

            def probe(record, procedure, quote):
                return fragment(jobs[0][record['index']], procedure, quote, current)

            current, decision = R.improve(current, train, probe, run_batch, not a.fixed_controller)
            write(a.out / f'edit{g}.json', decision)
            result.update(adopted=decision['adopted'], meta_changed=decision['meta_changed'],
                          training_work=decision['training_work'])
            print('agenda', current.value('agenda'), 'meta', decision['meta_changed'], flush=True)
            write(a.out / 'run.json', log)
    log['seconds'] = round(time.monotonic() - start, 2)
    write(a.out / 'run.json', log)


if __name__ == '__main__':
    main()
