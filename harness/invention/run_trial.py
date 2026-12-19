"""Fixed development replay. Collect raw predictions before opening the grader."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'harness/integrated')]
import solve
from boundary.client import Boundary
import entry
import invention
import state
from run import fingerprint

BUDGET = 1_000_000
ARMS = ('baseline', 'withheld', 'enabled')
KEYS = '04 05 06 07 08 09 10 12 13 14 15 16'.split()
STATE = HERE / 'adapted.json'


def check(ok, message):
    if not ok:
        raise RuntimeError(str(message))


ORIGINAL = '7b41a1bfd9f37c44db999277229a708f2e0d74474e7fc22a59ea6055eac2e10a'
OBSERVATIONS = '4899294d14b6c4ec0e158218802f44790cc98b4a4beccf7d6c178384a21df99f'
PARTITIONS = 'e42b60d9e96a8a96618afc70ad66028459d27eaf04708b775d5f94afd44a01cc'
SCREENED = '185ed2092221f6d5bb903455c6daf049e60901e87a0830171fc8e0ef3fd7b117'
MASKS = '04e637280eabe937a2b79130f47fdc361744447c09472a72a00e93b34f3bad5a'


def validate():
    for line in (HERE/'inputs.sha256').read_text().splitlines():
        h, path = line.split()
        check(sha256((HERE/path).read_bytes()).hexdigest() == h, path)
    check(state.load(STATE).digest == '70bd24e0e31b138d2eae40ab7f253ebcfbef9919b2e5829dfa4eb780750d86c4',
          'wrong prior state')
    check(fingerprint() in (ORIGINAL, MASKS, SCREENED, PARTITIONS, OBSERVATIONS), 'runtime')


def dump(path, data):
    path.write_text(json.dumps(data, sort_keys=True, separators=(',', ':'))+'\n')


def first(row):
    return next((t.get('answer') for t in row['routes'] if t['status']=='candidate'), None)


def attempt(job):
    key, arm, path, prior, *grading = job
    options = dict(record=key, state=state.load(STATE), invent=arm!='baseline', prior=prior,
                   ablate=arm=='withheld')
    if grading:
        result = solve.run(path, BUDGET, reference=grading[0], max_submissions=1, **options)
    else:
        with Boundary(path, budget=BUDGET, experiments=False, max_submissions=0) as b:
            result = entry.solve(b, BUDGET, **options)
        check(result['boundary']['submissions']==0, 'unexpected submission')
    check(0 <= result['paid'] <= BUDGET and result['boundary']['paid']==0, 'work')
    check(not any(t['status']=='error' for t in result['routes']), result)
    return result


def summary(row, graded, ref):
    prediction = first(row)
    check(prediction == first(graded), 'first answer changed')
    correct = type(prediction) is int and prediction == ref
    check((graded['status']=='solved') == correct, 'boundary disagreement')
    check(graded['boundary']['submissions'] == int(prediction is not None), 'submission count')
    inv = next((r for r in row['routes'] if r['name']=='invention'), {})
    ops = inv.get('evidence', {}).get('operations', [])
    return dict(prediction=prediction, reference=ref, status='correct' if correct else
                'abstain' if prediction is None else 'wrong', raw_paid=row['paid'],
                work=graded['paid'], operation=[e['id'] for e in ops if e['accepted']],
                tested=sum(e['tested'] for e in ops), reused=any(e.get('reused') for e in ops),
                submissions=graded['boundary']['submissions'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', required=True, type=Path)
    out = parser.parse_args().out
    validate()
    out.mkdir(parents=True, exist_ok=False)
    jobs = [(k, arm, HERE/'missions'/(k+'.json'), ()) for arm in ARMS for k in KEYS]
    with ProcessPoolExecutor(3) as pool:
        raw = list(pool.map(attempt, jobs))
        dump(out/'predictions.json', raw)
        learned = {k: invention.prior_from(row) for (k, arm, *_), row in zip(jobs, raw) if arm=='enabled'}
        extra = []
        for key, term in [('quadratic','(2*x+5)*(3*x-1)'), ('cubic','x*x*x+x')]:
            path = out/(key+'.json')
            dump(path, dict(schema='psolver-v185', kind='evaluate', parameters={},
                            term=f'total(x,integers(-77,21037),{term})'))
            for context in ((), learned['12']):
                extra.append((key,'enabled',path,context))
        extra.append(('14','enabled',HERE/'missions/14.json',learned['09']))
        transfers = list(pool.map(attempt, extra))
        dump(out/'transfer.json', transfers)
        # The references are imported only after committing all predictions to disk.
        from references import answers
        refs = answers()
        refs['quadratic'] = sum((2*x+5)*(3*x-1) for x in range(-77,21038))
        refs['cubic'] = sum(x*x*x+x for x in range(-77,21038))
        graded = list(pool.map(attempt, [(*job, refs[job[0]]) for job in jobs+extra]))
        dump(out/'replay.json', graded)
    results = {arm:{} for arm in ARMS}
    results['transfer'] = {}
    for j, ((k, arm, _, prior), row, checked) in enumerate(zip(jobs+extra,raw+transfers,graded)):
        dest = arm if j < len(jobs) else 'transfer'
        label = k if dest != 'transfer' else k+('_warm' if prior else '_cold')
        results[dest][label] = summary(row, checked, refs[k])
    for name, group in results.items():
        print(name, dict(Counter(r['status'] for r in group.values())))
    dump(out/'scores.json', results)
    dump(out/'receipts.json', dict(runtime=fingerprint(), files={
        p.name: sha256(p.read_bytes()).hexdigest() for p in sorted(out.glob('*.json'))}))


if __name__ == '__main__':
    main()
