"""Paired V1 trial and independent learning tests for every adopted generator."""
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from hashlib import sha256
from pathlib import Path
import argparse
import json
import random
import secrets
import sys
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.v1 import evaluate as V
from harness.observations.trial import check, store
import adaptive
import evolution as E
import invention
import rewriter as R

MODES = (*V.MODES, 'fixed-search', 'recursive')
RESEARCH = 4*V.CAP
PER_GOAL = 3


def audit(data):
    """Re-execute p(p) from the seed. The status row must match the resulting chain."""
    forms, sources, seen = [R.SEED], [], set()
    checked = {}
    for row in data['rows']:
        if row['status'] == 'solved' and not row['rejected']:
            for op in row['operations']:
                if not op.get('reused'):
                    checked[row['task'], op['goal']] = op
        s = row['research']
        if 'source' not in s:
            continue
        code = forms[-1]
        gen = len(forms)-1
        check(s['source'] == invention.digest(code) and s['program'] == code
              and s['generation'] == gen, 'wrong active generator')
        check(s['work'] == sum(s['ledger'].values()), 'research accounting')
        check(len(set(s['tasks'])) == 2 and not seen.intersection(s['tasks']), 'reused evidence')
        seen.update(s['tasks'])
        for task, name in zip(s['tasks'], ('practice', 'validation')):
            op = checked[task, s['goal']]
            if name in s:
                edits = R.proposals(code, E.Meter(RESEARCH), s['goal'], op['profile'], s['incumbent'])
                check(list(edits) == s[name]['proposals'], 'rule proposals differ')
        if 'successors' in s:
            generated = R.successors(code, E.Meter(RESEARCH))
            check(s['successors'] == [invention.digest(t) for t in generated], 'wrong self edits')
            sources.append(gen)
        if 'adopted_program' in s:
            child = s['adopted_program']
            check('successors' in s and child['program'] == s['child'] and s['child'] in generated,
                  'not produced by active generator')
            check(child['parent'] == s['source'] and child['id'] == invention.digest(s['child'])
                  and child['generation'] == gen+1, 'lineage mismatch')
            for old, new in [('practice', 'proposed'), ('validation', 'challenge')]:
                check(s[new]['fit'] <= s[old]['fit'] and s[new]['score'] < s[old]['score']
                      and set(map(invention.canonical, s[new]['proposals']))
                      != set(map(invention.canonical, s[old]['proposals'])), 'admission failure')
            forms.append(s['child'])
    final = data['status']['inventory']['improver'] or E.initial()
    check(final['generation'] == len(forms)-1 and final['program'] == forms[-1], 'persistence mismatch')
    return dict(forms=forms, sources=sources)


def held_out(seed, exclude):
    """Only after both campaigns, get new verified operations without learning."""
    cases = []
    for name, mission, ref in V.workload(str(('transfer', seed))):
        if name in ('sums', 'counts', 'sequences', 'inverse'):
            cases.append((name, mission, ref))
    # Supply exactly one block to the CLI, then extract cold operation records.
    with tempfile.TemporaryDirectory() as tmp:
        queue = Path(tmp)/'holdout.jsonl'
        queue.write_text(''.join(json.dumps(dict(mission=m, reference=y))+'\n' for _, m, y in cases))
        raw = subprocess.check_output([sys.executable, str(ROOT/'solve.py'), 'v1', '--mode', 'frozen',
            '--db', str(Path(tmp)/'test.db'), '--queue', str(queue), '--budget', str(V.CAP*len(cases))],
            text=True)
        rows = [json.loads(line) for line in raw.splitlines()]
    result = {g: [] for g in adaptive.GOALS}
    for (_, m, y), row in zip(cases, rows, strict=True):
        if row['task'] in exclude or row['status'] != 'solved' or row['rejected']:
            continue
        check(type(row['answer']) is type(y) and row['answer'] == y, 'wrong transfer reference')
        for op in row['operations']:
            goal = op['goal']
            if goal in result and not op.get('reused') and len(result[goal]) < PER_GOAL:
                result[goal].append(dict(mission=m, task=row['task'], operation=op['id'], profile=op['profile']))
                exclude.add(row['task'])
                break
    check(all(len(rows) == PER_GOAL for rows in result.values()), 'insufficient fresh evidence')
    return result


def test_generator(form, examples):
    result = {}
    for goal, batch in examples.items():
        outcomes = []
        for sample in batch:
            meter = E.Meter(V.CAP)
            exhausted = False
            try:
                trial = E.Episode(sample, goal, None, meter).learn(form)
            except E.Exhausted:
                trial = None
                exhausted = True
            if trial:
                check(trial['search'] == meter.paid, 'cold search bill')
            outcomes.append(dict(task=sample['task'], paid=meter.paid, exhausted=exhausted, trial=trial))
        result[goal] = outcomes
    return result


def summarize(results):
    """Keep the all-attempt bill and compare fit costs only on common successes."""
    rows = {key: {r['task']: r for batch in data.values() for r in batch}
            for key, data in results.items()}
    common = set.intersection(*({t for t, r in batch.items() if r['trial']} for batch in rows.values()))
    summary = {}
    for key, batch in rows.items():
        check(len(batch) == len(adaptive.GOALS)*PER_GOAL, 'duplicate transfer task')
        summary[key] = dict(search=sum(r['paid'] for r in batch.values()),
                            completed=sum(bool(r['trial']) for r in batch.values()),
                            exhausted=sum(r['exhausted'] for r in batch.values()),
                            matched=len(common),
                            matched_search=sum(batch[t]['paid'] for t in common),
                            matched_fit=sum(batch[t]['trial']['fit'] for t in common),
                            matched_score=sum(batch[t]['trial']['score'] for t in common))
    return summary


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--verify', action='store_true')
    p.add_argument('--seed', type=int)
    args = p.parse_args()
    out = args.out
    if args.verify:
        seed = json.loads((out/'run.json').read_text())['seed']
        check(args.seed in (None, seed), 'wrong seed')
    else:
        seed = secrets.randbits(32) if args.seed is None else args.seed
        out.mkdir(parents=True, exist_ok=False)
    print('seed', seed, flush=True)
    paths = [Path(__file__), Path(V.__file__), ROOT/'v1.py', Path(V.G.__file__),
             ROOT/'harness/representations/reference.py', ROOT/'harness/representations/draw.py',
             ROOT/'harness/integrated/results/combined.json']
    store(out/'run.json', dict(seed=seed, engine=V.fingerprint(), cap=V.CAP, research=RESEARCH,
          files={str(p.resolve().relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in paths}),
          args.verify)
    cases = V.workload(seed)
    programs = {}
    with ProcessPoolExecutor(4) as pool:
        for order in ('increasing', 'shuffled'):
            if order == 'shuffled':
                random.Random('order'+str(seed)).shuffle(cases)
            jobs = [(k, cases) for k in MODES]
            data = dict(zip(MODES, pool.map(partial(V.run, research_cap=RESEARCH), jobs), strict=True))
            store(out/(order+'-rows.json'), data, args.verify)
            scores = V.grade(cases, data)
            trace = audit(data['recursive'])
            store(out/(order+'-scores.json'), dict(scores=scores, trace=trace), args.verify)
            print(order, trace, flush=True)
            for k in MODES:
                print(k, dict(scores[k]['total']), flush=True)
            for code in trace['forms']:
                programs[invention.digest(code)] = code
    examples = held_out(seed, {r['task'] for r in data['frozen']['rows']})
    results = {}
    for key, code in programs.items():
        result = test_generator(code, examples)
        store(out/(key+'.json'), result, args.verify)
        results[key] = result
    summary = summarize(results)
    store(out/'transfer.json', summary, args.verify)
    for key, stats in summary.items():
        print(key[:8], stats, flush=True)


if __name__ == '__main__':
    main()
