"""Compare safety-only and storage-aware challenges under a frozen policy."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from pathlib import Path
import argparse
import json
import random
import secrets
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.efficiency import repair
from harness.efficiency.repair import C, Efficient, Unsupported
from harness.integrated.run import fingerprint
from harness.observations import trial as T
from harness.probing import trial as P
from tasks import generator as G

ARMS = ('direct', 'previous', 'repair')
DROPPED = 'observation dropped a required input'


def fresh(seed):
    for group, n, size, count in [('pairs', 8, 2, 24), ('larger', 10, 2, 24), ('triples', 9, 3, 16)]:
        for problem in P.starts(str((seed, group)), n, count, size):
            yield group, problem


def fit(job):
    group, problem, policy = job
    arms = {}
    for name, cls in [('previous', C.Episode), ('repair', Efficient)]:
        try:
            episode = cls(*problem)
            arms[name] = episode.apply(policy) if name == 'previous' else episode.attempt(policy)
        except C.Exhausted:
            arms[name] = dict(rule=None, work=T.CAP, probes=0, refit=False, exhausted=True)
    return group, problem, arms


def replay(records, prior):
    # Require the exact same incumbent on every exposed start before grading.
    historical = json.loads((prior/'predictions.json').read_text())
    for (g, problem, arms), (old_g, old_problem, old) in zip(records, historical, strict=True):
        T.check(g == old_g and json.loads(json.dumps(problem)) == old_problem
                and arms['previous'] == old['adopted'], 'incumbent mismatch')
    exposed = [(g, p, dict(fixed=a['previous'], adopted=a['repair'])) for g, p, a in records]
    result = P.grade(exposed, json.loads((prior/'run.json').read_text())['seed'])
    return dict(previous=result['grades']['total']['fixed'],
                repair=result['grades']['total']['adopted'], paired=result['paired'])


def fold(mission, rule):
    if rule is None:
        return T.baseline(mission, 'direct')
    r = T.interfaces.evaluate(T.task(mission, T.Meter(T.CAP)), T.CAP, 'forward', observation=rule)
    if r['status'] == 'done':
        T.check(r['trace']['observation']['id'] == rule['id'], 'fold bypass')
        return dict(status='answered', value=r['value'], work=r['work'])
    if r['status'] == 'too_costly':
        return dict(status='budget', work=r['work'])
    T.check(r['status'] == 'unsupported' and r['reason'] == DROPPED, 'unexpected refusal')
    return dict(status='refused', work=r['work'])


def quotient(mission, rule):
    meter = T.Meter(T.CAP)
    lab = T.invention.Lab(T.task(mission, T.Meter(T.CAP)), meter)
    lab.observation = rule
    try:
        answer = T.partition_search.represent(lab)
    except C.Exhausted:
        return dict(status='budget', work=meter.paid)
    except Unsupported as exc:
        if str(exc) != DROPPED:
            raise
        return dict(status='refused', work=meter.paid)
    T.audit(dict(details=lab.detail, operations=lab.events), answer)
    qs = list(lab.detail['quotients'].values())
    if rule:
        T.check(qs and all(q['observation']['id'] == rule['id'] for q in qs), 'quotient bypass')
    T.check(meter.paid == sum(meter.count.values()) <= T.CAP, 'quotient work')
    return dict(status='answered', value=answer, work=meter.paid)


def questions(seed):
    rng = random.Random('strings'+str(seed))
    for label, mission in T.targets(seed):
        if label != 'necklace':
            string, ref, _ = G.strings_task(rng)
            yield dict(fold=string, quotient=mission), dict(fold=ref, quotient=T.target_reference(label, mission))


def transfer(records, missions):
    # Cache identical invocations, charging each arm the standalone work.
    rows, cache = [], {}
    for i, (_, _, fits) in enumerate(records):
        j = i % len(missions)
        row = {}
        for kind, method in [('fold', fold), ('quotient', quotient)]:
            row[kind] = {}
            for name in ARMS:
                rule = None if name == 'direct' else fits[name]['rule']
                if name != 'direct' and rule is None:
                    row[kind][name] = dict(status='no_rule', work=0)
                    continue
                key = kind, j, rule['id'] if rule else None
                if key not in cache:
                    cache[key] = method(missions[j][kind], rule)
                row[kind][name] = cache[key]
        rows.append(row)
    return rows


def score(records, rows, refs, acquisition):
    costs = {k: Counter(acquisition=0 if k == 'direct' else acquisition) for k in ARMS}
    counts = {k: {a: Counter() for a in ARMS} for k in ('fold', 'quotient')}
    common = Counter()
    for i, ((_, _, fits), row) in enumerate(zip(records, rows, strict=True)):
        for name, fit_row in fits.items():
            costs[name]['fit'] += fit_row['work']
        for kind, arms in row.items():
            ref = refs[i % len(refs)][kind]
            for name, r in arms.items():
                status = r['status']
                if status == 'answered':
                    status = 'correct' if type(r['value']) is int and r['value'] == ref else 'wrong'
                counts[kind][name][status] += 1
                counts[kind][name]['work'] += r['work']
                costs[name]['solve'] += r['work']
            if all(r['status'] == 'answered' and type(r['value']) is int and r['value'] == ref
                   for r in arms.values()):
                common['answers'] += 1
                for name, r in arms.items():
                    common[name] += r['work']
    for c in costs.values():
        c['total'] = sum(c.values())
    return dict(costs=costs, counts=counts, common_solver_work=common)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prior', required=True, type=Path)
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--seed', type=int)
    parser.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    out, prior = args.out, args.prior
    if args.verify:
        seed = json.loads((out/'run.json').read_text())['seed']
        T.check(args.seed in (None, seed), 'wrong seed')
    else:
        seed = secrets.randbits(32) if args.seed is None else args.seed
        out.mkdir(parents=True, exist_ok=False)

    def save(name, data):
        T.store(out/(name+'.json'), data, args.verify)

    old = json.loads((prior/'run.json').read_text())
    T.check(old['runtime'] == fingerprint(), 'runtime changed')
    policy = C.load(prior/'policy.json')
    training = json.loads((prior/'training.json').read_text())
    T.check(policy == training['trials'][training['adopted']]['policy'], 'policy mismatch')
    T.check(training['cost'] == sum(training['ledger'].values()), 'training charge')
    files = [Path(__file__), Path(repair.__file__), Path(P.__file__), Path(C.__file__),
             Path(T.__file__), ROOT/'harness/framework/projection.py',
             ROOT/'harness/observations/refine.py', ROOT/'harness/representations/audit.py',
             ROOT/'harness/representations/draw.py']
    save('run', dict(seed=seed, prior=old, policy=policy, cap=T.CAP,
                     sources={str(f.resolve().relative_to(ROOT)): sha256(f.read_bytes()).hexdigest() for f in files}))
    print('seed', seed, flush=True)
    with ProcessPoolExecutor(4) as pool:
        def run(batch):
            return list(pool.map(fit, [(g, p, policy) for g, p in batch], chunksize=4))
        previous = run(P.measurement(old['seed']))
        records = run(fresh(seed))
    save('replay', previous)
    save('fits', records)
    missions, refs = zip(*questions(seed))
    rows = transfer(records, missions)
    save('predictions', dict(missions=missions, attempts=rows))
    results = dict(exposed=replay(previous, prior), transfer=score(records, rows, refs, training['cost']))
    save('results', results)
    print(json.dumps(results, sort_keys=True))


if __name__ == '__main__':
    main()
