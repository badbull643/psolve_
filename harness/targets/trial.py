"""Paired test of cost-directed target selection under two workload mixes."""
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse
import json
import random
import secrets
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.targets import search as S
from harness.feedback import problems as G, trial as F
from harness.integrated.run import fingerprint
from harness.observations.trial import store

MIXES = ('balanced', 'counting')
DRAWS = 12


def sample(seed, mix, phase, exclude=()):
    """Every mix exposes all four mathematical methods. Labels stay here."""
    rng = random.Random(str((seed, mix, phase)))
    source = list(G.mixed(('targets', seed, mix, phase)))
    if mix == 'balanced':
        # Two sums, two inverse queries and two instances of each counter.
        # Vary the degrees at evaluation beyond the practice examples.
        if phase in ('practice', 'validation'):
            degrees = (2, 3) if phase == 'practice' else (3, 4)
            for i, d in enumerate(degrees):
                source[4*i] = ('sum', d, G.summation(rng, d))
        result = source[:8]
    else:
        # One quadratic sum and one inverse query alongside sixteen counts.
        result = [('sum', 2, G.summation(rng, 2)), source[1]]
        result.extend(r for r in source if r[0] not in ('sum', 'inverse'))
    # A later batch never reuses a practice or adoption mission. Within
    # evaluation, repeated inputs represent repeated uses.
    excluded = set(exclude)
    for i, (kind, degree, mission) in enumerate(result):
        for _ in range(1000):
            if S.L.invention.digest(mission) not in excluded:
                break
            choices = [(d, m) for k, d, m in G.mixed(rng.getrandbits(64)) if k == kind and d == degree]
            if choices:
                _, mission = rng.choice(choices)
        else:
            raise ValueError('could not draw disjoint batches')
        result[i] = kind, degree, mission
        excluded.add(S.L.invention.digest(mission))
    rng.shuffle(result)
    return result


def predict(job):
    mission, edits = job
    return {name: S.run(mission, edit) for name, edit in edits.items()}


def controls(practice, validation, log, edits):
    """Exact uniform baseline. Only repeated computations share wall time."""
    cache = {}

    def replay(mission, edit, cap):
        key = S.L.invention.digest([mission, edit, cap])
        if key not in cache:
            cache[key] = S.run(mission, edit, cap)
        return cache[key]

    pairs = []
    sites = sorted((r['goal'], r['site']) for r in log['ranking'])
    S.L.check(len(sites) == 4*len(S.SITES), 'incomplete practice profile')
    for slots in combinations(sites, S.SLOTS):
        policy, history = S.learn(practice, validation, selected=slots, runner=replay)
        edit = policy['edit']
        name = next((k for k, v in edits.items() if v == edit), None)
        if name is None:
            name = 'control_'+str(len(edits))
            edits[name] = edit
        pairs.append(dict(slots=slots, arm=name, training=history['work'], decision=history['decision']))
        if list(slots) == log['slots']:
            S.L.check(edit == edits['profiled'] and history == log, 'control replay mismatch')
    return pairs


def campaign(seed, mix, save, pool):
    practice = [m for _, _, m in sample(seed, mix, 'practice')]
    excluded = {S.L.invention.digest(m) for m in practice}
    validation = [m for _, _, m in sample(seed, mix, 'validation', excluded)]
    excluded.update(S.L.invention.digest(m) for m in validation)
    policy, history = S.learn(practice, validation)
    save(mix+'-search', history)
    selected = S.load(save(mix+'-policy', policy))
    edits = dict(frozen=None, all_failures=dict(goal='*', site='feedback', code='cases'),
                 profiled=selected, global_edit=dict(selected, goal='*') if selected else None)
    charges = dict(frozen=0, all_failures=0, profiled=history['work'], global_edit=history['work'])
    pairs = controls(practice, validation, history, edits)
    save(mix+'-controls', dict(pairs=pairs, edits=edits))
    print(mix, selected, flush=True)
    # No test problems are generated before sealing all policies.
    cases = [r for i in range(DRAWS) for r in sample(seed, mix, i, excluded)]
    jobs = [(m, edits) for _, _, m in cases]
    predictions = list(pool.map(predict, jobs, chunksize=2))
    save(mix+'-predictions', [dict(mission=m, arms=row)
                              for (_, _, m), row in zip(cases, predictions, strict=True)])
    # Controls with the same adopted program have identical predictions.
    # Attribute their individual training bills after independent grading.
    totals = F.summarize(cases, predictions, {name: charges.get(name, 0) for name in edits})
    del totals['transfer'], totals['familiar']
    for pair in pairs:
        row = totals['mixed'][pair['arm']]
        pair.update(total=pair['training']+row['work'], work=row['work'],
                    correct=row['correct'], wrong=row['wrong'])
    for section in totals.values():
        for name in list(section):
            if name not in charges:
                del section[name]
    totals['pairs'] = pairs
    save(mix+'-scores', totals)
    print({k: (a['correct'], a['work'], a['total']) for k, a in totals['mixed'].items()}, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--seed', type=int)
    parser.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    out = args.out
    if args.verify:
        seed = json.loads((out/'run.json').read_text())['seed']
        S.L.check(args.seed in (None, seed), 'wrong seed')
    else:
        seed = secrets.randbits(32) if args.seed is None else args.seed
        out.mkdir(parents=True, exist_ok=False)

    def save(name, data):
        path = out/(name+'.json')
        store(path, data, args.verify)
        return path

    files = [Path(__file__), Path(S.__file__), Path(S.L.__file__), Path(G.__file__), Path(F.__file__),
             ROOT/'harness/observations/trial.py',
             *(ROOT/'harness/representations'/f for f in ('audit.py', 'draw.py', 'reference.py'))]
    save('run', dict(seed=seed, runtime=fingerprint(), cap=S.L.CAP, training_cap=S.L.LIMIT,
                     slots=S.SLOTS, draws=DRAWS, files={str(p.resolve().relative_to(ROOT)):
                     sha256(p.read_bytes()).hexdigest() for p in files}))
    print('seed', seed, flush=True)
    with ProcessPoolExecutor(4) as pool:
        for mix in MIXES:
            campaign(seed, mix, save, pool)


if __name__ == '__main__':
    main()
