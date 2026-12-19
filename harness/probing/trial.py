"""Fit a probe controller, check adoption, then evaluate its frozen policy."""
from collections import Counter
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
from harness.probing import controller as C
from harness.observations.refine import validate
from harness.observations.trial import CAP, Meter, O, check, store
from own_cases import Unsupported

# One budget per observation fit, plus a separate cap on all policy training.
TRAINING_CAP = 50_000_000


def starts(seed, n, number, size):
    rng = random.Random(seed)
    choices = list(combinations(range(n), size))
    seen = set()
    while len(seen) < number:
        rows = tuple(rng.sample(choices, 2 if size == 2 else 4))
        if rows not in seen:
            seen.add(rows)
            yield n, rows


def practice(seed, validation=False):
    # The selection and adoption batches use different numbers of coordinates.
    n = 6 if validation else 5
    return [*starts(str((seed, n)), n, 48, 2),
            *starts(str((seed, n, 3)), n, 12, 3)]


class Critic:
    """Local training only. One transfer grade per distinct observation."""
    def __init__(self, rng):
        self.m = Meter(TRAINING_CAP)
        self.cache = {}
        self.checks = []
        for _ in range(16):
            n = rng.randint(4, 6)
            rows = [tuple(sorted(rng.sample(range(n), rng.randint(1, 3))))
                    for _ in range(rng.randint(2, 6))]
            self.m.pay('local_checks', n+sum(map(len, rows)))
            self.checks.append((n, rows))

    def measure(self, output):
        rule = output['rule']
        if rule is None:
            return 1, 0, output['work']
        self.m.pay('lookup')
        if rule['id'] not in self.cache:
            bad, extra = 0, 0
            for n, scopes in self.checks:
                try:
                    live = O.plan(self.m, n, scopes, rule, {})
                except Unsupported:
                    bad, extra = 1, 0
                    break
                for k, kept in enumerate(live):
                    self.m.pay('storage', 1+sum(map(len, scopes)))
                    required = {p for row in scopes if max(row) > k for p in row if p <= k}
                    check(required.issubset(kept), 'unsafe plan accepted')
                    extra |= int(required != set(kept))
            self.cache[rule['id']] = bad, extra
        return *self.cache[rule['id']], output['work']


def table(problem):
    # Once per training start. Selection below combines the firing decision
    # and continuation cost. These fragments have no cross-dependencies.
    episode = C.Episode(*problem)
    gates = [episode.gate(gate) for gate in C.gates()]
    continuations = [episode.apply(C.NEVER)]
    for rank, limit, scope in C.actions():
        continuations.append(episode.apply(C.policy(1, rank, limit, scope)))
    return gates, continuations, episode.spent


def select(seed, pool):
    critic = Critic(random.Random('fit'+str(seed)))
    meter = critic.m
    batch = []
    for gates, outputs, paid in pool.map(table, practice(seed)):
        meter.pay('fit_fragments', paid)
        batch.append((gates, [critic.measure(row) for row in outputs]))
    best = {}
    options = list(C.alternatives())
    gate_ids = {str(gate): i for i, gate in enumerate(C.gates())}
    actions = {(str(r), k, scope): i+1 for i, (r, k, scope) in enumerate(C.actions())}
    for p in options:
        meter.pay('compose_policy', 3+6*len(batch))
        g = gate_ids[str(p['gate'])]
        a = actions[str(p['rank']), p['limit'], p['pool']]
        refused = extra = work = 0
        for gates, values in batch:
            active, cost = gates[g]
            bad, spare, units = values[a if active else 0]
            refused += bad
            extra += spare
            work += units+cost
        score = refused, extra, work
        tags = ['candidate']
        if 'outer' not in str(p['gate']):
            tags.append('no_syntax')
        if p['limit'] == C.WIDTH and p['rank'] == 0:
            tags.append('gate_only')
        if p['pool'] == 'full':
            tags.append('full_'+str(p['limit']))
        if p == C.FIXED:
            tags.append('fixed')
        for tag in tags:
            if tag not in best or score < best[tag]['fit']:
                best[tag] = dict(fit=score, policy=p)
    return best, meter, len(options)


def outcome(problem, programs):
    episode = C.Episode(*problem)
    return {name: episode.apply(p) for name, p in programs.items()}, episode.spent


def learn(seed, pool):
    best, meter, count = select(seed, pool)
    programs = {k: v['policy'] for k, v in best.items()}
    check_set = practice(seed, True)
    critic = Critic(random.Random('adopt'+str(seed)))
    scores = {k: [0, 0, 0] for k in programs}
    for outputs, work in pool.map(outcome, check_set, [programs]*len(check_set)):
        meter.pay('adoption_replays', work)
        for name, result in outputs.items():
            score = critic.measure(result)
            for i in range(3):
                scores[name][i] += score[i]
    meter.pay('adoption_grades', critic.m.paid)
    for k in best:
        best[k]['validation'] = scores[k]

    def improves(k):
        # Require a paired gain on both batches, and no trade of exact
        # schedules for cheaper ones when the refusal rate is unchanged.
        return all(best[k][key] < best['fixed'][key] for key in ('fit', 'validation'))

    # The syntax ablation is a diagnostic only. Require a strict improvement
    # over the parent on each batch, including the cost of all probes.
    eligible = [k for k in best if k != 'no_syntax' and improves(k)]
    winner = min(eligible, key=lambda k: scores[k], default='fixed')
    check(meter.paid == sum(meter.count.values()), 'policy budget')
    return dict(trials=best, adopted=winner, cost=meter.paid,
                ledger=dict(meter.count), choices=count), C.saveable(programs[winner])


def conditions(p, log):
    return dict(stop=C.NEVER, first=C.policy(1, 0, 1), fixed=C.FIXED, rivals=C.RIVALS,
                rival_first=C.policy(1, 'disagreement', 1),
                no_syntax=log['trials']['no_syntax']['policy'],
                gate_only=log['trials']['gate_only']['policy'],
                always=C.policy(1, p['rank'], p['limit'], p['pool']),
                prefix=C.policy(p['gate'], p['rank'], p['limit']),
                input_order=C.policy(p['gate'], 0, p['limit']),
                candidate=log['trials']['candidate']['policy'], adopted=p)


def measurement(seed):
    for group, n, size, count in [('pairs', 7, 2, 64), ('larger', 9, 2, 64), ('triples', 8, 3, 32)]:
        for problem in starts(str((seed, group)), n, count, size):
            yield group, problem


def predict(job):
    group, problem, programs = job
    trial, _ = outcome(problem, programs)
    return group, problem, trial


def grade(records, seed):
    results = {}
    cache = {}
    paired = Counter()
    for group, problem, arms in records:
        outcomes = {}
        for arm, row in arms.items():
            rule = row['rule']
            verdict = 'no_rule'
            if rule:
                if rule['id'] not in cache:
                    cache[rule['id']] = validate(rule, seed)
                small, fresh = cache[rule['id']]
                verdict = max((small, fresh), key=['exact','safe_extra','unsafe_refused'].index)
            outcomes[arm] = verdict
            for key in (group, 'total'):
                c = results.setdefault(key, {}).setdefault(arm, Counter())
                c.update(work=row['work'], probes=row['probes'], active=int(row['probes'] > 0),
                         refits=int(row['refit']))
                c[verdict] += 1
        paired[outcomes['fixed']+' -> '+outcomes['adopted']] += 1
    return dict(grades=results, programs=len(cache), paired=paired)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--seed', type=int)
    parser.add_argument('--verify', action='store_true')
    a = parser.parse_args()
    out = a.out
    if a.verify:
        seed = json.loads((out/'run.json').read_text())['seed']
        check(a.seed in (None, seed), 'wrong seed')
    else:
        seed = secrets.randbits(32) if a.seed is None else a.seed
        out.mkdir(exist_ok=False, parents=True)
    from harness.integrated.run import fingerprint
    code = [Path(__file__), Path(C.__file__), ROOT/'harness/observations/refine.py',
            ROOT/'harness/observations/trial.py', ROOT/'harness/representations/audit.py']
    meta = dict(seed=seed, runtime=fingerprint(), cap=CAP, training_cap=TRAINING_CAP,
                sources=[sha256(f.read_bytes()).hexdigest() for f in code])
    store(out/'run.json', meta, a.verify)
    print('seed', seed, flush=True)
    with ProcessPoolExecutor(4) as pool:
        log, state = learn(seed, pool)
        store(out/'training.json', log, a.verify)
        store(out/'policy.json', state, a.verify)
        print(json.dumps(log), flush=True)
        policies = conditions(C.load(out/'policy.json'), log)
        records = list(pool.map(predict, [(g, p, policies) for g,p in measurement(seed)]))
    store(out/'predictions.json', records, a.verify)
    result = grade(records, seed)
    total = result['grades']['total']
    result['net_saving'] = total['fixed']['work']-total['adopted']['work']-log['cost']
    store(out/'grades.json', result, a.verify)
    print(json.dumps(result['grades']['total'], sort_keys=True))


if __name__ == '__main__':
    main()
