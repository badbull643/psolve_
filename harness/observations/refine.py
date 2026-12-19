"""Can the learner find and repair an unsafe first fit before evaluation?"""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
from pathlib import Path
import argparse
import json
import random
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.observations.trial import CAP, O, check, check_probe, stress, train
from observe_search import fit
from own_cases import Unsupported
from psolve.universal_discovery import Exhausted, Meter

LIMIT = 8
MODES = ('initial', 'extra', 'challenge')


def neighbours(m, rows, previous):
    """One replacement in one row of the original. Skip the first probe."""
    for i, row in enumerate(rows):
        for j in range(len(row)):
            for new in range(6):
                m.pay('try_edit', 1+len(row))
                if new in row:
                    continue
                updated = tuple(sorted((*row[:j], new, *row[j+1:])))
                changed = (*rows[:i], updated, *rows[i+1:])
                m.pay('mutate', 2*len(rows)+len(row))
                if changed != previous:
                    yield changed


def follow_up(rows, parent, mode, limit=LIMIT):
    """Training uses only original and synthetic scopes. No evaluation labels."""
    if mode not in MODES:
        raise ValueError(mode)
    m = Meter(CAP)
    m.pay('initial', parent['work'])
    rule = parent['rule']
    log = dict(probes=0, refit=False)
    try:
        if rule is not None and mode != 'initial':
            previous = parent['search']['changed']
            for probe in neighbours(m, rows, previous):
                log['probes'] += 1
                if mode == 'challenge':
                    try:
                        O.plan(m, 6, probe, rule, {})
                    except Unsupported as err:
                        log['violation'] = str(err)
                    else:
                        if log['probes'] >= limit:
                            break
                        continue
                # Keep the original decisions in the enlarged fit. The fitter
                # independently checks every read on all three patterns.
                rule, _ = fit(m, [(6, rows), (6, previous), (6, probe)])
                log.update(refit=True, probe=probe)
                break
    except Exhausted:
        log['exhausted'] = True
        rule = None
    check(m.paid == sum(m.count.values()) <= CAP, 'training budget')
    return dict(rule=rule, work=m.paid, log=log)


def compare(rows):
    parent = train([rows], 'guided', True)
    if parent['rule']:
        check_probe([rows], parent['search'])
    return {mode: follow_up(rows, parent, mode) for mode in MODES}


def unseen(seed):
    """Larger scopes and different graph sizes, sampled after training."""
    rng = random.Random(seed)
    for i in range(200):
        n = 7+i%5
        yield n, [tuple(sorted(rng.sample(range(n), rng.randint(1, 5))))
                  for _ in range(rng.randint(3, 13))]


def validate(rule, seed):
    # Evaluate identical frozen programs only once. A rejected read plan is
    # a failure of transfer. An accepted unsafe plan is a harness failure.
    outcome = stress(rule)
    fresh = 'exact'
    for n, rows in unseen(seed):
        try:
            plan = O.plan(Meter(CAP), n, rows, rule, {})
        except Unsupported:
            fresh = 'unsafe_refused'
            break
        for k, live in enumerate(plan):
            required = {p for row in rows if max(row) > k for p in row if p <= k}
            check(required.issubset(live), 'lost a required input')
            if required != set(live):
                fresh = 'safe_extra'
    return outcome, fresh


def summarize(trials, seed):
    frozen = {}
    totals = {k: Counter() for k in MODES}
    for trial in trials:
        for mode, row in trial.items():
            c = totals[mode]
            c['work'] += row['work']
            c['refits'] += row['log']['refit']
            c['probes'] += row['log']['probes']
            if not row['rule']:
                c['no_rule'] += 1
                continue
            rule = row['rule']
            if rule['id'] not in frozen:
                frozen[rule['id']] = validate(rule, seed)
            small, fresh = frozen[rule['id']]
            c['small_'+small] += 1
            c['fresh_'+fresh] += 1
    return totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed', type=int, required=True)
    parser.add_argument('--reverse', action='store_true', help='reverse row order in every training graph')
    args = parser.parse_args()
    # Enumeration order matters to the proposer. Use one canonical order.
    graphs = combinations(combinations(range(6), 2), 4)
    if args.reverse:
        graphs = (rows[::-1] for rows in graphs)
    with ProcessPoolExecutor(4) as pool:
        results = list(pool.map(compare, graphs, chunksize=8))
    check(len(results) == 1365, 'incomplete graph set')
    print('seed', args.seed, 'reverse', args.reverse, 'training schedules', len(results))
    for mode in MODES:
        print(mode, 'distinct programs', len({r[mode]['rule']['id'] for r in results if r[mode]['rule']}))
    print(json.dumps(summarize(results, args.seed), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
