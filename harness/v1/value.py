"""Compare delayed discovery feedback, measurement alone and reuse after restart."""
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
from harness.v1 import recursive as H
from harness.observations.trial import check, store
import opportunity as O

V = H.V
MODES = (*V.MODES, 'controller', 'value-observe', 'value')
RESTART = {'reuse': 'value-use', 'ignore': 'controller'}


def run(job):
    mode, cases, horizon = job
    return V.run(('value' if mode in RESTART else mode, cases), H.RESEARCH, horizon,
                 second_mode=RESTART.get(mode))


def audit(data, horizon):
    """Rebuild forecasts from previously closed windows, then audit the next receipt."""
    history, prices, checked, spent = {}, {}, {}, set()
    seen = balance = 0
    pending = None
    stats = Counter()
    for row in data['rows']:
        mode = row['mode']
        if row['status'] == 'solved' and not row['rejected'] and row['operations']:
            seen += 1
            for op in row['operations']:
                if not op.get('reused'):
                    checked[row['task'], op['goal']] = op
        s = row['research']
        if 'abandoned' in s:
            check(pending and pending['source'] == s['abandoned'], 'wrong abandoned trial')
            pending = None
        if 'plan' not in s:
            check(not s['work'], 'missing decision')
            continue
        check(s['work'] == sum(s['ledger'].values()), 'research ledger')
        goal, tasks = s['goal'], s['tasks']
        check(tasks[1] == row['task'] and len(set(tasks)) == 2 and not spent.intersection(tasks)
              and all((t, goal) in checked for t in tasks), 'invalid evidence')
        spent.update(tasks)
        frame = {}
        past = prices.get(goal, [])
        plan = H.B.plan(past, checked[tasks[0], goal]['work'], horizon*2//max(2, seen),
                        horizon*(len(spent)//2)//(4+seen), s['plan']['available'], frame)
        c = s['controller']
        rank = c['active']['program']['rank']
        meter = H.E.Meter(H.RESEARCH)
        prior = H.C.decide('rank', rank, frame, meter)
        check(plan['action'] == c['original'], 'wrong starting price')
        if mode in ('value', 'value-use', 'sustain') and history.get(goal):
            changes = O.reprice(frame, history[goal])
            check(c['unadjusted'] == prior and c['adjustments'] == changes, 'premature feedback')
            stats['predictions'] += 1
        else:
            check('unadjusted' not in c and 'adjustments' not in c, 'unexpected feedback')
        plan['action'] = H.C.decide('rank', rank, frame, meter)
        check(c['rank']['frame'] == frame and s['plan'] == plan, 'wrong rank')
        stats['changes'] += int(plan['action'] != prior)
        e = s.get('value')
        check(bool(e) == (mode in O.TRIALS), 'unexpected comparison')
        live = e['live_work'] if e else s['work']
        if 'return_observation' in s:
            obs = H.B.observe(s, live)
            check(obs == s['return_observation'], 'measurement leaked into live price')
            prices[goal] = (past+[obs])[-H.B.WINDOW:]
        if 'value_loss' in s:
            loss = dict(origin='paid', source=tasks, cost=live, gross=0, net=-live, depth=plan['action'])
            check(s['decision'] == 'reject' and 'unadjusted' in c and plan['action'] != prior
                  and plan['action'] != 'skip' and loss == s['value_loss'], 'wrong correction')
            history[goal] = (history.get(goal, [])+[loss])[-O.WINDOW:]
            stats['corrections'] += 1
        if not e:
            continue
        check(e['mode'] == mode and live <= e['live_cap'] and live+e['measurement'] == s['work'],
              'wrong comparison bill')
        if mode == 'sustain':
            check(e['balance_before'] == balance, 'wrong incoming measurement balance')
            if balance < 0 and pending is None:
                check('probe' not in e and 'opened' not in e, 'comparison opened while in debt')
            if e['status'] == 'paused':
                check(balance < 0 and pending is None, 'unnecessary pause')
                stats['paused'] += 1
            balance += live-e['measurement']
            check(e['balance_after'] == balance, 'measurement balance mismatch')
        stats['measurement'] += e['measurement']
        if 'probe' in e:
            probe = e['probe']
            trial = probe['research']
            check(s['decision'] == 'skip' and trial['tasks'] == tasks and trial['goal'] == goal
                  and trial['source'] == c['proposer'], 'wrong skipped search')
            check(sum(probe['ledger'].values()) == probe['work'] == s['ledger']['value_probe']
                  and probe['work'] <= probe['cap'] <= O.PROBE_CAP, 'probe ledger')
            stats['probes'] += 1
            stats['discoveries'] += int(trial['decision'] == 'adopt')
        if 'opened' in e:
            o = e['opened']
            skip = o['origin'] == 'skip'
            check(not pending and o['tasks'] == tasks and o['goal'] == goal, 'overlapping trials')
            check((skip and 'probe' in e and o['cost'] == probe['work'] and o['depth'] == 'full')
                  or (not skip and s['decision'] == 'adopt' and o['cost'] == live
                      and o['depth'] == s.get('retry', plan)['action']), 'wrong acquisition cost')
            pending = dict(source=tasks, goal=goal, origin=o['origin'], depth=o['depth'],
                           cost=o['cost'], gross=0, pairs=0)
        if e['status'] in ('censored', 'unverified'):
            check('closed' not in e, 'incomplete comparison labelled')
            pending = None
            stats['unknown'] += 1
            continue
        if 'follow' in e:
            f = e['follow']
            check(f['source'] == pending['source'] and f['tasks'] == f['alternative']['tasks'] == tasks
                  and sum(f['ledger'].values()) == f['work'] == s['ledger']['value_continuation']
                  and f['work'] <= e['live_cap'], 'wrong continuation')
            fits = sum(r['live']-r['alternative'] for r in f['fits'])
            sign = 1 if pending['origin'] == 'skip' else -1
            delta = sign*(live-f['work']+fits)
            pending['gross'] += delta
            pending['pairs'] += 1
            check(f['fit_delta'] == fits and f['delta'] == delta and f['gross'] == pending['gross'],
                  'incorrect savings')
        if 'closed' in e:
            check(pending['pairs'] == O.FOLLOW or
                  ('probe' in e and trial['decision'] == 'reject' and pending['pairs'] == 0),
                  'short window')
            net = pending['gross']-pending['cost']
            check(e['closed'] == dict(pending, net=net), 'wrong delayed value')
            key = pending.pop('goal')
            pending.pop('pairs')
            history[key] = (history.get(key, [])+[dict(pending, net=net)])[-O.WINDOW:]
            stats[pending['origin']+'_closed'] += 1
            stats[pending['origin']+'_positive'] += int(net > 0)
            pending = None
    saved = data['status']['inventory']['value'].get(data['rows'][0]['mode'], O.initial())
    check(saved['history'] == history and bool(saved['pending']) == bool(pending), 'lost evidence')
    check(saved.get('balance', 0) == balance, 'lost measurement balance')
    stats['pending'] = int(bool(pending))
    return stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--seed', type=int)
    parser.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    out = args.out
    if args.verify:
        seed = json.loads((out/'run.json').read_text())['seed']
        check(args.seed in (None, seed), 'wrong seed')
    else:
        seed = secrets.randbits(32) if args.seed is None else args.seed
        out.mkdir(parents=True, exist_ok=False)
    paths = [Path(__file__), Path(H.__file__), Path(V.__file__), Path(V.G.__file__), ROOT/'v1.py']
    print('seed', seed, flush=True)
    store(out/'run.json', dict(seed=seed, engine=V.fingerprint(), research=H.RESEARCH,
          files={p.name: sha256(p.read_bytes()).hexdigest() for p in paths}), args.verify)
    mixed = V.workload(seed)
    shuffled = list(mixed)
    random.Random('order'+str(seed)).shuffle(shuffled)
    recurring = list(H.recurring(seed))
    with ProcessPoolExecutor(4) as pool:
        for label, cases, horizon in [('mixed', mixed, 64), ('shuffled', shuffled, 64),
                                      ('recurring', recurring, 64), ('long', recurring, 96)]:
            modes = (*MODES, *RESTART) if cases is recurring else MODES
            jobs = [(k, cases, horizon) for k in modes]
            data = dict(zip(modes, pool.map(run, jobs), strict=True))
            scores = V.grade(cases, data)
            H.audit_prices(data['controller'], True, horizon, 'controller')
            for mode in modes:
                extra = {}
                if mode not in V.MODES:
                    H.audit(data[mode])
                if mode in RESTART:
                    check(data[mode]['rows'][:V.BLOCK] == data['value']['rows'][:V.BLOCK],
                          'training diverged')
                if mode in O.TRIALS or mode in RESTART:
                    extra = audit(data[mode], horizon)
                    scores[mode]['comparison'] = extra
                print(label, mode, dict(scores[mode]['total']), 'after', scores[mode]['after']['work'],
                      dict(extra), flush=True)
            store(out/(label+'-attempts.json'), data, args.verify)
            store(out/(label+'-scores.json'), scores, args.verify)


if __name__ == '__main__':
    main()
