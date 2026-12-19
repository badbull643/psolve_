"""Offline census of full searches skipped by the unmodified controller on recurring queues."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import argparse
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.v1.value import H, O, V, check, store


def census(data, cases, horizon):
    """Reconstruct the real controller once. Fork a separate learner at every skip."""
    H.audit(data)
    H.audit_prices(data, True, horizon, 'controller')
    machine = H.E.initial()
    state = dict(policies={}, seen=0)
    samples, trials, active = {}, [], []
    replay_work = extra = 0
    for index, (row, (_, mission, ref)) in enumerate(zip(data['rows'], cases, strict=True), 1):
        check(row['status'] == 'solved' and not row['rejected'] and len(row['operations']) == 1
              and type(row['answer']) is type(ref) and row['answer'] == ref, 'bad recurring fit')
        op = row['operations'][0]
        check(not op.get('reused') and row['task'] not in samples, 'expected fresh fits')
        state['seen'] += 1
        samples[row['task']] = dict(task=row['task'], mission=mission, operation=op['id'],
                                    profile=op['profile'], work=op['work'])
        s = row['research']
        if 'plan' not in s:
            continue
        goal = s['goal']
        pair = [samples[t] for t in s['tasks']]
        machine['used'].extend(s['tasks'])
        fee = len(H.B.PRIOR)*(6+len(machine.get('returns', {}).get(goal, [])))+H.B.CONTEXT_COST
        cap = s['plan']['available']+5+fee
        meter = H.E.Meter(cap)
        old_policy = state['policies'].get(goal)
        log = {}
        H.E.select_depth(machine, state, goal, pair, meter, log, horizon, 'controller')
        check(s == dict(log, work=meter.paid, ledger=dict(meter.count)), 'live path mismatch')
        replay_work += meter.paid
        waiting = []
        for branch, trial in active:
            event = dict(live_cap=cap, live_work=meter.paid)
            sub = H.E.Meter(cap+V.CAP)
            p = branch['pending']
            try:
                valid = O.follow(p, machine, state, goal, pair, horizon, sub, log, event,
                                 old_policy, H.E.select_depth, None)
            except H.E.Exhausted:
                valid = False
            extra += sub.paid
            trial['follow'].append(dict(event=event, work=sub.paid))
            if not valid:
                trial['status'] = 'unknown'
            elif p['pairs'] == O.FOLLOW:
                O.record(branch, p, event)
                trial.update(status='closed', result=event['closed'])
            else:
                waiting.append((branch, trial))
        active = waiting
        if s['decision'] != 'skip':
            continue
        branch, event = O.initial(), {}
        sub = H.E.Meter(O.PROBE_CAP)
        O.probe(branch, machine, state, goal, pair, horizon, sub, log, event, H.E.round_trip)
        extra += sub.paid
        trial = dict(job=index, event=event, follow=[], status='unknown')
        trials.append(trial)
        if branch['pending']:
            branch['pending']['earlier'] = []
            active.append((branch, trial))
        elif 'closed' in event:
            trial.update(status='closed', result=event['closed'])
    check(replay_work == data['status']['research'], 'replay cost')
    stats = Counter(skips=len(trials), replay=replay_work, extra=extra)
    for trial in trials:
        if trial['event']['probe']['research']['decision'] == 'adopt':
            stats['discoveries'] += 1
            if trial['status'] == 'closed':
                stats['nonzero_gross'] += int(trial['result']['gross'] != 0)
                stats['positive'] += int(trial['result']['net'] > 0)
        stats[trial['status']] += 1
    return dict(stats=stats, trials=trials)


def evaluate(job):
    seed, horizon = job
    cases = list(H.recurring(seed))
    data = V.run(('controller', cases), H.RESEARCH, horizon)
    return dict(controller=data, **census(data, cases, horizon))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed', type=int, action='append')
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    if args.verify:
        seeds = json.loads((args.out/'run.json').read_text())['seeds']
        check(args.seed is None or args.seed == seeds, 'wrong seeds')
    else:
        seeds = args.seed or [988521534, *range(650148054, 650148058)]
        check(len(seeds) == len(set(seeds)), 'duplicate seed')
        args.out.mkdir(parents=True, exist_ok=False)
    store(args.out/'run.json', dict(seeds=seeds, engine=V.fingerprint()), args.verify)
    jobs = [(s, h) for s in seeds for h in (64, 96)]
    programs, exclude = {}, set()
    with ProcessPoolExecutor(4) as pool:
        for (seed, h), result in zip(jobs, pool.map(evaluate, jobs), strict=True):
            store(args.out/f'{seed}-{h}.json', result, args.verify)
            print(seed, h, dict(result['stats']), flush=True)
            exclude.update(r['task'] for r in result['controller']['rows'])
            for trial in result['trials']:
                attempt = trial['event']['probe']['research']
                if 'adopted_program' in attempt:
                    programs[attempt['source']] = attempt['program']
                    child = attempt['adopted_program']
                    programs[child['id']] = child['program']
    if programs:
        fresh = H.held_out(650148058, exclude)
        results = {key: H.test_generator(form, fresh) for key, form in programs.items()}
        summary = H.summarize(results)
        store(args.out/'transfer.json', dict(results=results, summary=summary), args.verify)
        for key, stats in summary.items():
            print(key[:8], stats, flush=True)


if __name__ == '__main__':
    main()
