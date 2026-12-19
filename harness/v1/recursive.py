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
import controller as C
import evolution as E
import invention
import rewriter as R
import search_budget as B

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
                edits = list(edits)
                if s.get('retry', s.get('plan', {})).get('action') == 'focus':
                    edits = [e for i, e in enumerate(edits)
                             if all(prior['site'] != e['site'] for prior in edits[:i])]
                check(edits == s[name]['proposals'], 'rule proposals differ')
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


def audit_prices(data, learn, horizon, mode=None):
    """Reconstruct decisions from earlier checked pairs, including across restarts."""
    records, checked, spent, decisions = {}, {}, set(), []
    schedules, promising = {}, {}
    controlled = mode in C.MODES
    adaptive_wait = mode == 'revisit' or controlled
    policy, generator = C.initial(), R.SEED
    seen = 0
    for i, row in enumerate(data['rows']):
        if row['status'] == 'solved' and not row['rejected'] and row['operations']:
            seen += 1
            for op in row['operations']:
                if not op.get('reused'):
                    checked[row['task'], op['goal']] = op
        s = row['research']
        if 'plan' not in s:
            check(not s['work'], 'unexplained charge')
            continue
        goal, (first, second) = s['goal'], s['tasks']
        check(first != second and second == row['task'] and (second, goal) in checked
              and not spent.intersection(s['tasks']), 'bad planning pair')
        remaining = horizon if horizon is not None else V.BLOCK-1-i%V.BLOCK
        history = records.get(goal, [])
        uses = remaining*2//max(2, seen)
        pairs = remaining*(1+len(spent)//2)//(4+seen)
        spent.update(s['tasks'])
        op = checked[first, goal]
        args = op['work'], uses, pairs, s['plan']['available']
        frame = {} if controlled else None
        choice = B.plan(history, *args, signals=frame)
        original = choice['action']
        if controlled:
            meter = E.Meter(RESEARCH)
            control = dict(active=C.describe(policy), original=original, proposer=invention.digest(generator))
            choice['action'] = C.vote(policy, 'rank', frame, meter, control)
        check(s['plan'] == choice, 'wrong price or history')
        check(s['work'] == sum(s['ledger'].values()), 'wrong planning bill')
        action = choice['action']
        event = dict(index=i, action=action, prior=B.plan([], *args)['action'])
        decisions.append(event)
        retry = None
        if mode in B.REVISIT or controlled:
            schedule = schedules.get(goal, {})
            match = False
            fee = len(B.PRIOR)*(6+len(history))
            if adaptive_wait:
                bucket = B.work_class(op['profile'])
                match = promising.get(goal) == bucket
                check(s['work_class'] == bucket and s['promising'] == match, 'wrong context')
                fee += B.CONTEXT_COST
            if action == original == 'skip' and history and choice['available'] > B.REVIEW_COST:
                check(s['ledger']['review_skip'] == B.REVIEW_COST, 'missing review charge')
                retry = B.review(choice, schedule, choice['available']+fee+5, match)
                if retry and controlled:
                    timing = {key: retry[key] for key in ('waited', 'interval')}
                    retry['due'] = C.vote(policy, 'delay', timing, meter, control) == 'retry'
            check(s.get('retry') == retry, 'wrong retry schedule')
            if retry:
                schedule = schedules.setdefault(goal, {})
                key = retry['key']
                if retry['due']:
                    action = event['retry'] = retry['action']
                    check(s['work'] <= retry['limit'], 'retry overrun')
                    credit = B.retry_credit(s)
                    check(credit == s['retry_credit'], 'wrong retry credit')
                    entry = B.next_interval(retry, credit > s['work'], adaptive_wait)
                    check(entry['interval'] == s['next_interval'], 'wrong backoff')
                    schedule[key] = entry
                else:
                    schedule[key] = B.next_interval(retry, False, False)
            elif action != 'skip':
                key = 'promising' if match and action == 'full' else action
                if key in schedule:
                    schedule[key]['waited'] = 0
            if 'adopted_program' in s:
                promising.clear()
                for prior in schedules.values():
                    prior.pop('promising', None)
            elif adaptive_wait and 'challenge' in s and s['decision'] != 'budget' and not match:
                promising[goal] = bucket
                schedule.pop('promising', None)
        allowed = {'price_search', 'retry_context', 'review_skip'}
        if controlled:
            allowed.update(meter.count)
            check(all(s['ledger'][name] >= n for name, n in meter.count.items())
                  and s['ledger'].get('control_instruction', 0) == meter.count['control_instruction'],
                  'B decision bill')
            if action != 'skip' and mode == 'controller':
                cost = sum(n for name, n in s['ledger'].items() if name.startswith('controller_study/'))
                cap = retry['limit'] if retry else choice['available']+fee+5
                replay = E.Meter(cap)
                replay.pay('observed', s['work']-cost)
                C.finish(policy, generator, replay, dict(s, controller=control))
                check(replay.paid == s['work'], 'controller learning bill')
                if 'adopted_program' in s or 'adopted_policy' in s:
                    check(s['decision'] == 'adopt', 'unrecorded gain')
            check(s['controller'] == control, 'controller replay mismatch')
            if 'adopted_program' in s:
                generator = s['adopted_program']['program']
            event['generation'] = control['active']['generation']
            event['changed'] = (original != choice['action'] or
                                bool(retry and retry['due'] != (retry['waited']+1 >= retry['interval'])))
        if action == 'skip':
            check(s['decision'] == 'skip' and set(s['ledger']) <= allowed
                  and 'return_observation' not in s and 'source' not in s, 'skip performed research')
            continue
        check('source' in s, 'missing paid investigation')
        if action != 'full':
            check('successors' not in s and 'adopted_program' not in s, 'unauthorized self edit')
        if 'adopted_policy' in s:
            check(s['projected_saving'] > s['work'], 'unpaid rule')
            if action != 'full':
                check(s['checked_fit'] < s['checked_baseline']
                      and s['adopted_policy'] == s['practice']['winner'] == s['finalist'],
                      'wrong validation winner')
        observation = B.observe(s, s['work'])
        check(observation == s['return_observation'], 'wrong return')
        if learn:
            records[goal] = (history+[observation])[-B.WINDOW:]
    inventory = data['status']['inventory']
    check(records == inventory['search_returns'], 'history failed to persist')
    if controlled:
        expected = C.describe(policy) if mode == 'controller' else None
        check(inventory['controller'] == expected, 'lost controller')
    if mode in B.REVISIT or controlled:
        check(schedules == inventory['retry_schedules'].get(mode, {})
              and promising == inventory['promising'], 'lost retry history')
    return decisions


def recurring(seed):
    """Vary coefficients to require repeated fresh inverse fits in one family."""
    rng = random.Random(str(('recurring', seed)))
    coefficients = list(range(1, 2*V.BLOCK+1))
    rng.shuffle(coefficients)
    for a in coefficients:
        degree = rng.randint(2, 6)
        mission = V.G.inverse(rng, degree)
        mission['parameters'].update(a=a, b=a+rng.randint(1, 4))
        yield 'inverse', mission, V.G.grade('inverse', degree, mission)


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
    modes_group = p.add_mutually_exclusive_group()
    modes_group.add_argument('--controller', action='store_true', help='compare editable and fixed B controllers')
    modes_group.add_argument('--revisit', action='store_true', help='compare adaptive, fixed and no retries')
    modes_group.add_argument('--selective', action='store_true', help='also compare learned and fixed prices')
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
          selective=args.selective, revisit=args.revisit, controller=args.controller,
          files={str(p.resolve().relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in paths}),
          args.verify)
    cases = V.workload(seed)
    programs = {}
    modes = (*MODES, 'selective-static', 'selective') if args.selective else MODES
    if args.controller:
        modes = (*V.MODES, 'revisit', *C.MODES)
    if args.revisit:
        modes = (*V.MODES, 'selective', *B.REVISIT)
    if args.selective or args.revisit:
        # Frozen first replacement from the preceding experiment. Test only.
        earlier = ['then', R.SEED, ['merge', ['prune'], ['swap']]]
        programs[invention.digest(earlier)] = earlier
    exclude = set()
    orders = ('increasing', 'shuffled', 'recurring') if args.revisit or args.controller else ('increasing', 'shuffled')
    with ProcessPoolExecutor(4) as pool:
        for order in orders:
            if order == 'shuffled':
                random.Random('order'+str(seed)).shuffle(cases)
            if order == 'recurring':
                cases = list(recurring(seed))
            horizons = (None, 64) if args.selective else (None,)
            if args.revisit:
                horizons = (64,) if order == 'recurring' else (None, 64)
            if args.controller:
                horizons = (32, 64, 96) if order == 'recurring' else (None, 64)
            for horizon in horizons:
                label = order if horizon is None else order+'-rolling'
                if args.controller and horizon is not None:
                    label += str(horizon)
                jobs = [(k, cases) for k in modes]
                run = partial(V.run, research_cap=RESEARCH, horizon=horizon)
                data = dict(zip(modes, pool.map(run, jobs), strict=True))
                store(out/(label+'-rows.json'), data, args.verify)
                scores = V.grade(cases, data)
                exclude.update(r['task'] for r in data['frozen']['rows'])
                traces = {}
                for k in modes:
                    if k == 'recursive' or k in B.SELECTIVE:
                        trace = traces[k] = audit(data[k])
                        if k in B.SELECTIVE:
                            trace['decisions'] = audit_prices(data[k], k != 'selective-static', horizon, k)
                        for code in trace['forms']:
                            programs[invention.digest(code)] = code
                    print(label, k, dict(scores[k]['total']), flush=True)
                store(out/(label+'-scores.json'), dict(scores=scores, traces=traces), args.verify)
                print(label, traces, flush=True)
    examples = held_out(seed, exclude)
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
