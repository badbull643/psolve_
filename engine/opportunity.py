"""Delayed, paired valuation of discoveries inside the V1 research budget."""
from copy import deepcopy

import adaptive
import continual
import invention
from psolve.universal_discovery import Exhausted, Meter

TRIALS = ('value', 'value-observe', 'sustain')
MODES = (*TRIALS, 'value-use')
FOLLOW = 4  # distinct later pairs, with the same evidence on both paths
WINDOW = 4
PROBE_CAP = 250000
MAX_STRIDE = 16
FIELDS = ('format', 'generation', 'program', 'id', 'parent', 'returns',
          'controller_state', 'controller', 'promising')


def initial():
    return dict(history={}, skips={}, pending=None)


def describe(data):
    pending = data['pending']
    return dict(history=data['history'], skips=data['skips'],
                **({'balance': data['balance']} if 'balance' in data else {}),
                pending={k: v for k, v in pending.items() if k != 'other'} if pending else None)


def validate(data, validate_machine):
    if type(data.get('balance', 0)) is not int:
        raise ValueError('invalid measurement balance')
    for goal, rows in data['history'].items():
        if goal not in adaptive.GOALS or type(rows) is not list or len(rows) > WINDOW:
            raise ValueError('invalid value history')
        for row in rows:
            if (type(row) is not dict or set(row) != {'cost', 'gross', 'net', 'depth', 'origin', 'source'}
                    or type(row['source']) is not list or len(row['source']) != 2
                    or not all(type(t) is str for t in row['source']) or len(set(row['source'])) != 2
                    or any(type(row[k]) is not int for k in ('net', 'cost', 'gross'))
                    or row['cost'] <= 0 or row['net'] != row['gross']-row['cost']
                    or row['origin'] not in ('skip', 'paid') or row['depth'] not in ('focus', 'broad', 'full')):
                raise ValueError('invalid return')
    for goal, n in data['skips'].items():
        if goal not in adaptive.GOALS or type(n) is not int or not 0 <= n < MAX_STRIDE:
            raise ValueError('invalid skip count')
    p = data['pending']
    if p is None:
        return
    if (p['goal'] not in adaptive.GOALS or p['origin'] not in ('skip', 'paid')
            or p['depth'] not in ('focus', 'broad', 'full') or type(p['cost']) is not int or p['cost'] <= 0
            or type(p['pairs']) is not int or not 0 <= p['pairs'] < FOLLOW or len(p['tasks']) != 2*(1+p['pairs'])
            or not all(type(t) is str for t in p['tasks']) or len(set(p['tasks'])) != len(p['tasks'])
            or type(p['gross']) is not int or type(p.get('earlier')) is not list
            or not all(type(t) is str for t in p['earlier'])):
        raise ValueError('invalid open comparison')
    other = p['other']
    if not set(other['machine']) <= set(FIELDS):
        raise ValueError('unexpected nested branch')
    validate_machine(other['machine'])
    for goal, rule in other['policies'].items():
        adaptive.validate(rule)
        if rule['goal'] != goal:
            raise ValueError('wrong policy scope')


def reprice(frame, history):
    """Blend one prior forecast with measured returns for the same method and depth."""
    changes = {}
    for depth, inputs in frame.items():
        rows = [r for r in history if r['depth'] == depth]
        if not rows:
            continue
        price = inputs['price']
        # Do not extrapolate more than one entire investigation in either direction.
        residuals = [max(-price, min(price, price*(r['gross']-r['cost'])//r['cost'])) for r in rows]
        prior = inputs['rule']+inputs['search']-price
        net = (prior+sum(residuals))//(1+len(rows))
        changes[depth] = dict(prior=prior, net=net, observations=len(rows))
        inputs['search'] += net-prior
    return changes


def snapshot(machine, state):
    # No recursive snapshots, mission library, reference answers or live pointers.
    return deepcopy(dict(machine={k: machine[k] for k in FIELDS if k in machine},
                         policies=state['policies']))


def spacing(rows):
    losses = 0
    for row in reversed(rows):
        if row['origin'] == 'skip':
            if row['net'] > 0:
                break
            losses += 1
    return min(MAX_STRIDE, 2 << losses)


def remember(data, goal, row):
    data['history'][goal] = (data['history'].get(goal, [])+[row])[-WINDOW:]


def correct(data, goal, log, cost):
    # A forecast that caused a new, fruitless search has direct evidence
    # against it. Otherwise one past gain can finance unlimited rejections.
    if log['decision'] != 'reject' or 'unadjusted' not in log['controller']:
        return
    depth = log['plan']['action']
    if (depth == 'skip' or depth == log['controller']['unadjusted']
            or log.get('reason', '').startswith(('no verified', 'unverified'))):
        return
    row = dict(source=log['tasks'], origin='paid', depth=depth, cost=cost, gross=0, net=-cost)
    remember(data, goal, row)
    log['value_loss'] = row


def record(data, result, event):
    row = {k: result[k] for k in ('origin', 'depth', 'cost', 'gross')}
    row.update(net=row['gross']-row['cost'], source=result['tasks'][:2])
    goal = result['goal']
    remember(data, goal, row)
    if row['origin'] == 'skip':
        data['skips'][goal] = spacing(data['history'][goal])-1
    event['closed'] = dict(row, goal=goal, pairs=result['pairs'])
    data['pending'] = None


def open_trial(data, event, other, goal, log, origin, depth, cost):
    p = dict(goal=goal, tasks=list(log['tasks']), other=other, origin=origin,
             cost=cost, depth=depth, gross=0, pairs=0, earlier=[])
    event['opened'] = dict(goal=goal, origin=origin, depth=depth, cost=cost,
                           tasks=log['tasks'], alternative=invention.digest(other))
    data['pending'] = p


def probe(data, machine, state, goal, pair, remaining, meter, log, event, round_trip):
    """Try one full investigation that the active controller declined."""
    stride = spacing(data['history'].get(goal, []))
    n = data['skips'].get(goal, 0)
    event['stride'] = stride
    data['skips'][goal] = max(0, n-1) if n else stride-1
    if n:
        event['status'] = 'spaced'
        return
    limit = min(PROBE_CAP, meter.cap-meter.paid)
    if limit <= 0:
        event['status'] = 'no credit'
        return
    other = snapshot(machine, state)
    trial = {}
    sub = Meter(limit)
    try:
        round_trip(other['machine'], dict(policies=other['policies'], seen=state['seen']),
                   goal, pair, sub, trial, remaining, True, depth='full')
    except Exhausted:
        trial['decision'] = 'budget'
    meter.pay('value_probe', sub.paid)
    event['probe'] = dict(work=sub.paid, cap=limit, research=trial, ledger=dict(sub.count))
    if trial.get('reason', '').startswith(('no verified', 'unverified')):
        event['status'] = 'unverified'
        return
    if trial['decision'] == 'budget':
        event['status'] = 'censored'
        return
    open_trial(data, event, other, goal, log, 'skip', 'full', sub.paid)
    if trial['decision'] == 'reject':
        # The experimental branch changes only the discovery. No change
        # makes the continuation identical without duplicating any work.
        record(data, data['pending'], event)
    else:
        event['status'] = 'following'


def follow(p, machine, state, goal, pair, remaining, meter, log, event, old_policy,
           select_depth, evidence):
    """Re-run the alternate learner on the same later pair, in arrival order."""
    tasks = log['tasks']
    if set(p['tasks']).intersection(tasks):
        raise ValueError('repeated discovery evidence')
    other = p['other']
    branch = other['machine']
    alt_policy = other['policies'].get(goal)
    fit_delta = 0
    event['follow'] = report = dict(source=p['tasks'][:2], tasks=tasks, fits=[])
    # Compare pre-investigation policies. Rebuild only if a rule differs.
    if old_policy != alt_policy:
        for sample in pair:
            if sample['task'] in p['earlier']:
                continue  # The first fit may have arrived before the discovery.
            live = continual.replay(sample, goal, old_policy, meter)
            alt = continual.replay(sample, goal, alt_policy, meter)
            if live is None or alt is None:
                event['status'] = 'unverified'
                return False
            report['fits'].append(dict(task=sample['task'], live=live, alternative=alt))
            fit_delta += live-alt
    # Use identical task counts and planning ceilings. Never give credit
    # for stopping early when only the experimental allowance ran out.
    alt_log = {}
    if meter.cap-meter.paid < event['live_cap']:
        event['status'] = 'censored'
        return False
    branch['used'] = tuple(machine['used'])
    sub = Meter(event['live_cap'])
    try:
        select_depth(branch, dict(policies=other['policies'], seen=state['seen']), goal, pair,
                     sub, alt_log, remaining, 'controller', evidence)
    except Exhausted:
        alt_log['decision'] = 'budget'
    del branch['used']
    meter.pay('value_continuation', sub.paid)
    report.update(alternative=alt_log, work=sub.paid, ledger=dict(sub.count), fit_delta=fit_delta)
    if (log['decision'] == 'budget' or alt_log['decision'] == 'budget'
            or 'plan' not in alt_log):
        event['status'] = 'censored'
        return False
    # Positive gross always means keeping the discovery was cheaper.
    delta = event['live_work']-sub.paid+fit_delta
    if p['origin'] == 'paid':
        delta = -delta
    p['gross'] += delta
    p['pairs'] += 1
    p['tasks'].extend(tasks)
    report.update(delta=delta, gross=p['gross'], pairs=p['pairs'])
    return True


def investigate(machine, state, goal, pair, meter, log, remaining, mode, select_depth, round_trip):
    if mode == 'value-use':
        history = machine.get('value', {}).get('history', {}).get(goal, [])
        select_depth(machine, state, goal, pair, meter, log, remaining, 'controller', history)
        if history:
            correct(machine['value'], goal, log, meter.paid)
        return
    data = machine.setdefault(mode, initial())
    pending = data['pending']
    # Give the two research paths the same ceiling, leaving space for
    # paired operation checks when their deployed policies differ.
    divisor = 1
    if pending:
        divisor = 3 if pending['other']['policies'].get(goal) != state['policies'].get(goal) else 2
    # This balance only controls when to open another comparison. It
    # cannot increase a job's allowance or interrupt an existing trial.
    paced = mode == 'sustain'
    index_cost = 7 if paced else 5
    cap = max(0, meter.cap-index_cost)//divisor
    event = dict(mode=mode, live_cap=cap)
    if paced:
        event['balance_before'] = data.get('balance', 0)
    before = snapshot(machine, state)
    evidence = data['history'].get(goal, []) if mode != 'value-observe' else None
    # A child can narrow its own retry limit. The enclosing job always
    # retains the original research ceiling.
    live = Meter(cap)
    try:
        select_depth(machine, state, goal, pair, live, log, remaining, 'controller', evidence)
    except Exhausted:
        log.update(decision='budget', reason='research limit reached')
    for k, n in live.count.items():
        meter.pay(k, n)
    log['value'] = event
    event.update(live_work=live.paid, status='idle')
    try:
        meter.pay('value_index', index_cost)
        if log['decision'] == 'budget':
            event['status'] = 'censored'
        elif pending:
            if follow(pending, machine, state, goal, pair, remaining, meter, log, event,
                      before['policies'].get(goal), select_depth, evidence):
                if pending['pairs'] == FOLLOW:
                    record(data, pending, event)
                else:
                    event['status'] = 'following'
        elif log['decision'] == 'reject':
            correct(data, goal, log, live.paid)
        elif paced and event['balance_before'] < 0:
            event['status'] = 'paused'
        elif log['decision'] == 'adopt' and remaining >= 2*FOLLOW:
            # Preserve the price/controller update on both sides. Remove
            # only the acquired rule and/or generator in the alternative.
            other = snapshot(machine, state)
            other['policies'] = before['policies']
            for k in ('id', 'parent', 'program', 'generation'):
                other['machine'][k] = before['machine'][k]
            depth = log.get('retry', log['plan'])['action']
            open_trial(data, event, other, goal, log, 'paid', depth, live.paid)
            event['status'] = 'following'
        elif log['decision'] == 'skip' and remaining >= 2*FOLLOW:
            probe(data, machine, state, goal, pair, remaining, meter, log, event, round_trip)
    except Exhausted:
        event['status'] = 'censored'
    if event['status'] in ('censored', 'unverified') and pending:
        event['abandoned'] = pending['tasks'][:2]
        data['pending'] = None
    if 'opened' in event and data['pending']:
        data['pending']['earlier'] = [s['task'] for s in machine.get('samples', {}).values()]
    if 'closed' in event:
        event['status'] = 'closed'
    event['measurement'] = meter.paid-live.paid
    if paced:
        data['balance'] = event['balance_before']+live.paid-event['measurement']
        event['balance_after'] = data['balance']
