"""Online self-application of the search program, with external acceptance."""
from copy import deepcopy

import adaptive
import continual
import controller as C
import invention
import opportunity as V
import rewriter as R
import search_budget
from psolve.universal_discovery import Meter, Exhausted

# Price a learning episode as one search and this many uses of its result.
# This is a selection proxy. The real ledger bills each computation once.
USES = 8
FORMAT = 'psolve/improver-1'


def initial():
    return dict(format=FORMAT, generation=0, program=deepcopy(R.SEED),
                id=invention.digest(R.SEED), parent=None, samples={}, used=[])


def validate(data):
    R.validate(data['program'])
    search_budget.validate(data.get('returns', {}))
    search_budget.validate_promising(data.get('promising', {}))
    for key in V.TRIALS:
        if key in data:
            V.validate(data[key], validate)
    if 'controller_state' in data:
        C.validate(data['controller_state'])
    for mode in (*search_budget.REVISIT, *C.MODES):
        search_budget.validate_schedule(data.get(mode, {}), mode in C.MODES)
    if (data['format'] != FORMAT or data['id'] != invention.digest(data['program'])
            or type(data['generation']) is not int or data['generation'] < 0):
        raise ValueError('invalid improver state')
    if not data['generation']:
        if data['parent'] is not None or data['program'] != R.SEED:
            raise ValueError('invalid seed')
    elif not isinstance(data['parent'], str) or len(data['parent']) != 64:
        raise ValueError('missing predecessor')


def describe(state):
    return {k: state[k] for k in ('generation', 'id', 'parent', 'program')}


class Episode:
    """An isolated cold fit. Alternative paths pay their standalone prices."""
    def __init__(self, sample, goal, incumbent, meter):
        self.sample = sample
        self.goal = goal
        self.incumbent = incumbent
        self.m = meter
        self.cache = {}
        self.baseline, self.cost = self.fit(incumbent)

    def fit(self, edit):
        key = invention.canonical(edit)
        self.m.pay('replay_index', 1+len(key))
        if key not in self.cache:
            start = self.m.paid
            value = continual.replay(self.sample, self.goal, edit, self.m)
            self.cache[key] = value, self.m.paid-start
        value, price = self.cache[key]
        return value, price+1+len(key)

    def learn(self, form, focus=False):
        start = self.m.paid
        edits = list(R.proposals(form, self.m, self.goal, self.sample['profile'], self.incumbent))
        if focus:
            first = {}
            for edit in edits:
                self.m.pay('focus_site')
                first.setdefault(edit['site'], edit)
            edits = list(first.values())
        price = self.cost+self.m.paid-start
        best, winner = self.baseline, self.incumbent
        if best is None or not edits:
            return None
        for edit in edits:
            adaptive.validate(edit)
            value, cost = self.fit(edit)
            price += cost
            if value is None:
                return None
            if value < best:
                best, winner = value, edit
        return dict(proposals=edits, winner=winner, fit=best, search=price, score=price+USES*best)


def improvement(baseline, candidate):
    """Require a real change in search and a strict cost gain at equal validity."""
    return bool(baseline and candidate and candidate['score'] < baseline['score']
                and candidate['fit'] <= baseline['fit']
                and set(map(invention.canonical, candidate['proposals']))
                != set(map(invention.canonical, baseline['proposals'])))


def round_trip(machine, state, goal, pair, meter, log, remaining, recursive, depth=None):
    """Use the current generator for ordinary edits and for its own successors."""
    program = machine['program'] if recursive or depth else R.SEED
    log.update(goal=goal, source=invention.digest(program), program=program,
               generation=machine['generation'] if recursive or depth else 0,
               tasks=[s['task'] for s in pair], decision='reject')
    incumbent = state['policies'].get(goal)
    log['incumbent'] = incumbent
    practice = Episode(pair[0], goal, incumbent, meter)
    parent = practice.learn(program, focus=depth == 'focus')
    if not parent:
        log['reason'] = 'no verified parent search'
        return
    parent['baseline_fit'] = practice.baseline
    log['practice'] = parent
    if depth in ('focus', 'broad'):
        # Only the practice winner can reach validation. Unsuccessful
        # searches stop before rebuilding the second fit.
        winner = parent['winner']
        if winner == incumbent:
            log['reason'] = 'no cheaper rule'
            return
        uses = remaining*2//max(2, state['seen'])
        gain = practice.baseline-parent['fit']
        if gain*uses <= meter.paid:
            log['reason'] = 'practice gain cannot repay search'
            return
        validation = Episode(pair[1], goal, incumbent, meter)
        check, _ = validation.fit(winner)
        log.update(finalist=winner, checked_fit=check, checked_baseline=validation.baseline)
        if check is None or validation.baseline is None:
            log['reason'] = 'unverified validation fit'
            return
        gain = min(gain, validation.baseline-check)
        log['projected_saving'] = gain*uses
        if gain*uses > meter.paid:
            state['policies'][goal] = winner
            log.update(adopted_policy=winner, decision='adopt')
        return
    finalist = None
    if recursive:
        offspring = R.successors(program, meter)
        log['successors'] = [invention.digest(child) for child in offspring]
        candidates = []
        for child in offspring:
            meter.pay('assess_program')
            trial = practice.learn(child)
            if (improvement(parent, trial)
                    and any(s != program for s in R.successors(child, meter))):
                candidates.append((trial['score'], child, trial))
        if candidates:
            _, finalist, log['proposed'] = min(candidates, key=lambda row: row[0])
            log['child'] = finalist
    # One finalist only. No validation result can change its syntax or
    # cause another candidate to be selected on this pair.
    validation = Episode(pair[1], goal, incumbent, meter)
    control = validation.learn(program)
    if not control:
        log['reason'] = 'no verified validation search'
        return
    control['baseline_fit'] = validation.baseline
    log['validation'] = control
    approved = False
    if finalist:
        trial = validation.learn(finalist)
        log['challenge'] = trial
        approved = improvement(control, trial)

    # Only deploy an ordinary rule selected on practice by the *current*
    # generator. Explicitly recheck that same rule on the other fit.
    winner = parent['winner']
    deploy = False
    if winner and winner != incumbent:
        check, _ = validation.fit(winner)
        if check is not None:
            gain = min(practice.baseline-parent['fit'], validation.baseline-check)
            uses = remaining*2//max(2, state['seen'])
            log['projected_saving'] = gain*uses
            bill = meter.paid if depth else parent['search']+control['search']
            deploy = gain > 0 and gain*uses > bill
    # No state mutation until all requested evaluations finish within cap.
    if approved:
        machine.update(generation=machine['generation']+1, parent=log['source'],
                       program=finalist, id=invention.digest(finalist))
        log['adopted_program'] = describe(machine)
        # The new generator may produce different edits for every method.
        machine.pop('promising', None)
        for key in ('revisit', *C.MODES):
            for schedule in machine.get(key, {}).values():
                schedule.pop('promising', None)
    if deploy:
        state['policies'][goal] = winner
        log['adopted_policy'] = winner
    if approved or deploy:
        log['decision'] = 'adopt'


def select_depth(machine, state, goal, pair, meter, log, remaining, mode, evidence=None):
    learn = mode != 'selective-static'
    history = machine.get('returns', {}).get(goal, []) if learn else []
    # Prepay the planning and update operations even if an experiment times out.
    meter.pay('price_search', len(search_budget.PRIOR)*(6+len(history)))
    work = pair[0]['work']
    uses = remaining*2//max(2, state['seen'])
    # Before this pair, at most one investigation per two new inventions.
    # Smooth the observed frequency with one opportunity in four inventions.
    pairs = remaining*(len(machine['used'])//2)//(4+state['seen'])
    promising = False
    controlled = mode in C.MODES
    adaptive_wait = mode == 'revisit' or controlled
    if adaptive_wait:
        meter.pay('retry_context', search_budget.CONTEXT_COST)
        bucket = search_budget.work_class(pair[0]['profile'])
        promising = machine.get('promising', {}).get(goal) == bucket
        log.update(work_class=bucket, promising=promising)
    available = max(0, meter.cap-meter.paid-5)
    frame = {} if controlled else None
    choice = search_budget.plan(history, work, uses, pairs, available, frame)
    original = choice['action']
    if controlled:
        policy = machine.setdefault('controller_state', C.initial()) if mode == 'controller' else C.initial()
        generator = machine['program']
        event = log['controller'] = dict(active=C.describe(policy), original=original,
                                         proposer=invention.digest(generator))
        if evidence:
            meter.pay('value_prediction', 3+len(evidence)*len(frame))
            event['unadjusted'] = C.decide('rank', policy['program']['rank'], frame, meter)
            event['adjustments'] = V.reprice(frame, evidence)
        choice['action'] = C.vote(policy, 'rank', frame, meter, event)
    log.update(plan=choice, tasks=[s['task'] for s in pair], goal=goal)
    action = choice['action']
    retry = None
    if mode in search_budget.REVISIT or controlled:
        schedule = machine.get(mode, {}).get(goal, {})
        # A veto of an ordinary paid search is final on this pair. Only
        # price-driven skips are eligible for a second look.
        if action == original == 'skip' and history and available > search_budget.REVIEW_COST:
            meter.pay('review_skip', search_budget.REVIEW_COST)
            retry = search_budget.review(choice, schedule, meter.cap, promising)
            if retry and controlled:
                timing = {key: retry[key] for key in ('waited', 'interval')}
                retry['due'] = C.vote(policy, 'delay', timing, meter, event) == 'retry'
                if meter.paid+5 >= retry['limit']:
                    log.update(decision='skip', reason='retry allowance spent on planning')
                    return
            if retry:
                log['retry'] = retry
                schedule = machine.setdefault(mode, {}).setdefault(goal, {})
                if retry['due']:
                    # This meter belongs only to this pair. Include planning in the limit.
                    meter.cap = retry['limit']
                    action = retry['action']
                else:
                    schedule[retry['key']] = search_budget.next_interval(retry, False, False)
        elif action != 'skip':
            key = 'promising' if promising and action == 'full' else action
            if key in schedule:
                schedule[key]['waited'] = 0
    if action == 'skip':
        reason = 'waiting for fresh evidence' if retry else 'no affordable positive return'
        log.update(decision='skip', reason=reason)
        return
    meter.pay('record_return', 5)
    try:
        round_trip(machine, state, goal, pair, meter, log, remaining,
                   action == 'full', depth=action)
    except Exhausted:
        log.update(decision='budget', reason='research limit reached')
    if mode == 'controller':
        C.finish(policy, generator, meter, log)
    if retry:
        credit = log['retry_credit'] = search_budget.retry_credit(log)
        entry = search_budget.next_interval(retry, credit > meter.paid, adaptive_wait)
        log['next_interval'] = entry['interval']
        if retry['key'] != 'promising' or 'adopted_program' not in log:
            schedule[retry['key']] = entry
    if (adaptive_wait and 'challenge' in log and 'adopted_program' not in log
            and log['decision'] != 'budget' and not promising):
        machine.setdefault('promising', {})[goal] = bucket
        machine.get(mode, {}).get(goal, {}).pop('promising', None)
    observation = search_budget.observe(log, meter.paid)
    log['return_observation'] = observation
    if learn:
        machine.setdefault('returns', {})[goal] = (history+[observation])[-search_budget.WINDOW:]


def investigate(state, mission, report, cap, remaining, recursive=True, selective=None):
    """Use two distinct checked fits per goal. Do not train on a recalled answer."""
    if selective not in (None, *search_budget.SELECTIVE) or (selective and not recursive):
        raise ValueError('invalid selective mode')
    if (not cap and selective is None) or not remaining:
        return dict(decision='skip', reason='no allowance or future work', work=0)
    log = dict(decision='skip', reason='need another checked fit', work=0)
    if report.get('status') != 'solved':
        return log
    machine = state.setdefault('improver' if recursive else 'fixed_search', initial())
    for event in continual.operations(report):
        goal, task = event['goal'], report['task_digest']
        if goal not in adaptive.GOALS or event.get('reused') or task in machine['used']:
            continue
        sample = dict(task=task, mission=mission, operation=event['id'], profile=event['profile'])
        if selective is not None:
            sample['work'] = event['work']
        previous = machine['samples'].get(goal)
        if previous is None:
            machine['samples'][goal] = sample
            continue
        if previous['task'] == task or not cap:
            continue
        del machine['samples'][goal]
        machine['used'].extend([previous['task'], task])
        meter = Meter(cap)
        log = {}
        try:
            if selective is None:
                round_trip(machine, state, goal, (previous, sample), meter, log, remaining, recursive)
            else:
                if 'work' not in previous:
                    previous['work'] = max(1, sum(previous['profile'].values()))
                if selective in V.MODES:
                    V.investigate(machine, state, goal, (previous, sample), meter, log, remaining,
                                  selective, select_depth, round_trip)
                else:
                    select_depth(machine, state, goal, (previous, sample), meter, log, remaining, selective)
        except Exhausted:
            log.update(decision='budget', reason='research limit reached')
        return dict(log, work=meter.paid, ledger=dict(meter.count))
    return log
