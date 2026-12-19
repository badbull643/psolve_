"""Choose the depth of a V1 investigation from earlier paid outcomes."""
from adaptive import GOALS
import controller
import opportunity

# One optimistic observation per action, in thousandths of a practice fit.
# Columns are total price, rule saving per use and search saving per future pair.
# Focus and broad replay the incumbent and up to 2 or 8 proposals on practice,
# then just the incumbent and finalist on validation. Full also tests successors.
PRIOR = {'focus': (5000, 250, 0), 'broad': (11000, 500, 0), 'full': (26000, 500, 3000)}
WINDOW = 8


def validate(records):
    if type(records) is not dict:
        raise ValueError('invalid search records')
    for goal, history in records.items():
        if goal not in GOALS:
            raise ValueError('invalid search goal')
        validate_history(history)


def validate_history(history):
    if type(history) is not list or len(history) > WINDOW:
        raise ValueError('invalid search history')
    for row in history:
        if (type(row) is not dict or set(row) != {'action', 'cost', 'rule', 'search'}
                or type(row['action']) is not str or row['action'] not in PRIOR
                or any(type(row[k]) is not int or row[k] < 0 for k in ('cost', 'rule', 'search'))):
            raise ValueError('invalid return observation')


def plan(history, work, uses, pairs, available, signals=None):
    """Replay a decision without access to either statement or any grade."""
    options = {}
    chosen, surplus = 'skip', 0
    for action, (cost, rule, search) in PRIOR.items():
        count = 1
        for row in history:
            if row['action'] == action:
                count += 1
                cost += row['cost']
                rule += row['rule']
                search += row['search']
        price = work*cost//(1000*count)
        benefit = work*(rule*uses+search*pairs)//(1000*count)
        options[action] = dict(price=price, benefit=benefit, observations=count-1)
        if signals is not None and price <= available:
            rule_gain = work*rule*uses//(1000*count)
            signals[action] = dict(price=price, work=work, rule=rule_gain, search=benefit-rule_gain)
        if price <= available and benefit-price > surplus:
            chosen, surplus = action, benefit-price
    return dict(action=chosen, options=options, work=work, uses=uses, pairs=pairs, available=available)


def observe(log, bill):
    """Credit only deployed changes. Failed and interrupted attempts still cost work."""
    saving = 0
    if 'adopted_program' in log:
        saving = min(log[a]['search']-log[b]['search']
                     for a, b in [('practice', 'proposed'), ('validation', 'challenge')])
    plan = log['plan']
    scale = max(1, plan['work'])
    rule = log.get('projected_saving', 0)//max(1, plan['uses']) if 'adopted_policy' in log else 0
    action = log.get('retry', plan)['action']
    return dict(action=action, cost=(1000*bill+scale-1)//scale,
                rule=1000*rule//scale, search=1000*max(0, saving)//scale)


# Count only fresh pairs where the learned prices say skip but the original
# estimates would still justify this particular action.
REVISIT = ('revisit', 'revisit-fixed')
SELECTIVE = ('selective', 'selective-static', *REVISIT, *controller.MODES, *opportunity.MODES)
CONTEXT_COST = 5
INITIAL_INTERVAL = 2
MAX_INTERVAL = 16
REVIEW_COST = 26  # reprice the three actions and maintain one schedule


def validate_schedule(schedule, editable=False):
    if type(schedule) is not dict:
        raise ValueError('invalid retry schedule')
    for goal, actions in schedule.items():
        if goal not in GOALS or type(actions) is not dict:
            raise ValueError('invalid retry goal')
        for action, entry in actions.items():
            if (action not in (*PRIOR, 'promising') or type(entry) is not dict or set(entry) != {'interval', 'waited'}
                    or type(entry['interval']) is not int or type(entry['waited']) is not int
                    or entry['interval'] not in (1, 2, 4, 8, MAX_INTERVAL)
                    or not 0 <= entry['waited'] < (controller.MAX_WAIT if editable else entry['interval'])):
                raise ValueError('invalid retry interval')


def validate_promising(data):
    if type(data) is not dict or any(goal not in GOALS or type(value) is not int or value < 0
                                     for goal, value in data.items()):
        raise ValueError('invalid practice context')


def work_class(profile):
    # Equation reduction measures fit size without the cost of trying old recipes.
    return (profile.get('equations') or profile.get('feedback', 0)).bit_length()


def review(choice, schedule, cap, promising=False):
    """A fresh pair can challenge a learned skip within the original benefit estimate."""
    if choice['action'] != 'skip':
        return None
    available = max(0, choice['available']-REVIEW_COST)
    prior = plan([], choice['work'], choice['uses'], choice['pairs'], available)
    action = prior['action']
    if action == 'skip' or not choice['options'][action]['observations']:
        return None
    option = prior['options'][action]
    limit = min(cap, option['benefit'])
    if limit <= cap-available:
        return None
    key = 'promising' if promising and action == 'full' else action
    entry = schedule.get(key, dict(interval=INITIAL_INTERVAL, waited=0))
    return dict(action=action, key=key, limit=limit,
                due=entry['waited']+1 >= entry['interval'], **entry)


def retry_credit(log):
    """Conservative estimated value of changes that survived both checks."""
    credit = log['projected_saving'] if 'adopted_policy' in log else 0
    if 'adopted_program' in log:
        # Score includes fit cost. Take the larger estimate to avoid double counting.
        saved = min(log[a]['score']-log[b]['score']
                    for a, b in [('practice', 'proposed'), ('validation', 'challenge')])
        credit = max(credit, saved*log['plan']['pairs'])
    return credit


def next_interval(review, profitable, adaptive):
    interval = review['interval']
    if not review['due']:
        return dict(interval=interval, waited=review['waited']+1)
    if adaptive:
        interval = max(1, interval//2) if profitable else min(MAX_INTERVAL, interval*2)
    return dict(interval=interval, waited=0)
