"""Choose the depth of a V1 investigation from earlier paid outcomes."""
from adaptive import GOALS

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


def plan(history, work, uses, pairs, available):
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
    return dict(action=plan['action'], cost=(1000*bill+scale-1)//scale,
                rule=1000*rule//scale, search=1000*max(0, saving)//scale)
