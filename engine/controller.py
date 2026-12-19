"""Executable B control of research depth and retry timing in the V1 worker."""
from copy import deepcopy

import invention
import portfolio
import rewriter as R
from psolve.universal_discovery import Meter, Exhausted

MODES = ('controller', 'controller-fixed')
SEED = dict(rank=['sub', ['add', 'rule', 'search'], 'price'],
            delay=['sub', ['add', 'waited', 1], 'interval'])
MAX_WAIT = 32
MAX_STUDY = 12000
KEEP = 4


def initial():
    return dict(generation=0, program=deepcopy(SEED), id=invention.digest(SEED), parent=None,
                pending={}, retained=[])


def describe(state):
    return {k: state[k] for k in ('generation', 'id', 'parent', 'program')}


def valid(code, site, depth=0):
    if type(code) in (int, str):
        return code in R.CONTROL[site]
    return (depth < 3 and type(code) is list and len(code) == 3 and code[0] in ('add', 'sub')
            and all(valid(x, site, depth+1) for x in code[1:]))


def validate(state):
    form = state['program']
    gen = state['generation']
    if (type(form) is not dict or set(form) != set(SEED)
            or not all(valid(code, site) for site, code in form.items())
            or state['id'] != invention.digest(form) or type(gen) is not int or gen < 0
            or (gen == 0 and (form != SEED or state['parent'] is not None))
            or (gen and (type(state['parent']) is not str or len(state['parent']) != 64))
            or type(state['pending']) is not dict
            or type(state['retained']) is not list or len(state['retained']) > KEEP):
        raise ValueError('invalid research controller')
    for site, trial in state['pending'].items():
        if (site not in SEED or type(trial) is not dict or not valid(trial['code'], site)
                or trial['parent'] != state['id'] or type(trial['tasks']) is not list
                or len(trial['tasks']) != 2 or not all(type(t) is str for t in trial['tasks'])
                or trial['tasks'][0] == trial['tasks'][1]
                or trial['code'] == form[site]):
            raise ValueError('invalid controller challenger')


def evaluate(tree, inputs, meter):
    """Read only integer signals on the local instruction tree."""
    meter.pay('control_instruction')
    if tree.op == 'term/var':
        return inputs[tree.args[0].atom]
    if tree.op == 'term/const':
        return tree.args[0].atom
    x, y = (evaluate(child, inputs, meter) for child in tree.args)
    if tree.op == 'term/add':
        return x+y
    if tree.op == 'term/sub':
        return x-y
    raise ValueError('unknown controller instruction')


def decide(site, code, frame, meter):
    if not valid(code, site):
        raise ValueError('invalid control expression')
    tree = portfolio.formula(R.Arena(meter), code)
    if site == 'delay':
        return 'retry' if evaluate(tree, frame, meter) >= 0 else 'skip'
    action, best = 'skip', 0
    for depth in ('focus', 'broad', 'full'):
        if depth not in frame:
            continue
        score = evaluate(tree, frame[depth], meter)
        if score > best:
            action, best = depth, score
    return action


def edits(generator, site, code, meter):
    """The same active transducer that proposes learning rules edits the controller."""
    R.validate(generator)
    arena = R.Arena(meter)
    program = R.compile_tree(arena, generator)
    subject = portfolio.formula(arena, code)
    for result in R.execute(arena, program, subject, site):
        child = portfolio.code(result)
        if valid(child, site):
            yield child


def responsive(site, code, meter):
    # Reject indiscriminate shutdown and inverted thresholds. The language
    # is affine, so the two endpoint checks cover every allowed interval.
    if site == 'delay':
        return all(decide(site, code, dict(waited=MAX_WAIT-1, interval=n), meter) == 'retry'
                   for n in (1, 16))
    def choose(rule, search):
        return decide(site, code, dict(full=dict(price=10, work=1, rule=rule, search=search)), meter)
    return choose(0, 0) == 'skip' and choose(100, 100) == 'full'


def study(state, site, frame, action, tasks, generator, changed, meter, event):
    """One nomination, then a prospective decision before the next outcome."""
    pending = state['pending'].get(site)
    if pending and not changed:
        meter.pay('control_admission', 4)
    if pending:
        # The vote was already executed before this investigation ran.
        event['validation'] = pending
        if (not changed and event['vote'] == 'skip'
                and not set(tasks).intersection(pending['tasks'])):
            program = dict(state['program'], **{site: pending['code']})
            state.update(generation=state['generation']+1, parent=state['id'],
                         id=invention.digest(program), program=program, pending={})
            event['adopted'] = describe(state)
        else:
            del state['pending'][site]
    if changed:
        if site == 'delay':
            state['pending'].pop('rank', None)
            state['retained'].append(dict(site='rank', frame=event['rank_frame'], action='skip'))
        state['retained'] = (state['retained']+[dict(site=site, frame=frame, action=action)])[-KEEP:]
        return
    if pending:
        return
    proposals = []
    for code in edits(generator, site, state['program'][site], meter):
        if decide(site, code, frame, meter) != 'skip' or not responsive(site, code, meter):
            continue
        if any(item['site'] == site and decide(site, code, item['frame'], meter) != item['action']
               for item in state['retained']):
            continue
        proposals.append(code)
    event['qualifying'] = len(proposals)
    if proposals:
        # Prefer the shortest serialized edit. Resolve ties by stream order.
        child = min(proposals, key=lambda c: len(invention.canonical(c)))
        state['pending'][site] = event['nominee'] = dict(
            parent=state['id'], code=child, tasks=tasks, proposer=invention.digest(generator))


def vote(state, site, frame, meter, event):
    """Run the incumbent and any already nominated challenger without seeing outcomes."""
    action = decide(site, state['program'][site], frame, meter)
    entry = event[site] = dict(frame=frame, action=action)
    if site in state['pending']:
        entry['vote'] = decide(site, state['pending'][site]['code'], frame, meter)
    return action


def finish(state, generator, meter, log):
    """Controller edits never spend past the pair limit or mutate on a partial search."""
    event = log['controller']
    site = 'delay' if 'retry' in log else 'rank'
    entry = event[site]
    if site == 'delay' and log['decision'] == 'adopt':
        entry['rank_frame'] = event['rank']['frame']
    if site == 'rank' and event['original'] == 'skip' and log['decision'] != 'adopt':
        # A skip here could have invoked a retry. Its cost is unknown.
        entry['study'] = 'unpriced alternative'
        return
    if log['decision'] == 'budget':
        entry['study'] = 'exhausted'
        return
    sub = Meter(min(MAX_STUDY, meter.cap-meter.paid))
    try:
        study(state, site, entry['frame'], entry['action'], log['tasks'], generator,
              log['decision'] == 'adopt', sub, entry)
    except Exhausted:
        entry['study'] = 'exhausted'
    for key, value in sub.count.items():
        meter.pay('controller_study/'+key, value)
    event['study_work'] = sub.paid
