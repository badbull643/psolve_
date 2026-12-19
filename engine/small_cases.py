"""Small-cases route (BASELINE F8, a declared seed strategy).

1. Vary one integer constant of the problem downward, collecting a contiguous sequence of small-case answers.
   Strict arm: the engine computes them itself (own_cases.py). Control arm: the boundary's experiment service.
2. Describe the sequence with CP84's learner (psolve.b_streams): the engine's own program search over B
   objects, not a supplied formula fitter. The last HOLDOUT points are withheld from the learner.
3. Accept the description only if it reproduces the withheld points, then run it out to the stated value and
   return that as the candidate answer. A sequence with fewer than MIN_NONZERO non-zero terms is never
   extrapolated (recovered from V114's HARDCODED.md, V104 audit fixes): its small cases haven't reached the
   range where the problem's structure shows.

Answers from this route are labelled 'conjecture': extrapolations checked only by the boundary, not proved.

Seed policy (declared, to become engine-rewritable under B9): constants are tried largest stated value first;
each gets half of what is left; within a constant, a quarter goes to experiments and the rest to description
and prediction; each experiment may use at most half of what remains of the experiment share.
"""
from fractions import Fraction

from psolve import base_objects as O
from psolve.b_streams import Streams, run, U

import own_cases

MAX_POINTS = 12       # most small cases collected per constant
MIN_POINTS = 8        # fewest needed: the learner wants at least 6, plus the withheld points
HOLDOUT = 2           # points withheld from the learner and used to check its description
MIN_NONZERO = 4       # recovered V104/V114 audit rule: never extrapolate a sequence with fewer non-zero terms
MIN_SHARE = 5_000     # don't start a constant with less than this


def route(ctx, cap):
    b = ctx['boundary']
    params = ctx['mission']['parameters']
    arm = ctx.get('arm', 'strict')
    start = b.status().get('paid', 0)
    state = dict(engine=0)

    def spent():
        return b.status().get('paid', 0) - start + state['engine']

    if arm == 'experiments':
        def source(p, v, max_work):                 # the boundary's experiment service (control arm)
            return b.experiment({p: v}, max_work=max_work)
    else:
        def source(p, v, max_work):                 # the engine's own counter (strict arm)
            r = own_cases.evaluate(ctx['mission'], dict(params, **{p: v}), max_work)
            state['engine'] += r['work']
            return r

    order = sorted((k for k, v in params.items() if type(v) is int and v >= 3), key=lambda k: (-params[k], k))
    attempts = []
    for p in order:
        left = cap - spent()
        if left < MIN_SHARE:
            break
        out = attempt(source, spent, params, p, left // 2 if p != order[-1] else left, state)
        attempts.append(out)
        if out['status'] == 'candidate':
            out['attempts'] = [x for x in attempts[:-1]]
            out['paid'] = state['engine']          # experiments are charged by the boundary, counted there
            out['kind'] = 'conjecture'
            out['evidence']['source'] = 'experiment service' if arm == 'experiments' else 'own counter'
            return out
    reason = '; '.join(f"{a['constant']}: {a['reason']}" for a in attempts) or 'no integer constant to vary'
    return dict(status='no_candidate', reason=reason, paid=state['engine'], evidence=dict(attempts=attempts))


def attempt(source, spent, params, p, share, state):
    stated = params[p]
    exp_budget = share // 4
    exp_start = spent()
    seq, v0, last = [], None, None
    for v in range(1, stated):
        used = spent() - exp_start
        if used >= exp_budget or len(seq) >= MAX_POINTS:
            break
        r = source(p, v, max(1, (exp_budget - used) // 2))
        last = r.get('status') if r.get('status') != 'unsupported' else 'unsupported: ' + r.get('reason', '')
        value = r.get('value')
        if r.get('status') == 'done' and type(value) is int:
            if v0 is None:
                v0 = v
            seq.append(value)
        elif seq:
            break                               # keep the sequence contiguous
        elif r.get('status') == 'unsupported':
            break                               # the same construct will be unsupported at every value
    info = dict(constant=p, first=v0, points=len(seq))
    if len(seq) < MIN_POINTS:
        return dict(status='no_candidate', reason=f'{len(seq)} small cases (last: {last})', **info)
    if sum(1 for x in seq if x != 0) < MIN_NONZERO:
        return dict(status='no_candidate', reason=f'small cases nearly all zero ({len(seq)} points)', **info)

    desc_budget = share - (spent() - exp_start)
    s = Streams([])
    s.submit([seq[:-HOLDOUT]])
    while 0 not in s.models and s.cost < desc_budget:
        if not s.step(cap=max(1, min(desc_budget - s.cost, 4_000_000))):
            break
    state['engine'] += s.cost
    if 0 not in s.models:
        return dict(status='no_candidate', reason='no description found', **info)

    m = U.Meter(max(1, desc_budget - s.cost))
    a = O.Arena(m)
    model = a.unpack(s.models[0])
    target = stated - v0
    try:
        check = [_int(x) for x in run(a, m, model, len(seq))]
        if check != seq:
            state['engine'] += m.paid
            return dict(status='no_candidate', reason='description failed the withheld points', **info)
        value = _int(run(a, m, model, target + 1)[target])
    except Exception as e:                       # budget spent, non-integer value, or an invalid program
        state['engine'] += m.paid
        return dict(status='no_candidate', reason='prediction failed: ' + type(e).__name__, **info)
    state['engine'] += m.paid
    return dict(status='candidate', answer=value, reason='',
                evidence=dict(info, holdout=HOLDOUT, model=O.show(model) if hasattr(O, 'show') else None,
                              learner_units=s.cost), **info)


def _int(x):
    if isinstance(x, Fraction):
        if x.denominator != 1:
            raise ValueError('non-integer')
        return int(x.numerator)
    if type(x) is not int:
        raise ValueError('non-integer')
    return x
