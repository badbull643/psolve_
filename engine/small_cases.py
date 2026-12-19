"""Small-cases route (BASELINE F8, a declared seed strategy).

1. Vary one integer constant of the problem downward, collecting a contiguous sequence of small-case answers.
   Strict arm: the engine computes them itself (own_cases.py). Control arm: the boundary's experiment service.
2. Describe the sequence with CP84's learner (psolve.b_streams): the engine's own program search over B
   objects, not a supplied formula fitter. If the engine state carries knowledge (engine/knowledge.py), the
   search starts from it: the library of programs from earlier fits is tried first. The last sc_holdout points are withheld from the learner.
3. Accept the description only if it reproduces the withheld points, then run it out to the stated value and
   return that as the candidate answer. A sequence with fewer than sc_min_nonzero non-zero terms is never
   extrapolated (recovered from V114's HARDCODED.md, V104 audit fixes): its small cases haven't reached the
   range where the problem's structure shows.

Coverage guard (engine state sc_coverage, sc_covers): when on, a sequence is extrapolated only if its small
cases reach past the problem's other constants (seed: last >= largest other + 1). It generalises the
non-zero rule: small cases below a period or threshold set by another constant can't show the structure (series
b9s3, generation 2: sum of x mod 47 looked like triangular numbers for N <= 12). States without it don't check.

Answers from this route are labelled 'conjecture': extrapolations checked only by the boundary, not proved.

Policy (engine state, entries sc_*): seed values try constants largest stated value first; each gets half of
what is left; within a constant, a quarter goes to experiments and the rest to description and prediction;
each experiment may use at most half of what remains of the experiment share.
"""
from fractions import Fraction

from psolve import base_objects as O
from psolve.b_streams import Streams, run, U

import own_cases
import knowledge as K

# Every number and choice below comes from the engine state (engine/state.py: entries sc_*), not from
# constants in this file. The seed values are the ones this route was written with.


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
            r = own_cases.evaluate(ctx['mission'], dict(params, **{p: v}), max_work, ctx['state'])
            state['engine'] += r['work']
            return r

    st = ctx['state']
    names = sorted(params)
    eligible = [k for k in names if type(params[k]) is int and st.value('sc_eligible', stated=params[k]) is True]
    order = sorted(eligible, key=lambda k: (st.integer('sc_constant_key', stated=params[k], index=names.index(k)), k))
    attempts = []
    for i, p in enumerate(order):
        left = cap - spent()
        if left < st.integer('sc_min_share'):
            break
        share = st.integer('sc_constant_share', left=left, remaining=len(order) - i)
        out = attempt(source, spent, params, p, min(share, left), state, st)
        attempts.append(out)
        if out['status'] == 'candidate':
            out['attempts'] = [x for x in attempts[:-1]]
            out['paid'] = state['engine']          # experiments are charged by the boundary, counted there
            out['kind'] = 'conjecture'
            out['evidence']['source'] = 'experiment service' if arm == 'experiments' else 'own counter'
            return out
    reason = '; '.join(f"{a['constant']}: {a['reason']}" for a in attempts) or 'no integer constant to vary'
    return dict(status='no_candidate', reason=reason, paid=state['engine'], evidence=dict(attempts=attempts))


def attempt(source, spent, params, p, share, state, st):
    stated = params[p]
    exp_budget = st.integer('sc_experiment_share', share=share)
    max_points, min_points = st.integer('sc_max_points'), st.integer('sc_min_points')
    holdout, min_nonzero = st.integer('sc_holdout'), st.integer('sc_min_nonzero')
    exp_start = spent()
    seq, v0, last = [], None, None
    for v in range(st.integer('sc_first_value'), stated):
        used = spent() - exp_start
        if used >= exp_budget or len(seq) >= max_points:
            break
        r = source(p, v, max(1, st.integer('sc_experiment_cap', remaining=exp_budget - used)))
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
    info = dict(constant=p, first=v0, points=len(seq), sequence=list(seq))
    if len(seq) < min_points:
        return dict(status='no_candidate', reason=f'{len(seq)} small cases (last: {last})', **info)
    if len(seq) - holdout < 6 or holdout < 0:
        return dict(status='no_candidate', reason=f'too few points for the learner ({len(seq)} with {holdout} held back)',
                    **info)
    if sum(1 for x in seq if x != 0) < min_nonzero:
        return dict(status='no_candidate', reason=f'small cases nearly all zero ({len(seq)} points)', **info)
    others = [v for k, v in params.items() if k != p and type(v) is int]
    if others and 'sc_coverage' in st.entries and st.value('sc_coverage') == 'on':
        last = v0 + len(seq) - 1
        if st.value('sc_covers', last=last, other=max(others)) is not True:
            return dict(status='no_candidate', reason=f'small cases stop at {p}={last}, short of the other constants '
                                                      f'(largest {max(others)})', **info)

    desc_budget = share - (spent() - exp_start)
    s = K.campaign([seq[:-holdout] if holdout else seq], st.knowledge())   # starts from what the engine knows
    while 0 not in s.models and s.cost < desc_budget:
        if not s.step(cap=max(1, min(desc_budget - s.cost, st.integer('sc_learner_step_cap')))):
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
                evidence=dict(info, holdout=holdout, model=O.show(model) if hasattr(O, 'show') else None,
                              learner_units=s.cost), **info)


def _int(x):
    if isinstance(x, Fraction):
        if x.denominator != 1:
            raise ValueError('non-integer')
        return int(x.numerator)
    if type(x) is not int:
        raise ValueError('non-integer')
    return x
