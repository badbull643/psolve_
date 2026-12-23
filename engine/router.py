"""A first look by direct evaluation for every problem, before any other route.

The survey of 92 problems (harness/survey) found half the failures were routing: the engine's own metered evaluator
(own_cases.evaluate) answers them at the stated constants, but no route reached it. term/mod, term/card and
term/setof had no route at all; inside the portfolio, a structural fold ran first and used the share; and set
answers were discarded.

  first   before every other route, with a small allowance (FIRST units): problems whose answer is cheap to compute,
          such as 7^999 mod 1000, are answered at once, and anything else costs at most FIRST.

Claims (term/forall, term/exists) are left to the routes that prove them, so their answers stay certified; every
gain on the survey was a computation (mod, card, setof, count).

A last turn with whatever budget is left was tried and dropped: on the survey it ran before routes the campaign adds
later and took their budget, and at 1,000,000 units it never found an answer they missed.

Answers are normalised for the boundary: a set becomes a sorted list, an integral fraction an int.
"""
from fractions import Fraction

import own_cases

FIRST = 5_000                  # every cheap case on the survey cost at most 1,300


def normal(value):
    if isinstance(value, Fraction) and value.denominator == 1:
        return int(value)
    if isinstance(value, (set, frozenset)):
        return sorted((normal(v) for v in value), key=lambda v: (type(v).__name__, v))
    if isinstance(value, (list, tuple)):
        return [normal(v) for v in value]
    return value


def answerable(value):
    return type(value) in (bool, int) or (type(value) is list and all(type(v) in (bool, int) for v in value))


def evaluate(ctx, allowance):
    st = ctx.get('state')
    state = st if st is not None and 'oc_and_order' in getattr(st, 'entries', {}) else None
    mission = ctx['mission']
    r = own_cases.evaluate(mission, mission['parameters'], allowance, state)
    if r['status'] == 'done':
        value = normal(r['value'])
        if answerable(value):
            return dict(status='candidate', paid=r['work'], answer=value, kind='computed',
                        evidence=dict(method='direct evaluation', work=r['work']))
        return dict(status='no_candidate', paid=r['work'], reason='answer of an unsupported type')
    return dict(status='no_candidate', paid=r['work'], reason=r.get('reason') or r['status'])


def first(ctx, cap):
    return evaluate(ctx, min(cap, FIRST))


CLAIMS = ('term/forall', 'term/exists')


def register(applicable, task):
    """Give direct evaluation the first turn, except on claims."""
    if task.op not in CLAIMS:
        applicable.insert(0, dict(name='evaluate-first', run=first))
