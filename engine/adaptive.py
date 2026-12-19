"""Verified invention with bounded feedback and row-reuse policies."""
from collections import Counter

import invention
import portfolio
import rewriter
from invent_sum import extend_fit

GOALS = ('discrete primitive', 'future lower bound', 'run debit', 'weighted coordinate partitions')
SITES = ('equations', 'feedback')


def proposals(site):
    """B programs over local counts only. No operation names or references."""
    if site == 'feedback':
        yield 2
        yield 'cases'
        yield 'attempt'
        for x in ('attempt', 'known'):
            for op in ('add', 'sub'):
                yield [op, x, 1]
    elif site == 'equations':
        yield 1
        for x in ('width', 'rows', 'attempt'):
            for a, b in ((x, 2), (2, x)):
                yield ['lt', a, b]
    else:
        raise ValueError('unknown site')


def validate(edit):
    if (not isinstance(edit, dict) or set(edit) != {'goal', 'site', 'code'}
            or edit['goal'] not in GOALS or edit['site'] not in SITES
            or not (rewriter.valid_formula(edit['code']) if edit['site'] == 'feedback'
                    else invention.canonical(edit['code']) in
                    {invention.canonical(p) for p in proposals('equations')})):
        raise ValueError('invalid learning policy')


class Adaptive(invention.Lab):
    def __init__(self, problem, meter, policies, prior=(), ablate=False):
        super().__init__(problem, meter, prior, ablate)
        self.policies = policies
        self.profile = Counter()
        self.decisions = []
        self.policy = self.reuse = self.saved = None
        self.code = 1

    def discover(self, goal, witness, candidates, verify, proof, **kwargs):
        # A failed repair can be followed by a different learner in this lab.
        # Never carry a partial equation system between operations.
        self.policy = self.reuse = self.saved = None
        self.code = 1
        self.decisions.clear()
        self.profile.clear()
        if self.policies and '*' not in self.policies:
            self.m.pay('target_match')
        edit = self.policies.get(goal, self.policies.get('*'))
        if edit:
            if edit['site'] == 'feedback':
                self.code = edit['code']
            else:
                self.reuse = portfolio.formula(self.a, edit['code'])

        def timed(tree):
            before = self.m.paid
            error = verify(tree)
            if error is not None:
                self.profile['feedback'] += self.m.paid-before
            return error

        start = len(self.events)
        try:
            return super().discover(goal, witness, candidates, timed, proof, **kwargs)
        finally:
            if len(self.events) > start:
                self.events[start].update(profile=dict(self.profile), policy=edit,
                                          decisions=list(self.decisions))

    def batch_size(self, cases, checked, known):
        if self.code == 1:
            return 1
        if self.policy is None:
            self.policy = portfolio.formula(self.a, self.code)
        env = dict(cases=cases, checked=checked, known=known, attempt=self.events[-1]['tested'])
        self.m.pay('feedback_inputs', 4)
        size = self.apply(self.policy, **env)
        invention.need(type(size) is int, 'noninteger feedback policy')
        self.m.pay('feedback_clamp', 2)
        size = max(1, min(size, cases))
        self.decisions.append(dict(**env, size=size))
        return size

    def fit(self, rows, width):
        start = self.m.paid
        result = super().fit(rows, width) if self.reuse is None else self.incremental(rows, width)
        self.profile['equations'] += self.m.paid-start
        return result

    def incremental(self, rows, width):
        self.m.pay('cache_decision', 3)
        active = self.apply(self.reuse, width=width, rows=len(rows), attempt=self.events[-1]['tested'])
        if not active:
            self.saved = None
            return super().fit(rows, width)
        # Retain a basis only within one fit. A changed prefix, changed width
        # or inconsistent system invalidates it. Never reuse a fitted answer.
        self.m.pay('snapshot', 1+len(rows)*(width+1))
        snapshot = tuple((tuple(row), rhs) for row, rhs in rows)
        offset, basis = 0, {}
        if self.saved is not None:
            old_width, previous, old_basis = self.saved
            self.m.pay('compare_prefix', 1+len(previous)*(width+1))
            if width == old_width and snapshot[:len(previous)] == previous:
                offset, basis = len(previous), old_basis
                self.profile['reused_rows'] += offset
        result = extend_fit(self.m, rows[offset:], width, basis)
        self.saved = None if result is None else (width, snapshot, basis)
        return result
