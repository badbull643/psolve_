"""Small, portable B programs for observations on lists of coordinate scopes.

The program sees row membership, lengths, positions and occurrence counts.
The independent schedule check below sees the original reads. Never load a
callable or an unrestricted program from a file.
"""
from collections import Counter
from hashlib import sha256
from itertools import permutations, product
import json

import own_cases as C
from psolve.base_objects import Arena

FORMAT = 'psolve/observation-1'
STATIC = ('position', 'frequency')
SCALARS = ('step', *STATIC)
OPS = ('eq', 'lt', 'le')


def features():
    """Filter rows, map each to an integer, then reduce the selected values."""
    guards = [('all', '')] + list(product(('member', 'absent', *OPS), STATIC))
    folds = ('total', 'minimum', 'maximum')
    summaries = [('count', '')] + list(product(folds, ('card', *folds)))
    for guard, summary in product(guards, summaries):
        yield (*guard, *summary)


def comparisons():
    for op in OPS:
        for x, y in permutations((*SCALARS, 'observed'), 2):
            if 'observed' in (x, y):
                yield op, x, y


def digest(data):
    return sha256(json.dumps(data, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def record(feature, decision):
    body = dict(format=FORMAT, feature=list(feature), decision=list(decision))
    return dict(body, id=digest(body))


def validate(data):
    def valid(key, length, grammar):
        form = data.get(key)
        return (type(form) is list and len(form) == length and all(type(v) is str for v in form)
                and tuple(form) in grammar())
    if (type(data) is not dict or data.get('format') != FORMAT or
            not valid('feature', 4, features) or not valid('decision', 3, comparisons) or
            data != record(data['feature'], data['decision'])):
        raise ValueError('invalid observation')
    return data


def load(path):
    if path.stat().st_size > 2048:
        raise ValueError('oversized observation')
    return validate(json.loads(path.read_text()))


class Programs:
    def __init__(self, meter):
        self.m = meter
        self.a = Arena(meter)
        self.run = C.Run(meter)

    def term(self, op, *args):
        return self.a.call('term/'+op, *args)

    def var(self, name):
        return self.term('var', self.a.datum(name))

    def feature(self, form):
        guard, operand, reduce, measure = form
        t, v = self.term, self.var
        row, j, source = v('row'), v('j'), v('rows')
        true = t('const', self.a.datum(True))
        if guard == 'all':
            cond = true
        elif guard in ('member', 'absent'):
            cond = t('member', v(operand), row)
            if guard == 'absent':
                cond = t('not', cond)
        else:
            cond = t(guard, t('card', row), v(operand))
        if reduce == 'count':
            tree = t('count', row, source, cond)
        else:
            item = t('card', row) if measure == 'card' else t(measure, j, row, j, true)
            tree = t(reduce, row, source, item, cond)
        return C.plan(self.a, tree)

    def decision(self, form):
        op, x, y = form
        return self.term(op, self.var(x), self.var(y))

    def observe(self, program, rows, p, f):
        result = self.run.value(program, dict(rows=rows, position=p, frequency=f))
        return 0 if result is None else result  # empty minimum or maximum

    def decide(self, program, step, p, f, result):
        return self.run.value(program, dict(step=step, position=p, frequency=f, observed=result))


def prepare(m, n, scopes):
    rows = []
    freq = Counter()
    for scope in scopes:
        m.pay('observation_input', 1+len(scope))
        if any(type(p) is not int or not 0 <= p < n for p in scope):
            raise ValueError('invalid scope')
        if scope:
            rows.append(tuple(scope))
            freq.update(scope)
    return tuple(rows), freq


def plan(m, n, scopes, data, stats):
    """Preflight the whole deletion schedule before counting, then use it verbatim.

    Positions are in assignment order. Once a coordinate disappears it
    cannot be resurrected. Extra live coordinates are safe and cost work.
    """
    validate(data)
    m.pay('observation_load', 1+len(data['id']))
    rows, freq = prepare(m, n, scopes)
    due = [[] for _ in range(n)]
    for row in rows:
        m.pay('observation_due', 1+len(row))
        due[max(row)].append(row)
    vm = Programs(m)
    feature = vm.feature(data['feature'])
    decision = vm.decision(data['decision'])
    live, result, values = [], [], []
    for k in range(n):
        values.append(vm.observe(feature, rows, k, freq[k]))
        live.append(k)
        available = set(live)
        m.pay('observation_cut', 1+len(live))
        for row in due[k]:
            m.pay('observation_read', 1+len(row))
            if not available.issuperset(row):
                raise C.Unsupported('observation dropped a required input')
        live = [p for p in live if vm.decide(decision, k, p, freq[p], values[p])]
        result.append(tuple(live))
    stats['observation'] = dict(id=data['id'], reads=len(rows), retained=sum(map(len, result)))
    return result
