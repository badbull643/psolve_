"""Induce B programs for recurring subproblems. Stored programs are proposals.

A task/cut asks for the last integer y for which k*y+rest <= limit.
A learner sees witness fields and previously checked *local* cuts only.
"""
from copy import deepcopy
from itertools import product

import invention
import own_cases as C
from psolve import base_objects as B
from psolve.universal_discovery import Meter, Exhausted
from psolve.program_kernel import Invalid

OPS = ('sub', 'add', 'mul', 'floordiv')
FIELDS = ('limit', 'rest', 'scale')
MAX_METHODS = 32


def initial():
    return dict(methods={}, slots={}, plans={}, pending={})


def ident(body):
    return 'cut_'+invention.digest(body)[:24]


def validate(data):
    if set(data) != {'methods', 'slots', 'plans', 'pending'}:
        raise ValueError('bad research state')
    methods = data['methods']
    if len(methods) > MAX_METHODS or len(data['plans']) > 64 or len(data['pending']) > 32:
        raise ValueError('research state too large')
    for name, body in methods.items():
        if name != ident(body):
            raise ValueError('changed definition')
        for part in body:
            if part not in FIELDS and part not in OPS and part not in methods:
                raise ValueError('unknown operand')
        if not (len(body) == 1 and body[0] in FIELDS or
                len(body) == 3 and body[0] in OPS and body[2] in FIELDS and
                (body[1] in FIELDS or body[1] in methods)):
            raise ValueError('bad cut program')
    for plan in data['plans'].values():
        if (len(plan['order']) > 64 or type(plan['hits']) is not int or plan['hits'] < 0
                or any(len(step) != 2 or any(type(i) is not int or i < 0 for i in step)
                       for step in plan['order'])):
            raise ValueError('bad constraint schedule')
    if len(data['slots']) > 4:
        raise ValueError('unknown cut scope')
    for slot in data['slots'].values():
        if 'name' in slot and slot['name'] not in methods:
            raise ValueError('unknown cut name')
        if len(slot['examples']) > 6 or len(slot['sources']) != len(set(slot['sources'])):
            raise ValueError('bad cut samples')
        if 'name' in slot and len(slot['sources']) < 2:
            raise ValueError('missing nomination evidence')
        if slot.get('active') and ('name' not in slot or len(slot['sources']) < 3):
            raise ValueError('unconfirmed method')


def call(a, methods, body, values, calls):
    """Expand the selected reads and named dependencies in the current B arena."""
    def field(key):
        if key in FIELDS:
            if values is None:
                return a.call('term/var', a.atom(key))
            return a.call('term/const', a.atom(values[FIELDS.index(key)]))
        if key in calls or len(calls) >= MAX_METHODS:
            raise Invalid('recursive definition')
        calls.append(key)
        return call(a, methods, methods[key], values, calls)

    if len(body) == 1:
        return field(body[0])
    return a.call('term/'+body[0], field(body[1]), field(body[2]))


def execute(a, methods, body, values, calls):
    return C.Run(a.m).value(call(a, methods, body, values, calls), {})


def synthesize(data, examples, meter, compose):
    # A successful definition becomes a new instruction in the *learner's*
    # language. Flat search has the same one-step budget and raw fields.
    a = B.Arena(meter)
    names = sorted({s['name'] for s in data['slots'].values() if s.get('active')})
    operands = (names if compose else []) + list(FIELDS)
    options = [[k] for k in FIELDS] + [list(p) for p in product(OPS, operands, FIELDS)]
    for body in options:
        meter.pay('cut_hypothesis')
        try:
            if all(execute(a, data['methods'], body, fields, []) == answer
                   for fields, answer in examples):
                return body
        except (ZeroDivisionError, C.Unsupported):
            continue


def certified(meter, fields, value):
    # Check both sides of the cut. Independent of search and stored definitions.
    limit, rest, k = fields
    meter.pay('check_cut', 5)
    return (type(value) is int and k > 0 and
            k*value+rest <= limit < k*(value+1)+rest)


def search(meter, fields):
    limit, rest, k = fields

    def feasible(n):
        meter.pay('probe_cut', 3)
        return k*n+rest <= limit

    lo, hi = -1, 1
    while not feasible(lo):
        lo *= 2
    while feasible(hi):
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if feasible(mid):
            lo = mid
        else:
            hi = mid
    return lo


class Lab:
    def __init__(self, arena, data, mode, task):
        self.a, self.data, self.mode, self.task = arena, data, mode, task
        self.samples = {}
        self.trace = []
        self.compiled = {}
        self.run = C.Run(arena.m)

    def cut(self, fields, coupled):
        meter = self.a.m
        key = ('coupled' if coupled else 'single')+('/unit' if fields[2] == 1 else '/scaled')
        request = self.a.call('task/cut', *(self.a.atom(x) for x in fields))
        slot = self.data['slots'].get(key, {})
        calls, proposed = [], None
        if ('name' in slot and self.mode not in ('fixed', 'direct') and
                (slot.get('active') or self.task not in slot['sources'])):
            name = slot['name']
            try:
                # Bind fields at invocation. Expanding a method once per job
                # suffices even when thousands of residuals instantiate it.
                meter.pay('dispatch_cut')
                if name not in self.compiled:
                    calls.append(name)
                    tree = call(self.a, self.data['methods'], self.data['methods'][name], None, calls)
                    self.compiled[name] = tree, calls
                tree, calls = self.compiled[name]
                env = {key: x.atom for key, x in zip(FIELDS, request.args, strict=True)}
                proposed = self.run.value(tree, env)
            except (Invalid, C.Unsupported, ZeroDivisionError):
                proposed = None
        matched = proposed is not None and certified(meter, fields, proposed)
        if self.mode == 'direct':
            meter.pay('supplied_division', 2)
            result = (fields[0]-fields[1])//fields[2]
        else:
            result = proposed if matched else search(meter, fields)
        if not matched and not certified(meter, fields, result):
            raise Invalid('cut verification failed')
        row = dict(scope=key, fields=list(fields), value=result, calls=calls, matched=matched)
        if len(self.trace) < 32:
            self.trace.append(row)
        # At most one training example per scope per job. Prefer counterexamples.
        if key not in self.samples or (calls and not matched):
            self.samples[key] = row
        return result


def update(data, evidence, task, passed, mode, budget):
    """Atomic acquisition. Failures can steer search, never supply positive examples."""
    m = Meter(min(20000, budget))
    events = []
    if mode in ('fixed', 'direct', 'frozen') or not budget:
        return data, dict(work=0, events=[])
    new = deepcopy(data)
    try:
        m.pay('research_index', 1+len(data['methods'])+len(data['pending'])+len(data['plans']))
        shape = evidence.get('shape')
        if shape and not passed:
            pending = new['pending']
            if len(pending) < 32 or shape in pending:
                pending[shape] = dict(task=task, reason=evidence['reason'],
                                      open_axes=evidence.get('open_axes', []))
                events.append(dict(action='defer', shape=shape))
        if passed and shape:
            new['pending'].pop(shape, None)
            order = evidence.get('order', [])
            if order and len(order) <= 64 and (len(new['plans']) < 64 or shape in new['plans']):
                m.pay('plan_extract', len(order))
                prior = new['plans'].get(shape)
                if prior and prior['order'] == order and prior['source'] != task:
                    prior['hits'] += 1
                    events.append(dict(action='reuse-plan', shape=shape))
                else:
                    new['plans'][shape] = dict(order=order, source=task, hits=0)
                    events.append(dict(action='form-plan', shape=shape))
        for key, row in evidence.get('samples', {}).items() if passed else ():
            m.pay('observe_cut', 5)
            slot = new['slots'].setdefault(key, dict(examples=[], sources=[], hits=0))
            if task in slot['sources']:
                continue
            if row['matched']:
                if slot.get('active'):
                    slot['hits'] += 1
                    action = 'use'
                else:
                    slot['active'] = True
                    slot['sources'].append(task)
                    action = 'promote'
                events.append(dict(action=action, scope=key, calls=row['calls']))
                continue
            if 'name' in slot:
                events.append(dict(action='withdraw', name=slot.pop('name'), scope=key))
                slot.update(active=False, hits=0)
            sample = [row['fields'], row['value']]
            if sample in slot['examples']:
                continue
            slot['examples'] = (slot['examples']+[sample])[-6:]
            slot['sources'] = (slot['sources']+[task])[-6:]
            if len(slot['examples']) < 2:
                continue
            body = synthesize(new, slot['examples'], m, mode != 'flat')
            if body is None:
                events.append(dict(action='unbound', scope=key))
            elif ident(body) in new['methods'] or len(new['methods']) < MAX_METHODS:
                name = ident(body)
                new['methods'][name] = body
                slot.update(name=name, active=False)
                events.append(dict(action='nominate', scope=key, name=name, body=body))
        validate(new)
    except Exhausted:
        return data, dict(work=m.paid, events=[], status='budget')
    return new, dict(work=m.paid, events=events, ledger=dict(m.count))
