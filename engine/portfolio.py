"""An executable B decision list with bounded calls and a shared work meter.

Programs are nested state/seq, state/symbol and term/const expressions. The
search language has no Python evaluation, imports, files or answer channel.
"""
from pathlib import Path

import interfaces
import translations
import own_cases
import state as S

BASE = Path(__file__).parent / 'state' / 'b9s4_gen2.json'
SHAPES = ('term/count', 'term/total', 'term/minimum', 'term/maximum', 'term/forall', 'term/exists')
FEATURES = ('gain', 'saving', 'support', 'size', 'errors')
CONTROL = ('gain', 'saving', 'errors')


def expr(a, form):
    if isinstance(form, (tuple, list)):
        return a.call('state/seq', *(expr(a, f) for f in form))
    if isinstance(form, str):
        return a.call('state/symbol', a.datum(form))
    return S._const(a, form)


def formula(a, tree):
    if type(tree) is int:
        return S._const(a, tree)
    if isinstance(tree, str):
        return S._var(a, tree)
    return a.call('term/' + tree[0], *(formula(a, c) for c in tree[1:]))


def code(t):
    if t.op in ('term/const', 'term/var'):
        return t.args[0].atom
    return [t.op.split('/')[1], *(code(c) for c in t.args)]


def rule(root, domain, cap, program):
    return ['when', root, domain, ['limit', cap, program]]


def seed(full=False):
    # Discovery mode starts without any new procedure in the solving agenda.
    agenda = []
    if full:
        agenda = [rule('*', '*', 950000, ['fold', 'forward', 'project']),
                  rule('*', '*', 120000, ['shift', 2]),
                  rule('*', '*', 750000, ['evaluate', 'input'])]
    return S.load(BASE).derive('integrated' if full else 'discovery', 'supplied B interpreter and grammar', {},
        add={'agenda': (lambda a: expr(a, agenda), ()),
             'projection_book': (lambda a: expr(a, []), ()),
             'propose_score': (lambda a: formula(a, 'saving'), FEATURES),
             'admit': (lambda a: formula(a, ['and', ['le', 'errors', 0],
                       ['or', ['lt', 0, 'gain'], ['and', ['eq', 0, 'gain'], ['lt', 0, 'saving']]]]), CONTROL)})


def shape(task):
    return task.op, task.args[1].op if len(task.args) >= 2 else None


def matches(row, signature):
    return all(g == '*' or g == x for g, x in zip(row[1:3], signature))


def validate(row):
    if not (isinstance(row, list) and len(row) == 4 and row[0] == 'when' and
            all(isinstance(v, str) for v in row[1:3]) and isinstance(row[3], list) and
            len(row[3]) == 3 and row[3][0] == 'limit' and type(row[3][1]) is int and row[3][1] > 0):
        raise S.InvalidState('malformed guarded procedure')
    p = row[3][2]
    if not (p == ['evaluate', 'input'] or p in (['shift', 1], ['shift', 2]) or
            (isinstance(p, list) and len(p) == 3 and p[0] == 'fold' and
             p[1] in ('forward', 'reverse', 'connected') and p[2] in ('project', 'retain'))):
        raise S.InvalidState('unknown instruction')


def execute(mission, task, state, program, cap, observation=None):
    if program[0] == 'evaluate':
        return own_cases.evaluate(mission, mission['parameters'], cap, state)
    if program[0] == 'shift':
        return translations.evaluate(task, cap, program[1])
    return interfaces.evaluate(task, cap, program[1], program[2] == 'project',
                               state.value('projection_book'), observation)


def route(ctx, cap):
    task, st = ctx['task'], ctx['state']
    # Keep the existing CP84 fallback reachable on a costly new procedure.
    if task.op in ('term/count', 'term/total', 'term/minimum', 'term/maximum'):
        reserve = 3 if task.op in ('term/maximum', 'term/minimum') else 1
        cap -= reserve * cap // 10
    sig = shape(task)
    trace = []
    paid = 0
    for row in st.value('agenda'):
        validate(row)
        paid = min(cap, paid + 8)
        if paid >= cap:
            break
        if not matches(row, sig):
            continue
        _, quote, program = row[3]
        allowance = min(cap - paid, quote)
        if 'campaign' in ctx and program[0] == 'fold':
            result = ctx['campaign'].fold(ctx, program, allowance)
        else:
            result = execute(ctx['mission'], task, st, program, allowance, ctx.get('observation'))
        if not 0 <= result['work'] <= allowance:
            raise S.InvalidState('invalid procedure cost')
        paid += result['work']
        event = dict(program=program, budget=allowance, **{k: v for k, v in result.items() if k != 'value'})
        trace.append(event)
        if result['status'] == 'done' and type(result['value']) in (bool, int):
            return dict(status='candidate', paid=paid, answer=result['value'], kind='computed',
                        evidence=dict(signature=sig, attempts=trace, method=program))
        event['obligation'] = ('reduce work or increase share' if result['status'] == 'too_costly'
                               else 'change representation')
    return dict(status='no_candidate', paid=paid, reason='no applicable procedure completed',
                evidence=dict(signature=sig, attempts=trace))
