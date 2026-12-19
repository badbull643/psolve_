"""Supplied change of representation for finite integer folds.

Search for a displacement h such that the predicate is invariant and the
summand changes by a constant d. Prove the translation structurally before
computing one block. Only total integer expressions in a small grammar.
"""
from itertools import product

import own_cases as C
from psolve.universal_discovery import Meter, Exhausted


class Unknown(Exception):
    pass


def translation(t, var, h, m):
    """Return (constant value or None, constant difference), otherwise abstain."""
    m.pay('translate')
    op = t.op
    if op == 'term/const':
        x = t.args[0].atom
        if type(x) not in (int, bool):
            raise Unknown
        return x, 0
    if op == 'term/var' and t.args[0].atom == var:
        return None, h
    if op in ('term/neg', 'term/not'):
        x, dx = translation(t.args[0], var, h, m)
        if op == 'term/neg':
            return (None if x is None else -x), -dx
        if dx == 0:
            return None, 0
        raise Unknown
    if len(t.args) != 2:
        raise Unknown
    x, dx = translation(t.args[0], var, h, m)
    y, dy = translation(t.args[1], var, h, m)
    if op in ('term/add', 'term/sub'):
        sign = 1 if op == 'term/add' else -1
        return (None if x is None or y is None else x + sign * y), dx + sign * dy
    if op == 'term/mul':
        if dx == dy == 0:
            return (None if x is None or y is None else x * y), 0
        if x is not None:
            return None, x * dy
        if y is not None:
            return None, y * dx
    if op in ('term/eq', 'term/ne', 'term/le', 'term/lt') and dx == dy:
        return None, 0
    if op in ('term/and', 'term/or') and dx == dy == 0:
        return None, 0
    if op in ('term/mod', 'term/floordiv') and type(y) is int and y and dx % y == 0:
        return None, 0 if op == 'term/mod' else dx // y
    raise Unknown


def congruent(t, var, h, modulus, m):
    """Invariance modulo a fixed modulus is closed under +, -, and *."""
    m.pay('congruence')
    if t.op in ('term/add', 'term/sub', 'term/mul'):
        return all(congruent(c, var, h, modulus, m) for c in t.args)
    if t.op == 'term/pow' and t.args[1].op == 'term/const':
        power = t.args[1].args[0].atom
        if type(power) is int and power >= 0:
            return congruent(t.args[0], var, h, modulus, m)
    return translation(t, var, h, m)[1] % modulus == 0


def normalize(t, var, h, m):
    # A comparison or Boolean combination of invariant terms is invariant.
    m.pay('normalize')
    if t.op == 'term/mod' and t.args[1].op == 'term/const':
        modulus = t.args[1].args[0].atom
        if type(modulus) is int and modulus and congruent(t.args[0], var, h, modulus, m):
            return 0
    if t.op in ('term/eq', 'term/ne', 'term/le', 'term/lt'):
        if normalize(t.args[0], var, h, m) == normalize(t.args[1], var, h, m):
            return 0
        raise Unknown
    if t.op in ('term/and', 'term/or', 'term/not'):
        if all(normalize(c, var, h, m) == 0 for c in t.args):
            return 0
        raise Unknown
    return translation(t, var, h, m)[1]


def literals(node, m):
    m.pay('literal')
    if node.op == 'term/const':
        v = node.args[0].atom
        if type(v) is int and v:
            yield abs(v)
    else:
        for c in node.args:
            yield from literals(c, m)


def evaluate(task, cap, depth):
    m = Meter(cap)
    run = C.Run(m)
    trace = dict(rejected=0)
    try:
        if task.op not in ('term/count', 'term/total') or task.args[1].op != 'term/dom_integers':
            raise C.Unsupported('requires an integer fold')
        x, dom, *args = task.args
        var = x.args[0].atom
        lo, hi = (run.value(c, {}) for c in dom.args)
        if type(lo) is not int or type(hi) is not int or hi < lo:
            raise C.Unsupported('requires a finite nonempty interval')
        size = hi - lo + 1
        body = args[0] if len(args) == 2 else None
        cond = args[-1]
        unconditional = cond.op == 'term/const' and cond.args[0].atom is None
        steps = {1}
        for arg in args:
            steps.update(literals(arg, m))
        if depth == 2:
            for u, v in product(sorted(steps), repeat=2):
                m.pay('compose')
                steps.add(u * v)
        for h in sorted(steps):
            if h >= size:
                break
            try:
                if not unconditional and normalize(cond, var, h, m):
                    raise Unknown
                delta = 0 if body is None else normalize(body, var, h, m)
            except Unknown:
                trace['rejected'] += 1
                continue
            q, rem = divmod(size, h)
            trace.update(displacement=h, increment=delta, blocks=q, remainder=rem)
            result = 0
            for i in range(h):
                m.pay('block', 8)
                env = {var: lo + i}
                if not unconditional:
                    ok = run.value(cond, env)
                    if type(ok) is not bool:
                        raise C.Unsupported('predicate')
                    if not ok:
                        continue
                value = 1 if body is None else run.value(body, env)
                if type(value) is not int:
                    raise C.Unsupported('summand')
                count = q + (i < rem)
                result += value * count + delta * count * (count - 1) // 2
            return dict(status='done', work=m.paid, value=result, trace=trace)
        raise C.Unsupported('no justified displacement')
    except Exhausted:
        return dict(status='too_costly', work=cap, trace=trace)
    except (C.Unsupported, ZeroDivisionError, TypeError, ValueError) as exc:
        return dict(status='unsupported', work=m.paid, reason=str(exc), trace=trace)
