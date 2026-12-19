"""The engine's own small-case counter, for the strict arm (no experiment service).

A problem term (B objects: term/count, term/dom_subsets, term/add, ...) is turned by a seed planner into a B
program of prog/* nodes, and the program is run by a small interpreter:

    prog/fold(kind, var, enumeration, body, condition)    count, total, minimum, maximum, exists, forall, setof, image
    prog/enumerate(domain)                                 integers, subsets, sequences, tuples, permutations,
                                                           functions, colourings, or the elements of a set value

Scalar term nodes are evaluated one step at a time: add, sub, mul, div, eq, ne, lt, le, and, or, not go
through psolve.elementary.step (the approved instruction set). Operators the problem statement itself uses
(mod, floordiv, pow, abs, neg) are applied as single metered steps, logged as 'problem_op': reading the
problem means applying its operators. Every node visited, object built and step taken is charged.

Declared seed parts (supplied): the planner and the fold semantics. Engine-state choices (engine/state.py):
oc_and_order (which side of and/or is evaluated first) and oc_subsets_order (by size, or by inclusion). Deliberately absent, unlike V114's evaluator: compiled conditions, bounding of unbounded
searches, dovetailing, best-first ordering, memoisation. An unbounded domain is supported only where a plain
ascending search is exact: exists, and minimum of the bound variable itself.
"""
from fractions import Fraction
from itertools import combinations, permutations, product

from psolve import base_engine as B
from psolve import base_objects as O
from psolve import elementary as E
from psolve import universal_discovery as U

BINDERS = {'term/count', 'term/total', 'term/minimum', 'term/maximum', 'term/exists', 'term/forall',
           'term/setof', 'term/image'}
ELEMENTARY = {'term/add': 'add', 'term/sub': 'sub', 'term/mul': 'mul', 'term/div': 'div', 'term/eq': 'eq',
              'term/ne': 'ne', 'term/lt': 'lt', 'term/le': 'le'}
PROBLEM_OPS = {'term/mod': lambda x, y: x % y, 'term/floordiv': lambda x, y: x // y,
               'term/pow': lambda x, y: x ** y}


class Unsupported(Exception):
    pass


class FMap:
    """A finite function as an immutable value (for functions and colourings)."""
    __slots__ = ('pairs', '_d')

    def __init__(self, pairs):
        self.pairs = tuple(pairs)
        self._d = dict(self.pairs)

    def __getitem__(self, k):
        return self._d[k]

    def __eq__(self, other):
        return isinstance(other, FMap) and self.pairs == other.pairs

    def __hash__(self):
        return hash(self.pairs)


# ------------------------------------------------------------------------------------------------ planner

def plan(a, t):
    """Seed planner: binders become prog/fold, their domains prog/enumerate. Scalars stay term nodes."""
    if t.kind != 'apply':
        return t
    if t.op in BINDERS:
        x, D, *rest = t.args
        body, cond = (None, rest[0]) if t.op in ('term/count', 'term/exists', 'term/forall', 'term/setof') else \
                     (rest[0], None) if t.op == 'term/image' else (rest[0], rest[1])
        kind = t.op.split('/', 1)[1]
        none = a.call('term/const', a.datum(None))
        return a.call('prog/fold', a.symbol(kind), x, a.call('prog/enumerate', plan(a, D)),
                      plan(a, body) if body is not None else none, plan(a, cond) if cond is not None else none)
    return a.call(t.op, *(plan(a, c) for c in t.args))


# ------------------------------------------------------------------------------------------------ interpreter

class Run:
    def __init__(self, m, and_order='as-written', subsets_order='by-size'):
        self.m = m
        self.and_order = and_order          # engine state oc_and_order
        self.subsets_order = subsets_order  # engine state oc_subsets_order

    def value(self, t, env):
        m = self.m
        m.pay('node')
        op = t.op
        if op == 'term/const':
            return t.args[0].atom if t.args[0].kind == 'atom' else _datum(t.args[0])
        if op == 'term/var':
            name = t.args[0].atom
            if name not in env:
                raise Unsupported('unbound variable ' + str(name))
            return env[name]
        if op == 'prog/fold':
            return self.fold(t, env)
        if op in ELEMENTARY:
            x, y = (self.value(c, env) for c in t.args)
            return E.step(ELEMENTARY[op], [_num(x), _num(y)], m)
        if op == 'term/and' or op == 'term/or':
            first, second = (t.args[1], t.args[0]) if self.and_order == 'right-first' else (t.args[0], t.args[1])
            x = self.value(first, env)
            if type(x) is not bool:
                raise Unsupported('connective on a non-boolean')
            if (op == 'term/and' and not x) or (op == 'term/or' and x):
                return x                                         # the right side can't change the result
            y = self.value(second, env)
            return E.step(op.split('/')[1], [x, y], m)
        if op == 'term/not':
            return E.step('not', [self.value(t.args[0], env)], m)
        if op in PROBLEM_OPS:
            x, y = (self.value(c, env) for c in t.args)
            m.pay('problem_op')
            if op != 'term/pow' and y == 0:
                raise Unsupported('division by zero')
            return PROBLEM_OPS[op](x, y)
        if op == 'term/neg' or op == 'term/abs':
            x = self.value(t.args[0], env)
            m.pay('problem_op')
            return -x if op == 'term/neg' else abs(x)
        if op == 'term/member':
            x, S = (self.value(c, env) for c in t.args)
            m.pay('member')
            return x in S
        if op == 'term/card':
            S = self.value(t.args[0], env)
            m.pay('card')
            return len(S)
        if op == 'term/index':
            x, i = (self.value(c, env) for c in t.args)
            m.pay('index')
            try:
                return x[i]
            except (IndexError, KeyError, TypeError):
                raise Unsupported('index out of range')
        if op == 'term/tuple':
            return tuple(self.value(c, env) for c in t.args)
        if op == 'term/if':
            c = self.value(t.args[0], env)
            return self.value(t.args[1] if c else t.args[2], env)
        if op == 'prog/enumerate':
            raise Unsupported('a domain used as a value')
        if op.startswith('term/dom_'):
            return ('domain', t)                                # enumerated by prog/enumerate only
        raise Unsupported('term ' + op)

    def fold(self, t, env):
        kind_b, x, enum, body, cond = t.args
        kind, name = kind_b.atom, x.args[0].atom
        none = lambda n: n.op == 'term/const' and n.args[0].kind == 'atom' and n.args[0].atom is None
        unbounded = self.unbounded(enum.args[0], env)
        if unbounded and not (kind == 'exists' or (kind == 'minimum' and body.op == 'term/var'
                                                   and body.args[0].atom == name)):
            raise Unsupported(f'{kind} over an unbounded domain')
        acc = {'count': 0, 'total': 0, 'minimum': None, 'maximum': None, 'exists': False, 'forall': True,
               'setof': set(), 'image': set()}[kind]
        e = dict(env)
        for v in self.enumerate(enum.args[0], env):
            e[name] = v
            ok = True if none(cond) else self.value(cond, e)
            if type(ok) is not bool:
                raise Unsupported('condition is not boolean')
            self.m.pay('fold')
            if kind == 'count':
                acc += ok
            elif kind == 'exists':
                if ok:
                    return True
            elif kind == 'forall':
                if not ok:
                    return False
            elif kind == 'setof':
                if ok:
                    acc.add(v)
            elif kind == 'image':
                acc.add(self.value(body, e))
            elif ok:
                y = self.value(body, e)
                if kind == 'total':
                    acc += y
                elif kind == 'minimum':
                    if unbounded:
                        return y                                # ascending search: the first hit is least
                    acc = y if acc is None or y < acc else acc
                else:
                    acc = y if acc is None or y > acc else acc
        return frozenset(acc) if kind in ('setof', 'image') else acc

    def unbounded(self, D, env):
        return D.op == 'term/dom_integers' and self.value(D.args[1], env) is None

    def finite(self, D, env):
        if D.op == 'term/dom_integers' and self.unbounded(D, env):
            raise Unsupported('an unbounded domain where a finite one is needed')
        if D.op.startswith('term/dom_'):
            return list(self.enumerate(D, env))
        S = self.value(D, env)
        if isinstance(S, (frozenset, set, tuple, list)):
            return sorted(S, key=_key) if isinstance(S, (frozenset, set)) else list(S)
        raise Unsupported('not a finite domain')

    def enumerate(self, D, env):
        m, op = self.m, D.op
        if op == 'term/dom_integers':
            lo, hi = (self.value(c, env) for c in D.args)
            if lo is None:
                raise Unsupported('integers without a lower bound')
            v = lo
            while hi is None or v <= hi:
                m.pay('build')
                yield v
                v = E.step('add', [v, 1], m)
            return
        if op == 'term/dom_subsets':
            items = self.finite(D.args[0], env)
            k = self.value(D.args[1], env)
            if k is None and self.subsets_order == 'by-inclusion':
                for bits in product((False, True), repeat=len(items)):
                    chosen = [x for x, b in zip(items, bits) if b]
                    m.pay('build', len(chosen) + 1)
                    yield frozenset(chosen)
                return
            sizes = range(len(items) + 1) if k is None else [k]
            for size in sizes:
                for c in combinations(items, size):
                    m.pay('build', size + 1)
                    yield frozenset(c)
            return
        if op == 'term/dom_sequences':
            symbols = self.finite(D.args[0], env)
            n = self.value(D.args[1], env)
            for s in product(symbols, repeat=n):
                m.pay('build', n + 1)
                yield s
            return
        if op == 'term/dom_tuples':
            parts = [self.finite(c, env) for c in D.args]
            for s in product(*parts):
                m.pay('build', len(s) + 1)
                yield s
            return
        if op == 'term/dom_permutations':
            items = self.finite(D.args[0], env)
            for s in permutations(items):
                m.pay('build', len(s) + 1)
                yield s
            return
        if op in ('term/dom_functions', 'term/dom_colourings'):
            items = self.finite(D.args[0], env)
            if op == 'term/dom_functions':
                values = self.finite(D.args[1], env)
            else:
                values = list(range(self.value(D.args[1], env)))
            for s in product(values, repeat=len(items)):
                m.pay('build', len(s) + 1)
                yield FMap(zip(items, s))
            return
        if op.startswith('term/dom_'):
            raise Unsupported('domain ' + op)
        for v in self.finite(D, env):                           # the elements of a set or tuple value
            m.pay('build')
            yield v


def _num(x):
    if type(x) is bool or not isinstance(x, (int, Fraction)):
        raise Unsupported('arithmetic on a non-number')
    return x


def _datum(b):
    return b.atom


def _key(v):
    return (0, v) if isinstance(v, (int, Fraction)) else (1, repr(v))


# ------------------------------------------------------------------------------------------------ entry

def evaluate(mission, params, cap, state=None):
    """Answer the mission at these constants with the engine's own program, within cap units.
    state supplies oc_and_order and oc_subsets_order (default: the seed values)."""
    opts = {}
    if state is not None:
        opts = dict(and_order=state.value('oc_and_order'), subsets_order=state.value('oc_subsets_order'))
    m = U.Meter(cap)
    a = O.Arena(m)
    try:
        q = B.mission_task(a, dict(mission, parameters=params))
        term = B.freeze_params(a, q.args[0], params)
        program = plan(a, term)
        value = Run(m, **opts).value(program, {})
    except U.Exhausted:
        return dict(status='too_costly', work=cap)
    except (Unsupported, ZeroDivisionError) as e:
        return dict(status='unsupported', reason=str(e) or type(e).__name__, work=m.paid)
    except Exception as e:                                        # an invalid instance at these constants
        return dict(status='error', reason=type(e).__name__, work=m.paid)
    if isinstance(value, Fraction) and value.denominator == 1:
        value = int(value)
    return dict(status='done', value=value, work=m.paid)
