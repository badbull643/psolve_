"""Questions described from the ground up: naturals built from nothing, arithmetic as definitions, and a question's
own operations (count, total) turned into definitions of the same kind.

A natural is Z or S(n), the empty tuple of marks or one more mark (docs/NUMBERS.md). Every operation is a list of
equations by cases on Z and S, so its meaning is in the question itself and the engine's moves can act on it: unfold
an equation, rewrite with a proved one, split a natural into its two cases. Nothing else is supplied: no number
operation, no arithmetic facts. Every fact the prover uses about add or mul it must first prove (induct.py).

Numbers stay compact. A term is a tuple (head, *args); ('v', name) is a variable; S(S(Z)) can be built for small
constants, while a question's parameters stay symbols. The evaluator reads the equations with naturals held as
Python ints (Z is 0, S(n) is n + 1, a pattern S(x) matches n > 0 with x = n - 1): a compact notation for marks,
used only to evaluate. Agreement with the mark programs of harness/theory/number_tower.py is checked in the tests.

Conventions the definitions fix (they are total): x % 0 = x and x // 0 = 0.
"""
import ast
from functools import lru_cache
import sys

sys.setrecursionlimit(20000)

Z, T, F = ('Z',), ('true',), ('false',)
CONSTRUCTORS = {'Z', 'S', 'true', 'false', 'pair'}


def S(t):
    return ('S', t)


def v(name):
    return ('v', name)


def num(k):
    t = Z
    for _ in range(k):
        t = S(t)
    return t


def is_var(t):
    return t[0] == 'v'


def show(t):
    if t[0] == 'v':
        return t[1]
    k, u = 0, t
    while u[0] == 'S':
        k, u = k+1, u[1]
    if u == Z:
        return str(k)
    if k:
        return f'{show(u)}+{k}' if k > 1 else f'S({show(u)})'
    if len(t) == 1:
        return t[0]
    return f'{t[0]}({", ".join(show(a) for a in t[1:])})'


def variables(t, out=None):
    out = [] if out is None else out
    if t[0] == 'v':
        if t[1] not in out:
            out.append(t[1])
    else:
        for a in t[1:]:
            variables(a, out)
    return out


x_, y_, a_, n_, b_ = v('x'), v('y'), v('a'), v('n'), v('b')
r_ = ('mod', n_, a_)
BASE = [
    ('eqn', [(('eqn', Z, Z), T), (('eqn', Z, S(y_)), F), (('eqn', S(x_), Z), F),
             (('eqn', S(x_), S(y_)), ('eqn', x_, y_))]),
    ('ite', [(('ite', T, a_, b_), a_), (('ite', F, a_, b_), b_)]),
    ('ind', [(('ind', T), S(Z)), (('ind', F), Z)]),
    ('add', [(('add', Z, y_), y_), (('add', S(x_), y_), S(('add', x_, y_)))]),
    ('mul', [(('mul', Z, y_), Z), (('mul', S(x_), y_), ('add', y_, ('mul', x_, y_)))]),
    ('pow', [(('pow', x_, Z), S(Z)), (('pow', x_, S(y_)), ('mul', x_, ('pow', x_, y_)))]),
    ('mod', [(('mod', Z, a_), Z), (('mod', S(n_), a_), ('ite', ('eqn', S(r_), a_), Z, S(r_)))]),
    ('quot', [(('quot', Z, a_), Z),
              (('quot', S(n_), a_), ('ite', ('eqn', S(r_), a_), S(('quot', n_, a_)), ('quot', n_, a_)))]),
]
BOOL = {'eqn'}


class Theory:
    """Definitions by equations, in the order they were made (a later one may use earlier ones)."""

    def __init__(self, defs=BASE):
        self.eqs = {}
        self.order = []
        self.kinds = {}
        self._ev = None
        for name, eqs in defs:
            self.define(name, eqs, 'bool' if name in BOOL else 'nat')

    def copy(self):
        t = Theory(())
        t.eqs, t.order, t.kinds = dict(self.eqs), list(self.order), dict(self.kinds)
        t._ev = None
        if getattr(self, 'sigs', None):
            t.sigs = dict(self.sigs)
        if getattr(self, 'arith', None):
            t.arith = set(self.arith)
        return t

    def define(self, name, eqs, kind='nat'):
        self.eqs[name] = list(eqs)
        self.order.append(name)
        self.kinds[name] = kind
        self._ev = None

    def undefine(self, name):
        del self.eqs[name]
        self.order.remove(name)
        del self.kinds[name]
        self._ev = None

    def signature(self):
        """Argument and result kinds of each definition, for the checker."""
        if getattr(self, 'sigs', None):
            out = {}
            for name in self.order:
                out[name] = self.sigs.get(name) or (('nat',)*(len(self.eqs[name][0][0])-1), self.kinds[name])
            return out
        special = {'eqn': (('nat', 'nat'), 'bool'), 'ite': (('bool', 'nat', 'nat'), 'nat'), 'ind': (('bool',), 'nat'),
                   'or': (('bool', 'bool'), 'bool'), 'and': (('bool', 'bool'), 'bool'), 'not': (('bool',), 'bool')}
        return {name: special.get(name, (('nat',)*(len(self.eqs[name][0][0])-1), self.kinds[name]))
                for name in self.order}

    def definitions(self):
        return [(name, list(self.eqs[name])) for name in self.order]

    def equations(self):
        """Every defining equation as (label, lhs, rhs)."""
        return [(('def', name, i), l, r) for name in self.order for i, (l, r) in enumerate(self.eqs[name])]

    def evaluator(self):
        if self._ev is None:
            self._ev = make_evaluator(self)
        return self._ev

    def value(self, term, env):
        return self.evaluator()(term, env)


def match_value(p, val, b):
    h = p[0]
    if h == 'v':
        if p[1] in b:
            return b[p[1]] == val
        b[p[1]] = val
        return True
    if h == 'Z':
        return val == 0 and val is not True and val is not False
    if h == 'S':
        return type(val) is int and val > 0 and match_value(p[1], val-1, b)
    if h == 'true':
        return val is True
    if h == 'false':
        return val is False
    if h == 'pair':
        return type(val) is tuple and len(val) == 2 and match_value(p[1], val[0], b) and match_value(p[2], val[1], b)
    raise ValueError(f'not a pattern: {p}')


class Big(Exception):
    pass


SPEED = True


class Spent(Exception):
    """The evaluation meter ran out."""


class Meter:
    """Counts evaluation work: one unit per term node evaluated and per equation applied."""

    def __init__(self, limit):
        self.limit, self.paid = limit, 0

    def pay(self, k=1):
        self.paid += k
        if self.paid > self.limit:
            raise Spent


def make_evaluator(th, cap=10**12, meter=None):
    eqs = th.eqs
    pay = meter.pay if meter is not None else (lambda k=1: None)

    @lru_cache(maxsize=100_000)
    def call(name, args):
        pay()
        for lhs, rhs in eqs[name]:
            b = {}
            if all(match_value(p, a, b) for p, a in zip(lhs[1:], args)):
                return ev(rhs, tuple(sorted(b.items())))
        raise ValueError(f'no equation of {name} covers {args}')

    def ev(t, env):
        e = dict(env) if not isinstance(env, dict) else env
        pay()
        h = t[0]
        if h == 'v':
            return e[t[1]]
        if h == 'Z':
            return 0
        if h == 'S':
            r = ev(t[1], e)+1
            if r > cap:
                raise Big
            return r
        if h == 'true':
            return True
        if h == 'false':
            return False
        if h in ('ite', 'itep', 'iteb'):
            return ev(t[2], e) if ev(t[1], e) else ev(t[3], e)
        if h == 'pair':
            return (ev(t[1], e), ev(t[2], e))
        if h == 'add' and SPEED:                # the same equations, read at speed (checked against them in tests)
            return fast(ev(t[1], e)+ev(t[2], e))
        if h == 'mul' and SPEED:
            return fast(ev(t[1], e)*ev(t[2], e))
        if h == 'pow' and SPEED:
            x, y = ev(t[1], e), ev(t[2], e)
            if x > 1 and y > 60:
                raise Big
            return fast(x**y)
        if h == 'mod' and SPEED:
            x, y = ev(t[1], e), ev(t[2], e)
            return x % y if y else x
        if h == 'quot' and SPEED:
            x, y = ev(t[1], e), ev(t[2], e)
            return x // y if y else 0
        return call(h, tuple(ev(a, e) for a in t[1:]))

    def fast(r):
        if r > cap:
            raise Big
        return r
    return ev


# ---------------------------------------------------------------- questions into definitions
OPS = {ast.Add: 'add', ast.Mult: 'mul', ast.Mod: 'mod', ast.FloorDiv: 'quot', ast.Pow: 'pow'}


def translate(text, theory=None, prefix='q'):
    """The question as a term over definitions, with each count or total binder made a new definition by cases on
    the bound of its range. Returns (term, theory, params)."""
    th = (theory or Theory()).copy()
    counter = [0]

    def go(n, bound):
        if isinstance(n, ast.Name):
            return v(n.id)
        if isinstance(n, ast.Constant):
            if n.value is True:
                return T
            if n.value is False:
                return F
            if type(n.value) is int and n.value >= 0:
                return num(n.value)
        if isinstance(n, ast.BinOp) and type(n.op) in OPS:
            return (OPS[type(n.op)], go(n.left, bound), go(n.right, bound))
        if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Sub) and 'sub' in th.eqs:
            return ('sub', go(n.left, bound), go(n.right, bound))
        if isinstance(n, ast.Compare) and len(n.ops) == 1 and 'le' in th.eqs and \
                type(n.ops[0]) in (ast.Lt, ast.LtE, ast.Gt, ast.GtE):
            l, r = go(n.left, bound), go(n.comparators[0], bound)
            op = type(n.ops[0])
            if op in (ast.Gt, ast.GtE):
                l, r = r, l
            return ('lt' if op in (ast.Lt, ast.Gt) else 'le', l, r)
        if isinstance(n, ast.Compare) and len(n.ops) == 1 and isinstance(n.ops[0], ast.Eq):
            return ('eqn', go(n.left, bound), go(n.comparators[0], bound))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ('count', 'total'):
            return binder(n, bound)
        if isinstance(n, ast.BoolOp) and isinstance(n.op, (ast.Or, ast.And)):
            name = 'or' if isinstance(n.op, ast.Or) else 'and'
            connective(name)
            t = go(n.values[0], bound)
            for w in n.values[1:]:
                t = (name, t, go(w, bound))
            return t
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Not):
            connective('not')
            return ('not', go(n.operand, bound))
        raise ValueError(f'cannot describe from the ground up: {ast.unparse(n)}')

    def connective(name):
        """Boolean connectives, defined by cases on true and false the first time a question uses one."""
        if name in th.eqs:
            return
        if name == 'not':
            th.define('not', [(('not', T), F), (('not', F), T)], 'bool')
        elif name == 'or':
            th.define('or', [(('or', T, y_), T), (('or', F, y_), y_)], 'bool')
        else:
            th.define('and', [(('and', T, y_), y_), (('and', F, y_), F)], 'bool')

    def binder(n, bound):
        kind = n.func.id
        x = n.args[0].id
        dom = n.args[1]
        if not (isinstance(dom, ast.Call) and dom.func.id == 'integers' and len(dom.args) == 2):
            raise ValueError(f'domain not supported: {ast.unparse(dom)}')
        lo, hi = dom.args
        lo = lo.value if isinstance(lo, ast.Constant) else None
        if lo == 1 and isinstance(hi, ast.Name):
            top, shift = hi.id, 1                       # x in 1..h: the new element at S(m) is S(m)
        elif lo == 0 and isinstance(hi, ast.BinOp) and isinstance(hi.op, ast.Sub) and \
                isinstance(hi.left, ast.Name) and isinstance(hi.right, ast.Constant) and hi.right.value == 1:
            top, shift = hi.left.id, 0                  # x in 0..h-1: the new element at S(m) is m
        else:
            raise ValueError(f'range not supported: {ast.unparse(dom)}')
        body = go(n.args[2], bound | {x})
        if kind == 'count':
            body = ('ind', body)
        free = [u for u in variables(body) if u != x and u != top]
        counter[0] += 1
        name = f'{prefix}{counter[0]}'
        m = v('m_')
        args = [v(u) for u in free]
        elem = S(m) if shift else m
        th.define(name, [((name, Z, *args), Z),
                         ((name, S(m), *args), ('add', (name, m, *args), subst(body, {x: elem})))])
        return (name, v(top), *args)

    tree = ast.parse(text, mode='eval').body
    term = go(tree, frozenset())
    return term, th, variables(term)


def translate_statement(text, theory=None, prefix='q'):
    """A statement 'L == R' with each side described from the ground up. Returns (lhs, rhs, theory, params)."""
    tree = ast.parse(text, mode='eval').body
    if not (isinstance(tree, ast.Compare) and len(tree.ops) == 1 and isinstance(tree.ops[0], ast.Eq)):
        raise ValueError('a statement is L == R')
    l, th, _ = translate(ast.unparse(tree.left), theory, prefix)
    r, th, _ = translate(ast.unparse(tree.comparators[0]), th, prefix+'r')
    return l, r, th, list(dict.fromkeys(variables(l)+variables(r)))


def subst(t, b):
    if t[0] == 'v':
        return b.get(t[1], t)
    return (t[0],)+tuple(subst(a, b) for a in t[1:])
