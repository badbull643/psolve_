"""The V105 term language: one typed representation for problems, conditions, data and learned facts.

An encoding builds terms with ordinary-looking Python (operators are overloaded), so the solver can READ a
condition, not only call it. A problem is a closed term whose value is the answer:
    count(x, D, cond)     how many x in D satisfy cond
    maximum(x, D, t, cond) / minimum(...)   the best value of t over x in D satisfying cond
    exists(x, D, cond)    is there one;      forall(x, D, cond)   does it hold for all (a "prove" question)
    setof(x, D, cond)     all of them;       total(x, D, t, cond) the sum of t over them
    any other closed term: a value to compute
Domains: integers(lo, hi), cells(r, c), subsets(D, size), sequences(symbols, n), tuples(D1, ...),
permutations(D), functions(D, C), colourings(D, k), setof(x, D, cond) as a finite set.
Escape hatch: opaque(python_function, *args), so nothing the V104 format could say is lost.

Terms compile to Python closures for speed; the tree stays available for the verbs and for naming.
"""
import itertools, math
from fractions import Fraction
from . import spaces as SP

class TermError(TypeError): pass

class Node:
    __slots__ = ('op', 'args', '_fn')
    def __init__(self, op, *args):
        self.op = op; self.args = args; self._fn = None
    # building
    def __add__(a, b): return Node('add', a, wrap(b))
    def __radd__(a, b): return Node('add', wrap(b), a)
    def __sub__(a, b): return Node('sub', a, wrap(b))
    def __rsub__(a, b): return Node('sub', wrap(b), a)
    def __mul__(a, b): return Node('mul', a, wrap(b))
    def __rmul__(a, b): return Node('mul', wrap(b), a)
    def __truediv__(a, b): return Node('div', a, wrap(b))
    def __rtruediv__(a, b): return Node('div', wrap(b), a)
    def __floordiv__(a, b): return Node('floordiv', a, wrap(b))
    def __rfloordiv__(a, b): return Node('floordiv', wrap(b), a)
    def __mod__(a, b): return Node('mod', a, wrap(b))
    def __rmod__(a, b): return Node('mod', wrap(b), a)
    def __pow__(a, b): return Node('pow', a, wrap(b))
    def __rpow__(a, b): return Node('pow', wrap(b), a)
    def __neg__(a): return Node('neg', a)
    def __abs__(a): return Node('abs', a)
    def __eq__(a, b): return Node('eq', a, wrap(b))
    def __ne__(a, b): return Node('ne', a, wrap(b))
    def __lt__(a, b): return Node('lt', a, wrap(b))
    def __le__(a, b): return Node('le', a, wrap(b))
    def __gt__(a, b): return Node('lt', wrap(b), a)
    def __ge__(a, b): return Node('le', wrap(b), a)
    def __and__(a, b): return Node('and', a, wrap(b))
    def __rand__(a, b): return Node('and', wrap(b), a)
    def __or__(a, b): return Node('or', a, wrap(b))
    def __ror__(a, b): return Node('or', wrap(b), a)
    def __invert__(a): return Node('not', a)
    def __getitem__(a, i): return Node('index', a, wrap(i))
    def __hash__(self): return id(self)
    def __bool__(self):
        raise TermError('a term has no truth value while the problem is being written: use & | ~ instead of and / or / not, '
                        'and if_(c, a, b) instead of if')
    def __iter__(self): raise TermError('a term cannot be iterated while the problem is being written; use the quantifiers')
    def __repr__(self): return show(self)

def wrap(x):
    if isinstance(x, Node): return x
    if isinstance(x, (list, set, frozenset)): x = tuple(x) if isinstance(x, list) else frozenset(x)
    if isinstance(x, tuple) and any(isinstance(e, Node) for e in x): return Node('tuple', *[wrap(e) for e in x])
    return Node('const', x)

# ---------------------------------------------------------------- constructors an encoding uses
def param(name): return Node('param', name)
def var(name): return Node('var', name)
def integers(lo=None, hi=None): return Node('dom_integers', wrap(lo), wrap(hi))
def reals(lo=None, hi=None): return Node('dom_reals', wrap(lo), wrap(hi))
def cells(rows, cols=None): return Node('dom_cells', wrap(rows), wrap(rows if cols is None else cols))
def points(rows, cols=None): return cells(rows, cols)
def subsets(D, size=None): return Node('dom_subsets', wrap(D), wrap(size))
def sequences(symbols, n): return Node('dom_sequences', wrap(symbols), wrap(n))
def tuples(*Ds): return Node('dom_tuples', *[wrap(d) for d in Ds])
def permutations(D): return Node('dom_permutations', wrap(D))
def functions(D, C): return Node('dom_functions', wrap(D), wrap(C))
def colourings(D, k): return Node('dom_colourings', wrap(D), wrap(k))
def setof(x, D, cond): return Node('setof', x, wrap(D), wrap(cond))
def image(x, D, t): return Node('image', x, wrap(D), wrap(t))
def member(x, S): return Node('member', wrap(x), wrap(S))
def card(S): return Node('card', wrap(S))
def count(x, D, cond=True): return Node('count', x, wrap(D), wrap(cond))
def total(x, D, t, cond=True): return Node('total', x, wrap(D), wrap(t), wrap(cond))
def maximum(x, D, t, cond=True): return Node('maximum', x, wrap(D), wrap(t), wrap(cond))
def minimum(x, D, t, cond=True): return Node('minimum', x, wrap(D), wrap(t), wrap(cond))
def exists(x, D, cond): return Node('exists', x, wrap(D), wrap(cond))
def forall(x, D, cond): return Node('forall', x, wrap(D), wrap(cond))
def if_(c, a, b): return Node('if', wrap(c), wrap(a), wrap(b))
def named(label, t):
    """Give any sub-term a name (V109). Evaluation ignores the name; the engine records it as a named object."""
    return Node('named', Node('const', label), wrap(t))
def opaque(fn, *args): return Node('opaque', Node('const', fn), *[wrap(a) for a in args])
def And(*xs):
    t = wrap(xs[0])
    for x in xs[1:]: t = Node('and', t, wrap(x))
    return t
def Or(*xs):
    t = wrap(xs[0])
    for x in xs[1:]: t = Node('or', t, wrap(x))
    return t
def Not(x): return Node('not', wrap(x))

VOCABULARY = dict(param=param, var=var, integers=integers, reals=reals, cells=cells, points=points, subsets=subsets, sequences=sequences,
                  tuples=tuples, permutations=permutations, functions=functions, colourings=colourings, setof=setof,
                  image=image, member=member, card=card, count=count, total=total, maximum=maximum, minimum=minimum,
                  exists=exists, forall=forall, if_=if_, named=named, opaque=opaque, And=And, Or=Or, Not=Not, math=math)

BINDERS = ('setof', 'image', 'count', 'total', 'maximum', 'minimum', 'exists', 'forall')
PROBLEM_KINDS = {'count': 'count', 'total': 'sum', 'maximum': 'max', 'minimum': 'min', 'exists': 'exists',
                 'forall': 'forall', 'setof': 'all'}

# ---------------------------------------------------------------- display
INFIX = {'add': '+', 'sub': '-', 'mul': '*', 'div': '/', 'floordiv': '//', 'mod': '%', 'pow': '^', 'eq': '=',
         'ne': '!=', 'lt': '<', 'le': '<=', 'and': '&', 'or': '|'}
def show(t, depth=0):
    if not isinstance(t, Node): return repr(t)
    o, a = t.op, t.args
    if o == 'const':
        v = a[0]; return v.__name__ if callable(v) else repr(v)
    if o in ('param', 'var'): return a[0]
    if o in INFIX: return f'({show(a[0])} {INFIX[o]} {show(a[1])})'
    if o == 'not': return f'~{show(a[0])}'
    if o == 'neg': return f'-{show(a[0])}'
    if o == 'index': return f'{show(a[0])}[{show(a[1])}]'
    if o in BINDERS:
        rest = ', '.join(show(x) for x in a[2:])
        return f'{o}({show(a[0])} in {show(a[1])}: {rest})'
    if o == 'opaque': return f'{show(a[0])}({", ".join(show(x) for x in a[1:])})'
    return f'{o.replace("dom_", "")}({", ".join(show(x) for x in a)})'

# ---------------------------------------------------------------- traversal (used by the verbs and by naming)
def walk(t):
    yield t
    for x in t.args:
        if isinstance(x, Node): yield from walk(x)

def free_vars(t, bound=frozenset()):
    if t.op == 'var': return set() if t.args[0] in bound else {t.args[0]}
    if t.op in BINDERS or t.op == 'byscore':
        v = t.args[0].args[0]
        out = free_vars(t.args[1], bound)
        for x in t.args[2:]: out |= free_vars(x, bound | {v})
        return out
    out = set()
    for x in t.args:
        if isinstance(x, Node): out |= free_vars(x, bound)
    return out

def substitute(t, name, value):
    """Replace free occurrences of variable `name` by the term `value`."""
    if t.op == 'var': return value if t.args[0] == name else t
    if t.op == 'const': return t
    if t.op in BINDERS and t.args[0].args[0] == name:
        return Node(t.op, t.args[0], substitute(t.args[1], name, value), *t.args[2:])
    return Node(t.op, *[substitute(x, name, value) if isinstance(x, Node) else x for x in t.args])

# ---------------------------------------------------------------- compilation to closures
def _dom(op, vals):
    if op == 'dom_integers': return SP.integers(*vals)
    if op == 'dom_cells': return SP.cells(*vals)
    if op == 'dom_subsets':
        D, k = vals
        if isinstance(D, SP.Integers) and not D.finite and k is not None: return SP.IntSubsets(D, k)
        return SP.subsets(_finite(D), k)
    if op == 'dom_reals': return SP.reals(*vals)
    if op == 'dom_sequences': return SP.sequences(_finite(vals[0]), vals[1])
    if op == 'dom_tuples': return SP.tuples(*[d if isinstance(d, SP.Space) else _finite(d) for d in vals])
    if op == 'dom_permutations': return SP.permutations(_finite(vals[0]))
    if op == 'dom_functions': return SP.functions(_finite(vals[0]), _finite(vals[1]))
    if op == 'dom_colourings':
        D, k = vals; return SP.colourings(_finite(D), k)
    raise TermError(op)

def _finite(D):
    if isinstance(D, SP.Space):
        if not D.finite: raise TermError('an infinite domain was used where a finite one is needed')
        return list(D)
    if isinstance(D, (str, bytes)): return list(D)
    return list(D)

def _W(D):
    """Boundary counting hook (added): every generated binder loop goes through iterate()."""
    return iterate(D)

def iterate(D):
    """Iterate a domain value: a space, a finite collection, or a string of symbols."""
    return iter(D)

ARITH = {'add': lambda x, y: x + y, 'sub': lambda x, y: x - y, 'mul': lambda x, y: x * y,
         'div': lambda x, y: Fraction(x, y) if isinstance(x, int) and isinstance(y, int) else x / y,
         'floordiv': lambda x, y: x // y, 'mod': lambda x, y: x % y, 'pow': lambda x, y: x ** y,
         'eq': lambda x, y: x == y, 'ne': lambda x, y: x != y, 'lt': lambda x, y: x < y, 'le': lambda x, y: x <= y}

CACHED = ('setof', 'image', 'byscore') + tuple('dom_' + d for d in ('integers', 'reals', 'cells', 'subsets', 'sequences', 'tuples',
                                                         'permutations', 'functions', 'colourings'))

def compile_term(t):
    """Return f(env) -> value. env maps variable and parameter names to values.
    Sets and domains are remembered for each combination of the values they depend on, so a set that does not change
    while an outer variable is being enumerated is built once (the edge list of a graph, a board's cells)."""
    if t._fn is not None: return t._fn
    if t.op in CACHED:
        fv = tuple(sorted(free_vars(t) | {x.args[0] for x in walk(t) if x.op == 'param'}))
        t._fn = None
        inner = _compile(t)
        memo = {}
        def f(env):
            try: key = tuple(env[v] for v in fv)
            except KeyError: return inner(env)
            try:
                return memo[key]
            except KeyError: pass
            except TypeError: return inner(env)          # unhashable inputs: no memo
            val = inner(env)
            if isinstance(val, SP.Space) and not val.finite: return val
            if len(memo) > 4096: memo.clear()
            memo[key] = val
            return val
        t._fn = f
        return f
    return _compile(t)

def _compile(t):
    if t._fn is not None: return t._fn
    o, a = t.op, t.args
    if o == 'const':
        v = a[0]; f = lambda env: v
    elif o in ('param', 'var'):
        n = a[0]
        def f(env):
            try: return env[n]
            except KeyError: raise TermError(f'unknown name {n!r}')
    elif o in ARITH:
        g, h, op = compile_term(a[0]), compile_term(a[1]), ARITH[o]; f = lambda env: op(g(env), h(env))
    elif o == 'and':
        g, h = compile_term(a[0]), compile_term(a[1]); f = lambda env: bool(g(env)) and bool(h(env))
    elif o == 'or':
        g, h = compile_term(a[0]), compile_term(a[1]); f = lambda env: bool(g(env)) or bool(h(env))
    elif o == 'not':
        g = compile_term(a[0]); f = lambda env: not g(env)
    elif o == 'neg':
        g = compile_term(a[0]); f = lambda env: -g(env)
    elif o == 'abs':
        g = compile_term(a[0]); f = lambda env: abs(g(env))
    elif o == 'index':
        g, h = compile_term(a[0]), compile_term(a[1]); f = lambda env: g(env)[h(env)]
    elif o == 'tuple':
        gs = [compile_term(x) for x in a]; f = lambda env: tuple(g(env) for g in gs)
    elif o == 'member':
        g, h = compile_term(a[0]), compile_term(a[1]); f = lambda env: g(env) in h(env)
    elif o == 'singleton':
        g = compile_term(a[0]); f = lambda env: frozenset((g(env),))
    elif o == 'card':
        g = compile_term(a[0]); f = lambda env: len(g(env))
    elif o == 'if':
        c, g, h = map(compile_term, a); f = lambda env: g(env) if c(env) else h(env)
    elif o == 'opaque':
        fn = a[0].args[0]; gs = [compile_term(x) for x in a[1:]]; f = lambda env: fn(*[g(env) for g in gs])
    elif o == 'named':
        f = compile_term(a[1])
    elif o.startswith('dom_'):
        gs = [compile_term(x) for x in a]; f = lambda env, o=o: _dom(o, [g(env) for g in gs])
    elif o in BINDERS:
        name = a[0].args[0]; D = compile_term(a[1]); rest = [compile_term(x) for x in a[2:]]
        def each(env):
            e = dict(env)
            for x in iterate(D(env)):
                e[name] = x; yield x, e
        if o == 'setof':
            c = rest[0]; f = lambda env: frozenset(x for x, e in each(env) if c(e))
        elif o == 'image':
            g = rest[0]; f = lambda env: frozenset(g(e) for x, e in each(env))
        elif o == 'count':
            c = rest[0]; f = lambda env: sum(1 for x, e in each(env) if c(e))
        elif o == 'total':
            g, c = rest; f = lambda env: sum(g(e) for x, e in each(env) if c(e))
        elif o in ('maximum', 'minimum'):
            g, c = rest; pick = max if o == 'maximum' else min
            def f(env, g=g, c=c, pick=pick):
                vals = [g(e) for x, e in each(env) if c(e)]
                return pick(vals) if vals else None
        elif o == 'exists':
            c = rest[0]; f = lambda env: any(c(e) for x, e in each(env))
        elif o == 'forall':
            c = rest[0]; f = lambda env: all(c(e) for x, e in each(env))
    else:
        raise TermError(f'unknown term {o}')
    if t.op not in CACHED: t._fn = f
    return f

def evaluate(t, env):
    return compile_term(t)(env)

# ---------------------------------------------------------------- code generation (fast evaluation; the tree is unchanged)
_PYOP = {'add': '+', 'sub': '-', 'mul': '*', 'floordiv': '//', 'mod': '%', 'pow': '**', 'eq': '==', 'ne': '!=',
         'lt': '<', 'le': '<='}

def _div(x, y):
    return Fraction(x, y) if isinstance(x, int) and isinstance(y, int) else x / y

def _finite_static(D):
    """A domain term with no unbounded integer range in it (so it can be listed and sorted)."""
    for x in walk(D):
        if x.op == 'dom_reals': return False
        if x.op == 'dom_integers' and any(isinstance(b, Node) and b.op == 'const' and b.args[0] is None for b in x.args[:2]):
            return False
    return True

def _best(vals, pick):
    return pick(vals) if vals else None

class _Gen:
    def __init__(self, skip=None):
        self.consts = []; self.cached = []; self.skip = skip; self.bounders = []
    def const(self, v):
        self.consts.append(v); return f'_K[{len(self.consts) - 1}]'
    def name(self, kind, n): return f'{kind}_{n}'
    def expr(self, t, bound):
        o, a = t.op, t.args
        if o == 'const': return self.const(a[0])
        if o == 'param': return self.name('p', a[0])
        if o == 'var': return self.name('v', a[0])
        if o in _PYOP: return f'({self.expr(a[0], bound)} {_PYOP[o]} {self.expr(a[1], bound)})'
        if o == 'div': return f'_div({self.expr(a[0], bound)}, {self.expr(a[1], bound)})'
        if o == 'and': return f'(bool({self.expr(a[0], bound)}) and bool({self.expr(a[1], bound)}))'
        if o == 'or': return f'(bool({self.expr(a[0], bound)}) or bool({self.expr(a[1], bound)}))'
        if o == 'not': return f'(not {self.expr(a[0], bound)})'
        if o == 'neg': return f'(-{self.expr(a[0], bound)})'
        if o == 'abs': return f'abs({self.expr(a[0], bound)})'
        if o == 'index': return f'{self.expr(a[0], bound)}[{self.expr(a[1], bound)}]'
        if o == 'tuple': return '(' + ''.join(self.expr(x, bound) + ', ' for x in a) + ')'
        if o == 'member': return f'({self.expr(a[0], bound)} in {self.expr(a[1], bound)})'
        if o == 'card': return f'len({self.expr(a[0], bound)})'
        if o == 'singleton': return f'frozenset(({self.expr(a[0], bound)},))'
        if o == 'if': return f'({self.expr(a[1], bound)} if {self.expr(a[0], bound)} else {self.expr(a[2], bound)})'
        if o == 'opaque': return f'{self.const(a[0].args[0])}(' + ', '.join(self.expr(x, bound) for x in a[1:]) + ')'
        if o == 'named': return self.expr(a[1], bound)
        if o in CACHED and t is not self.skip and not (free_vars(t) & bound):
            # a set or domain that does not depend on any variable bound around it: build once per parameter values
            fv = sorted(free_vars(t)); ps = sorted({x.args[0] for x in walk(t) if x.op == 'param'})
            fn = _memo_fn(t, fv, ps); self.cached.append(fn)
            args = [self.name('v', v) for v in fv] + [self.name('p', p) for p in ps]
            return f'_C[{len(self.cached) - 1}](' + ', '.join(args) + ')'
        if o.startswith('dom_'):
            return f'_dom({o!r}, [' + ', '.join(self.expr(x, bound) for x in a) + '])'
        if o == 'byscore':      # (score, object) pairs of a domain, best score first (built once, see ordering by score)
            v = self.name('v', a[0].args[0]); inner = bound | {a[0].args[0]}
            return (f'sorted([(({self.expr(a[2], inner)}), {v}) for {v} in {self.expr(a[1], bound)}], '
                    f'key=lambda _p: _p[0], reverse={a[3].args[0]!r})')
        if o in BINDERS:
            v = self.name('v', a[0].args[0]); D = self.expr(a[1], bound); inner = bound | {a[0].args[0]}
            if o == 'setof': return f'frozenset({v} for {v} in _W({D}) if {self.expr(a[2], inner)})'
            if o == 'image': return f'frozenset({self.expr(a[2], inner)} for {v} in _W({D}))'
            if o == 'count': return f'sum(1 for {v} in _W({D}) if {self.expr(a[2], inner)})'
            if o == 'total': return f'sum({self.expr(a[2], inner)} for {v} in _W({D}) if {self.expr(a[3], inner)})'
            if o in ('maximum', 'minimum') and not (free_vars(a[1]) & bound) and free_vars(a[2]) <= {a[0].args[0]} \
                    and a[1].op in CACHED and _finite_static(a[1]):
                # ordering by score: when neither the domain nor the score depends on outer variables, visit the objects
                # best score first and stop at the first that satisfies the condition (exact, not a heuristic)
                key = Node('byscore', a[0], a[1], a[2], Node('const', o == 'maximum'))
                pairs = self.expr(key, bound)
                return f'next((_s for _s, {v} in _W({pairs}) if {self.expr(a[3], inner)}), None)'
            if o in ('maximum', 'minimum'):
                return f'_best([{self.expr(a[2], inner)} for {v} in _W({D}) if {self.expr(a[3], inner)}], {"max" if o == "maximum" else "min"})'
            if o in ('exists', 'forall') and not _finite_static(a[1]):
                # V108: an unbounded inner search is closed by a limit read off the condition, or budgeted (dovetailing)
                from .unbsearch import Bounder
                self.bounders.append(Bounder(a[0].args[0], None, a[2]))
                names = sorted(free_vars(a[2]) - {a[0].args[0]})
                ps = sorted({x.args[0] for x in walk(a[2]) if x.op == 'param'})
                env = '{' + ', '.join([f'{n!r}: {self.name("v", n)}' for n in names] + [f'{q!r}: {self.name("p", q)}' for q in ps]) + '}'
                return f'_UNB({o!r}, {D}, lambda {v}: {self.expr(a[2], inner)}, _B[{len(self.bounders) - 1}], {env})'
            if o == 'exists': return f'any({self.expr(a[2], inner)} for {v} in _W({D}))'
            if o == 'forall': return f'all({self.expr(a[2], inner)} for {v} in _W({D}))'
        raise TermError(f'cannot generate code for {o}')

def _make(t, argnames, bound=frozenset(), skip=None):
    g = _Gen(skip); body = g.expr(t, bound)
    src = 'def _f(' + ', '.join(argnames) + '):\n    return ' + body + '\n'
    from .unbsearch import unbounded as _UNB
    ns = dict(_W=_W, _K=g.consts, _C=g.cached, _div=_div, _best=_best, _dom=_dom, frozenset=frozenset, Fraction=Fraction,
              _B=g.bounders, _UNB=_UNB)
    exec(compile(src, '<term>', 'exec'), ns)
    return ns['_f'], src

def _memo_fn(t, fv, ps):
    f, _ = _make(t, [f'v_{v}' for v in fv] + [f'p_{p}' for p in ps], bound=frozenset(fv), skip=t)
    memo = {}
    def m(*args):
        try: return memo[args]
        except KeyError: pass
        except TypeError: return f(*args)
        val = f(*args)
        if isinstance(val, SP.Space) and not val.finite: return val
        if len(memo) > 4096: memo.clear()
        memo[args] = val
        return val
    return m

def fast(t):
    """Compile a term into a Python function f(env) through generated code."""
    fv = sorted(free_vars(t)); ps = sorted({x.args[0] for x in walk(t) if x.op == 'param'})
    f, src = _make(t, [f'v_{v}' for v in fv] + [f'p_{p}' for p in ps], bound=frozenset(fv))
    def g(env): return f(*[env[v] for v in fv], *[env[p] for p in ps])
    g.source = src
    return g

# ---------------------------------------------------------------- plain-data form (for the library file and between processes)
def to_data(t):
    if not isinstance(t, Node): return ['lit', repr(t)]
    if t.op == 'const':
        v = t.args[0]
        if callable(v): return ['const', 'fn:' + getattr(v, '__name__', 'f')]
        try:
            import json; json.dumps(v); return ['const', v]
        except Exception: return ['const', repr(v)]
    return [t.op] + [to_data(x) if isinstance(x, Node) else ['lit', x if isinstance(x, (int, str)) else repr(x)] for x in t.args]

def from_data(d):
    op = d[0]
    if op == 'lit': return d[1]
    if op == 'const': return Node('const', tuple(d[1]) if isinstance(d[1], list) else d[1])
    if op in ('param', 'var'): return Node(op, d[1] if not isinstance(d[1], list) else from_data(d[1]))
    return Node(op, *[from_data(x) for x in d[1:]])
