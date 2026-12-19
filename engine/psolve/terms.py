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
Opaque callback constructor excluded from V211.

Only archived syntax and lexical substitution are present; no evaluation.
"""
from fractions import Fraction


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
                  exists=exists, forall=forall, if_=if_, named=named, And=And, Or=Or, Not=Not)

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

def names(t):
    """All variable/parameter names, including bound names (for freshness)."""
    return {u.args[0] for u in walk(t) if u.op in ('var', 'param')}


def fresh_name(used, prefix='_fresh'):
    i = 0
    while f'{prefix}{i}' in used: i += 1
    result = f'{prefix}{i}'
    used.add(result)
    return result


def substitute_many(t, replacements):
    """Simultaneous, capture-avoiding substitution of free variables.

    Domains are outside their binder's scope. Replacement terms are not
    recursively substituted. Alpha-renaming is local and uses unused names.
    """
    replacements = {k: wrap(v) for k, v in replacements.items()}
    used = names(t) | set(replacements)
    for v in replacements.values(): used |= names(v)

    def go(u, repl):
        if not isinstance(u, Node) or not repl: return u
        if u.op == 'var': return repl.get(u.args[0], u)
        if u.op in ('const', 'param'): return u
        if u.op in BINDERS or u.op == 'byscore':
            binder, domain, *body = u.args
            name = binder.args[0]
            dom = go(domain, repl)
            inner = {k: v for k, v in repl.items() if k != name}
            # Only substitutions that can actually occur under this binder matter.
            free = set().union(*(free_vars(x) for x in body if isinstance(x, Node)))
            active = {k: v for k, v in inner.items() if k in free}
            if any(name in free_vars(v) for v in active.values()):
                nv = fresh_name(used)
                body = [go(x, {name: var(nv)}) for x in body]
                binder = var(nv)
            return Node(u.op, binder, dom, *[go(x, inner) for x in body])
        return Node(u.op, *[go(x, repl) for x in u.args])
    return go(t, replacements)


def substitute(t, name, value):
    return substitute_many(t, {name: value})

