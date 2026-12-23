"""The engine's own copy of the steps/v1 statement language: polynomials, formulas and the translation of claims.

The boundary has its own (boundary/steps.py) and the engine never imports it. Proofs the engine writes with this
module are checked there; if the two ever disagree about a formula, the proof simply fails to check.
"""
import ast
from fractions import Fraction

KIND = 'steps/v1'
MAX_TERMS = 20000
MAX_DEGREE = 64
MAX_BITS = 4096
MAX_WORK = 10**12


class Bad(Exception):
    """Raised inside a rule; turned into a Failed report for the step being checked."""


def need(ok, why):
    if not ok:
        raise Bad(why)


# ---------------------------------------------------------------- polynomials
# A polynomial is a dict {monomial: Fraction}; a monomial is a sorted tuple of (variable, exponent) pairs.

class Meter:
    def __init__(self, limit=MAX_WORK):
        self.left = limit

    def pay(self, n=1):
        self.left -= n
        need(self.left >= 0, 'proof check too costly')


def tidy(p):
    p = {m: c for m, c in p.items() if c}
    need(len(p) <= MAX_TERMS, 'too many terms')
    for m, c in p.items():
        need(sum(k for _, k in m) <= MAX_DEGREE, 'degree too large')
        need(c.numerator.bit_length() <= MAX_BITS and c.denominator.bit_length() <= MAX_BITS, 'number too large')
    return p


def const(v):
    return tidy({(): Fraction(v)})


def var(x):
    return {((x, 1),): Fraction(1)}


def add(p, q, k=1):
    out = dict(p)
    for m, c in q.items():
        out[m] = out.get(m, 0)+k*c
    return tidy(out)


def mono_times(a, b):
    d = dict(a)
    for x, k in b:
        d[x] = d.get(x, 0)+k
    return tuple(sorted(d.items()))


def times(p, q, meter):
    meter.pay(1+len(p)*len(q))
    out = {}
    for a, c in p.items():
        for b, d in q.items():
            m = mono_times(a, b)
            out[m] = out.get(m, 0)+c*d
    return tidy(out)


def power(p, k, meter):
    out = const(1)
    for _ in range(k):
        out = times(out, p, meter)
    return out


def variables(p):
    return {x for m in p for x, _ in m}


def integral(p):
    return all(c.denominator == 1 for c in p.values())


def substitute(p, x, t, meter):
    """p with the polynomial t in place of the variable x."""
    out = {}
    for m, c in p.items():
        k = dict(m).get(x, 0)
        rest = {tuple((y, e) for y, e in m if y != x): c}
        if k:
            rest = times(rest, power(t, k, meter), meter)
        out = add(out, rest)
    return out


def evaluate(p, env):
    total = Fraction(0)
    for m, c in p.items():
        term = c
        for x, k in m:
            term *= env[x]**k
        total += term
    return total


def parse(text, fractions=False):
    """A polynomial from text: integers (and a/b fractions when allowed), names, + - * and ** by a constant."""
    need(type(text) is str and len(text) <= 100_000, 'polynomial must be text')
    try:
        node = ast.parse(text, mode='eval').body
    except SyntaxError:
        raise Bad('unreadable polynomial')
    meter = Meter()

    def go(n):
        meter.pay()
        if isinstance(n, ast.Constant) and type(n.value) is int:
            return const(n.value)
        if isinstance(n, ast.Name):
            need(n.id.isidentifier() and not n.id.startswith('_'), 'bad name')
            return var(n.id)
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.USub, ast.UAdd)):
            p = go(n.operand)
            return {m: -c for m, c in p.items()} if isinstance(n.op, ast.USub) else p
        if isinstance(n, ast.BinOp):
            if isinstance(n.op, ast.Pow):
                need(isinstance(n.right, ast.Constant) and type(n.right.value) is int and 0 <= n.right.value <= MAX_DEGREE,
                     'bad exponent')
                return power(go(n.left), n.right.value, meter)
            if isinstance(n.op, ast.Div) and fractions:
                a, b = go(n.left), go(n.right)
                need(set(b) <= {()} and b.get((), 0) != 0, 'division only by a nonzero constant')
                return {m: c/b[()] for m, c in a.items()}
            a, b = go(n.left), go(n.right)
            if isinstance(n.op, ast.Add):
                return add(a, b)
            if isinstance(n.op, ast.Sub):
                return add(a, b, -1)
            if isinstance(n.op, ast.Mult):
                return times(a, b, meter)
        raise Bad('unsupported polynomial syntax')
    p = go(node)
    need(fractions or integral(p), 'coefficients must be integers')
    return tidy(p)


def show_poly(p):
    if not p:
        return '0'
    parts = []
    for m, c in sorted(p.items(), key=lambda t: (-sum(k for _, k in t[0]), t[0])):
        body = '*'.join(x if k == 1 else f'{x}**{k}' for x, k in m)
        num = str(c) if c.denominator == 1 else f'({c})'
        parts.append(num if not body else (body if c == 1 else f'-{body}' if c == -1 else f'{num}*{body}'))
    return ' + '.join(parts).replace('+ -', '- ')


def frozen(p):
    return tuple(sorted(p.items()))


def thaw(t):
    return dict(t)


def signed(p):
    """p or -p, whichever has a positive leading coefficient: p = 0 and -p = 0 say the same."""
    if not p:
        return p
    lead = max(p)
    return p if p[lead] > 0 else {m: -c for m, c in p.items()}


# ---------------------------------------------------------------- formulas
# Internally a formula is a tuple: ('ge', P) ('eq', P) ('ne', P) with P a frozen polynomial, ('true',), ('false',),
# ('and', f, g) ('or', f, g) ('not', f) ('implies', f, g), ('forall' | 'exists', x, lo, hi, f) with lo, hi frozen or None.

ATOMS = ('ge', 'eq', 'ne')
QUANTS = ('forall', 'exists')


def atom(kind, p):
    p = tidy(p)
    need(integral(p), 'atoms need integer coefficients')
    if kind in ('eq', 'ne'):
        p = signed(p)
    return (kind, frozen(p))


def formula(x):
    """A formula from its JSON form, checked and normalised."""
    need(type(x) is list and x and type(x[0]) is str, 'malformed formula')
    k = x[0]
    if k in ATOMS:
        need(len(x) == 2, 'malformed atom')
        return atom(k, parse(x[1]))
    if k in ('true', 'false'):
        need(len(x) == 1, 'malformed constant')
        return (k,)
    if k in ('and', 'or', 'implies'):
        need(len(x) == 3, 'malformed connective')
        return (k, formula(x[1]), formula(x[2]))
    if k == 'not':
        need(len(x) == 2, 'malformed negation')
        return (k, formula(x[1]))
    if k in QUANTS:
        need(len(x) == 5 and type(x[1]) is str and x[1].isidentifier(), 'malformed quantifier')
        lo = None if x[2] is None else frozen(parse(x[2]))
        hi = None if x[3] is None else frozen(parse(x[3]))
        for end in (lo, hi):
            need(end is None or x[1] not in variables(thaw(end)), 'a range may not mention its own variable')
        return (k, x[1], lo, hi, formula(x[4]))
    raise Bad('unknown formula '+k)


def free(f):
    k = f[0]
    if k in ATOMS:
        return variables(thaw(f[1]))
    if k in ('true', 'false'):
        return set()
    if k in QUANTS:
        ends = set().union(*(variables(thaw(e)) for e in f[2:4] if e is not None))
        return ends | (free(f[4])-{f[1]})
    return set().union(*(free(g) for g in f[1:]))


def subst(f, x, t, meter):
    """f with the polynomial t in place of the free variable x. Refuses to capture a variable of t."""
    k = f[0]
    if k in ATOMS:
        return atom(k, substitute(thaw(f[1]), x, t, meter))
    if k in ('true', 'false'):
        return f
    if k in QUANTS:
        y, lo, hi, body = f[1:]
        lo2 = None if lo is None else frozen(substitute(thaw(lo), x, t, meter))
        hi2 = None if hi is None else frozen(substitute(thaw(hi), x, t, meter))
        if y == x:
            return (k, y, lo2, hi2, body)
        need(y not in variables(t) or x not in free(body), 'substitution would capture a variable')
        return (k, y, lo2, hi2, subst(body, x, t, meter))
    return (k,)+tuple(subst(g, x, t, meter) for g in f[1:])


def bounds(x, lo, hi):
    """The hypotheses saying lo <= x <= hi."""
    out = []
    if lo is not None:
        out.append(atom('ge', add(var(x), thaw(lo), -1)))
    if hi is not None:
        out.append(atom('ge', add(thaw(hi), var(x), -1)))
    return out


def text(f):
    """A formula back in its JSON form."""
    k = f[0]
    if k in ATOMS:
        return [k, show_poly(thaw(f[1]))]
    if k in ('true', 'false'):
        return [k]
    if k in QUANTS:
        return [k, f[1], None if f[2] is None else show_poly(thaw(f[2])),
                None if f[3] is None else show_poly(thaw(f[3])), text(f[4])]
    return [k]+[text(g) for g in f[1:]]


# ---------------------------------------------------------------- claims in the problem language

def translate(term, params=None):
    """A claim in the problem language as a formula, when it uses only polynomial comparisons, And, Or, Not,
    quantifiers over integers(lo, hi), and p % k or p // k for a positive constant k. Returns None otherwise.

    A comparison containing p % k (or p // k) becomes: for every q and every r with 0 <= r <= k - 1, if p = k*q + r
    then the comparison with r (or q) in its place. Integer division has exactly one such q and r, so this says the
    same thing."""
    params = params or {}
    try:
        root = ast.parse(term, mode='eval').body
    except SyntaxError:
        return None
    meter = Meter()
    taken = {n.id for n in ast.walk(root) if isinstance(n, ast.Name)}
    pending = []                     # (q, r, p, k) introduced by % and // inside the current comparison
    count = [0]

    def division(n):
        """p % k or p // k for a positive integer constant k: a quotient q and remainder r with p = k*q + r and
        0 <= r <= k - 1. The comparison holding them is wrapped in for-alls over q and r (see compare)."""
        p, d = num(n.left), num(n.right)
        if not (set(d) <= {()} and d.get((), 0) > 0):
            raise Bad('only division by a positive constant')
        k = int(d[()])
        for q, r, p2, k2 in pending:
            if p2 == p and k2 == k:
                break
        else:
            while True:
                count[0] += 1
                q, r = f'quo{count[0]}', f'rem{count[0]}'
                if q not in taken and r not in taken:
                    break
            pending.append((q, r, p, k))
        return var(r) if isinstance(n.op, ast.Mod) else var(q)

    def compare(make):
        """An atom, wrapped as forall q, forall r in 0..k-1: p = k*q + r implies the atom, for each division in it."""
        start = len(pending)
        f = make()
        for q, r, p, k in reversed(pending[start:]):
            e = atom('eq', add(add(p, {((q, 1),): Fraction(k)}, -1), var(r), -1))
            f = ('forall', q, None, None, ('forall', r, frozen(const(0)), frozen(const(k-1)), ('implies', e, f)))
        del pending[start:]
        return f

    def num(n):
        meter.pay()
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Mod, ast.FloorDiv)):
            return division(n)
        if isinstance(n, ast.Constant) and type(n.value) is int:
            return const(n.value)
        if isinstance(n, ast.Name):
            return const(params[n.id]) if n.id in params else var(n.id)
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            return {m: -c for m, c in num(n.operand).items()}
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Add, ast.Sub, ast.Mult)):
            a, b = num(n.left), num(n.right)
            return add(a, b) if isinstance(n.op, ast.Add) else add(a, b, -1) if isinstance(n.op, ast.Sub) \
                else times(a, b, meter)
        if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Pow) and isinstance(n.right, ast.Constant) \
                and type(n.right.value) is int and 0 <= n.right.value <= MAX_DEGREE:
            return power(num(n.left), n.right.value, meter)
        raise Bad('outside the polynomial fragment')

    def end(n):
        if isinstance(n, ast.Constant) and n.value is None:
            return None
        return frozen(num(n))

    def go(n):
        meter.pay()
        if isinstance(n, ast.Constant) and type(n.value) is bool:
            return ('true',) if n.value else ('false',)
        if isinstance(n, ast.Compare) and len(n.ops) == 1:
            return compare(lambda: comparison(n))
        return connective(n)

    def comparison(n):
        a, b, op = num(n.left), num(n.comparators[0]), type(n.ops[0])
        if op is ast.GtE:
            return atom('ge', add(a, b, -1))
        if op is ast.Gt:
            return atom('ge', add(add(a, b, -1), const(1), -1))
        if op is ast.LtE:
            return atom('ge', add(b, a, -1))
        if op is ast.Lt:
            return atom('ge', add(add(b, a, -1), const(1), -1))
        if op is ast.Eq:
            return atom('eq', add(a, b, -1))
        if op is ast.NotEq:
            return atom('ne', add(a, b, -1))
        raise Bad('unsupported comparison')

    def connective(n):
        if isinstance(n, ast.BoolOp):
            parts = [go(v) for v in n.values]
            out = parts[-1]
            for p in reversed(parts[:-1]):
                out = ('and' if isinstance(n.op, ast.And) else 'or', p, out)
            return out
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Not):
            return ('not', go(n.operand))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            name, args = n.func.id, n.args
            if name in ('And', 'Or') and args:
                parts = [go(a) for a in args]
                out = parts[-1]
                for p in reversed(parts[:-1]):
                    out = (name.lower(), p, out)
                return out
            if name == 'Not' and len(args) == 1:
                return ('not', go(args[0]))
            if name in QUANTS and len(args) == 3 and isinstance(args[0], ast.Name):
                dom = args[1]
                if isinstance(dom, ast.Call) and isinstance(dom.func, ast.Name) and dom.func.id == 'integers' \
                        and len(dom.args) == 2:
                    x = args[0].id
                    lo, hi = end(dom.args[0]), end(dom.args[1])
                    for e in (lo, hi):
                        if e is not None and x in variables(thaw(e)):
                            raise Bad('range mentions its own variable')
                    return (name, x, lo, hi, go(args[2]))
        raise Bad('outside the polynomial fragment')
    try:
        return go(root)
    except (Bad, KeyError, RecursionError):
        return None



def nonnegative_vars(facts):
    """Variables v with the fact v >= 0 among the given formulas."""
    out = set()
    for f in facts:
        if f[0] == 'ge':
            p = thaw(f[1])
            if len(p) == 1:
                (m, c), = p.items()
                if c > 0 and len(m) == 1 and m[0][1] == 1:
                    out.add(m[0][0])
    return out


def evidently(p, signs):
    """Every coefficient nonnegative and every variable with an odd exponent known to be nonnegative."""
    for m, c in p.items():
        if c < 0:
            return f'negative coefficient on {show_poly({m: Fraction(1)})}'
        for x, k in m:
            if k % 2 and x not in signs:
                return f'{x} has an odd exponent and is not known to be nonnegative'
    return None


