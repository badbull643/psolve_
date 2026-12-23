"""Check a proof as a chain of steps, each verified on its own. See docs/STEPS.md.

A proof is {"kind": "steps/v1", "steps": [...]}. Each step is a sequent: from the hypotheses `given`, the formula
`show` follows by the rule `by`, using the earlier steps named in `from` and the arguments in `use`. A premise may be
used when its hypotheses are among those the rule allows. The last step must have no hypotheses and show the claim,
or its negation.

Variables range over the integers. Nothing here imports the engine, and nothing about how a proof was found is
trusted: every rule below is the whole of what it accepts.
"""
import ast
from fractions import Fraction
from itertools import product

from .certificate import Rejected

KIND = 'steps/v1'
MAX_STEPS = 50_000
MAX_TERMS = 2000
MAX_DEGREE = 64
MAX_BITS = 4096
MAX_WORK = 20_000_000
MAX_COMPUTE = 200_000          # points one compute step may evaluate
MAX_RESIDUES = 1024


class Failed(Rejected):
    """A step that does not check. `report` says which step, why, and a witness when one was found."""
    def __init__(self, report):
        super().__init__(f"step {report.get('step')}: {report.get('why')}")
        self.report = report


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


# ---------------------------------------------------------------- the rules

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


def monomial(text_):
    p = parse(text_)
    need(len(p) == 1 and next(iter(p.values())) == 1, 'expected a monomial')
    return next(iter(p))


class Checker:
    def __init__(self):
        self.meter = Meter()
        self.proved = {}             # id -> (given set, show)

    def premise(self, ref, allowed):
        need(type(ref) is str and ref in self.proved, f'unknown premise {ref}')
        given, show = self.proved[ref]
        missing = given-allowed
        if missing:
            raise Bad(f'premise {ref} uses a hypothesis this step does not have: {text(next(iter(missing)))}')
        return show

    def available(self, G, refs, f):
        """f is a hypothesis, or one of the named premises (with hypotheses among G) shows it."""
        return f in G or any(self.premise(r, G) == f for r in refs)

    def check(self, step):
        need(type(step) is dict and type(step.get('id')) is str, 'a step needs an id')
        need(step['id'] not in self.proved, 'duplicate id')
        G = frozenset(formula(g) for g in step.get('given', []))
        phi = formula(step.get('show'))
        refs = step.get('from', [])
        need(type(refs) is list, 'from must be a list')
        use = step.get('use', {})
        need(type(use) is dict, 'use must be an object')
        rule = step.get('by')
        fn = getattr(self, 'rule_'+str(rule), None)
        need(fn is not None, f'unknown rule {rule}')
        self.meter.pay(1+len(G)+len(refs))
        fn(G, phi, refs, use)
        self.proved[step['id']] = (G, phi)
        return G, phi

    # -- logic

    def rule_hyp(self, G, phi, refs, use):
        need(phi in G, 'not among the hypotheses')

    def rule_and(self, G, phi, refs, use):
        need(phi[0] == 'and' and len(refs) == 2, 'needs a conjunction and two premises')
        shows = [self.premise(r, G) for r in refs]
        need(sorted(map(repr, shows)) == sorted(map(repr, phi[1:])), 'premises do not show both parts')

    def rule_and_left(self, G, phi, refs, use):
        need(len(refs) == 1, 'needs one premise')
        s = self.premise(refs[0], G)
        need(s[0] == 'and' and s[1] == phi, 'premise is not a conjunction with this left part')

    def rule_and_right(self, G, phi, refs, use):
        need(len(refs) == 1, 'needs one premise')
        s = self.premise(refs[0], G)
        need(s[0] == 'and' and s[2] == phi, 'premise is not a conjunction with this right part')

    def rule_or_left(self, G, phi, refs, use):
        need(phi[0] == 'or' and len(refs) == 1 and self.premise(refs[0], G) == phi[1], 'premise is not the left part')

    def rule_or_right(self, G, phi, refs, use):
        need(phi[0] == 'or' and len(refs) == 1 and self.premise(refs[0], G) == phi[2], 'premise is not the right part')

    def rule_cases(self, G, phi, refs, use):
        need(len(refs) == 3, 'needs a disjunction and a proof from each part')
        d = self.premise(refs[0], G)
        need(d[0] == 'or', 'first premise is not a disjunction')
        for r, part in zip(refs[1:], d[1:]):
            need(self.premise(r, G | {part}) == phi, f'premise {r} does not show the conclusion')

    def rule_intro(self, G, phi, refs, use):
        need(phi[0] == 'implies' and len(refs) == 1, 'needs an implication and one premise')
        need(self.premise(refs[0], G | {phi[1]}) == phi[2], 'premise does not show the consequent')

    def rule_apply(self, G, phi, refs, use):
        need(len(refs) == 2, 'needs an implication and its antecedent')
        imp, a = self.premise(refs[0], G), self.premise(refs[1], G)
        need(imp[0] == 'implies' and imp[1] == a and imp[2] == phi, 'premises do not give this conclusion')

    def rule_not_intro(self, G, phi, refs, use):
        need(phi[0] == 'not' and len(refs) == 1, 'needs a negation and one premise')
        need(self.premise(refs[0], G | {phi[1]}) == ('false',), 'premise does not show false')

    def rule_absurd(self, G, phi, refs, use):
        need(len(refs) == 2, 'needs a formula and its negation')
        a, b = self.premise(refs[0], G), self.premise(refs[1], G)
        need(b == ('not', a) or a == ('not', b) or a == ('false',), 'premises are not contradictory')

    def rule_negate(self, G, phi, refs, use):
        """For integers, not (p >= 0) is p <= -1; not (p = 0) is p != 0; and the converses."""
        need(len(refs) == 1, 'needs one premise')
        s = self.premise(refs[0], G)
        pairs = []
        if s[0] == 'not' and s[1][0] == 'ge':
            pairs.append(atom('ge', add(const(-1), thaw(s[1][1]), -1)))
        if s[0] == 'not' and s[1][0] == 'eq':
            pairs.append(atom('ne', thaw(s[1][1])))
        if s[0] == 'ne':
            pairs.append(('not', atom('eq', thaw(s[1]))))
        if s[0] == 'ge':
            pairs.append(('not', atom('ge', add(const(-1), thaw(s[1]), -1))))
        if s[0] == 'eq':
            pairs.append(('not', atom('ne', thaw(s[1]))))
        need(phi in pairs, 'not the negation of the premise')

    def rule_lemma(self, G, phi, refs, use):
        """From a proof of f, and a proof of the conclusion that may also assume f."""
        need(len(refs) == 2, 'needs a lemma and a proof using it')
        f = self.premise(refs[0], G)
        need(self.premise(refs[1], G | {f}) == phi, 'second premise does not show the conclusion')

    def rule_equal(self, G, phi, refs, use):
        """From p >= 0 and -p >= 0, p = 0."""
        need(phi[0] == 'eq' and len(refs) == 2, 'needs an equation and two inequalities')
        a, b = self.premise(refs[0], G), self.premise(refs[1], G)
        need(a[0] == b[0] == 'ge' and add(thaw(a[1]), thaw(b[1])) == {} and atom('eq', thaw(a[1])) == phi,
             'premises are not p >= 0 and -p >= 0 for this p')

    def rule_apart(self, G, phi, refs, use):
        """From p - 1 >= 0, or from -p - 1 >= 0, p != 0."""
        need(phi[0] == 'ne' and len(refs) == 1, 'needs p != 0 and one inequality')
        s = self.premise(refs[0], G)
        need(s[0] == 'ge', 'premise is not an inequality')
        q = add(thaw(s[1]), const(1))
        need(atom('ne', q) == phi, 'premise is not p - 1 >= 0 or -p - 1 >= 0 for this p')

    def rule_generalize(self, G, phi, refs, use):
        need(phi[0] == 'forall' and len(refs) == 1, 'needs a for-all and one premise')
        x, lo, hi, body = phi[1:]
        need(all(x not in free(g) for g in G), f'{x} is not fresh: a hypothesis mentions it')
        need(self.premise(refs[0], G | set(bounds(x, lo, hi))) == body, 'premise does not show the body')

    def rule_instance(self, G, phi, refs, use):
        need(len(refs) >= 1, 'needs a for-all')
        f = self.premise(refs[0], G)
        need(f[0] == 'forall', 'first premise is not a for-all')
        t = parse(use.get('term', ''))
        x, lo, hi, body = f[1:]
        for b in bounds(x, lo, hi):
            inst = subst(b, x, t, self.meter)
            if not self.available(G, refs[1:], inst):
                raise Bad(f'the range bound {text(inst)} is not shown')
        need(subst(body, x, t, self.meter) == phi, 'conclusion is not the instance')

    def rule_witness(self, G, phi, refs, use):
        need(phi[0] == 'exists' and refs, 'needs a there-exists and premises')
        x, lo, hi, body = phi[1:]
        t = parse(use.get('term', ''))
        for f in [subst(body, x, t, self.meter)]+[subst(b, x, t, self.meter) for b in bounds(x, lo, hi)]:
            if not self.available(G, refs, f):
                raise Bad(f'{text(f)} is not shown')

    def rule_choose(self, G, phi, refs, use):
        need(len(refs) == 2, 'needs a there-exists and a proof using it')
        e = self.premise(refs[0], G)
        need(e[0] == 'exists', 'first premise is not a there-exists')
        y = use.get('name')
        need(type(y) is str and y.isidentifier(), 'needs a fresh name')
        need(y not in free(phi) and y not in free(e) and all(y not in free(g) for g in G), f'{y} is not fresh')
        x, lo, hi, body = e[1:]
        inst = [subst(body, x, var(y), self.meter)]+[subst(b, x, var(y), self.meter) for b in bounds(x, lo, hi)]
        need(self.premise(refs[1], G | set(inst)) == phi, 'second premise does not show the conclusion')

    # -- integers

    def rule_split(self, G, phi, refs, use):
        """Either p <= c or p >= c + 1, for an integer polynomial p and an integer c."""
        need(len(refs) == 2, 'needs a proof for each side')
        p = parse(use.get('poly', ''))
        c = use.get('at')
        need(type(c) is int, 'needs an integer at')
        low = atom('ge', add(const(c), p, -1))
        high = atom('ge', add(add(p, const(c), -1), const(1), -1))
        need(self.premise(refs[0], G | {low}) == phi, 'first premise does not show the conclusion')
        need(self.premise(refs[1], G | {high}) == phi, 'second premise does not show the conclusion')

    def rule_residues(self, G, phi, refs, use):
        """p = k*q + r for an integer q and one r in 0..k-1."""
        p, k, q = parse(use.get('poly', '')), use.get('k'), use.get('name')
        need(type(k) is int and 2 <= k <= MAX_RESIDUES and len(refs) == k, 'needs k from 2 and one proof per residue')
        need(type(q) is str and q.isidentifier(), 'needs a fresh name')
        need(q not in free(phi) and q not in variables(p) and all(q not in free(g) for g in G), f'{q} is not fresh')
        for r, ref in enumerate(refs):
            h = atom('eq', add(add(p, {((q, 1),): Fraction(k)}, -1), const(r), -1))
            need(self.premise(ref, G | {h}) == phi, f'premise {ref} does not show the conclusion for residue {r}')

    def rule_define(self, G, phi, refs, use):
        """Name a polynomial: a fresh y with y = t."""
        y, t = use.get('name'), parse(use.get('term', ''))
        need(len(refs) == 1 and type(y) is str and y.isidentifier(), 'needs a name, a term and one premise')
        need(y not in free(phi) and y not in variables(t) and all(y not in free(g) for g in G), f'{y} is not fresh')
        need(self.premise(refs[0], G | {atom('eq', add(var(y), t, -1))}) == phi, 'premise does not show the conclusion')

    def rule_substitute(self, G, phi, refs, use):
        """With the hypothesis x = t, a proof of the statement with t in place of x, from the hypotheses with t in
        place of x, proves it."""
        x, t = use.get('var'), parse(use.get('term', ''))
        need(len(refs) == 1 and type(x) is str and x not in variables(t), 'needs a variable, a term without it, a premise')
        need(atom('eq', add(var(x), t, -1)) in G, f'{x} = {show_poly(t)} is not a hypothesis')
        moved = {subst(g, x, t, self.meter) for g in G}
        need(self.premise(refs[0], moved) == subst(phi, x, t, self.meter), 'premise does not show the substituted statement')

    def rule_divide(self, G, phi, refs, use):
        """From k*p + c >= 0 with k >= 1, for integers p + floor(c/k) >= 0."""
        k = use.get('k')
        need(type(k) is int and k >= 1 and len(refs) == 1, 'needs k >= 1 and one premise')
        s = self.premise(refs[0], G)
        need(s[0] == 'ge', 'premise is not an inequality')
        p = thaw(s[1])
        c = p.get((), Fraction(0))
        rest = {m: v for m, v in p.items() if m}
        need(all(v.numerator % k == 0 for v in rest.values()), 'varying coefficients are not divisible by k')
        q = add({m: v/k for m, v in rest.items()}, const(c.numerator//k))
        need(phi == atom('ge', q), 'conclusion is not the divided inequality')

    def rule_induction(self, G, phi, refs, use):
        need(phi[0] == 'forall' and phi[3] is None and phi[2] is not None and len(refs) == 2,
             'needs a for-all from a start with no end, a base case and a step')
        n, a, _, body = phi[1:]
        need(self.premise(refs[0], G) == subst(body, n, thaw(a), self.meter), 'first premise is not the base case')
        step = ('forall', n, a, None, ('implies', body, subst(body, n, add(var(n), const(1)), self.meter)))
        need(self.premise(refs[1], G) == step, 'second premise is not the step')

    # -- arithmetic

    def facts(self, G, refs):
        out = set(G)
        for r in refs:
            out.add(self.premise(r, G))
        return out

    def refer(self, G, refs, ref):
        """A hypothesis by position (h0, h1, ...) in the step's list, or a premise by id."""
        if type(ref) is str and ref.startswith('h') and ref[1:].isdigit():
            ordered = self._given
            need(int(ref[1:]) < len(ordered), f'no hypothesis {ref}')
            return ordered[int(ref[1:])]
        need(ref in refs, f'{ref} is not among the premises')
        return self.premise(ref, G)

    def rule_combine(self, G, phi, refs, use):
        """r >= 0 (or r = 0, or false as -1 >= 0) when r minus the stated combination is evidently nonnegative:
        multipliers m >= 0 on hypotheses h >= 0, any multipliers on hypotheses g = 0, terms lambda * s**2."""
        facts = self.facts(G, refs)
        signs = nonnegative_vars(facts)
        if phi[0] == 'false':
            kind, r = 'ge', const(-1)
        else:
            need(phi[0] in ('ge', 'eq'), 'combine shows an inequality, an equation or false')
            kind, r = phi[0], thaw(phi[1])
        rest = dict(r)
        for ref, mult in use.get('ge', []):
            h = self.refer(G, refs, ref)
            need(h[0] == 'ge', f'{ref} is not an inequality')
            need(kind == 'ge', 'an equation can only use equations')
            m = parse(mult, fractions=True)
            bad = evidently(m, signs)
            need(bad is None, f'multiplier of {ref}: {bad}')
            rest = add(rest, times(m, thaw(h[1]), self.meter), -1)
        for ref, mult in use.get('eq', []):
            g = self.refer(G, refs, ref)
            need(g[0] == 'eq', f'{ref} is not an equation')
            rest = add(rest, times(parse(mult, fractions=True), thaw(g[1]), self.meter), -1)
        for lam, s in use.get('squares', []):
            need(kind == 'ge', 'an equation cannot use squares')
            lam = parse(lam, fractions=True)
            need(set(lam) <= {()} and lam.get((), 0) >= 0, 'a square needs a nonnegative constant weight')
            sq = parse(s, fractions=True)
            rest = add(rest, times(lam, times(sq, sq, self.meter), self.meter), -1)
        if kind == 'eq':
            need(not rest, f'not an identity: {show_poly(rest)} is left')
        else:
            bad = evidently(rest, signs)
            need(bad is None, f'remainder {show_poly(rest)}: {bad}')

    def rule_amgm(self, G, phi, refs, use):
        """sum w_i M_i - M >= 0 for monomials M_i, weights >= 0 summing to 1 whose average exponent is M's; scaled by a
        constant c >= 0. Each variable must be known nonnegative, or have an even exponent in every M_i.

        Why the second case is sound: then every M_i is nonnegative for any sign of the variables, so weighted AM-GM
        gives sum w_i M_i >= prod M_i^w_i = prod |x|^(average exponent) = |M| >= M."""
        facts = self.facts(G, refs)
        signs = nonnegative_vars(facts)
        terms = use.get('terms', [])
        need(type(terms) is list and 1 <= len(terms) <= 16, 'needs one to sixteen weighted monomials')
        target = monomial(use.get('target', ''))
        c = parse(use.get('scale', '1'), fractions=True)
        need(set(c) <= {()} and c.get((), 0) >= 0, 'scale must be a nonnegative constant')
        c = c.get((), Fraction(0))
        total, avg, poly, monos = Fraction(0), {}, {}, []
        for w, mtext in terms:
            w = parse(w, fractions=True)
            need(set(w) <= {()} and w.get((), 0) >= 0, 'weights must be nonnegative constants')
            w = w.get((), Fraction(0))
            m = monomial(mtext)
            monos.append(dict(m))
            total += w
            for x, k in m:
                avg[x] = avg.get(x, 0)+w*k
            poly = add(poly, {m: c*w})
        need(total == 1, 'weights do not sum to one')
        need({x: v for x, v in avg.items() if v} == {x: Fraction(k) for x, k in target}, 'average exponent is not the target')
        for x in set(avg) | {x for x, _ in target}:
            even = all(m.get(x, 0) % 2 == 0 for m in monos)
            need(x in signs or even, f'{x} is not known to be nonnegative and has an odd exponent in a weighted term')
        poly = add(poly, {target: c}, -1)
        need(phi == atom('ge', poly), 'conclusion is not this AM-GM inequality')

    def rule_congruence(self, G, phi, refs, use):
        """p != 0 when every non-constant coefficient is divisible by k and the constant is not."""
        k = use.get('k')
        need(type(k) is int and k >= 2, 'needs k >= 2')
        need(phi[0] == 'ne', 'congruence shows p != 0')
        p = thaw(phi[1])
        need(all(c.numerator % k == 0 for m, c in p.items() if m), 'a varying coefficient is not divisible by k')
        need(p.get((), Fraction(0)).numerator % k != 0, 'the constant is divisible by k')

    def rule_compute(self, G, phi, refs, use):
        """A statement with no free variables, every quantifier over a finite range, checked by evaluation."""
        need(not free(phi), 'compute needs a statement with no free variables')
        count = [0]

        def truth(f, env):
            k = f[0]
            if k in ATOMS:
                v = evaluate(thaw(f[1]), env)
                return v >= 0 if k == 'ge' else (v == 0 if k == 'eq' else v != 0)
            if k == 'true':
                return True
            if k == 'false':
                return False
            if k == 'not':
                return not truth(f[1], env)
            if k == 'and':
                return truth(f[1], env) and truth(f[2], env)
            if k == 'or':
                return truth(f[1], env) or truth(f[2], env)
            if k == 'implies':
                return (not truth(f[1], env)) or truth(f[2], env)
            x, lo, hi, body = f[1:]
            need(lo is not None and hi is not None, 'compute needs finite ranges')
            a, b = evaluate(thaw(lo), env), evaluate(thaw(hi), env)
            vals = []
            for v in range(int(a), int(b)+1):
                count[0] += 1
                need(count[0] <= MAX_COMPUTE, 'too many points to compute')
                vals.append(truth(body, {**env, x: Fraction(v)}))
                if (k == 'forall' and not vals[-1]) or (k == 'exists' and vals[-1]):
                    break
            return all(vals) if k == 'forall' else any(vals)
        need(truth(phi, {}), 'the statement is false')


# ---------------------------------------------------------------- witnesses for failed steps

def witness(step, reach=5, limit=20_000):
    """A small integer point where the step's atomic hypotheses hold and its conclusion does not, or None."""
    try:
        G = [formula(g) for g in step.get('given', [])]
        phi = formula(step.get('show'))
    except Bad:
        return None
    if phi[0] not in ATOMS+('false',):
        return None
    hyps = [g for g in G if g[0] in ATOMS]
    names = sorted(set().union(free(phi), *(free(g) for g in hyps)))
    if len(names) > 6:
        return None

    def holds(f, env):
        v = evaluate(thaw(f[1]), env)
        return v >= 0 if f[0] == 'ge' else (v == 0 if f[0] == 'eq' else v != 0)
    tried = 0
    for point in product(range(-reach, reach+1), repeat=len(names)):
        tried += 1
        if tried > limit:
            return None
        env = {x: Fraction(v) for x, v in zip(names, point)}
        if all(holds(g, env) for g in hyps) and (phi[0] == 'false' or not holds(phi, env)):
            return {x: v for x, v in zip(names, point)}
    return None


# ---------------------------------------------------------------- whole proofs

def check(mission, proof):
    """A report: {"ok": True, "value": True or False, "steps": n} when the last step proves the claim (True) or its
    negation (False); otherwise {"ok": False, "step": id, "rule": ..., "why": ..., "witness": ..., "proved": [ids]}."""
    if type(proof) is not dict or proof.get('kind') != KIND or type(proof.get('steps')) is not list:
        return dict(ok=False, step=None, why='not a steps/v1 proof')
    steps = proof['steps']
    if not steps or len(steps) > MAX_STEPS:
        return dict(ok=False, step=None, why='needs between 1 and %d steps' % MAX_STEPS)
    goal = translate(mission['term'], mission.get('parameters', {}))
    if goal is None:
        return dict(ok=False, step=None, why='the claim is outside the polynomial fragment')
    c = Checker()
    for step in steps:
        c._given = []
        try:
            c._given = [formula(g) for g in step.get('given', [])] if type(step) is dict else []
            G, phi = c.check(step)
        except Exception as e:                  # any malformed input rejects the step; nothing is accepted by accident
            sid = step.get('id') if type(step) is dict else None
            why = str(e) if isinstance(e, Bad) else f'malformed step ({type(e).__name__})'
            return dict(ok=False, step=sid, rule=step.get('by') if type(step) is dict else None, why=why,
                        witness=witness(step) if type(step) is dict else None, proved=list(c.proved))
    G, phi = c.proved[steps[-1]['id']]
    if G:
        return dict(ok=False, step=steps[-1]['id'], why='the last step still has hypotheses', proved=list(c.proved))
    if phi == goal:
        return dict(ok=True, value=True, steps=len(steps))
    if phi == ('not', goal):
        return dict(ok=True, value=False, steps=len(steps))
    return dict(ok=False, step=steps[-1]['id'], why='the last step is not the claim or its negation',
                proved=list(c.proved))


def prove(mission, proof):
    """True or False for the claim, or raise Failed with the report."""
    r = check(mission, proof)
    if not r['ok']:
        raise Failed(r)
    return r['value']
