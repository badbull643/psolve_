"""V105b · verbs on sequences, and naming a sequence by a defining relation built from verbs alone.

The only built-in description is CONSTANT ("all values are equal"). Everything else is constructed:
a sequence a is described by finding a composition R of verbs such that R(a) is constant. R is then a defining
relation (Daniel's naming idea, V103), and it predicts new terms by solving R(a)(N) = c for a(N).

Verbs used here (each a typed operation on sequences, i.e. functions from integers to rationals):
  transform  shift:            a -> (n -> a(n - s))
  compare    difference/ratio: (a, b) -> (n -> a(n) - b(n))  or  (n -> a(n) / b(n))
  combine    sum/product:      (a, b) -> (n -> a(n) + b(n))  or  (n -> a(n) * b(n))
  collect    partial sum/product (the reverse of difference/ratio)
  restrict   to n >= k
  repeat     apply a verb k times
Base objects: the sequence itself, the index n, and the constant 1. No polynomials, recurrences, factorials or
powers are written in: they arise as compositions (repeated differences, products of shifts, repeated products).
Return obligation: every relation is checked on terms it was not built from (held out) before it is accepted.
"""
import itertools, time
from fractions import Fraction as Fr

# ---------------------------------------------------------------- relation terms (tiny expression trees over sequences)
class R:
    """A relation term: a sequence-valued expression over the unknown sequence 'a', 'n' and constants."""
    def __init__(self, op, *args): self.op, self.args = op, args
    def __repr__(self): return show(self)
    def size(self): return 1 + sum(x.size() for x in self.args if isinstance(x, R))

A = R('a'); N = R('n'); ONE = R('one')
def shift(x, s=1): return R('shift', x, s)
def diff(x, y): return R('sub', x, y)
def ratio(x, y): return R('div', x, y)
def plus(x, y): return R('add', x, y)
def times(x, y): return R('mul', x, y)
def psum(x): return R('psum', x)
def pprod(x): return R('pprod', x)

def show(r):
    o, a = r.op, r.args
    if o == 'a': return 'a(n)'
    if o == 'n': return 'n'
    if o == 'one': return '1'
    if o == 'shift': return show(a[0]).replace('(n)', f'(n-{a[1]})') if a[0].op == 'a' else f'shift[{a[1]}]({show(a[0])})'
    if o == 'sub': return f'({show(a[0])} - {show(a[1])})'
    if o == 'div': return f'({show(a[0])} / {show(a[1])})'
    if o == 'add': return f'({show(a[0])} + {show(a[1])})'
    if o == 'mul': return f'({show(a[0])} * {show(a[1])})'
    if o == 'psum': return f'sum_k<=n {show(a[0])}'
    if o == 'pprod': return f'prod_k<=n {show(a[0])}'
    return o

def ev(r, a, n, memo=None):
    """Value of relation r at index n, given the sequence a (a dict); raises KeyError if out of range."""
    o, x = r.op, r.args
    if o == 'a': return a[n]
    if o == 'n': return Fr(n)
    if o == 'one': return Fr(1)
    if o == 'shift': return ev(x[0], a, n - x[1])
    if o == 'sub': return ev(x[0], a, n) - ev(x[1], a, n)
    if o == 'add': return ev(x[0], a, n) + ev(x[1], a, n)
    if o == 'mul': return ev(x[0], a, n) * ev(x[1], a, n)
    if o == 'div':
        d = ev(x[1], a, n)
        if d == 0: raise ZeroDivisionError
        return ev(x[0], a, n) / d
    if o in ('psum', 'pprod'):
        lo = min(a); tot = Fr(0) if o == 'psum' else Fr(1)
        for k in range(lo, n + 1):
            v = ev(x[0], a, k)
            tot = tot + v if o == 'psum' else tot * v
        return tot
    raise ValueError(o)

def values(r, a, ks):
    out = {}
    for k in ks:
        try: out[k] = ev(r, a, k)
        except (KeyError, ZeroDivisionError, OverflowError): pass
    return out

# ---------------------------------------------------------------- the generator: compositions of verbs, smallest first
def candidates(max_size=7, max_shift=4):
    """Relation terms built from verbs, in increasing size. Each mentions the unknown sequence a."""
    base = [A] + [shift(A, s) for s in range(1, max_shift + 1)] + [N, ONE]
    layers = {1: list(base)}
    seen = {repr(x) for x in base}
    def mentions_a(r): return r.op in ('a', 'shift') or any(isinstance(y, R) and mentions_a(y) for y in r.args)
    for size in range(2, max_size + 1):
        new = []
        for x in layers.get(size - 1, []):
            for u in (psum(x), pprod(x)):
                if repr(u) not in seen: seen.add(repr(u)); new.append(u)
            if x.op not in ('n', 'one') and not (x.op == 'shift'):
                for s in (1, 2, 3):
                    u = shift(x, s)
                    if repr(u) not in seen: seen.add(repr(u)); new.append(u)
        for ls in range(1, size - 1):
            rs = size - 1 - ls
            for x in layers.get(ls, []):
                for y in layers.get(rs, []):
                    for mk in (diff, ratio, plus, times):
                        if mk in (plus, times) and repr(x) > repr(y): continue      # commutative: one order only
                        u = mk(x, y)
                        if repr(u) in seen: continue
                        seen.add(repr(u)); new.append(u)
        layers[size] = [u for u in new if mentions_a(u)] + [u for u in new if not mentions_a(u)]
    for size in sorted(layers):
        for r in layers[size]:
            if mentions_a(r): yield r

def describe_by_relation(seq, deadline, hold=2, max_size=7):
    """Find the smallest verb composition R with R(a) constant on the visible terms, that also holds on `hold`
    held-out terms. Returns (relation, constant, predictor) or None. The only built-in test is constancy."""
    ks = sorted(k for k, v in seq.items() if v is not None and not isinstance(v, bool))
    if len(ks) < 5 + hold: return None
    a = {k: Fr(seq[k]) for k in ks}
    vis_ks = ks[:-hold]; vis = {k: a[k] for k in vis_ks}
    tried = 0
    for r in candidates(max_size):
        if time.time() > deadline: break
        tried += 1
        vals = values(r, vis, vis_ks)
        if len(vals) < 4: continue                                   # a relation must be checked on enough terms
        if len(set(vals.values())) != 1: continue                    # the only built-in description: constant
        c = next(iter(vals.values()))
        pred = predictor(r, c, vis)
        if pred is None: continue
        try:
            if all(pred(k) == a[k] for k in ks[-hold:]):             # held-out terms: the return obligation
                return r, c, pred, tried, len(vals)
        except Exception:
            continue
    return None

def predictor(r, c, known):
    """Extend the sequence by solving R(a)(N) = c for a(N): R is evaluated with a(N) = 0 and a(N) = 1, and is used
    only if it is linear in a(N) (checked with a third value)."""
    data = dict(known)
    def nxt(N):
        trial = {}
        for t in (Fr(0), Fr(1), Fr(2)):
            data[N] = t
            try: trial[t] = ev(r, data, N)
            except (KeyError, ZeroDivisionError): data.pop(N, None); return None
        data.pop(N, None)
        f0, f1, f2 = trial[Fr(0)], trial[Fr(1)], trial[Fr(2)]
        slope = f1 - f0
        if slope == 0 or (f2 - f0) != 2 * slope: return None          # not solvable for a(N) by a linear step
        return (c - f0) / slope
    def P(v):
        if v in data: return data[v]
        k = max(data)
        while k < v:
            k += 1; x = nxt(k)
            if x is None: raise ValueError('the relation does not determine the next term')
            data[k] = x
        return data[v]
    # the relation must be able to produce the next term at all
    try:
        k = max(known); test = nxt(k + 1)
        if test is None: return None
    except Exception:
        return None
    return P

# ---------------------------------------------------------------- linear relations among verb-built terms
def _nullspace(rows):
    from .describe import nullspace
    return nullspace(rows)

def basis_terms(max_shift, max_power, constant_part=True):
    """Verb-built pieces: shift(a, s) combined with n repeatedly (n^j * a(n-s)), and n^j * 1 for the constant part."""
    out = []
    for s in range(0, max_shift + 1):
        x = A if s == 0 else shift(A, s)
        for j in range(0, max_power + 1):
            out.append((x if j == 0 else _pow_n(x, j)))
    if constant_part:
        for j in range(0, max_power + 1):
            out.append(ONE if j == 0 else _pow_n(ONE, j))
    return out

def _pow_n(x, j):
    for _ in range(j): x = times(N, x)
    return x

def describe_by_linear_relation(seq, deadline, hold=2, max_shift=4, max_power=2):
    """Find a combination sum_i c_i * B_i(a) = 0 of verb-built pieces B_i (shifts of a times powers of n, and powers
    of n), with exact rational coefficients from a null space. Smallest piece sets first. Returns
    (relation text, predictor, pieces, held-out checks) or None."""
    ks = sorted(k for k, v in seq.items() if v is not None and not isinstance(v, bool))
    if len(ks) < 5 + hold: return None
    a = {k: Fr(seq[k]) for k in ks}; vis_ks = ks[:-hold]; vis = {k: a[k] for k in vis_ks}
    if sum(1 for k in ks if a[k] != 0) < 4: return None             # almost all zero: too little information
    # witness-directed composition: the shape of the failure decides which pieces are tried first. Ratios that keep
    # growing mean the relation needs powers of n (polynomial coefficients); otherwise shifts come first.
    nz = [a[k] for k in vis_ks if a[k] != 0]
    rat = [nz[i] / nz[i - 1] for i in range(1, len(nz))]
    growing = len(rat) >= 4 and all(rat[i] > rat[i - 1] for i in range(len(rat) - 3, len(rat)))
    combos = [(s, j, cp) for s in range(1, max_shift + 1) for j in range(0, max_power + 1) for cp in (False, True)]
    combos.sort(key=lambda c: ((-c[1], c[0]) if growing else (c[0], c[1]), c[2]))
    for s, j, cp in combos:
            if time.time() > deadline: return None
            pieces = [B for B in basis_terms(s, j, cp)]
            rows = []
            for k in vis_ks:
                try: row = [ev(B, vis, k) for B in pieces]
                except (KeyError, ZeroDivisionError): continue
                if any(x != 0 for x in row): rows.append(row)                   # all-zero rows are not equations
            if len(rows) < len(pieces): continue                     # one more equation than the null space needs (V110)
            ns = _nullspace(rows)
            if len(ns) != 1: continue                                # a unique relation (up to scale)
            co = ns[0]
            rel = R('lin', tuple(zip(co, pieces)))
            pred = _lin_predictor(co, pieces, vis)
            if pred is None: continue
            try:
                if all(pred(k) == a[k] for k in ks[-hold:]):
                    text = ' + '.join(f'({c})*{show(B)}' for c, B in zip(co, pieces) if c != 0) + ' = 0'
                    return text, pred, len(pieces), len(rows) - len(pieces) + hold
            except Exception:
                continue
    return None

def _lin_predictor(co, pieces, known):
    data = dict(known)
    def nxt(N):
        tot = Fr(0); lead = Fr(0)
        for c, B in zip(co, pieces):
            if c == 0: continue
            if B.op == 'a' or (B.op == 'mul' and _base(B).op == 'a'):
                lead += c * _coef_n(B, N)                            # the term in a(N) itself
            else:
                tot += c * ev(B, data, N)
        if lead == 0: return None
        return -tot / lead
    def P(v):
        if v in data: return data[v]
        k = max(data)
        while k < v:
            k += 1; x = nxt(k)
            if x is None: raise ValueError('the relation does not determine the next term')
            data[k] = x
        return data[v]
    return P

def _base(B):
    while B.op == 'mul': B = B.args[1]
    return B

def _coef_n(B, N):
    c = Fr(1)
    while B.op == 'mul': c *= N; B = B.args[1]
    return c
