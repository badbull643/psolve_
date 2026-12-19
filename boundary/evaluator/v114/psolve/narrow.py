"""Bound propagation (V106): derive finite ranges for unbounded integer unknowns from the condition term itself.

Interval reasoning over the term tree. Forward: the interval of each sub-term from the intervals of its parts.
Backward: a comparison in a top-level conjunct narrows the intervals of the parts it constrains (add, sub, neg,
multiplication by a constant). Repeated until nothing changes. Exact: every object removed violates a conjunct.
"""
import math
from . import terms as TM
from . import spaces as SP

INF = math.inf

def _conjuncts(t):
    if t.op == 'and': return _conjuncts(t.args[0]) + _conjuncts(t.args[1])
    return [t]

def _num(x):
    return isinstance(x, (int, float)) and not isinstance(x, bool)

class Narrower:
    def __init__(self, var, atoms, P, real=()):
        self.var, self.P = var, P
        self.I = dict(atoms)              # atom key -> [lo, hi]
        self.real = set(real)             # atoms that are real numbers (no rounding to integers)

    def key(self, t):
        if t.op == 'var' and t.args[0] == self.var: return ()
        if t.op == 'index' and t.args[0].op == 'var' and t.args[0].args[0] == self.var and t.args[1].op == 'const':
            return (t.args[1].args[0],)
        return None

    def fwd(self, t):
        k = self.key(t)
        if k is not None and k in self.I: return tuple(self.I[k])
        o, a = t.op, t.args
        if o == 'const': return (a[0], a[0]) if _num(a[0]) else (-INF, INF)
        if o == 'param':
            v = self.P.get(a[0]); return (v, v) if _num(v) else (-INF, INF)
        if o == 'var':                       # an outer variable whose value is known (V108)
            v = self.P.get(a[0]); return (v, v) if _num(v) else (-INF, INF)
        if o == 'add':
            x, y = self.fwd(a[0]), self.fwd(a[1]); return (x[0] + y[0], x[1] + y[1])
        if o == 'sub':
            x, y = self.fwd(a[0]), self.fwd(a[1]); return (x[0] - y[1], x[1] - y[0])
        if o == 'neg':
            x = self.fwd(a[0]); return (-x[1], -x[0])
        if o == 'mul':
            x, y = self.fwd(a[0]), self.fwd(a[1])
            ps = [p * q for p in x for q in y if not ((p == 0 and abs(q) == INF) or (q == 0 and abs(p) == INF))]
            return (min(ps), max(ps)) if ps else (-INF, INF)
        return (-INF, INF)

    def back(self, t, lo, hi):
        """Narrow the atoms in t so that t's value can lie in [lo, hi]. Returns True if anything changed."""
        k = self.key(t)
        if k is not None and k in self.I:
            cur = self.I[k]; rnd = k not in self.real
            nlo = max(cur[0], math.ceil(lo) if (lo != -INF and rnd) else lo)
            nhi = min(cur[1], math.floor(hi) if (hi != INF and rnd) else hi)
            if (nlo, nhi) != tuple(cur): self.I[k] = [nlo, nhi]; return True
            return False
        o, a = t.op, t.args
        if o == 'add':
            x, y = self.fwd(a[0]), self.fwd(a[1])
            return self.back(a[0], lo - y[1], hi - y[0]) | self.back(a[1], lo - x[1], hi - x[0])
        if o == 'sub':
            x, y = self.fwd(a[0]), self.fwd(a[1])
            return self.back(a[0], lo + y[0], hi + y[1]) | self.back(a[1], x[0] - hi, x[1] - lo)
        if o == 'neg': return self.back(a[0], -hi, -lo)
        if o == 'mul':
            for c_side, o_side in ((a[0], a[1]), (a[1], a[0])):
                c = self.fwd(c_side)
                if c[0] == c[1] and _num(c[0]) and c[0] != 0 and abs(c[0]) != INF:
                    c = c[0]; b = sorted((lo / c, hi / c))
                    return self.back(o_side, b[0], b[1])
        return False

    def conjunct(self, c):
        o, a = c.op, c.args
        if o == 'eq':
            x, y = self.fwd(a[0]), self.fwd(a[1])
            return self.back(a[0], y[0], y[1]) | self.back(a[1], x[0], x[1])
        if o in ('le', 'lt'):
            d = 1 if (o == 'lt' and not self.real) else 0     # integers: x < y means x <= y - 1
            x, y = self.fwd(a[0]), self.fwd(a[1])
            return self.back(a[0], -INF, y[1] - d) | self.back(a[1], x[0] + d, INF)
        return False

def narrow(spec, P, S, reals_ok=False):
    """Return (a finite space, description) if the condition bounds every unbounded integer unknown, else None.
    With reals_ok, tuples of real numbers are allowed too, and the result is ('box', [(lo, hi), ...]) instead."""
    t = getattr(spec, 'cond_term', None)
    if t is None or S.finite: return None
    var = spec.var_name; real = []
    def rng_of(sp): return [sp.lo if sp.lo is not None else -INF, sp.hi if sp.hi is not None else INF]
    if isinstance(S, SP.Integers): atoms = {(): rng_of(S)}
    elif isinstance(S, SP.Tuples):
        atoms = {}
        for i, (c, sp) in enumerate(zip(S.coords, S.spaces)):
            if c is not None: continue
            if isinstance(sp, SP.Reals):
                if not reals_ok: return None
                real.append((i,))
            elif not isinstance(sp, SP.Integers): return None
            atoms[(i,)] = rng_of(sp)
    else: return None
    N = Narrower(var, atoms, P, real); cs = _conjuncts(t)
    for _ in range(50):
        if not any([N.conjunct(c) for c in cs]): break
    if any(abs(v) == INF for lo_hi in N.I.values() for v in lo_hi): return None
    if isinstance(S, SP.Integers):
        lo, hi = N.I[()]; return SP.integers(int(lo), int(max(lo - 1, hi))), f'integers({int(lo)}, {int(hi)})'
    if real:
        from fractions import Fraction as Fr
        box = [tuple(Fr(v).limit_denominator(10 ** 6) for v in N.I[(i,)]) if (i,) in N.I else None for i in range(len(S.coords))]
        return box, 'box ' + ' x '.join(f'[{lo}, {hi}]' for lo, hi in box)
    coords = []
    for i, (c, sp) in enumerate(zip(S.coords, S.spaces)):
        if c is not None: coords.append(c)
        else:
            lo, hi = N.I[(i,)]; coords.append(range(int(lo), int(hi) + 1))
    return SP.tuples(*coords), 'tuples(' + ', '.join(f'{r.start}..{r.stop - 1}' if isinstance(r, range) else '...' for r in coords) + ')'
