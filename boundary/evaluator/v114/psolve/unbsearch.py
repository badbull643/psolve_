"""V108 · fair search of nested unbounded quantifiers (dovetailing), and ways for a search branch to close.

An inner `exists x in D: cond` (or `forall`) whose domain D is unbounded used to be searched x = lo, lo+1, ... until
an answer appeared, so one hopeless case froze everything outside it. Now:

1. **Closing a branch for certain.** Before searching, the condition is read for an upper limit on x, given the
   values of the outer variables:
   - interval reasoning over comparisons (V106), now also reading the outer variables' values;
   - divisibility: if `X % M == 0` is a conjunct, then X = 0 or |M| <= |X|. With X and M polynomials in x (the outer
     values substituted), a root bound (Fujiwara) on X and on M^2 - X^2 limits x. This is exact.
   With a limit, the branch is searched to the end and closed: "no x exists" is then certain.
2. **A stop rule checked on samples.** For a conjunct T(x) == C, where T does not decrease on every value seen so far
   (at least 64), the search stops once T(x) > C. The answer then rests on that observation, and it is labelled so.
3. **Fair interleaving.** Otherwise the branch is searched with a budget. When the budget runs out it raises
   NeedMore, the outer search moves on to other cases, and it comes back later with a larger budget (evaluate.py).
"""
import math
from . import terms as TM

BUDGET = [None]          # None: unlimited (the old behaviour); an int: inner steps allowed per inner search
ASSUMED = set()          # stop rules used that rest on sample-checked observations

class NeedMore(Exception):
    pass

def _conj(t):
    return _conj(t.args[0]) + _conj(t.args[1]) if t.op == 'and' else [t]

def _fujiwara(coeffs):
    """An upper bound on the absolute values of the real roots of sum c_i x^i (coeffs from degree 0 up)."""
    while coeffs and coeffs[-1] == 0: coeffs = coeffs[:-1]
    n = len(coeffs) - 1
    if n <= 0: return 0
    an = abs(float(coeffs[-1])); terms = []
    for i in range(1, n + 1):
        c = abs(float(coeffs[n - i])) / an
        if i == n: c /= 2
        terms.append(c ** (1.0 / i))
    return 2 * max(terms) * 1.000001 + 1

class Bounder:
    def __init__(self, x, lo_term, cond):
        self.x = x; self.cond = cond
        self.cs = _conj(cond)
        self.fv = sorted((TM.free_vars(cond) - {x}))
        self.divs = []; self.mono = None
        for c in self.cs:
            if c.op == 'eq':
                l, r = c.args
                if l.op == 'mod' and r.op == 'const' and r.args[0] == 0: self.divs.append((TM.fast(l.args[0]), TM.fast(l.args[1])))
                elif r.op == 'mod' and l.op == 'const' and l.args[0] == 0: self.divs.append((TM.fast(r.args[0]), TM.fast(r.args[1])))
                elif self.mono is None:
                    lf, rf = TM.free_vars(l), TM.free_vars(r)
                    if x in lf and x not in rf: self.mono = (TM.fast(l), TM.fast(r))
                    elif x in rf and x not in lf: self.mono = (TM.fast(r), TM.fast(l))

    def limit(self, env, lo):
        """An upper limit for x implied by the condition, or None."""
        best = None
        from .narrow import Narrower
        try:
            N = Narrower(self.x, {(): [lo, math.inf]}, env)
            for _ in range(20):
                if not any([N.conjunct(c) for c in self.cs]): break
            hi = N.I[()][1]
            if hi != math.inf: best = int(hi)
        except Exception:
            pass
        if self.divs:
            from .unbounded import Poly
            X1 = Poly.var(0, 1)
            for Xf, Mf in self.divs:
                try:
                    X = Xf(dict(env, **{self.x: X1})); M = Mf(dict(env, **{self.x: X1}))
                    X = X if isinstance(X, Poly) else Poly.const(X, 1); M = M if isinstance(M, Poly) else Poly.const(M, 1)
                    def co(p): d = p.degree(); return [p.c.get((i,), 0) for i in range(d + 1)]
                    G = M * M - X * X
                    if G.degree() > (X * X).degree() and co(G)[-1] > 0:
                        b = max(_fujiwara(co(G)), _fujiwara(co(X)) if X.degree() > 0 else 0)
                        b = int(math.ceil(b))
                        best = b if best is None else min(best, b)
                except Exception:
                    continue
        return best

_STATE = {}              # resumable inner searches: (bounder, outer values) -> (iterator, steps, prev, nondecr, seen)

def unbounded(q, D, pred, B, env):
    """Evaluate `exists` / `forall` over an unbounded domain D: closed by a limit, by the stop rule, or budgeted.
    A budgeted search that runs out is kept and resumed where it stopped when it is asked again."""
    lo = getattr(D, 'lo', None); ascending = getattr(D, 'hi', 0) is None and lo is not None
    try: key = (id(B), tuple(sorted(env.items())))
    except TypeError: key = None
    st = _STATE.pop(key, None) if key is not None else None
    if st is None:
        hi = B.limit(env, lo) if ascending else None
        it = iter(D); prev = None; nondecr = True; seen = 0
    else:
        it, hi, prev, nondecr, seen = st
    budget = BUDGET[0]; n = 0
    c = None
    if q == 'exists' and B.mono is not None and ascending:
        try: c = B.mono[1](env)
        except Exception: c = None
    menv = dict(env)
    for x in it:
        if hi is not None and x > hi: return q == 'forall'
        r = pred(x)
        if q == 'exists' and r: return True
        if q == 'forall' and not r: return False
        if c is not None:
            try:
                menv[B.x] = x; t = B.mono[0](menv)
                if prev is not None and t < prev: nondecr = False
                prev = t; seen += 1
                if nondecr and seen >= 64 and t > c:
                    ASSUMED.add('stop rule: a term equal to a target did not decrease on every value seen, so the search '
                                'stopped once it passed the target')
                    return False
            except Exception:
                pass
        n += 1
        if budget is not None and n >= budget:
            if key is not None and len(_STATE) < 200000: _STATE[key] = (it, hi, prev, nondecr, seen)
            raise NeedMore()
    return q == 'forall'

def has_unbounded_inner(t):
    """Does the condition contain exists/forall over an unbounded domain?"""
    for u in TM.walk(t):
        if u.op in ('exists', 'forall') and not TM._finite_static(u.args[1]): return True
    return False
