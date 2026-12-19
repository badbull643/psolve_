"""V106 · problems over unbounded or real objects.

Three general moves, each checked before it is used:
- symmetry read off the problem: translation invariance of the condition and the score, checked on samples, gives a
  canonical form (smallest element 0);
- ordering by score: objects are visited level by level, and for a minimum the search stops at the first level that
  has a valid object, when the score is at least the level (checked on samples);
- pruned search: when the condition is closed under taking subsets (checked on samples), a set is built element by
  element and a branch is cut as soon as the partial set fails;
- real numbers: bound propagation gives a box; the problem is solved exactly on rational grids of finer mesh; then
  polynomial algebra (eliminate linear equalities, write the gap as a quadratic form, test it exactly for being
  positive semidefinite) can prove the grid value is the true optimum.
"""
import itertools, math, random, time
from fractions import Fraction as F
from . import spaces as SP
from . import terms as TM

# ---------------------------------------------------------------- integer sets
def _shift(x, t): return frozenset(e + t for e in x)

def translation_invariant(spec, P, S, rng, n=150):
    for _ in range(n):
        x = S.sample(rng); t = rng.randint(-50, 50)
        if spec.holds(x, P) != spec.holds(_shift(x, t), P): return False
        if spec.score is not None and spec.val(x, P) != spec.val(_shift(x, t), P): return False
    return True

def down_closed(spec, P, k, rng, n=300, spread=None):
    spread = spread or 3 * k * k
    seen = 0
    for _ in range(20 * n):
        size = rng.randint(2, k); x = frozenset(rng.sample(range(spread), size))
        if not spec.holds(x, P): continue
        seen += 1
        y = frozenset(rng.sample(sorted(x), rng.randint(0, size - 1)))
        if not spec.holds(y, P): return False
        if seen >= n: break
    return seen > 10

def level_search_min(spec, P, S, deadline, log):
    rng = random.Random(1); k = S.k
    if not translation_invariant(spec, P, S, rng):
        log.append('Unbounded sets: the condition or score changes under translation; no canonical form'); return None
    log.append('Symmetry: condition and score unchanged under translation on 150 samples, so the smallest element is fixed at 0')
    pruned = down_closed(spec, P, k, rng)
    log.append('Pruning: ' + ('the condition held for every subset of a valid set on 300 samples, so partial sets that fail are cut'
                              if pruned else 'the condition is not closed under subsets on samples; no pruning'))
    # the score must be at least the level (here: the largest element of a set whose smallest element is 0)
    for _ in range(200):
        x = frozenset([0]) | frozenset(rng.sample(range(1, 4 * k * k), k - 1))
        if spec.val(x, P) < max(x):
            log.append('Ordering by score: the score is below the level on a sample; no stopping rule'); return None
    log.append('Ordering by score: the score was at least the largest element on 200 samples, so the first level with a valid set is optimal')
    nodes = 0
    for m in itertools.count(k - 1):
        def dfs(chosen, nxt):
            nonlocal nodes
            nodes += 1
            if time.time() > deadline: raise TimeoutError
            if len(chosen) == k - 1:
                x = frozenset(chosen + [m]); return x if spec.holds(x, P) else None
            for e in range(nxt, m - (k - 1 - len(chosen)) + 1):
                c2 = chosen + [e]
                if pruned and not spec.holds(frozenset(c2 + [m]), P): continue
                r = dfs(c2, e + 1)
                if r is not None: return r
            return None
        try: found = dfs([0], 1)
        except TimeoutError:
            log.append(f'Level search stopped at level {m} ({nodes} nodes)'); return None
        if found is not None:
            v = spec.val(found, P)
            log.append(f'Level search: no valid set below level {m}; first valid set {sorted(found)} ({nodes} nodes)')
            return ('exact-structure', v, f'level search with translation symmetry and pruning; first valid level {m} '
                                          '(assumes the three properties checked on samples)')

# ---------------------------------------------------------------- polynomials (for real-number problems)
class Poly:
    __slots__ = ('c', 'n')
    def __init__(self, c, n): self.c = {m: v for m, v in c.items() if v != 0}; self.n = n
    @staticmethod
    def var(i, n): return Poly({tuple(1 if j == i else 0 for j in range(n)): F(1)}, n)
    @staticmethod
    def const(v, n): return Poly({(0,) * n: F(v)}, n)
    def _w(self, o): return o if isinstance(o, Poly) else Poly.const(o, self.n)
    def __add__(a, b):
        b = a._w(b); c = dict(a.c)
        for m, v in b.c.items(): c[m] = c.get(m, 0) + v
        return Poly(c, a.n)
    __radd__ = __add__
    def __neg__(a): return Poly({m: -v for m, v in a.c.items()}, a.n)
    def __sub__(a, b): return a + (-a._w(b))
    def __rsub__(a, b): return a._w(b) + (-a)
    def __mul__(a, b):
        b = a._w(b); c = {}
        for m1, v1 in a.c.items():
            for m2, v2 in b.c.items():
                m = tuple(x + y for x, y in zip(m1, m2)); c[m] = c.get(m, 0) + v1 * v2
        return Poly(c, a.n)
    __rmul__ = __mul__
    def __pow__(a, k):
        r = Poly.const(1, a.n)
        for _ in range(k): r = r * a
        return r
    def degree(self): return max((sum(m) for m in self.c), default=0)
    def subst(self, i, q):
        out = Poly.const(0, self.n)
        for m, v in self.c.items():
            t = Poly.const(v, self.n)
            for j, e in enumerate(m):
                t = t * ((q if j == i else Poly.var(j, self.n)) ** e)
            out = out + t
        return out

def _psd(M):
    """Exact test that a symmetric rational matrix is positive semidefinite (symmetric Gaussian elimination)."""
    M = [row[:] for row in M]; n = len(M)
    for i in range(n):
        if M[i][i] < 0: return False
        if M[i][i] == 0:
            if any(M[i][j] != 0 for j in range(i + 1, n)): return False
            continue
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            for cc in range(i, n): M[r][cc] -= f * M[i][cc]
    return True

def certify_quadratic(spec, P, nvars, best, direction, log):
    """Prove best is the optimum over all reals satisfying the linear equalities of the condition, when the gap
    (best - f for a maximum) is a quadratic polynomial after elimination."""
    v = spec.var_name; X = tuple(Poly.var(i, nvars) for i in range(nvars))
    f = TM.fast(spec.score_term)(dict(P, **{v: X}))
    gap = (Poly.const(best, nvars) - f) if direction == 'max' else (f - Poly.const(best, nvars))
    eliminated = []
    def conj(t): return conj(t.args[0]) + conj(t.args[1]) if t.op == 'and' else [t]
    for c in conj(spec.cond_term):
        if c.op != 'eq': continue
        try:
            e = TM.fast(c.args[0])(dict(P, **{v: X})) - TM.fast(c.args[1])(dict(P, **{v: X}))
        except Exception: continue
        if not isinstance(e, Poly) or e.degree() != 1: continue
        i = next(i for i in range(nvars) if e.c.get(tuple(1 if j == i else 0 for j in range(nvars)), 0) != 0 and i not in eliminated)
        a = e.c[tuple(1 if j == i else 0 for j in range(nvars))]
        q = (Poly.var(i, nvars) * a - e) * F(1, 1) * (1 / F(a))          # x_i = x_i - e / a
        gap = gap.subst(i, q); eliminated.append(i)
        log.append(f'Polynomial algebra: eliminated unknown {i} with a linear equality of the condition')
    if gap.degree() > 2: log.append('Polynomial algebra: the gap has degree above 2; no certificate'); return False
    keep = [i for i in range(nvars) if i not in eliminated]; idx = [None] + keep; n = len(idx)
    M = [[F(0)] * n for _ in range(n)]
    for m, c in gap.c.items():
        nz = [j for j in range(nvars) for _ in range(m[j])]
        if not nz: M[0][0] += c
        elif len(nz) == 1: p = idx.index(nz[0]); M[0][p] += c / 2; M[p][0] += c / 2
        else:
            p, q = idx.index(nz[0]), idx.index(nz[1])
            if p == q: M[p][p] += c
            else: M[p][q] += c / 2; M[q][p] += c / 2
    ok = _psd(M)
    log.append('Polynomial algebra: the gap is ' + ('a positive semidefinite quadratic form (a sum of squares), so the bound holds for all real values'
                                                   if ok else 'not positive semidefinite; no certificate'))
    return ok

def reals_opt(spec, P, S, deadline, log):
    """Max/min over tuples of real numbers: bound propagation, exact optimum on rational grids, then a certificate."""
    from .narrow import narrow
    r = narrow(spec, P, S, reals_ok=True)
    if r is None or not isinstance(r[0], list) or any(b is None for b in r[0]) or len(S.spaces) > 4:
        log.append('Real numbers: no small bounded grid (unbounded, or too many unknowns); continuous optimisation instead')
        return continuous_opt(spec, P, S, deadline, log)
    coords, desc = r; log.append(f'Bound propagation: the unknowns lie in {desc}')
    vals = []
    for d in (1, 2, 3, 4, 6, 8):
        if time.time() > deadline: break
        axes = [[F(i, d) for i in range(math.ceil(lo * d), math.floor(hi * d) + 1)] for lo, hi in coords]
        best = None; wit = None
        for x in itertools.product(*axes):
            if time.time() > deadline: break
            if spec.holds(x, P):
                s = spec.val(x, P)
                if best is None or (s > best if spec.kind == 'max' else s < best): best, wit = s, x
        vals.append((d, best, wit))
    if not vals or vals[-1][1] is None: return None
    log.append('Rational grids, mesh 1/d: ' + ', '.join(f'd={d}: {b}' for d, b, _ in vals))
    best, wit = vals[-1][1], vals[-1][2]
    if certify_quadratic(spec, P, len(coords), best, spec.kind, log):
        return ('exact-structure', best, f'attained at {tuple(str(c) for c in wit)} and proved by a sum-of-squares certificate')
    if len(vals) >= 3 and len({b for _, b, _ in vals[-3:]}) == 1:
        return ('pattern', best, f'the grid optimum is the same for the last three meshes ({vals[-3][0]} to {vals[-1][0]})')
    return ('search', best, 'best grid value (finer meshes may do better)')

def best_first_min(spec, P, S, deadline, log):
    """V111: a minimum over tuples of integers with lower bounds and no upper bound. If the score never decreases when
    one coordinate goes up (checked on samples), tuples are visited in order of increasing score (best-first from the
    lower corner, each tuple generated once), so the first valid tuple is optimal."""
    import heapq
    los = [sp.lo for sp in S.spaces]; rng = random.Random(5); m = len(los)
    for _ in range(300):
        x = tuple(lo + rng.randint(0, 200) for lo in los); j = rng.randrange(m)
        y = tuple(v + (1 if i == j else 0) for i, v in enumerate(x))
        try:
            if spec.val(y, P) < spec.val(x, P): log.append('Ordering by score: the score decreases when a coordinate grows; not used'); return None
        except Exception: return None
    log.append('Ordering by score: the score never decreased when one coordinate grew (300 samples), so tuples are visited in order of increasing score')
    start = tuple(los); heap = [(spec.val(start, P), start, 0)]; pops = 0
    while heap:
        if time.time() > deadline: log.append(f'Ordering by score: stopped after {pops} tuples'); return None
        sc, x, last = heapq.heappop(heap); pops += 1
        if spec.holds(x, P):
            log.append(f'Ordering by score: first valid tuple {x} after {pops} tuples')
            return ('exact-structure', sc, f'visited in order of increasing score (monotone in each coordinate, checked on samples); first valid tuple {x}')
        for j in range(last, m):                         # each tuple is generated once: increment only coordinates >= last
            y = tuple(v + (1 if i == j else 0) for i, v in enumerate(x))
            heapq.heappush(heap, (spec.val(y, P), y, j))
    return None

def stage(spec, P, deadline, log):
    try: S = spec.space(P)
    except Exception: return None
    if isinstance(S, SP.Integers) and spec.kind == 'count':
        from .symmetry import quotient_count
        q = quotient_count(spec, P, min(deadline, time.time() + 10), log)
        if q: return q
    if isinstance(S, SP.IntSubsets) and not S.finite and spec.kind == 'min':
        return level_search_min(spec, P, S, deadline, log)
    if isinstance(S, SP.Tuples) and any(isinstance(s, SP.Reals) for s in S.spaces if s is not None) and spec.kind in ('max', 'min'):
        return reals_opt(spec, P, S, deadline, log)
    if (isinstance(S, SP.Tuples) and spec.kind == 'min' and spec.score is not None and all(c is None for c in S.coords)
            and all(isinstance(sp, SP.Integers) and sp.lo is not None and sp.hi is None for sp in S.spaces)):
        return best_first_min(spec, P, S, deadline, log)
    return None

# ---------------------------------------------------------------- G1 · continuous optimisation adapter (V90–V91)
def continuous_opt(spec, P, S, deadline, log, starts=12):
    """Local optimisation of the score over tuples of reals, with the condition's equalities and inequalities as
    constraints (SLSQP). Saddle witness (V91): at a stationary point, a negative curvature direction of the objective
    along the constraints is followed ('break along the unstable direction'); if that does not improve, the witness
    rule escalates to a random restart. The result is a search value, not a proof."""
    try:
        import numpy as np
        from scipy.optimize import minimize
    except Exception:
        return None
    from . import terms as TM
    m = len(S.spaces) if isinstance(S, SP.Tuples) else 0
    if not m: return None
    v = spec.var_name
    sign = -1.0 if spec.kind == 'max' else 1.0
    f = lambda z: sign * float(spec.val(tuple(float(t) for t in z), P))
    cons = []
    def conj(t): return conj(t.args[0]) + conj(t.args[1]) if t.op == 'and' else [t]
    for c in conj(spec.cond_term):
        if c.op in ('eq', 'le', 'lt', 'ge', 'gt'):
            a, b = TM.fast(c.args[0]), TM.fast(c.args[1])
            g = (lambda a, b: lambda z: float(a(dict(P, **{v: tuple(z)}))) - float(b(dict(P, **{v: tuple(z)}))))(a, b)
            if c.op == 'eq': cons.append(dict(type='eq', fun=g))
            elif c.op in ('le', 'lt'): cons.append(dict(type='ineq', fun=(lambda g: lambda z: -g(z))(g)))
            else: cons.append(dict(type='ineq', fun=g))
    bounds = [(sp.lo if sp.lo is not None else None, sp.hi if sp.hi is not None else None) for sp in S.spaces]
    rng = random.Random(3); best = None; bx = None; saddles = 0; escapes = 0
    def rand_start():
        return np.array([rng.uniform(lo if lo is not None else -3, hi if hi is not None else 3) for lo, hi in bounds])
    z = rand_start()
    def restore(z0):
        # feasibility first (minimise the squared constraint violation), so that the optimiser starts inside
        viol = lambda z: sum(c_['fun'](z) ** 2 if c_['type'] == 'eq' else min(0.0, c_['fun'](z)) ** 2 for c_ in cons)
        try: return minimize(viol, z0, method='L-BFGS-B', bounds=bounds).x
        except Exception: return z0
    last_best = None
    for it in range(starts):
        if time.time() > deadline: break
        z = restore(z)
        try: r = minimize(f, z, method='SLSQP', bounds=bounds, constraints=cons, options=dict(maxiter=300))
        except Exception: z = rand_start(); continue
        feas = all(abs(c_['fun'](r.x)) < 1e-4 if c_['type'] == 'eq' else c_['fun'](r.x) > -1e-4 for c_ in cons)
        if feas and (best is None or r.fun < best - 1e-9): best, bx = r.fun, r.x
        # saddle witness: curvature of the objective (finite differences); follow a negative direction once
        h = 1e-4; n = len(r.x); H = np.zeros((n, n))
        try:
            for i in range(n):
                for j in range(n):
                    e_i = np.eye(n)[i] * h; e_j = np.eye(n)[j] * h
                    H[i, j] = (f(r.x + e_i + e_j) - f(r.x + e_i) - f(r.x + e_j) + f(r.x)) / h ** 2
            w, V = np.linalg.eigh((H + H.T) / 2)
        except Exception: w = [0.0]
        improved = last_best is None or (best is not None and best < last_best - 1e-9); last_best = best
        if len(w) and w[0] < -1e-3 and improved:
            saddles += 1; z = r.x + 0.1 * V[:, 0]            # the witness names a direction: follow it
        else:
            escapes += 1; z = rand_start()                  # the witness rule escalates: a fresh start
    if best is None: return None
    val = sign * best
    log.append(f'Continuous optimisation (SLSQP with the condition as constraints): best {val:.6g} at {tuple(round(float(t), 4) for t in bx)}; '
               f'{saddles} saddle witnesses followed, {escapes} restarts')
    from fractions import Fraction as F_
    vr = F_(val).limit_denominator(100000)
    return ('search', vr if abs(float(vr) - val) < 1e-6 * max(1, abs(val)) else round(val, 9), 'continuous local optimisation with saddle-witness escapes (not a proof)')
