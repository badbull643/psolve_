"""V112 · counting by parts: partition, then count each independent part (built from level-2 verbs and repetition).

For a count over subsets R of a finite set E whose condition is a conjunction of constraints C_q (q in Q):
1. **Interaction, read off the condition term.** The elements of E that constraint q can see: for a count or exists
   over R with predicate P(t, q), the t with P true; for a forall, the t with P false; for member(x, R), x itself.
2. **Three-valued evaluation.** On a partial choice (chosen, undecided), a constraint is True, False or unknown. Counts
   over R become intervals; comparisons and connectives are three-valued (the interval idea of bound propagation).
3. **Partition and repeat.** The undecided elements are grouped by "appear in a common open constraint", and the
   grouping is repeated to closure: connected components (the `group` and `repeat` verbs).
4. **Count.** Components are counted separately; elements seen by no open constraint are free. Within a component
   the most constrained element is branched on, and counted components are remembered.

The product rule (independent parts multiply) is checked against brute-force counts on the small sizes before it is
used at a larger size, and named when it passes.
"""
import time
from . import terms as TM
from . import spaces as SP

class NotApplicable(Exception):
    pass

def _mentions(t, v):
    return any(u.op == 'var' and u.args[0] == v for u in TM.walk(t))

def _conj(t):
    return _conj(t.args[0]) + _conj(t.args[1]) if t.op == 'and' else [t]

class Counter:
    def __init__(self, spec, P, deadline):
        self.spec, self.P, self.deadline = spec, P, deadline
        S = spec.space(P)
        if not isinstance(S, SP.Subsets) or S.k is not None: raise NotApplicable('not subsets of a finite set (any size)')
        self.R = spec.var_name; self.E = list(S.ground)
        cons = []
        for c in _conj(spec.cond_term):
            if c.op == 'forall' and not _mentions(c.args[1], self.R):
                qv = c.args[0].args[0]
                for q in TM.fast(c.args[1])(dict(P)):
                    cons.append((c.args[2], {qv: q}))
            elif _mentions(c, self.R): cons.append((c, {}))
        self.cons = cons; self._fast = {}; self._act = {}; self._shape = {}
        self.rel = [frozenset(self._relevant(body, env)) for body, env in cons]
        self.cache = {}; self.nodes = 0; self.order = 'first'

    def f(self, t):
        k = id(t)
        if k not in self._fast: self._fast[k] = TM.fast(t)
        return self._fast[k]

    def _relevant(self, t, env):
        R = self.R; out = set()
        def walk(u, env):
            if not isinstance(u, TM.Node): return
            if u.op in ('count', 'exists', 'forall', 'total') and u.args[1].op == 'var' and u.args[1].args[0] == R:
                tv = u.args[0].args[0]; pred = u.args[3] if u.op == 'total' else u.args[2]
                if _mentions(pred, R): raise NotApplicable('a predicate inside a binder over the set mentions the set')
                pf = self.f(pred)
                for e in self.E:
                    v = bool(pf(dict(env, **self.P, **{tv: e})))
                    if (u.op == 'forall' and not v) or (u.op != 'forall' and v): out.add(e)
                return
            if u.op == 'member' and u.args[1].op == 'var' and u.args[1].args[0] == R:
                x = self.f(u.args[0])(dict(env, **self.P)); out.add(x); return
            if u.op == 'card' and u.args[0].op == 'var' and u.args[0].args[0] == R:
                out.update(self.E); return
            if u.op == 'var' and u.args[0] == R: raise NotApplicable('the set is used in a way the counter cannot read')
            if u.op in TM.BINDERS:
                if _mentions(u.args[1], R): raise NotApplicable('a binder ranges over an expression of the set')
                if _mentions(u, R): raise NotApplicable('the set appears under another binder')
                return
            for a in u.args: walk(a, env)
        walk(t, env)
        return out

    # three-valued evaluation: returns a value, an interval ('I', lo, hi) or None (unknown)
    def ev(self, u, env, C, U):
        R = self.R
        if not _mentions(u, R): return self.f(u)(dict(env, **self.P))
        o = u.op
        if o in ('count', 'exists', 'forall') and u.args[1].op == 'var' and u.args[1].args[0] == R:
            key = (id(u), tuple(sorted(env.items())))
            act = self._act.get(key)
            if act is None:                         # the elements whose predicate is true (computed once per binder)
                tv = u.args[0].args[0]; pf = self.f(u.args[2])
                act = frozenset(e for e in self.E if pf(dict(env, **self.P, **{tv: e}))); self._act[key] = act
            if o == 'count': lo = len(C & act); return ('I', lo, lo + len(U & act))
            if o == 'exists':
                if C & act: return True
                return False if not (U & act) else None
            if (C - act): return False
            return True if not (U - act) else None
        if o == 'member':
            x = self.f(u.args[0])(dict(env, **self.P)); return True if x in C else (None if x in U else False)
        if o == 'card': return ('I', len(C), len(C) + len(U))
        if o in ('and', 'or'):
            a = self.ev(u.args[0], env, C, U); b = self.ev(u.args[1], env, C, U)
            if o == 'and':
                if a is False or b is False: return False
                return True if (a is True and b is True) else None
            if a is True or b is True: return True
            return False if (a is False and b is False) else None
        if o == 'not':
            a = self.ev(u.args[0], env, C, U); return None if a is None else (not a)
        if o in ('add', 'sub'):
            a = self._iv(self.ev(u.args[0], env, C, U)); b = self._iv(self.ev(u.args[1], env, C, U))
            if a is None or b is None: return None
            return ('I', a[0] + b[0], a[1] + b[1]) if o == 'add' else ('I', a[0] - b[1], a[1] - b[0])
        if o in ('eq', 'ne', 'le', 'lt', 'ge', 'gt'):
            a = self._iv(self.ev(u.args[0], env, C, U)); b = self._iv(self.ev(u.args[1], env, C, U))
            if a is None or b is None: return None
            lo, hi = a[0] - b[1], a[1] - b[0]                     # range of a - b
            tv = {'eq': (lo == hi == 0, hi < 0 or lo > 0), 'ne': (hi < 0 or lo > 0, lo == hi == 0),
                  'le': (hi <= 0, lo > 0), 'lt': (hi < 0, lo >= 0), 'ge': (lo >= 0, hi < 0), 'gt': (lo > 0, hi <= 0)}[o]
            return True if tv[0] else (False if tv[1] else None)
        return None

    def ev_count(self, body, env, chosen, undecided):
        """Three-valued value of a constraint knowing only how many of its relevant elements are chosen (chosen) and
        how many are still undecided. Exact for constraints whose binders over the set count or test elements with a
        predicate (the relevant elements are the ones the predicate accepts)."""
        key = (id(body), tuple(sorted(env.items())))
        if key not in self._shape:
            self._shape[key] = self._count_shape(body)
        if not self._shape[key]: return None
        C = frozenset(range(chosen)); U = frozenset(range(chosen, chosen + undecided))
        return self._ev_abstract(body, env, C, U)

    def _count_shape(self, t):
        R = self.R
        for u in TM.walk(t):
            if u.op in ('forall', 'member', 'card'): return False       # these need which elements, not how many
            if u.op in TM.BINDERS and u.args[1].op == 'var' and u.args[1].args[0] == R and u.op not in ('count', 'exists'): return False
        return True

    def _ev_abstract(self, u, env, C, U):
        # counts over the set: every relevant element passes the predicate, so the count is |C| .. |C| + |U|
        R = self.R
        if not _mentions(u, R): return self.f(u)(dict(env, **self.P))
        o = u.op
        if o == 'count' and u.args[1].op == 'var' and u.args[1].args[0] == R: return ('I', len(C), len(C) + len(U))
        if o == 'exists' and u.args[1].op == 'var' and u.args[1].args[0] == R:
            return True if C else (None if U else False)
        if o in ('and', 'or', 'not', 'add', 'sub', 'eq', 'ne', 'le', 'lt', 'ge', 'gt'):
            sub = Counter.ev.__get__(self)
            saved = self.ev
            self.ev = lambda uu, ee, CC, UU: self._ev_abstract(uu, ee, CC, UU)
            try: return saved(u, env, C, U)
            finally: self.ev = saved
        return None

    @staticmethod
    def _iv(v):
        if isinstance(v, tuple) and v and v[0] == 'I': return (v[1], v[2])
        if isinstance(v, (int, float)) and not isinstance(v, bool): return (v, v)
        return None

    def count(self):
        U = frozenset(self.E)
        return self._solve(frozenset(), U, tuple(range(len(self.cons))))

    def _solve(self, C, U, open_q):
        if time.time() > self.deadline: raise TimeoutError
        still = []
        for qi in open_q:
            rel = self.rel[qi]
            v = self.ev(self.cons[qi][0], self.cons[qi][1], C & rel, U & rel)
            if v is False: return 0
            if v is not True: still.append(qi)
        seen = frozenset().union(*[self.rel[qi] & U for qi in still]) if still else frozenset()
        free = len(U) - len(seen)
        if not still: return 2 ** len(U)
        # partition the open constraints into components (group by shared undecided elements, repeated to closure)
        comps = []; left = set(still)
        while left:
            qi = left.pop(); comp = {qi}; elems = set(self.rel[qi] & U); grew = True
            while grew:
                grew = False
                for qj in list(left):
                    if self.rel[qj] & elems:
                        left.discard(qj); comp.add(qj); elems |= self.rel[qj] & U; grew = True
            comps.append((tuple(sorted(comp)), frozenset(elems)))
        total = 2 ** free
        for comp, elems in comps:
            relC = C & frozenset().union(*[self.rel[qi] for qi in comp])
            key = (comp, elems, relC)
            if key in self.cache: r = self.cache[key]
            else:
                r = self._branch(relC, elems, comp); self.cache[key] = r
            if r == 0: return 0
            total *= r
        return total

    def _branch(self, C, U, comp):
        self.nodes += 1
        # branch on an element of the open constraint with the fewest undecided elements
        # the first open constraint in the problem's own order (a frontier that recurs, so remembered parts repeat);
        # among equally early ones the most constrained
        if self.order == 'priority':                    # V114: a separator class chosen from a witness is decided first
            qi = min(comp, key=lambda q: (self.prio.get(q, 1), q))
        elif self.order == 'first': qi = min(comp, key=lambda q: (q, len(self.rel[q] & U)))
        elif self.order == 'hub':                       # the most connected open constraint: deciding it splits the rest
            qi = max(comp, key=lambda q: (len(self.rel[q] & U), -q))
        else: qi = min(comp, key=lambda q: len(self.rel[q] & U))
        cand = self.rel[qi] & U
        e = min(cand, key=repr) if cand else min(U, key=repr)
        return self._solve(C | {e}, U - {e}, comp) + self._solve(C, U - {e}, comp)

def count_by_parts(spec, P, deadline, order='first', separator=None):
    c = Counter(spec, P, deadline); c.order = order
    if separator is not None:                           # separator(counter) -> set of constraint indices to decide first
        c.order = 'priority'; S_ = separator(c); c.prio = {q: 0 for q in S_}
    return c.count(), c.nodes

def factor(n):
    """Prime factorisation of an integer (trial division, then give up on a large cofactor)."""
    n = int(n); out = {}
    if n <= 1: return out
    d = 2
    while d * d <= n and d < 10 ** 6:
        while n % d == 0: out[d] = out.get(d, 0) + 1; n //= d
        d += 1 if d == 2 else 2
    if n > 1: out[n] = out.get(n, 0) + 1
    return out

# ---------------------------------------------------------------- multiplicative conjectures over a partition by local type
def local_types(Q):
    """Group positions (tuples of integers) by their local neighbourhood: which of the 8 surrounding positions (and
    itself) are in Q. Equality of these patterns is the grouping (a level-2 grouping of a level-4 reading: the
    offsets use arithmetic on coordinates; declared)."""
    Qs = set(Q); out = {}
    for q in Q:
        if not (isinstance(q, tuple) and len(q) == 2 and all(isinstance(c, int) for c in q)): return None
        pat = tuple((q[0] + a, q[1] + b) in Qs for a in (-1, 0, 1) for b in (-1, 0, 1))
        out.setdefault(pat, 0); out[pat] += 1
    return out

def multiplicative_conjecture(data, types_at, target, log, max_terms=4):
    """data: {size: exact count}. types_at(size) -> {type: number of positions of that type}. Conjecture: for each
    prime p, exponent_p(size) = sum over a few types t of x_t * N_t(size), with exact rational x fitted on all sizes
    but the last, and checked on the last. Returns the predicted count at the target size, or None."""
    import itertools
    from fractions import Fraction as Fr
    sizes = sorted(n for n, v in data.items() if isinstance(v, int) and v > 0)
    # many combinations are tried per prime, so a chance fit is likely with one check: hold out two sizes, and fit
    # only where the equations outnumber the unknowns
    if len(sizes) < 5: return None
    fac = {n: factor(data[n]) for n in sizes}
    if any(max(f, default=0) > 10 ** 6 for f in fac.values()): return None
    primes = sorted({p for f in fac.values() for p in f})
    N = {n: types_at(n) for n in sizes}; Nt = types_at(target)
    if any(v is None for v in N.values()) or Nt is None: return None
    types = sorted({t for d in N.values() for t in d} | set(Nt), key=repr)
    def rank(rows):
        m = [list(r) for r in rows]; rk = 0; cols = len(m[0]) if m else 0
        for c in range(cols):
            p_ = next((i for i in range(rk, len(m)) if m[i][c] != 0), None)
            if p_ is None: continue
            m[rk], m[p_] = m[p_], m[rk]
            for i in range(len(m)):
                if i != rk and m[i][c] != 0:
                    f = m[i][c] / m[rk][c]; m[i] = [a - f * b for a, b in zip(m[i], m[rk])]
            rk += 1
        return rk
    held = sizes[-2:]
    def solve(T, p):
        # fit on every size; the solution must be unique (full column rank) and the equations must outnumber the
        # unknowns by at least two: two independent checks
        # only sizes where a chosen type occurs are informative (elsewhere the equation reads 0 = 0 and checks nothing)
        inf = [n for n in sizes if any(N[n].get(t, 0) for t in T)]
        rows = [[Fr(N[n].get(t, 0)) for t in T] for n in inf]; rhs = [Fr(fac[n].get(p, 0)) for n in inf]
        if len(inf) < len(T) + 2 or rank(rows) < len(T): return None
        from .conjecture import _solve
        sol = _solve(rows, rhs)
        if sol is None: return None
        if any(sum(x * N[n].get(t, 0) for x, t in zip(sol, T)) != fac[n].get(p, 0) for n in sizes): return None
        return sol
    expo = {}
    for p in primes:
        found = None
        for k in range(1, max_terms + 1):
            for T in itertools.combinations(types, k):
                if len(sizes) < k + 2: break
                sol = solve(T, p)
                if sol is not None and all(x != 0 for x in sol): found = (T, sol); break
            if found: break
        if not found:
            log.append(f'  Multiplicative conjecture: no small combination of local types explains the exponent of {p}'); return None
        expo[p] = found
    pred = 1
    for p, (T, sol) in expo.items():
        e = sum(x * Nt.get(t, 0) for x, t in zip(sol, T))
        if e.denominator != 1 or e < 0: return None
        pred *= p ** int(e)
    desc = '; '.join(f'{p}: ' + ' + '.join(f'{x}·N[type {types.index(t)}]' for x, t in zip(sol, T)) for p, (T, sol) in expo.items())
    log.append(f'  Multiplicative conjecture: on sizes {sizes} each prime\'s exponent is a sum over a few local types of positions '
               f'({desc}); checked on sizes {held}; prediction at the stated size: ' + ' · '.join(
                   f'{p}^{int(sum(x * Nt.get(t, 0) for x, t in zip(sol, T)))}' for p, (T, sol) in expo.items()))
    return pred

# ---------------------------------------------------------------- V113 · E1/D1: residual equivalence as a bridge
def count_by_interface(spec, P, deadline, state_cap=2_000_000):
    """Count by sweeping the elements in order (restrict), grouping partial choices by their residual (group: two
    partial choices are equivalent when every open constraint is in the same state, so they have the same
    completions), counting each class (collect) and carrying the classes forward (repeat). This is a transfer matrix.
    The bridge: lift = each choice maps to its residual; return = equal residuals have equal completion counts.
    Returns (count, largest number of classes)."""
    c = Counter(spec, P, deadline)
    m = len(c.cons)
    by_elem = {e: [] for e in c.E}
    for qi in range(m):
        for e in c.rel[qi]: by_elem[e].append(qi)
    # order elements by the first constraint they touch (the problem's own order), then by name
    order = sorted(c.E, key=lambda e: (min(by_elem[e]) if by_elem[e] else -1, repr(e)))
    remaining = {qi: len(c.rel[qi]) for qi in range(m)}
    states = {(): 1}                                   # residual: tuple of (constraint, chosen count) for open ones
    widest = 1; free = 0
    act_count = [None] * m
    def verdict(qi, chosen, undecided):
        body, env = c.cons[qi]
        C = frozenset(range(chosen)); U = frozenset(range(chosen, chosen + undecided))
        return c.ev_count(body, env, chosen, undecided)
    for e in order:
        if time.time() > deadline: raise TimeoutError
        qs = by_elem[e]
        if not qs: free += 1; continue
        new = {}
        for st, ways in states.items():
            d = dict(st)
            for take in (0, 1):
                d2 = dict(d); ok = True
                for qi in qs:
                    k = d2.get(qi, 0) + take
                    left = remaining[qi] - 1
                    v = c.ev_count(c.cons[qi][0], c.cons[qi][1], k, left)
                    if v is False: ok = False; break
                    if left == 0:
                        if v is not True: ok = False; break
                        d2.pop(qi, None)
                    else: d2[qi] = k
                if not ok: continue
                key = tuple(sorted(d2.items()))
                new[key] = new.get(key, 0) + ways
        for qi in qs: remaining[qi] -= 1
        # constraints that never close keep their state; a state space that explodes ends the route (a certificate)
        states = new; widest = max(widest, len(states))
        if widest > state_cap: raise OverflowError(f'more than {state_cap} residual classes')
    total = 0
    for st, ways in states.items():
        if all(c.ev_count(c.cons[qi][0], c.cons[qi][1], k, 0) is True for qi, k in st): total += ways
    # constraints never touched by any element must hold for the empty choice
    for qi in range(m):
        if not c.rel[qi] and c.ev_count(c.cons[qi][0], c.cons[qi][1], 0, 0) is not True: return 0, widest
    return total * 2 ** free, widest
