"""Full-size search when enumeration is too large.

1. Probe the encoding's own condition to learn its structure, with no problem-specific knowledge:
   - is it hereditary (removing an element from a valid object keeps it valid)?
   - which small sets are minimally forbidden (every proper subset valid, the set itself not)?
   The explanation "valid  <=>  contains no forbidden set" is then tested on random and greedy objects. A mismatch is
   a certificate that the learned structure is incomplete, and the exact route is abandoned.
2. If the explanation survives, compile it for an exact solver (CP-SAT) and solve max / min / count / exists exactly
   (exact relative to the learned structure; the report says so).
3. Otherwise, local search on the typed objects (moves come from the space type).
"""
import itertools, random, time
from .spaces import Subsets

def _try(spec, x, P):
    try: return spec.holds(x, P)
    except Exception: return None

def learn_forbidden(spec, P, S, deadline, max_size=4, rng=None):
    """For a subset space: hereditary check and minimal forbidden sets of size <= max_size. Returns dict."""
    rng = rng or random.Random(0)
    G = list(S.ground); info = dict(probes=0)
    if _try(spec, frozenset(), P) is False: info['note'] = 'the empty set is not valid'; return info
    forb = []; forb_set = set()
    valid_small = {frozenset()}
    for r in range(1, max_size + 1):
        if time.time() > deadline: info['stopped_at_size'] = r; break
        nxt = set()
        for c in itertools.combinations(G, r):
            if time.time() > deadline: info['stopped_at_size'] = r; break
            fc = frozenset(c)
            if any((fc - {e}) not in valid_small for e in fc): continue      # contains a forbidden set already
            info['probes'] += 1
            v = _try(spec, fc, P)
            if v is None: info['note'] = 'the condition cannot be evaluated on smaller sets'; return info
            if v: nxt.add(fc)
            else: forb.append(fc); forb_set.add(fc)
        valid_small |= nxt
        info['max_size_probed'] = r
    info['forbidden'] = forb
    return info

def explain_check(spec, P, S, forb, deadline, rng, trials=400):
    """Test 'valid iff no forbidden set inside' on random and greedy objects. Returns (ok, counterexample)."""
    G = list(S.ground); fl = [set(f) for f in forb]
    def predicted(x): return not any(f <= x for f in fl)
    samples = []
    for _ in range(trials):
        if time.time() > deadline: break
        p = rng.random(); x = frozenset(e for e in G if rng.random() < p * 0.5)
        samples.append(x)
    # greedy maximal objects under the learned structure, which are the ones that matter for max
    for _ in range(20):
        order = G[:]; rng.shuffle(order); x = set()
        for e in order:
            if predicted(x | {e}): x.add(e)
        samples.append(frozenset(x))
    for x in samples:
        if S.k is not None and len(x) != S.k: continue
        v = _try(spec, x, P)
        if v is None: continue
        if bool(v) != predicted(set(x)): return False, sorted(x)
    return True, None

def cpsat(spec, P, S, forb, kind, seconds, size_is_score, limit_count=10 ** 6):
    try:
        from ortools.sat.python import cp_model
    except ImportError:
        return dict(status='unavailable', note='OR-Tools is not installed')
    G = list(S.ground); idx = {e: i for i, e in enumerate(G)}
    m = cp_model.CpModel(); x = [m.NewBoolVar('') for _ in G]
    for f in forb: m.Add(sum(x[idx[e]] for e in f) <= len(f) - 1)
    if S.k is not None: m.Add(sum(x) == S.k)
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = max(1.0, seconds); s.parameters.num_workers = 2
    if kind in ('max', 'min'):
        if not size_is_score: return dict(status='unsupported', note='objective is not the set size')
        (m.Maximize if kind == 'max' else m.Minimize)(sum(x))
        st = s.Solve(m); name = s.StatusName(st)
        if name not in ('OPTIMAL', 'FEASIBLE'): return dict(status=name.lower())
        w = frozenset(G[i] for i in range(len(G)) if s.Value(x[i]))
        return dict(status='optimal' if name == 'OPTIMAL' else 'feasible', value=int(round(s.ObjectiveValue())),
                    bound=int(round(s.BestObjectiveBound())), witness=w)
    if kind in ('count', 'exists'):
        class CB(cp_model.CpSolverSolutionCallback):
            def __init__(self): super().__init__(); self.n = 0; self.first = None
            def on_solution_callback(self):
                self.n += 1
                if self.first is None: self.first = frozenset(G[i] for i in range(len(G)) if self.Value(x[i]))
                if kind == 'exists' or self.n >= limit_count: self.StopSearch()
        cb = CB(); s.parameters.enumerate_all_solutions = True; s.parameters.num_workers = 1
        st = s.Solve(m, cb); name = s.StatusName(st)
        if kind == 'exists':
            return dict(status='done' if name in ('OPTIMAL', 'FEASIBLE', 'INFEASIBLE') else name.lower(), value=cb.first is not None, witness=cb.first)
        return dict(status='done' if name == 'OPTIMAL' else name.lower(), value=cb.n)
    return dict(status='unsupported')

def local_search(spec, P, S, kind, deadline, rng):
    """Generic local search for max / min on any typed space; returns best valid object found."""
    sign = 1 if kind == 'max' else -1
    best = None; bestv = None; restarts = 0
    def val(x):
        try:
            if not spec.holds(x, P): return None
            return spec.val(x, P)
        except Exception: return None
    while time.time() < deadline:
        restarts += 1
        if isinstance(S, Subsets) and S.k is None and kind == 'max':   # grow greedily from a random order
            order = list(S.ground); rng.shuffle(order); x = frozenset()
            for e in order:
                y = x | {e}
                if val(y) is not None: x = y
        elif isinstance(S, Subsets) and S.k is None and kind == 'min':  # shrink greedily from the whole ground set
            order = list(S.ground); rng.shuffle(order); x = frozenset(order)
            if val(x) is None: x = S.sample(rng)
            else:
                for e in order:
                    y = x - {e}
                    if val(y) is not None: x = y
        else:
            x = S.sample(rng)
        v = val(x)
        for _ in range(2000):
            if time.time() > deadline: break
            moved = False
            for y in S.neighbours(x, rng, 12):
                w = val(y)
                if w is not None and (v is None or sign * w > sign * v or (sign * w == sign * v and rng.random() < 0.3)):
                    x, v, moved = y, w, True; break
            if not moved and isinstance(S, Subsets) and S.k is None:   # perturb, then keep climbing
                if kind == 'max' and x: x = x - {rng.choice(list(x))}
                elif kind == 'min':
                    out = [e for e in S.ground if e not in x]
                    if out: x = x | {rng.choice(out)}
                v = val(x)
        if v is not None and (bestv is None or sign * v > sign * bestv): best, bestv = x, v
    return dict(value=bestv, witness=best, restarts=restarts)

def size_is_score(spec, P, S, rng, n=30):
    if spec.score is None: return False
    try:
        for _ in range(n):
            x = S.sample(rng)
            if spec.val(x, P) != len(x): return False
        return True
    except Exception: return False

# ---------------------------------------------------------------- learning constraints from failures (CEGAR)
def quickxplain(C, pred, deadline):
    """Minimal subset X of list C with pred(X) true, for pred monotone (supersets of a true set are true) and pred(C)
    true. Divide and conquer (Junker's QuickXplain): about k log(n/k) calls of pred for a result of size k."""
    def qx(B, D, C):
        if time.time() > deadline: return C
        if D and pred(B): return []
        if len(C) == 1: return C
        h = len(C) // 2; C1, C2 = C[:h], C[h:]
        X2 = qx(B + C1, C1, C2)
        X1 = qx(B + X2, X2, C1)
        return X1 + X2
    if pred([]): return []
    return qx([], [], list(C))
def monotonicity(spec, P, S, rng, deadline, trials=60):
    """Empirical direction of the condition on a subset space: 'down' (subsets of valid sets are valid),
    'up' (supersets of valid sets are valid), or None. A single violation rules a direction out (a certificate)."""
    G = list(S.ground); down = up = True
    e0, e1 = _try(spec, frozenset(), P), _try(spec, frozenset(G), P)
    if e0 is None or e1 is None: return None
    if e0 is False: down = False       # a down-closed condition with any valid set accepts the empty set
    if e1 is False: up = False         # an up-closed condition with any valid set accepts the whole ground set
    for _ in range(trials):
        if time.time() > deadline or not (down or up): break
        x = frozenset(e for e in G if rng.random() < rng.random())
        v = _try(spec, x, P)
        if v is None: return None
        if v and x and down:
            e = rng.choice(list(x))
            if _try(spec, x - {e}, P) is False: down = False
        if v and len(x) < len(G) and up:
            e = rng.choice([g for g in G if g not in x])
            if _try(spec, x | {e}, P) is False: up = False
        if not v and x and up:
            e = rng.choice(list(x))
            if _try(spec, x - {e}, P) is True: up = False
        if not v and len(x) < len(G) and down:
            e = rng.choice([g for g in G if g not in x])
            if _try(spec, x | {e}, P) is True: down = False
    return 'down' if down and not up else 'up' if up and not down else None

def cegar(spec, P, S, kind, direction, deadline, rng, seed_cuts=(), incumbent=None, on_cuts=None, name_after=6):
    """Exact max (direction 'down') or min (direction 'up') of |x|, learning constraints from failed candidates.
    down: a candidate that fails is shrunk to minimal failing subsets F; constraint 'not all of F'.
    up:   a candidate that fails yields minimal R with (all minus R) failing; constraint 'at least one of R'.
    Once a valid set (the incumbent) is known, the relaxation is asked only for something strictly better; if it
    proves there is none, the incumbent is optimal (given that the learned constraints are valid, which follows from
    the monotonicity seen on samples). Each round has a short time limit that doubles when the solver needs more."""
    try:
        from ortools.sat.python import cp_model
    except ImportError:
        return dict(status='unavailable')
    G = list(S.ground); idx = {e: i for i, e in enumerate(G)}; cuts = list(seed_cuts); rounds = 0; tl = 0.5
    best = None
    if incumbent is not None and _try(spec, frozenset(incumbent), P): best = frozenset(incumbent)
    named = None; tried_naming = False
    while time.time() < deadline:
        rounds += 1
        if on_cuts is not None and not tried_naming and len(cuts) - len(seed_cuts) >= name_after:
            tried_naming = True                 # ask whether the facts learned so far form a nameable family
            fam = on_cuts([c for c in cuts if c not in seed_cuts])
            if fam:
                named = fam; have = set(cuts)
                cuts = cuts + [c for c in fam['instances'] if c not in have]
                tl = max(tl, deadline - time.time())   # the family is complete: one uninterrupted exact solve
        m = cp_model.CpModel(); x = [m.NewBoolVar('') for _ in G]
        for kind_c, c in cuts:
            if kind_c == 'not_all': m.Add(sum(x[idx[e]] for e in c) <= len(c) - 1)
            elif kind_c == 'at_most': m.Add(sum(x[idx[e]] for e in c[0] if e in idx) <= c[1])     # V113: window cuts
            else: m.AddBoolOr([x[idx[e]] for e in c])
        if best is not None:
            if kind == 'max': m.Add(sum(x) >= len(best) + 1)
            else: m.Add(sum(x) <= len(best) - 1)
            for e in G: m.AddHint(x[idx[e]], 1 if e in best else 0)
        (m.Maximize if kind == 'max' else m.Minimize)(sum(x))
        s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = max(0.2, min(tl, deadline - time.time())); s.parameters.num_workers = 2
        st = s.StatusName(s.Solve(m))
        if st == 'INFEASIBLE':
            if best is None: return dict(status='no valid set', rounds=rounds, cuts=len(cuts), named=named)
            return dict(status='optimal', value=len(best), witness=best, rounds=rounds, cuts=len(cuts), named=named)
        if st not in ('OPTIMAL', 'FEASIBLE'):
            tl *= 2; continue
        cand = frozenset(G[i] for i in range(len(G)) if s.Value(x[i]))
        v = _try(spec, cand, P)
        if v is None: return dict(status='error', rounds=rounds)
        if v:
            best = cand
            if st == 'OPTIMAL': return dict(status='optimal', value=len(best), witness=best, rounds=rounds, cuts=len(cuts), named=named)
            continue
        # Several independent reasons per failed candidate: find one, patch it, look for the next (up to K).
        K = 40
        if direction == 'down':     # minimal failing subsets F of the candidate: no valid set contains all of F
            cur = set(cand)
            for _ in range(K):
                if time.time() > deadline: break
                order = list(cur); rng.shuffle(order)
                F = quickxplain(order, lambda T: _try(spec, frozenset(T), P) is False, deadline)
                if not F: break
                cuts.append(('not_all', frozenset(F)))
                cur.discard(rng.choice(F))
                if _try(spec, frozenset(cur), P): break
        else:                       # minimal R outside the candidate with (everything minus R) failing:
            Gs = frozenset(G); cur = set(cand)                          # every valid set uses some element of R
            for _ in range(K):
                if time.time() > deadline: break
                order = [g for g in G if g not in cur]; rng.shuffle(order)
                if _try(spec, Gs - frozenset(order), P) is not False: break
                R = quickxplain(order, lambda T: _try(spec, Gs - frozenset(T), P) is False, deadline)
                if not R: break
                cuts.append(('at_least_one', frozenset(R)))
                cur.add(rng.choice(R))
                if _try(spec, frozenset(cur), P): break
    return dict(status='timeout', rounds=rounds, cuts=len(cuts), value=len(best) if best is not None else None, witness=best, named=named)
