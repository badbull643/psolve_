"""V113 · symmetry (V81–V89), structure as cuts for the exact solver (V85, V93), and the quotient move (V78–V80).

B  Automatic symmetry: candidate maps of the ground set are read off its type: the 8 symmetries of a square board,
   translations of a board with wrap-around, reflection of an integer range. A map is kept if the condition and the
   score are unchanged on sampled objects (sample-checked, and labelled).
   Orbit languages: only unions of orbits of a subgroup are searched. That is exact within the family when the orbits
   are few, and otherwise a local search.
   Subgroup choice: several subgroups are tried (the full group, rotations, each reflection), keeping the best; both
   V89 selection rules (large groups, semiregular groups) are tried.
   Ceiling certificate: when a subgroup's family is searched exhaustively, its optimum is certified for that family.
   A better unsymmetric answer then proves a symmetry ceiling.
C  Window cuts: if the condition is hereditary (the restriction of a valid object to a k x k window, shifted to the
   origin, is a valid object of the k-instance; sample-checked), then every window holds at most M(k) elements, where
   M(k) is the exact optimum of the small instance. CP-SAT with only these cuts gives an upper bound. If it equals the
   best answer found, that answer is proved optimal, conditional on heredity.
G4 Quotient: if the condition is periodic in an integer coordinate (ok(x) = ok(x + m) on samples), a count over a long
   range is periods x (count over one period) + count over the remainder.
"""
import itertools, random, time
from . import spaces as SP

# ---------------------------------------------------------------- candidate maps from the type of the ground set
def _board_maps(G):
    pts = [g for g in G if isinstance(g, tuple) and len(g) == 2 and all(isinstance(c, int) for c in g)]
    if len(pts) != len(G) or not pts: return []
    r0 = min(p[0] for p in pts); r1 = max(p[0] for p in pts); c0 = min(p[1] for p in pts); c1 = max(p[1] for p in pts)
    n, m = r1 - r0, c1 - c0
    Gs = set(G); maps = {}
    cand = {'reflect rows': lambda p: (r0 + r1 - p[0], p[1]), 'reflect columns': lambda p: (p[0], c0 + c1 - p[1]),
            'rotate 180': lambda p: (r0 + r1 - p[0], c0 + c1 - p[1])}
    if n == m:
        cand.update({'transpose': lambda p: (p[1] - c0 + r0, p[0] - r0 + c0), 'anti-transpose': lambda p: (r1 - (p[1] - c0), c1 - (p[0] - r0)),
                     'rotate 90': lambda p: (p[1] - c0 + r0, c1 - (p[0] - r0)), 'rotate 270': lambda p: (r1 - (p[1] - c0), p[0] - r0 + c0)})
    for nm, f in cand.items():
        mp = {p: f(p) for p in pts}
        if set(mp.values()) == Gs: maps[nm] = mp
    return list(maps.items())

def _int_maps(G):
    xs = [g for g in G if isinstance(g, int)]
    if len(xs) != len(G) or not xs: return []
    a, b = min(xs), max(xs)
    if set(xs) != set(range(a, b + 1)): return []
    return [('reflect the range', {x: a + b - x for x in xs})]

def _apply(mp, x, S):
    if isinstance(S, SP.Subsets): return frozenset(mp[e] for e in x)
    if isinstance(S, SP.Functions): return SP.FrozenMap({mp[a]: v for a, v in x.items()}.items())
    return None

def valid_samples(spec, P, S, rng, n=60, deadline=None):
    """Valid objects, so that checks are not satisfied trivially by invalid ones: for subsets, random greedy maximal
    valid sets and their random subsets; otherwise random objects that happen to be valid."""
    out = []
    if isinstance(S, SP.Subsets) and S.k is None:
        G = list(S.ground)
        for _ in range(n):
            if deadline and time.time() > deadline: break
            rng.shuffle(G); cur = frozenset()
            for g in G:
                y = cur | {g}
                try:
                    if spec.holds(y, P): cur = y
                except Exception: pass
            out.append(cur)
            if cur: out.append(frozenset(rng.sample(sorted(cur, key=repr), rng.randint(0, len(cur)))))
        return out
    for _ in range(n * 30):
        x = S.sample(rng)
        try:
            if spec.holds(x, P): out.append(x)
        except Exception: pass
        if len(out) >= n: break
    return out

def find_symmetries(spec, P, S, rng, samples=120):
    """Maps of the ground set (read off its type) that leave the condition and score unchanged on samples."""
    G = list(S.ground) if isinstance(S, SP.Subsets) else list(S.domain) if isinstance(S, SP.Functions) else None
    if G is None: return []
    out = []
    xs = valid_samples(spec, P, S, rng, n=samples // 2, deadline=time.time() + 10) + [S.sample(rng) for _ in range(samples // 2)]
    if len([x for x in xs if spec.holds(x, P)]) < 10: return []          # too few valid objects to check anything
    for nm, mp in _board_maps(G) + _int_maps(G):
        ok = True
        for x in xs:
            y = _apply(mp, x, S)
            try:
                if spec.holds(x, P) != spec.holds(y, P): ok = False; break
                if spec.score is not None and spec.holds(x, P) and spec.val(x, P) != spec.val(y, P): ok = False; break
            except Exception: ok = False; break
        if ok: out.append((nm, mp))
    return out

def orbits(G, maps):
    """Orbits of the group generated by the maps (repeat to closure)."""
    seen = {}; orb = []
    for g in G:
        if g in seen: continue
        cur = {g}; frontier = [g]
        while frontier:
            h = frontier.pop()
            for _, mp in maps:
                k = mp[h]
                if k not in cur: cur.add(k); frontier.append(k)
        for h in cur: seen[h] = len(orb)
        orb.append(frozenset(cur))
    return orb

def orbit_search(spec, P, S, orbs, deadline, rng, exhaustive_cap=22):
    """Search unions of orbits (subsets) or orbit-constant colourings (functions). Returns (best value, object,
    exhaustive?)."""
    better = (lambda a, b: a > b) if spec.kind == 'max' else (lambda a, b: a < b)
    best = None; bx = None
    def build(choice):
        if isinstance(S, SP.Subsets): return frozenset().union(*[o for o, c in zip(orbs, choice) if c])
        return SP.FrozenMap({e: c for o, c in zip(orbs, choice) for e in o}.items())
    vals = (0, 1) if isinstance(S, SP.Subsets) else tuple(S.codomain)
    if len(orbs) * max(1, len(vals) - 1) <= exhaustive_cap:
        for choice in itertools.product(vals, repeat=len(orbs)):
            if time.time() > deadline: return best, bx, False
            x = build(choice)
            try:
                if spec.holds(x, P):
                    v = spec.val(x, P)
                    if best is None or better(v, best): best, bx = v, x
            except Exception: continue
        return best, bx, True
    choice = [rng.choice(vals) for _ in orbs]
    def score(ch):
        x = build(ch)
        try: return (spec.val(x, P) if spec.holds(x, P) else None), x
        except Exception: return None, x
    cur, x = score(choice)
    while time.time() < deadline:
        i = rng.randrange(len(orbs)); ch2 = list(choice); ch2[i] = rng.choice(vals)
        v, y = score(ch2)
        if v is not None and (cur is None or not better(cur, v)):
            choice, cur, x = ch2, v, y
            if best is None or better(v, best): best, bx = v, y
    return best, bx, False

def symmetry_stage(spec, P, deadline, log, rng=None):
    """Find symmetries, choose subgroups, search orbit languages. Returns candidates."""
    rng = rng or random.Random(4)
    if spec.kind not in ('max', 'min'): return []
    try: S = spec.space(P)
    except Exception: return []
    if not isinstance(S, (SP.Subsets, SP.Functions)): return []
    syms = find_symmetries(spec, P, S, rng)
    if not syms: log.append('Symmetry: no map read off the ground set preserves the condition and score on samples'); return []
    log.append(f'Symmetry: {len(syms)} maps preserve the condition and score on samples: ' + ', '.join(n for n, _ in syms))
    G = list(S.ground) if isinstance(S, SP.Subsets) else list(S.domain)
    subgroups = [('all found', syms)] + [(nm, [(nm, mp)]) for nm, mp in syms]
    rot = [(n, m) for n, m in syms if n.startswith('rotate')]
    if rot: subgroups.insert(1, ('rotations', rot))
    out = []; t_each = (deadline - time.time()) / max(1, len(subgroups))
    for gname, maps in subgroups:
        if time.time() > deadline: break
        orbs = orbits(G, maps)
        semireg = all(len(o) == len(orbs[0]) for o in orbs)
        v, x, exh = orbit_search(spec, P, S, orbs, min(deadline, time.time() + t_each), rng)
        if v is None: continue
        log.append(f'  orbit language under {gname}: {len(orbs)} orbits{" (semiregular)" if semireg else ""}; best {v}' +
                   (' (exhaustive: certified optimum of this family)' if exh else ''))
        out.append(('search', v, f'orbit language under {gname} ({len(orbs)} orbits)' + ('; exhaustive within the family' if exh else ''), exh, gname))
    return out

# ---------------------------------------------------------------- C · window cuts and a certified upper bound
def window_cuts(spec, P, p, deadline, small_opt, k_max=4):
    """The cuts themselves: ('at_most', (cells of a k x k window, M(k))) for every window, for the hereditary k."""
    log = []
    holder = {}
    def so(k):
        v = small_opt(k); holder[k] = v; return v
    ub = window_bound(spec, P, p, deadline, log, so, k_max=k_max, cuts_out=holder)
    return holder.get('cuts', []), log
def window_bound(spec, P, p, deadline, log, small_opt, k_max=4, cuts_out=None):
    """Upper bound for a maximum over subsets of a square board, from the exact optima M(k) of k x k instances, if
    the condition is hereditary on windows (sample-checked). small_opt(k) returns the exact optimum at size k or None."""
    try:
        from ortools.sat.python import cp_model
    except Exception:
        return None
    if spec.kind != 'max': return None
    S = spec.space(P)
    if not isinstance(S, SP.Subsets): return None
    G = list(S.ground)
    if not all(isinstance(g, tuple) and len(g) == 2 for g in G): return None
    r0 = min(g[0] for g in G); c0 = min(g[1] for g in G); n = max(g[0] for g in G) - r0 + 1
    if spec.score is None: return None
    rng = random.Random(9); Ms = {}
    for k in range(2, k_max + 1):
        if time.time() > deadline: break
        try: Sk = spec.space(dict(P, **{p: k}))
        except Exception: continue
        Gk = set(Sk.ground)
        # heredity, sample-checked: windows of valid objects at the stated size, shifted, are valid k-objects
        ok = True; seen = 0
        for x in valid_samples(spec, P, S, rng, n=30, deadline=time.time() + 8):
            seen += 1
            a = rng.randint(0, n - k); b = rng.randint(0, n - k)
            w = frozenset((e[0] - a - r0 + min(g[0] for g in Gk), e[1] - b - c0 + min(g[1] for g in Gk)) for e in x if a <= e[0] - r0 < a + k and b <= e[1] - c0 < b + k)
            if not w <= Gk or not spec.holds(w, dict(P, **{p: k})): ok = False; break
            if seen >= 40: break
        if not ok or seen < 5: continue
        m = small_opt(k)
        if m is not None: Ms[k] = m
    if not Ms: return None
    model = cp_model.CpModel(); xv = {g: model.NewBoolVar(str(g)) for g in G}; cl = []
    for k, m in Ms.items():
        for a in range(n - k + 1):
            for b in range(n - k + 1):
                cells = frozenset((r0 + a + i, c0 + b + j) for i in range(k) for j in range(k) if (r0 + a + i, c0 + b + j) in xv)
                model.Add(sum(xv[c] for c in cells) <= m); cl.append(('at_most', (cells, m)))
    if cuts_out is not None: cuts_out['cuts'] = cl
    model.Maximize(sum(xv.values()))
    solver = cp_model.CpSolver(); solver.parameters.max_time_in_seconds = max(1.0, deadline - time.time()); solver.parameters.num_workers = 1
    st = solver.Solve(model)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): return None
    ub = int(solver.BestObjectiveBound())
    log.append(f'Window cuts: windows of sizes {sorted(Ms)} hold at most {[Ms[k] for k in sorted(Ms)]} elements (exact small optima; '
               f'heredity checked on samples); upper bound {ub}' + (' (proved by the solver)' if st == cp_model.OPTIMAL else ''))
    return ub

# ---------------------------------------------------------------- G4 · the quotient move
def quotient_count(spec, P, deadline, log, rng=None):
    """A count over a long integer range whose condition is periodic: periods x count per period + remainder."""
    rng = rng or random.Random(12)
    if spec.kind != 'count': return None
    S = spec.space(P)
    if not isinstance(S, SP.Integers) or S.hi is None or S.lo is None: return None
    L = S.hi - S.lo + 1
    if L < 10 ** 6: return None
    for m in range(1, 2001):
        if time.time() > deadline: return None
        ok = True
        for _ in range(60):
            x = rng.randint(S.lo, S.hi - m)
            if spec.holds(x, P) != spec.holds(x + m, P): ok = False; break
        if ok:
            per = sum(1 for x in range(S.lo, S.lo + m) if spec.holds(x, P))
            q, r = divmod(L, m)
            rem = sum(1 for x in range(S.lo + q * m, S.hi + 1) if spec.holds(x, P))
            log.append(f'Quotient: the condition repeats with period {m} (60 samples); {q} periods of {per}, plus {rem} in the remainder')
            return ('exact-structure', q * per + rem, f'quotient by the period {m} of the condition (periodicity checked on samples)')
    return None
